import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2080911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16108052592) (lf 57349) (lf 57349)) (lf 8707709976289488437388) (lf 15906480269) (lf 2056439)) (node (lf 95118293082253) (lf 32988906012708) (lf 5704810516) (lf 3309861)) (node (lf 121506572230805) (lf 139101174472861) (lf 1013431976446263456) (lf 9664364560)) (node (lf 6912548903) (lf 56630151028807) (lf 110016382146554406048989228) (lf 125357211287616))) (node (node (lf 2483200005) (lf 16040452263) (lf 16040714383) (lf 16577781975)) (node (lf 7674638247921714299016) (lf 106115288703145) (lf 1794139) (lf 3178813)) (node (lf 270353) (lf 12953575611) (lf 9003074085041039229092) (lf 123155772080156)) (node (lf 26391030841380) (lf 7896134315035445444742) (lf 9298226494919463764140) (lf 876611))) (node (node (lf 9597689991) (lf 91880723694654925561987088) (lf 101553901283135817486237712) (lf 8389492796)) (node (lf 46732801122323) (lf 9224227824150620029082) (lf 1135030266232520908) (lf 3195211)) (node (lf 123708011454621) (lf 869299194305118384) (lf 9076870067985174806694) (lf 105564391079976)) (node (lf 8560118009301034107016) (lf 7969930299079227113608) (lf 8855513644349823500462) (lf 138551887888456))) (node (node (lf 4899020805) (lf 132503030800529) (lf 132505178546321) (lf 3227907)) (node (lf 2214764553) (lf 68723570745373) (lf 15101321423) (lf 3162479)) (node (lf 88253503491431971867082756) (lf 55530505183301) (lf 893035) (lf 109963242962996)) (node (lf 3288703013) (lf 1925327) (lf 8892402629997261095088) (lf 125359358771296)))) (node (node (node (lf 286727) (lf 7449485359) (lf 6376005711) (lf 2056419)) (node (lf 1171471) (lf 101716973740181) (lf 5839142982) (lf 3309863)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 15504023779) (lf 126453501706256)) (node (lf 88859811084653856798556166) (lf 56630687883271) (lf 132507057823949) (lf 131954281152576))) (node (node (lf 11074084997) (lf 35737416622121) (lf 62127843434569) (lf 2072827)) (node (lf 1204243) (lf 1531963) (lf 14967087323) (lf 3309885)) (node (lf 6509830161) (lf 35738356260897) (lf 9003074085041038983332) (lf 15771861020)) (node (lf 97318121824421) (lf 40136939708425) (lf 62129856700463) (lf 16107044931))) (node (node (lf 10134610055) (lf 106114751783081) (lf 114912858284177) (lf 1139548160517701820)) (node (lf 3556941829) (lf 68723839311931) (lf 53332690034775) (lf 3178833)) (node (lf 303139) (lf 869298094524989600) (lf 132506789404873) (lf 11274977320)) (node (lf 483375) (lf 8560262142083443753096) (lf 62129856716849) (lf 15435874388))) (node (node (lf 40134926016521) (lf 1466419) (lf 8855378520966094717072) (lf 3326211)) (node (lf 2147647496) (lf 95509714816837451367415836) (lf 6510329936) (lf 3309935)) (node (lf 125905692598437) (lf 55531042086981) (lf 1941739) (lf 125356405981236)) (node (lf 7315234853) (lf 1679437) (lf 1007715) (lf 131956428636256)))) (node (node (node (lf 1597573) (lf 4228243471) (lf 5302181903) (lf 1859763)) (node (lf 113261375774854) (lf 9002857885867424759956) (lf 9076798002144061571222) (lf 3260715)) (node (lf 4228128795) (lf 1564735) (lf 55531981545509) (lf 138548129792016)) (node (lf 127005338427527) (lf 118211393167559) (lf 132507057627309) (lf 14362001475))) (node (node (lf 11074183301) (lf 35737416605737) (lf 62127843418185) (lf 2056379)) (node (lf 14161191059) (lf 8254890043) (lf 9224371956933029675162) (lf 3227973)) (node (lf 6509830173) (lf 35738289143840) (lf 60480052543526) (lf 13422362659)) (node (lf 128104984289445) (lf 40136872591368) (lf 132507192058063) (lf 13422461000))) (node (node (lf 13356032135) (lf 132504104607919) (lf 123709085556937) (lf 137455464202430)) (node (lf 46732801187861) (lf 35738221977629) (lf 6510338127) (lf 3342673)) (node (lf 1351717) (lf 680003) (lf 132506789388457) (lf 126455112319016)) (node (lf 1433773) (lf 876623) (lf 508967238280806448) (lf 16912449620))) (node (node (lf 110510650499207) (lf 483379) (lf 5704933395) (lf 3244301)) (node (lf 102265051635858) (lf 103916399665309) (lf 6510215200) (lf 3219847)) (node (lf 125906229502117) (lf 97926681079912863791333380) (lf 1941613) (lf 131953475846196)) (node (lf 12685025453) (lf 5167947789) (lf 811059) (lf 15772450916)))) (node (node (node (lf 106662426886276) (lf 12819243183) (lf 16040730831) (lf 16980549813)) (node (lf 2951695242168969052168) (lf 4161159206) (lf 123709622509769) (lf 3211569)) (node (lf 1318945) (lf 532543) (lf 55531914428452) (lf 13087506460)) (node (lf 26940786663461) (lf 118210990497927) (lf 139104127393965) (lf 15301640259))) (node (node (lf 1105927) (lf 35737416572945) (lf 53331750363153) (lf 8389607532)) (node (lf 1220629) (lf 12685107355) (lf 139103322218701) (lf 3211591)) (node (lf 6510092321) (lf 106115691421857) (lf 9076870068535266394310) (lf 15435874339)) (node (lf 8560118009301034123428) (lf 119311039013063) (lf 132507191861423) (lf 126457259802696))) (node (node (lf 4899020807) (lf 106114751766673) (lf 123709085556881) (lf 1126035162746568894)) (node (lf 99516339626117) (lf 68723839311901) (lf 123710025195735) (lf 3195245)) (node (lf 55528894308389) (lf 1728707) (lf 1049465172316979368) (lf 138549740404776)) (node (lf 1925295) (lf 1794253) (lf 132507192107217) (lf 14362173526))) (node (node (lf 110512261177481) (lf 12550824083) (lf 14698569875) (lf 3178789)) (node (lf 88521223397525) (lf 106115557138589) (lf 1013431976714764496) (lf 105562780467216)) (node (lf 1368103) (lf 918844288368394372) (lf 68727060930637) (lf 109964048269376)) (node (lf 15906218149) (lf 14832738501) (lf 2056437) (lf 15772467302))))) (node (node (node (node (node (lf 155653) (lf 16912449643) (lf 155653) (lf 155653)) (lf 1433647) (lf 8707854109071898083468) (lf 2023651)) (node (lf 112710479126669) (lf 32988906012692) (lf 1761367) (lf 3326245)) (node (lf 88521223348365) (lf 103915996946589) (lf 1013430876934635680) (lf 117657408552976)) (node (lf 56627600613383) (lf 56630687899719) (lf 110016824881924623630434348) (lf 126456722931776))) (node (node (lf 4630683653) (lf 16040583343) (lf 8781650092566125265038) (lf 2056315)) (node (lf 7674638256168252850316) (lf 12886417588) (lf 6376087635) (lf 3195197)) (node (lf 532513) (lf 12953575599) (lf 8707908163813707907236) (lf 125354795368476)) (node (lf 22542538801160) (lf 8486430125394151096454) (lf 1957999) (lf 1925187))) (node (node (lf 10134560903) (lf 91882494649641645491191848) (lf 101553901350691461298487312) (lf 1139548161054703836)) (node (lf 1946329093) (lf 1548349) (lf 1008927827197264028) (lf 3244363)) (node (lf 123708011454609) (lf 869299194305118368) (lf 132506789404901) (lf 11274838056)) (node (lf 385069) (lf 8560226109437932765320) (lf 1974385) (lf 14362001492))) (node (node (lf 40134925950981) (lf 132504104607889) (lf 132506252353681) (lf 3252619)) (node (lf 262164) (lf 95507501207548606221221916) (lf 14967070935) (lf 3211631)) (node (lf 88255274378863047984037892) (lf 55531042054213) (lf 909419) (lf 12080283700)) (node (lf 4094042157) (lf 1794243) (lf 1085498367919390896) (lf 126458870415456)))) (node (node (node (lf 9518817198302440767492) (lf 4228243495) (lf 7449747535) (lf 2056403)) (node (lf 9961593105863934074886) (lf 134702591025301) (lf 6308945990) (lf 3162411)) (node (lf 8117414157133615939724) (lf 7084401006900703232156) (lf 1053968771944571074) (lf 9664552976)) (node (lf 96218610196615) (lf 98530627489893313900199942) (lf 132507057823917) (lf 138551351017536))) (node (node (lf 13221568645) (lf 62125695688745) (lf 62128917192783) (lf 16980599003)) (node (lf 10134659219) (lf 4228358203) (lf 16846135515) (lf 3350935)) (node (lf 6510092321) (lf 35738356162593) (lf 1892455) (lf 131951865233436)) (node (lf 101716705222823) (lf 44535120453641) (lf 13503521126143666798638) (lf 16107724912))) (node (node (lf 11208351879) (lf 97318524493969) (lf 132506252353743) (lf 9335178535360133824700)) (node (lf 5704425477) (lf 68723570860085) (lf 6510338139) (lf 3211601)) (node (lf 319523) (lf 1597507) (lf 132506789404841) (lf 117659019165736)) (node (lf 876591) (lf 647245) (lf 62129722499121) (lf 876628))) (node (node (lf 4899282953) (lf 434227) (lf 1728595) (lf 3350935)) (node (lf 1269787) (lf 106115557187765) (lf 53332622835744) (lf 3342703)) (node (lf 99517145063557) (lf 46734412128261) (lf 1958123) (lf 126455917625396)) (node (lf 7315365933) (lf 5436448837) (lf 1007699) (lf 138553498501216)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 7449862223) (lf 1728691)) (node (lf 44533509398537) (lf 9002839869819446395028) (lf 9076770979996205891734) (lf 3309867)) (node (lf 6375858209) (lf 4362592315) (lf 59930162274341) (lf 92369446043676)) (node (lf 95668787273862) (lf 127007486189767) (lf 139104127590605) (lf 14362894422))) (node (node (lf 13221666949) (lf 62125695672361) (lf 62128917192781) (lf 16846119099)) (node (lf 10403111059) (lf 4228341811) (lf 139103322218715) (lf 3293509)) (node (lf 53330676293661) (lf 35738289045536) (lf 495452590436827174) (lf 688163)) (node (lf 101716705222793) (lf 43985364631560) (lf 132507192058031) (lf 117661166649416))) (node (node (lf 1122313) (lf 106114751766697) (lf 132505178579145) (lf 137455464071358)) (node (lf 46732801122309) (lf 68723839311925) (lf 6376087639) (lf 3211615)) (node (lf 29140078370853) (lf 811075) (lf 128108474212521) (lf 11275165736)) (node (lf 1532077) (lf 12175328519692063703106) (lf 62129789599792) (lf 123159664394326))) (node (node (lf 110512261111943) (lf 417811) (lf 5839151123) (lf 3211535)) (node (lf 119859250946194) (lf 139100906021045) (lf 123709890961617) (lf 85771570872336)) (node (lf 125906229436549) (lf 125907840344261) (lf 68727060930661) (lf 138550545711156)) (node (lf 15906250925) (lf 14027432133) (lf 679987) (lf 131956697071716)))) (node (node (node (lf 1409359877) (lf 16040468655) (lf 14966972615) (lf 16443547829)) (node (lf 2951695242168969035784) (lf 507954) (lf 15034163414) (lf 3244337)) (node (lf 270365) (lf 4362592303) (lf 59380406452260) (lf 109961632350236)) (node (lf 22542605918217) (lf 127007083520135) (lf 9298240007368016167084) (lf 15302418532))) (node (node (lf 2617319431) (lf 62126769446953) (lf 62127843385361) (lf 68727664902204)) (node (lf 1946329107) (lf 16845873339) (lf 123709890863261) (lf 3227975)) (node (lf 53330676293649) (lf 106115691389105) (lf 9076870068535266394278) (lf 16107044899)) (node (lf 8560081976655523119240) (lf 114912455614601) (lf 16040911055) (lf 13422649416))) (node (node (lf 40134925950983) (lf 132504104607917) (lf 132505178579089) (lf 3162371)) (node (lf 85771907383428) (lf 33538661785629) (lf 15101321435) (lf 3244397)) (node (lf 55528088969221) (lf 1859779) (lf 1080992019110232232) (lf 105565196386356)) (node (lf 1925307) (lf 1925325) (lf 132507192107185) (lf 15772336214))) (node (node (lf 1155085) (lf 102266662445202) (lf 5704925252) (lf 3195173)) (node (lf 103914654638235) (lf 139101174472885) (lf 8302034753247350751392) (lf 9664225296)) (node (lf 3154452519) (lf 1026932878448541828) (lf 68727060930605) (lf 12885590080)) (node (lf 12684992653) (lf 15906480325) (lf 2007267) (lf 131956831289446))))) (node (node (node (node (node (lf 286725) (lf 16913358972) (lf 286725) (lf 286725)) (lf 3288719399) (lf 1695823) (lf 2023635)) (node (lf 112711552966797) (lf 29140413874196) (lf 51682885648454) (lf 3162407)) (node (lf 121506840682645) (lf 139100905971885) (lf 1859683) (lf 123154966773776)) (node (lf 6912598055) (lf 47833655336967) (lf 110016824868412175078228012) (lf 12885778496))) (node (node (lf 4630814725) (lf 16040452239) (lf 1712209) (lf 8389615707)) (node (lf 7674638256168252850312) (lf 12416614568) (lf 8255168603) (lf 3244349)) (node (lf 794657) (lf 105565935583406) (lf 9003056068993060733092) (lf 126454307012636)) (node (lf 26391030841352) (lf 1646665) (lf 62129856897103) (lf 1597547))) (node (node (lf 11208302727) (lf 91882494582086001678942224) (lf 123709085573321) (lf 1139548161054703804)) (node (lf 3557007381) (lf 35738222026805) (lf 1135028616763637916) (lf 3293515)) (node (lf 105563922071696) (lf 869299194305052832) (lf 128108608659657) (lf 13087604776)) (node (lf 876589) (lf 8560262138234951729288) (lf 62129856946257) (lf 15033172052))) (node (node (lf 2751602697) (lf 7084346957107568115856) (lf 8855446076609906966728) (lf 3260675)) (node (lf 163848) (lf 95509714830349899919687708) (lf 14967038159) (lf 3244399)) (node (lf 88255274414894044026257412) (lf 46734143692805) (lf 876643) (lf 117659824472116)) (node (lf 7315267629) (lf 1925339) (lf 1085498367650955440) (lf 15033262176)))) (node (node (node (lf 1106053) (lf 3154436111) (lf 6375989319) (lf 2056371)) (node (lf 113809185431687) (lf 6936804533563976614036) (lf 9076798002144061571270) (lf 3195179)) (node (lf 8117414155484147122316) (lf 9298023808194401697948) (lf 1876069) (lf 15771762704)) (node (lf 127005338443943) (lf 98531217785703672605851654) (lf 139104396091597) (lf 688195))) (node (node (lf 11074117765) (lf 35737416622097) (lf 62127843434513) (lf 16980598971)) (node (lf 10403094675) (lf 4094124083) (lf 14832853147) (lf 3178821)) (node (lf 2214830097) (lf 35738221944865) (lf 61029808136231) (lf 138548935098396)) (node (lf 128104984289447) (lf 44535120437257) (lf 13503516619794991923246) (lf 16912449603))) (node (node (lf 11208417415) (lf 132503030849705) (lf 123709085573265) (lf 1139544861982818492)) (node (lf 5704687637) (lf 68723570860061) (lf 53332690001999) (lf 3244369)) (node (lf 417827) (lf 565315) (lf 128108608430249) (lf 123156577386536)) (node (lf 876603) (lf 876621) (lf 62129789829200) (lf 1925204))) (node (node (lf 79791760605864921497911300) (lf 3959857203) (lf 5839167571) (lf 3178761)) (node (lf 120407060603027) (lf 106115557187741) (lf 6510329888) (lf 3252619)) (node (lf 125906229469349) (lf 55531042021381) (lf 1925347) (lf 12080472116)) (node (lf 3984766962290204639244) (lf 7315529805) (lf 1007667) (lf 126459138850916)))) (node (node (node (lf 1597575) (lf 4058562945784431820814) (lf 14027448519) (lf 9224480056518695862450)) (node (lf 44533509529617) (lf 9002857884217955877012) (lf 9076798002144061472918) (lf 3326251)) (node (lf 34087008157710) (lf 4362592315) (lf 59380406698052) (lf 98966515908636)) (node (lf 126455515504774) (lf 113812943986823) (lf 139104127590573) (lf 15033172035))) (node (node (lf 13221798021) (lf 35737416605713) (lf 53331750395921) (lf 2072701)) (node (lf 12013723795) (lf 8254906427) (lf 123709890977949) (lf 3342661)) (node (lf 4362346513) (lf 35738154827808) (lf 56631426072614) (lf 14362001443)) (node (lf 128105521225897) (lf 43985364615176) (lf 16175194319) (lf 123158724870216))) (node (node (lf 1140924423) (lf 97318390276241) (lf 114912724066449) (lf 137454927200446)) (node (lf 83418980840616371454885892) (lf 35738221912093) (lf 6376054863) (lf 3318163)) (node (lf 55528357437477) (lf 1614019) (lf 132506789159081) (lf 15771959336)) (node (lf 1925293) (lf 1695949) (lf 62129655382064) (lf 125358687682646))) (node (node (lf 110510650499205) (lf 12550840499) (lf 14698602707) (lf 3244303)) (node (lf 1286173) (lf 139100906021021) (lf 123709890896033) (lf 92368640737296)) (node (lf 810742502202318980) (lf 112713432342661) (lf 62129722662989) (lf 12885450816)) (node (lf 12684992677) (lf 14832771277) (lf 67076786634802) (lf 138553766936676)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 16040714439) (lf 2023655)) (node (lf 6493974569610265067656) (lf 409638) (lf 14564376776) (lf 3309873)) (node (lf 4362346525) (lf 516155) (lf 130307766132933) (lf 10469670940)) (node (lf 26940786663433) (lf 127008023109831) (lf 8855504637150434525356) (lf 15435874371))) (node (node (lf 4764803079) (lf 62125695639569) (lf 62128917192721) (lf 8389607484)) (node (lf 3556941843) (lf 12819325083) (lf 139103322218653) (lf 3342663)) (node (lf 106113677893777) (lf 106115691389089) (lf 9076843046387410583718) (lf 16912449571)) (node (lf 8560118005452542083208) (lf 119310502109321) (lf 16040911023) (lf 15772221512))) (node (node (lf 1140924421) (lf 106114751733905) (lf 132506252353737) (lf 3187075)) (node (lf 98966046916740) (lf 68723570810925) (lf 123710025162959) (lf 3309933)) (node (lf 55528894341157) (lf 1613893) (lf 1080992018976014504) (lf 12080144436)) (node (lf 128655344124076) (lf 1695939) (lf 1085498367919587536) (lf 131955757547606))) (node (node (lf 9887797121271134789636) (lf 1482805) (lf 5704925204) (lf 3227941)) (node (lf 86322065875085) (lf 106115557073053) (lf 1013431976714764448) (lf 13087408144)) (node (lf 56628003282983) (lf 1630279) (lf 68726792429645) (lf 117660629778496)) (node (lf 15906349229) (lf 13758931085) (lf 2007251) (lf 138553901154406))))) (node (node (node (node (node (lf 155655) (lf 138554572243056) (lf 155655) (lf 155655)) (lf 4228259887) (lf 5436465223) (lf 2023603)) (node (lf 918828891648401540) (lf 32988905898004) (lf 6308946002) (lf 3211559)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 6913040483) (lf 125353990062096)) (node (lf 6912532487) (lf 56629748359175) (lf 139104396091621) (lf 15772155968))) (node (node (lf 10000343173) (lf 1450033) (lf 53331750412361) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 12886417576) (lf 549490837693284378) (lf 3277117)) (node (lf 4362346513) (lf 1581121) (lf 9003074083391570215076) (lf 10469859356)) (node (lf 26391030824968) (lf 44535120453701) (lf 62129856897071) (lf 1925315))) (node (node (lf 13355786375) (lf 91882494649641645491191824) (lf 132505178595529) (lf 1139548161054572732)) (node (lf 5704491029) (lf 35738222026781) (lf 1826911) (lf 3342667)) (node (lf 123156108116112) (lf 869299194036617376) (lf 128108608659625) (lf 109962437656616)) (node (lf 385059) (lf 8560262142083443769480) (lf 62129856946225) (lf 15301640276))) (node (node (lf 4899086345) (lf 8855301943827497320616) (lf 8265082710607389065360) (lf 3293443)) (node (lf 262152) (lf 95509714830349899919622172) (lf 1843297) (lf 3285391)) (node (lf 99517413531813) (lf 55530236715013) (lf 1007723) (lf 123157382692916)) (node (lf 4094009381) (lf 1053962173398220994) (lf 1085497268139327664) (lf 15772418144)))) (node (node (node (lf 1204357) (lf 7449468967) (lf 7449731143) (lf 1859795)) (node (lf 113811198713999) (lf 9002857885867424759972) (lf 8191327264458147414166) (lf 3244331)) (node (lf 8117414157133615890572) (lf 9298023808193998979228) (lf 59930162520101) (lf 131951059927056)) (node (lf 127004935774343) (lf 98531217821735768159698950) (lf 139104396091565) (lf 1597524))) (node (node (lf 13221601413) (lf 62126769446959) (lf 53331750395977) (lf 2056411)) (node (lf 12013707411) (lf 4094124059) (lf 14967070875) (lf 3195205)) (node (lf 4362346525) (lf 35738289143856) (lf 60480052543558) (lf 548899)) (node (lf 101716705222821) (lf 43985364631620) (lf 16175194343) (lf 16913031292))) (node (node (lf 13355901063) (lf 106114751783057) (lf 132505178595473) (lf 137455464202462)) (node (lf 46731190509573) (lf 35738221977645) (lf 6510338135) (lf 3293521)) (node (lf 811043) (lf 581699) (lf 132506789388489) (lf 125355600674856)) (node (lf 10994736881380318609442) (lf 745551) (lf 62129789829168) (lf 16107044948))) (node (node (lf 92918464454791) (lf 3557187603) (lf 6107603027) (lf 3211529)) (node (lf 120409073885339) (lf 139101174472891) (lf 53332622835744) (lf 3187075)) (node (lf 125905424130181) (lf 97926090784102505085681668) (lf 2056427) (lf 15772057652)) (node (lf 11879686309) (lf 7315497029) (lf 811091) (lf 15301697636)))) (node (node (node (lf 1597587) (lf 11879702695) (lf 14966989007) (lf 16980549861)) (node (lf 2951695233922430500872) (lf 9002857885867424645268) (lf 9076798001593970114710) (lf 3178801)) (node (lf 51681207468046) (lf 4362592303) (lf 59380406698020) (lf 105563585773596)) (node (lf 1384489) (lf 127008023060679) (lf 130307497500845) (lf 15033983072))) (node (node (lf 7231862348606289805445) (lf 62126769446957) (lf 62128917192777) (lf 68727732019261)) (node (lf 14161240211) (lf 12819341499) (lf 139103053766813) (lf 3162439)) (node (lf 6509830161) (lf 106115691421873) (lf 60480052314150) (lf 15301640227)) (node (lf 6789194545579406164104) (lf 114912455614661) (lf 16175194287) (lf 125357748158536))) (node (node (lf 2751537159) (lf 132503030833321) (lf 132506252353741) (lf 135255903944894)) (node (lf 99516339626131) (lf 68723839311917) (lf 12913153249393756520526) (lf 3178861)) (node (lf 29139809902597) (lf 1630403) (lf 1080992019110461608) (lf 131952670539816)) (node (lf 1532079) (lf 1679555) (lf 132507192107241) (lf 126458199326806))) (node (node (lf 110512261111941) (lf 12148170899) (lf 14430134419) (lf 3277077)) (node (lf 33537319477269) (lf 106115557138605) (lf 123709622460577) (lf 98965710602256)) (node (lf 1026915284316102788) (lf 125907571875973) (lf 62129722662957) (lf 13087801408)) (node (lf 11611185293) (lf 15906513101) (lf 2023669) (lf 15435915366)))) (node (node (node (lf 4630585349) (lf 11745419407) (lf 16040845519) (lf 2023639)) (node (lf 7674566190327676371080) (lf 507942) (lf 15034163400) (lf 3326257)) (node (lf 6509830173) (lf 516143) (lf 9003074085041039229124) (lf 117658213859356)) (node (lf 26940786647049) (lf 127008023044231) (lf 9298240007368015970476) (lf 15436636262))) (node (node (lf 4765048839) (lf 62126769446929) (lf 101553310987325458780586000) (lf 68727664902204)) (node (lf 5704425491) (lf 16845856923) (lf 139103053652125) (lf 3162443)) (node (lf 123705863938193) (lf 7121298999747529801888) (lf 9076870068535266164902) (lf 98967321215016)) (node (lf 8560118009301034123400) (lf 8560262142083443769540) (lf 16040714415) (lf 131954818023496))) (node (node (lf 2751537157) (lf 132504104607913) (lf 123709085524113) (lf 3195139)) (node (lf 10134634630) (lf 68723570810909) (lf 15101321431) (lf 3342701)) (node (lf 55528894275589) (lf 46734412161093) (lf 1925227) (lf 13087703092)) (node (lf 1417261) (lf 1794255) (lf 1085498367919587504) (lf 138552827412566))) (node (node (lf 86321394720901) (lf 33538661720085) (lf 46734747664404) (lf 3260709)) (node (lf 103914386186389) (lf 139101174472877) (lf 1013431976714698912) (lf 109960827043856)) (node (lf 2751782919) (lf 47834058006599) (lf 68726792429613) (lf 123158187999296)) (node (lf 15906218125) (lf 15906611405) (lf 2007219) (lf 16107044971))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x474404c3190661 0x20361c184849017 0xa3614685ff052d 0x121a0b5c0d902d6) (w 0x17ac23d45ff88da 0xc8c0ee480f8c72 0x15341e143218642 0x19342fc86489023)) (q (w 0x193606682828c93 0x1394246481384d6 0x17c414e48158c3e 0x33407148178a6a) (w 0x148c2fd85289033 0x1814305864e8a47 0x3e405680f08a53 0x3e62f98486815b))) (q (q (w 0x190a40dc26b0535 0x11b423e481d8c52 0x208630f8490903f 0x1252411c46d0911) (w 0xe44247c48f0c0a 0x314141449589ba 0x1dcc2c38768904b 0x141c29748278ee2)) (q (w 0x20ae31486469053 0x20aa416c46d0909 0x1462417c2fb0c32 0x154c3c048318bde) (w 0x14f2419c7410ef2 0x18a43224835872e 0x5b43f881dc906f 0x94c0ee483982ce)))) (q (q (q (w 0x20f63e683209077 0x836108820d0531 0xa12108c25f0691 0x161c324483f84d6) (w 0x210e30c87629083 0xf4c34986d50d89 0x16dc0ee4845839e 0x212613b8290908f)) (q (w 0x62425c25f0681 0xbec323484d8732 0x19ac34a484f8c32 0xc841a04695839e) (w 0x1462428c2fb02ce 0x186432348538be2 0x18b40ee4855860e 0x2166188833290af))) (q (q (w 0x192242dc1ef03b9 0x217e25f885d8b1a 0x1922426c3571099 0x18ac25848618ae2) (w 0x219625c84f890c7 0x73a433c5f308fd 0x12f442a46938d26 0x11e407684b090d3)) (q (w 0x21ae2b9864081db 0xcd2436c4ab0c29 0x18cc30a486f847e 0x21c62f982828c67) (w 0x1982439c6290c9d 0x2c34788758dda 0xbcc18281dc90ef 0x2c43a86c285e7))))) (q (q (q (q (w 0x9ac140487587a6 0x21ee37686c290f3 0x148243ec5930a3d 0x18b430a487f8b26) (w 0x9ac14c488184f2 0xbd418481dc9107 0xc26335866885eb 0x11ec334c5ef0a29)) (q (w 0x212606b88488cd7 0x1852442c1590341 0x56428c48878c56 0x1e041b187789113) (w 0x223621b84f09117 0x177c20a859107cd 0x1772447c3570bca 0xcca448c5e503e6))) (q (q (w 0x22442d048938476 0x18c40ee48958bba 0x22661b1847a912f 0x13c244dc0c70e29) (w 0x15c431c489d884a 0x198c330800a913f 0xa142f9847c8cc3 0x17941fb85a08cc7)) (q (w 0x15cc3df48a18bbe 0x19407348a38f6e 0x229e23a8632914b 0x1da2454c06b0761) (w 0x18f2455c76106c6 0xfbc31c48ad85a6 0x22c605c8480915f 0x20fa459c18d03b9)))) (q (q (q (w 0x97405348b5819a 0x21de43b81ce916f 0x33445cc5ed0505 0x1cfc45dc8ad05a6) (w 0xb4c45c48bd8e82 0x1a3c0e748ad915a 0x22e62f882988d1f 0x22fe23e85eb0c71)) (q (w 0xf4a460c5e90a29 0xbac0ee46c38d86 0xc0c17881dc9187 0x231e2f5863c918b) (w 0xd8c1d748c988f6 0x2336063871a9197 0xa12467c1f50521 0x33444d48d1819a))) (q (q (w 0x234e13482949137 0x235603580670de9 0x235e09c81310e2d 0x196e32e865b0015) (w 0x13b232ec56f112d 0x1943814897898e 0x236e05c80e291b3 0x194246ec319053d)) (q (w 0xc4414f48df8c52 0x238e03080e891c3 0xa72472c26b0539 0x23a624488e78be6) (w 0x18f2475c0c901d1 0xa0a476c2830bda 0x23c616f88ef81a2 0x11f2479c3191105)))))) (q (q (q (q (q (w 0x47c27648f58172 0x23e62b9863891ef 0x23ee2bd82dd0c75 0x230a47ec2df0e2d) (w 0x74c18748c385ee 0x17c428b430d861a 0x177a47fc285061f 0x242480c5e507ee)) (q (w 0x1ac0d2421f843e 0x12242f7852e9207 0xd0c12788c2920b 0x9641904907868e) (w 0xa3a484c3430692 0x7cc322860d03de 0x24362de81dc9217 0x1232487c4dd0919))) (q (q (w 0x1bfa488c47509b2 0x230a489c06b00ca 0x77248ac2fb100a 0x149a176c2ed05fa) (w 0x222c23f42fd86ba 0x1abe37886ae922f 0x5dc14749198d96 0xd2248dc1d304ea)) (q (w 0x544146491d8282 0x248626284f8923f 0xd1a491c5ef0a69 0x1144281492584a2) (w 0x137428049278972 0x15cc31d49298896 0x24b61be85409257 0x247a497c43b0769)))) (q (q (q (w 0x1340c949318172 0x191249ac21d1267 0xe0c24449378b0e 0x216e10c885a9273) (w 0x216a49dc0470a79 0xd24148829704ea 0x216e2a0855a852f 0x18742a086090ca1)) (q (w 0x17ec308828e927b 0x25061fb8502927f 0x250e2a7845d0bc9 0x14ea184c3090015) (w 0x137c24749458c3a 0x252603483b4928f 0x252e16183110685 0x14c24a6c43b0ba9))) (q (q (w 0xe6c1e3494f8a0e 0x233e467829292a3 0x247a4a9c4df1041 0x168c32c491f8586) (w 0x141c29a49558622 0x256632e865092af 0x256e380823d0f9d 0xbbe17f82ef03b9)) (q (w 0x19724aec5090a71 0x257e32b86530b6e 0xa6c4b0c3110ca5 0x25962f6862312c7) (w 0x21ee1e9887b0d61 0x15cc2bc896786e2 0xbdc12d834892d3 0x190c304852692d7))))) (q (q (q (q (w 0x18342b4864492db 0xbec1a18291052e 0x19543008656852f 0x1f041b187f48cab) (w 0xb40fb81768caf 0x12e025821e83ef 0xe8a10fc56b0b81 0xd6c28543a386ae)) (q (w 0xe861ab83a086b7 0xde21bdc35506f5 0x126424a437986aa 0x142e2b4859c892b) (w 0x166a2cec5690b3d 0x15a42d0459b8ad2 0x16162b085848b3f 0x16022c1c5610b05))) (q (q (w 0x52c0c445818ac2 0xdc61a683708313 0xe3a1c5c34f0715 0xd3c1c6438f869e) (w 0x5860a48160871b 0xdba2d0c5630b55 0x158c2d6436f869a 0x58e0a481628b57)) (q (w 0x21fa0b2c14902c9 0x185c4b645ad8c2e 0x21fe182890a8b83 0x25a2447c1d5111d) (w 0x199c005490b8ac2 0x197e32f800a8ccf 0x73a005c6650015 0x1a340e746658d16)))) (q (q (q (w 0x73e34881ce8d17 0xf4a346c6bf07a5 0x1b141e946918d82 0xf4e36383d28d7f) (w 0x1ada342c6ef0d09 0x1bbc37046b78dde 0x199637786648d83 0x19ea346c6ef0d19)) (q (w 0x1bc4351467b8de2 0x1b1637886d88d47 0x1a2a32fc6f10cbd 0x1bc4348468b8de2) (w 0x19f6376867c8d23 0x1aea358c6ed0d61 0x1b9c33f46bb8dda 0x2e373800a8cff))) (q (q (w 0x1aca0e7c6e7039d 0x1b5436746b38daa 0x199e36a86668d8f 0x1a0a35fc6d50d7d) (w 0x1aac34f46838d56 0x1aae3d380188d3f 0x621eec3dd0031 0xd5400c435986b2)) (q (w 0x1b3e3d2801886ab 0x621a5c34b0031 0xf5c00c435786ae 0xf8e1f1801887af) (w 0x6236ac7450031 0x1e3c00c46d98f36 0x1b9e3bb80188dc3 0x62376c7af0031))))))) (q (q (q (q (q (q (w 0x1e4c00c46ef8f56 0x1d163cf80188de3 0x623bbc7970031 0x1bf400c475f8ebe) (w 0x6638c80188dfb 0xf9a00bc01707cd 0x541f340118022 0xf9e30c887e802b)) (q (w 0x214238cc34d1215 0x56447f478f8542 0x1e5e18c881a8f27 0x1e6e0ac88530501) (w 0x9be137826d10ed 0x17723cfc3190535 0x191a3d2c58908ae 0xa0a3d3c50b03fa))) (q (q (w 0x16bc2ef47ab84d6 0x88c19247af8a96 0x214631488730ca6 0x214e26a84d30d7d) (w 0x190a43fc23f0665 0xb6440547a78f4e 0x8f403281a691ff 0x25a60ac82809217)) (q (w 0x22324b6c2690535 0xc4147496f8272 0x77448d82750063 0xd241a183e70432) (w 0x17a431c4297852e 0x11bc43a491b8a2e 0xc3c14d497188e2 0x25ce0638480861f)))) (q (q (q (w 0x13c24bac4370769 0x54428c49778866 0x11ec05c85ef051a 0x7e428549798902) (w 0x25f602b897092f7 0xa3c4bdc3ff12f5 0x180430386450c8e 0x2606433828292ff)) (q (w 0x192432381f310ad 0x5f40c1887690af 0x260e314865282fb 0x237c2b885a30b9d) (w 0xc44161897f106e 0x4e411d8333066a 0xa5a4c2c5c30c32 0xa3a14bc2fb0c32))) (q (q (w 0xc440fc898792da 0x131c41b89830642 0xbec3e6861909da 0xbec4bf82970232) (w 0x18640cb89850ef6 0xcca14bc5c30f9a 0x93c0ee497f8632 0x14c053424f84b2)) (q (w 0x2626188833e930b 0x15724c5c1810a61 0xf4a4c6c541072e 0x3a24c7c42b0866) (w 0x6044a749918186 0x265626584ec9327 0x265e01983f906f5 0x13b42d184c70c9d))))) (q (q (q (q (w 0x18a441b85710b9e 0x266630c81250c3e 0x145c282898d0a75 0x26360cb81790332) (w 0x26324cdc27110ed 0x18842e185a30b8e 0xa7c3e381810f92 0x10944c280e68b8f)) (q (w 0x15c40ff85cd024a 0xc442e3883d106e 0x170c4ad8227068a 0xa7c18e86928b8f) (w 0x15c0ce80bb0cce 0x1c7407380e300be 0x256c2e38119027a 0x18644cc822b0466))) (q (q (w 0x170c3e5878d0e66 0x1f0c14b8197054e 0x171e11d8334852f 0xbec183877b11ae) (w 0x173a14bc2970586 0x68241ec5610ac6 0x11f24c2c14b0292 0xd3423d498d818e)) (q (w 0x17c4be499986a2 0x25f606380e908fa 0x267635f86dd0b09 0x38a4cfc3ef0901) (w 0x15c18449a1817e 0x268e4d080e700be 0x38a4d2c2730535 0x15c441b49a78232)))) (q (q (q (w 0x26ae30f89829353 0xd4c3cc89a90a29 0x268c4c749ad869a 0x49427889af932a) (w 0x261441e8619135a 0x17cc14d49ad852e 0xba40e786a69363 0x2e00586769367)) (q (w 0x145428b815b06dd 0x26d616a83348cef 0x20524dbc3ff0c8d 0x2ec33349b98722) (w 0x26f621584f09377 0x1b9a4dfc97712fa 0x1b9e0088015002e 0xed40d385130ba9))) (q (q (w 0xa5a4e0c06b086e 0x20f43ba8717137e 0x235c1618335130a 0x235e4d682fb060e) (w 0x1ac4d6c3630769 0x270e0bf829c937f 0x17324e2c05701cd 0x1cda4e3c5610ac6)) (q (w 0x27260a4814f0a2e 0x39a4e5c995131d 0x1fbc28b89cd833e 0x172c4e489af0aca) (w 0x13c24d7c99909e2 0x26bc46b49cb9396 0x39a14bc125052e 0x15cc28a48d780d6)))))) (q (q (q (q (q (w 0xd4c3cc87ad135f 0x18ec40149cf869a 0xb8a4e8c5610ace 0xac433289d38d42) (w 0xac434a898e93ab 0x190431c84f10c4a 0x275e2b9891a8563 0x1cf60a487370e7a)) (q (w 0x13ba4ecc8031395 0x273c4ec49db89a2 0x159c312898e93b3 0x276427885cb0c72) (w 0x1cf44e781251346 0x15cc09282b08e7b 0x1f443e387330f96 0x8cc11589cf0e7a))) (q (q (w 0x1a344e942b1852e 0x174c20984ee8e67 0x265441e898f07a6 0x26144e789771346) (w 0x1cf61588297024a 0x17a4312887b0ced 0x175421584330c72 0x1f443e385731382)) (q (w 0x20f414b89cf0e7a 0x159c4ea42978562 0x18e2158c6410c72 0x189c31e473d8ace) (w 0x1962166c2cd10f7 0x229422049c18c3e 0x10242c186dd0d8e 0x273e27884ed07da)))) (q (q (q (w 0x27561d281e5024a 0x91a4ecc5a30bc5 0x1a324eec1c50396 0x1b4434f89dd132a) (w 0x277e19384410d92 0x20dc2c783211355 0xda445289de93c3 0x268c36849df8812)) (q (w 0x1e144d183d293c7 0x27964f184410472 0x27924f3c2a70519 0xe944cc89df132a) (w 0x275433583691392 0x49427884ed0812 0x265434849d5852e 0x1a624f2c4410d96))) (q (q (w 0xfb412385830d8a 0x1b5c2c149e983ca 0x7941f689eb8d1a 0xd8c4ef49ed8ac2) (w 0x13b427889990cd6 0x277e30c82fb1352 0x273c4f7c46f1131 0x10244cc81e513da)) (q (w 0x11024e7c4f109da 0x277c445823913c6 0x13c4276840906d2 0x19ac1b189991392) (w 0x273c3358657139e 0x273e14b89d5024a 0x1a5a4eac56113d5 0x278e12389df8cca))))) (q (q (q (q (w 0x11044f5c68d0d91 0x27c63ff87a913db 0x1abc34883530ced 0x27724f9c4410d96) (w 0x11044f986d10d3e 0x27d60f2858293bb 0x1b144fa84cb13b9 0xe9420484410d96)) (q (w 0x273428d49dd864e 0x27744e6c3eb07da 0xdbc18486b493bb 0x27724fbc34d0046) (w 0x277627884ed114a 0x676073819d0539 0x1b144fa86770be2 0x273422086cb0d5e))) (q (q (w 0x1dea33bc3a50812 0xa5c4ee86770472 0x49427684f1139e 0xd3c1a688a88cef) (w 0x234e0a888d28d8b 0x145a4e6c3111355 0x235c3d849dd8aca 0x19de09289cf0cee)) (q (w 0x273e1038205053d 0x68a39ec5610e79 0x19024fac14b0292 0x27ee2bf89f983c6) (w 0x27f62be83690cd5 0x7241b182e31191 0x1a8436482470882 0x25f44ca868d0d2e)))) (q (q (q (w 0x13c420489fb0e7a 0x11024bec9fd1332 0x91c035869d0d8e 0x27ec4be81c713ea) (w 0x25f64fe84f10812 0x21124ffc2c910f5 0x13c4204873d132a 0x1782500c9ff1332)) (q (w 0x14cc39c85af0a92 0x1adc360838b0b42 0x1ac22087310d92 0x1cec4e489f50ae2) (w 0x28040a58009029e 0x27ec113897d0452 0x27f42788409084a 0x132c3484009914a))) (q (q (w 0x18e42be84410d8a 0x1a6434e86270d8e 0x27ec39e824713c6 0x110234cc4f10812) (w 0x1ade34686c911ae 0x1e742b885af0bc5 0xd4c3d485330a2a 0x1ada299c34f069a)) (q (w 0x14cc204873d0996 0x18e235bc4f1084a 0x1b062be83eb1182 0x1a6410482050d6d) (w 0x49427886c1044e 0xdbc359869c8d33 0x27d428c824700d6 0x140a4814f038e)))))))) (q (q (q (q (q (q (q (w 0x13c436089fb0d32 0x132c42241c7824a 0x1a4c36384410d8a 0x13c436084090e7a) (w 0x2464220469993fe 0x1464035836f0d6f 0x140a4814f13ea 0x27ec0e382290d32)) (q (w 0x49427886c10812 0x2e00580d4800b 0x49400488a50009 0x1633b829704fa) (w 0x13b206ac15113cd 0x160028149824a 0x53e1048205129d 0x3a20e3c5af0ff9))) (q (q (w 0x145a33bc05f0196 0xda44b846998a0e 0x1b164cc847d0902 0x1b2630c82fb13c1) (w 0x1cc620684130a5d 0x1ce617d82f90e59 0x145a34dc6610d35 0x273c0cf85f113d2)) (q (w 0xdba39dc0e7033a 0x16bc2f248a587d6 0x25f628385149233 0x272630c82fb106d) (w 0x191a39dc0650e75 0x14524f0c2950c1a 0x18644f049e98be2 0x27d62d7865493c3)))) (q (q (q (w 0x15244fdc3970a71 0x1ac1d94a018b5e 0x27762b089dc9407 0xd52502c8c10c75) (w 0x1ac0744355806a 0xb2418a8330940f 0x1a4c4e286669413 0x283606387229417)) (q (w 0x4400b80150db1 0x283e00287c68db3 0x11ea4fcc1e513f1 0x6741e985f307d6) (w 0x13c420489a3132a 0x1e6439b87ef09da 0x160028a0f024a 0x6760ad805f034d))) (q (q (w 0xa724d1c31b0665 0x18643e84a0f8336 0x187c2d7853e9423 0x69c05c80d49427) (w 0x25fc3bd40d581d2 0x65c06a4a15800a 0x1b9e3c386e681ab 0x110405f86610d99)) (q (w 0x266402b80650d8a 0x285e39e80e70d8b 0x2866204867713fa 0x286e1f583ed0cd5) (w 0x1b2c19a86a305d1 0x11040e681c50f0a 0x1e2a174c0650d8a 0xb0c19a8717060e))))) (q (q (q (q (w 0x19dc13e82e901aa 0x1984366844081ab 0x11c402b82e980ca 0x354063847d01d2) (w 0x13b42048a191436 0x261433b899909e2 0x19dc50b40d5852e 0xfac35b46a38812)) (q (w 0x276429946b7914a 0x1bec28c82630336 0x1b2c2b8869106a6 0x1adc22089f313e2) (w 0x14521a9c42500ca 0x283a299c5610aca 0xfb428a851b0be2 0x19435b853306a6))) (q (q (w 0x10240ce84cb01ce 0x285446b84f109da 0xa720cec005052e 0x21ca1a9c1a111a6) (w 0x235c06a46b78b6a 0xc142c7883681ab 0x268417443058c32 0x102433b80e7138a)) (q (w 0x266427884ed1436 0x1414b88d7130a 0x282a0cec125033a 0xb5c33b89a10636) (w 0xaac3cc87370fde 0x1f1c09c83350666 0x1b1600b835685d3 0x131c17489ab0fe9)))) (q (q (q (w 0x4e4199831109da 0x160ce8781000a 0xba61f583ed101d 0x26544e289a110e9) (w 0x102417486cb8cee 0x1cdc3f784f109da 0x1fd237dc7c70f32 0x13b426386fb0d92)) (q (w 0x1b742c046c98fe2 0x1b243f946fb8d7e 0xa5c0ce8005024a 0x67649a8496800b) (w 0x18f2364c2d710ed 0x10bc36547378c4a 0x14ea365c9bf084e 0xcca3ccc5490b5e))) (q (q (w 0x1b942d082290426 0x255c207838b0d76 0x1f5c4e281811326 0x8c434948758c3a) (w 0x264c3eb48778452 0x21cc2d185af114b 0x2443a87df130b 0x9f43e186cb01aa)) (q (w 0x1e4439a82970fba 0x1df427684c70fb2 0x1a8a004c0050faa 0x13c436087c30d96) (w 0x1f643c8873509da 0x168c45240d58faa 0x1a8e4c286550c3a 0x5c00880150de1)))))) (q (q (q (q (q (w 0x1cec07346c18fb6 0xc9c35184c709d6 0x1f6c3ee83050642 0xc8435144eb8fbe) (w 0xd4a351c7db060a 0x1f5c0c080e30172 0x1b042da86510c3a 0xffc27586a30952)) (q (w 0x18a418288370642 0x1f7c30c82fb105e 0x1f543ed87dd01aa 0x49400282970012) (w 0x2604880a0800b 0x16bc24b860f0a71 0x196206ac549072e 0x14e449a82978c12))) (q (q (w 0x18842d78a1301aa 0x11bc23d40d5872e 0x13ae190895e86a7 0x96c128832112b1) (w 0x1b2e1b383b08d47 0x35239ac1810345 0x9c414d40d58a92 0x264c20785348e77)) (q (w 0x240243ac1810a0e 0x1a8c452c5490b5e 0x18b432249598b5e 0x123402780de930b) (w 0x268433b866093b3 0x541aa49f1938a 0x27ce18389e086ab 0x17522d5c5ab0b9d)))) (q (q (q (w 0x31c0714a0b8ae6 0x285621a84f09427 0x285e12d825103b9 0x28662b5856f0c9d) (w 0x36a182c3050641 0xb0c46440db820a 0x15cc3354a1d92f2 0xe441cc86c4943f)) (q (w 0x5c00a86ee8d8b 0x263c27846ef9002 0x288e31286389443 0x64a512c2d70669) (w 0x289e29e85390442 0xefa1adc56d06b5 0xefa514c3c70056 0xb0c3204a2b86f6))) (q (q (w 0xc60188290945b 0x21cc517c223043d 0x11dc1ac4a319356 0x22562da88949467) (w 0x13ba51ac5b70ca1 0x58251bc3af081a 0x109c51b4a398d06 0x8b611689a2946f)) (q (w 0xcca4d1c9cf0665 0x15f428a414f829e 0x26643c64a3b86c2 0x1cc639884ee947b) (w 0x1b7251fc03f0715 0x1604520c3710d66 0x277e4ef82449487 0x291618b81850531))))) (q (q (q (q (w 0x199c523c1870539 0x101c2974a498d26 0x1cc63988a4b8816 0xcd2526c37d075d) (w 0x15c43204a4f846a 0x294e271848c94a3 0x280252ac1e902c1 0x32c2404a018c3e)) (q (w 0x168c2984a5786da 0x18f431185e90cb2 0x296e169863a94b3 0x13ba52ec41d0745) (w 0x140252fc1370872 0x161c3214a61888a 0x28761b18a1c94c7 0x299630e85af0d45))) (q (q (w 0x148a533c3630761 0x11449d4a698ae2 0x29ae2c485e69277 0x20da536c5710a29) (w 0x16dc17783410bb6 0x10dc27745db91be 0x29c626784ec94df 0x14ba539c43d09e1)) (q (w 0xd0a53ac5a50702 0x263a53bc96b0642 0x58427889950d06 0x133c2ff4a7986da) (w 0x196c356837094f7 0x29f605c881e8d5b 0x1482406c9231019 0x1482491c58b02e2)))) (q (q (q (w 0x35c36a4a7f8a12 0x176e18285da9503 0x1bd24b9c36312e5 0x33423e4a83827a) (w 0x2a1e0f489d4950b 0x24ba544c67d0d85 0x11742f34a8b80ce 0x2a3e334847e951b)) (q (w 0x2a02548c3630901 0x27e419a4a8181b2 0x6144cd4a9385ae 0x266e14f829b134a) (w 0x2a5624c845d0a01 0x842251c4a308f9 0x48407342118542 0x2a6606280e2952f))) (q (q (w 0x195254dc13901c5 0xd3c4114a9d8b6e 0x46c0714a9f8f1a 0x117424c84f89543) (w 0x2a9616188089547 0x14e2553c46309fd 0x18742dd8aa98726 0x18742d7864e9557)) (q (w 0x2abe31089fa955b 0x1952558c1a90a75 0x2ad62da8ab389c2 0x34455bc2d10505) (w 0xc043244ab984d6 0x5b4150828c9577 0x2afe2a28a26957b 0x1912515ca291455))))))) (q (q (q (q (q (q (w 0x2b0630b862905fe 0x2b02561c3110535 0x12f44154ac18b2a 0x20aa563c307158b) (w 0x11342804ac9860e 0x2b361ce88149597 0xcca567c12b09d9 0xaf43294ad18472)) (q (w 0x50427f42bf857e 0xafc23a80f295a7 0x12340278490857f 0x2b560958332809f) (w 0x161c2904ad78632 0x2b6e03380e695b3 0x28be3278a2f0ca5 0xa6a56ec2610bc9))) (q (q (w 0x185c5314adf8bda 0x1804305804e94c7 0x25064a0864895c3 0x2b8e093823f12fd) (w 0x13ea572c0c71541 0x137c54a4ae788a2 0x2bae17c8abc95d3 0xc64576c1230661)) (q (w 0x179a578c2c315df 0x5b41494af384be 0x185c2c3881c95eb 0x2bde03280e8903b) (w 0x2612568c31915a1 0x8642f149858b0e 0x2bee284852495f3 0x2bf605580b112a5)))) (q (q (q (w 0x24da57fc4d910c5 0x18a432549378c2e 0x18841cb853e9603 0x2c160fe859c9607) (w 0x174a583c475009d 0xb4c1404b098476 0x2c3604180a69617 0x2c3e3148307126d)) (q (w 0x277a588c4470bc9 0x41a397c7a10e5e 0x131c27749df80fe 0x2c560a885229627) (w 0xcc22acc1970ab1 0x16d42f24b178266 0x2c6e1d1848c9633 0x124258ec12b0661))) (q (q (w 0x69258fc47509c6 0x11d42484b2182f2 0x2c9609d887e9647 0x193a593c20f0b41) (w 0x138435b4b2989be 0x2cae16983308d6f 0x22561ea844b1129 0x1b82596c0f90539)) (q (w 0x1f3400a8011002e 0x12441cf8a32965f 0xa3a519c621091e 0x20ea598c16d04ea) (w 0x187429c483b8492 0x14fe30e853e9667 0xd40ba4b358b5e 0x2ce61838716966f))))) (q (q (q (q (w 0x2cee06080d30611 0x2bfe259847515fd 0x2cf622284510029 0x77207cc0f90535) (w 0x191c32181fd056e 0x2d0606687ce967f 0x1bbe40080110ddd 0x2be057828904f5)) (q (w 0xa0a13dc11b1531 0x11d4529426f84de 0x4a427742898c3e 0x165e2cb852694a7) (w 0x199c33e89c302c5 0x19025a1c6930d1e 0x108410f4b4583d2 0x2d141404b47844a))) (q (q (w 0xfc2444b4585ba 0x40c0504b49853a 0xd8c28c4103814a 0x2d3609780e29697) (w 0x2d3e32c84c7090d 0x202a5a8c5091401 0x137c4c14b538586 0x184c1494b558c3e)) (q (w 0x5340a5829c96af 0x12e428586448297 0x2d6630e88de829b 0xb0c3254b5b8b5e) (w 0x10f409d84f096bb 0x27ee28489fa96bf 0xde25b0c4c70ca9 0xbac5984b6387f6)))) (q (q (q (w 0x2492175c2a10c36 0x29dc4b588c30642 0x25ae0928a70924b 0x2182538c5b51621) (w 0x7fc2854a778586 0x16dc1774b118802 0x2d9620b85029663 0xcd25b3c1f30a15)) (q (w 0xd41bc4b698272 0x163422b85e6806b 0x250625c894096d7 0x217a5b6c4c7159d) (w 0x188c3294b6f8602 0x261630b898496e3 0x2252116c1270459 0x15844ce489587c2))) (q (q (w 0x256630e8958933b 0xafa518c61f1461 0x8dc51242bf8c0a 0x2dce30e8652944b) (w 0xafa4acc3db12b1 0x18642ed40b7816e 0x176e0ac883e857f 0x36e006801301b5)) (q (w 0x30e0a580c31375 0x43a1aac01706a9 0x193a4ddc6491622 0x17e42fb85bb09c2) (w 0x2dde0c088e496eb 0x158c34785770b41 0xb8a5bcc14b0dca 0x1ab2067c0d3019e)))))) (q (q (q (q (q (w 0x3c07946ad8296 0x7de0fb8177021a 0x2dee31584b710a9 0x12725bec3f90069) (w 0x2dfe27e84ff08ba 0x52c122872f0d35 0x1cbe45c85308d37 0x14ba45cc209040e)) (q (w 0x1fc436c4b818706 0x2e0e2f7847c8db3 0x14525c2c5f10509 0x17bc1b08b878aea) (w 0x187c23a849686c3 0x2e2e356847a9713 0x11ea5c6c2730539 0x8c3644b8f915e))) (q (q (w 0x52c23e847b0c7a 0x2e460f081648d93 0x18742a0856b1219 0x4400b86fc921b) (w 0x13f237ec70d002a 0x12f43254b6596ca 0x187c26f84969727 0x115c25d84fe972b)) (q (w 0x81410785d2972f 0x111427084fe9733 0x2e7616b863c9737 0x123a527c135149d) (w 0x2442023c043008e 0x121a5cfc621072e 0x1af41c64ba189a6 0xf406583091747)))) (q (q (q (w 0x52c4d080e701c6 0x32c1b5847e974b 0xe3435c86910cbe 0x44c14f89a5007e) (w 0x17fc2698489174a 0x19321b5c14b08da 0x48c073464d84da 0x5f60a5817c974b)) (q (w 0x197a32dc14b0cb5 0x52c4b8465f8296 0xc260a5830892e3 0x199a330c14b0cc1) (w 0x52c34946678296 0x1a560a586948d27 0x1992347c14b0d1d 0x52c34546658296))) (q (q (w 0x73e0a581ce8d17 0x2112158c14b0561 0x52c43b48458296 0x278e0a589e290ef) (w 0x27c24d9c14b1365 0x52c00549f18296 0x27de0a589f68017 0x266a524c14b1491)) (q (w 0x52c137499b8296 0x2cee0a58b3a84df 0x6220a5c14b1685 0x27ea344c6670d12) (w 0x199c34949fb8a8a 0x1f540ac874a9687 0x1b432d866c974f 0x58c33386809753))))) (q (q (q (q (w 0x2eb621b85d29757 0x5c00880150eed 0x114c2ee47778fce 0xc241e94baf8b1a) (w 0x2476176891c9763 0x14c25d9c13d0689 0x6045dac29d0be2 0x2ee6188881a976f)) (q (w 0x237a5ddc1590509 0x31438e4b319662 0x845d54bbd819a 0x38a5d5c2810506) (w 0x75c1854bbf8246 0xe7c29e4bc183a2 0x1b0a5e1c621031e 0x23b25e2c4cd0992))) (q (q (w 0x187c50c4bc781a2 0x2f2e1af8bb09793 0x198a496c1791259 0x11b45424bcd82b2) (w 0x15bc30b8644979f 0x5e42a04bd18ad2 0x2f560bc888297a7 0x14ea5ebc5730a35)) (q (w 0x6c45584bd98a86 0x14e2558c56d0ad6 0x15b42b5853b00a2 0x54447a828c97b7) (w 0x1d5414c81a10be6 0x1dbc1138179035a 0x20b42638a1897bb 0x15041be839f0fb6)))) (q (q (q (w 0x15b42b58bdb17ba 0x2012416c7cd0622 0x186c36c8619143a 0x1ef41f083db07ca) (w 0xe5c41187da9433 0x1aaa5eec37d1432 0xc414886150162 0x64a018c56d0ade)) (q (w 0x15ac5ee8541035a 0x1f6a058c56d03b2 0x6a4557828d14fa 0x2c429d81931432) (w 0xcec2b681d90ad6 0x2ee43b787cd066e 0xcec19b882d0062 0xc630e8bb90ede))) (q (q (w 0x2b0a058c5ff0fb5 0x1912018c03104d2 0x20b62b4856f0c32 0xa6250cc1810349) (w 0x13c253ec26b0302 0x2f3436c4bdd8252 0xf941f083db17a2 0x2f360c0829e8db3)) (q (w 0x1bf4146812111b5 0x1dbc3aa825d0362 0xcec188881b179a 0xf9401887f9066e) (w 0x38a5e8c3db07c2 0x97437e8bdf8242 0x1dbc06686d90eaa 0xf9419b882d0f9a))))))))) (q (q (q (q (q (q (q (q (w 0x145a19bc3db07c2 0x266c0a888390af6 0x39c029805d037a 0x97c37e88010242) (w 0x1d540bc818704ba 0x2f3414f876f0be2 0x76c0ec881b0536 0xcec18887a30abe)) (q (w 0x1fe41ed83e107ca 0xcdc4028bd10062 0x17606680e48063 0x195430f84c70161) (w 0x2c62b5856f0ca2 0x2112018c0310f9a 0x60459643378af6 0xf962ff87cc8677))) (q (q (w 0x76440289151059 0x1bf630e86508db3 0x22fa48ac3091745 0x15cc2e74ba38ae6) (w 0x2f86402880117a3 0x147a5edcbdb0325 0x14ea59bc521166e 0x11b43e64bdb97b6)) (q (w 0x15242a6826697c7 0x2f9601881d903aa 0x15a42b584630bb9 0x12165f1848497cf) (w 0x15b42b5861d17b5 0x11b444c4bdb83b2 0xa6418886fc97d3 0x15040bc88990be6)))) (q (q (q (w 0x15bc5f487db0c42 0x2f943de856d0ad6 0x99c5ed85430fe2 0x2fae0ec803103aa) (w 0x2fac5f6c37d1151 0x1fc45f287bd06c6 0x7541338bdb0a86 0x1f343aa81d90062)) (q (w 0x187442c865897b7 0x1e1c2b582270ade 0xc43c3812b0062 0x20e42904be58fce) (w 0x15a40ed81d90fe2 0x35c3554beb8ada 0xb64146872901b2 0x2014188832f0586))) (q (q (w 0x15bc30e88730cb2 0xc43c382270ad6 0x2f6c0d481ab031e 0x1aae4d884888353) (w 0x15b42b581a91289 0x14ec2fb8b928353 0xb440bc88050e52 0xcbc44182c305a6)) (q (w 0x15b42b4856b0ade 0x25160188787044e 0x15bc188861d0cb1 0x25143b74bef8ad6) (w 0x6a65f78be50352 0xd5c1cf86ab0fb5 0x5ae1be816b01ae 0x1ca416c88731009))))) (q (q (q (q (w 0x206c3b7828d02d6 0x15b42b58ab10a82 0xcbc16181b5035a 0x2fbc1138bdb0352) (w 0x1ca20b5c0310f0e 0xb4c16888051726 0x17dc303828f0ede 0xcbc161816b0362)) (q (w 0x15a42b781a9036a 0x2fbc5f28bdb044e 0x12120b5c0310f0e 0x5ac0d4c37d098e) (w 0x1f9a242c39f0fb6 0x5ac11384df15ae 0x12141d080310f0e 0x754486448587c2))) (q (q (w 0x2cca4a2c56d03b6 0x15b42b58945035a 0x6a43ed41ad97b6 0x6b4242816b072e) (w 0xc418c878682d7 0x2e4c1308be08353 0x1f9c38687290a5a 0x4e409a812f053e)) (q (w 0xccc19782c30d56 0x15a42b78beb0352 0x1f6c0b587f9044e 0xc43c385f70c3e) (w 0xc43cb87868353 0x12020d4c1a90ede 0x137c32c41ad84fe 0x4ac3f3856b0ade)))) (q (q (q (w 0x15bc1888650890b 0x12f432449458ad6 0xb441698729100a 0x15a44a2832f0586) (w 0x25160188787044e 0x15ac2b78325169d 0x2ac601881db03b2 0x2ac25a7c1230665)) (q (w 0x840b04ab197c6 0x6a455887da97b7 0x79c0f5851697c3 0x764192848497c7) (w 0x89c18c833303b6 0x2f840d480310f0e 0x1e1c113897e8353 0x15bc30f8b28890b))) (q (q (w 0x13c58d4b298ad6 0x2f8616b88449637 0x2b5a406c3831019 0x99c5f387e7044e) (w 0x7640ea81a904ca 0xcd20d4c0310f0e 0x60440641d583ce 0x195430f84c70fb6)) (q (w 0x9962b5856f0ca2 0xc4242812b0f0d 0x203633e868e890b 0x2f343fc4be582c2) (w 0x1e1c18c816b17cf 0x2ac20b5c7550062 0xb4c3b789870bee 0xc64113832f0586)))))) (q (q (q (q (q (w 0x6d40d880310f0e 0x2ca43ed81a902d6 0x1dba0b5c4850fce 0x191441685f7128a) (w 0x15a42b7832f0586 0xc43c38319044e 0x5ac40284850fce 0x5ae03581a68063)) (q (w 0x1a620d4c5a71089 0x54414341b18ae6 0xd2417c8728890b 0x20b601881190262) (w 0x11f24a2c0cd1301 0x8c005498788d6 0x26fc1da817f0236 0x206c14f80e701ca))) (q (q (w 0x1ef4188806b134a 0x152437e87550fe2 0x1e8c2b787af0a86 0x15ac2f184250bbe) (w 0x2a42005c0310ad2 0x20b42784ab1819a 0xeca416c4250fce 0x1f6c386838300ce)) (q (w 0xa844168b2908c6 0x1fe42aa87bd084a 0x15ac2f185df0016 0x1f6a416c0310ad2) (w 0x19c59483b30706 0xf841ed870d08ce 0x13ba1edc7bd084a 0xa6c092831116c2)))) (q (q (q (w 0x9ac1ed84630fce 0x177c2aa882d0ede 0x15a42b585e3084a 0xf8600587f90062) (w 0x119e032813701cd 0x2f32416c4610e1a 0x1ef41328beb8622 0x15ac01885e3105a)) (q (w 0x1fe41f087550ad2 0x118c1ed42658016 0x9943f3845d07b7 0x15ac2f1800b0ff2) (w 0x2922005c0310ad2 0x295428a4265817a 0x9c414c43e18a32 0x200400587868f7b))) (q (q (w 0x20b633286d68017 0x29560aa8231034d 0x13c2221c9eb0885 0xdb428c49eb8272) (w 0xe244ab436d82b6 0x118c38641838306 0x2fbe09c81350fce 0x2fbc2318ad10e19)) (q (w 0xc42b4856b0bc6 0x2b4627887e68e1b 0x178c5f784250e1a 0x1c3601885690ad6) (w 0x152c3fc855507b5 0x177c2f1870d0eaa 0x20042b4856b0062 0x178c2128bef15a2))))) (q (q (q (q (w 0x200401885690ad6 0x10bc278400b8016 0x18641838b9287b7 0xe2a386c5690ade) (w 0x117c27d47f980d6 0x1ca4386876e89f7 0x1a3c0bf86608e1b 0x2b4611d832e9003)) (q (w 0x17fc5f7cb290fb5 0xc4430e8be697e3 0x2fc426380b10c9e 0x1f343aa856b0ade) (w 0xc4432a40b18fce 0x2f9e0a480b08eab 0x131c2678bc90fb5 0x18ea058c0b117ce))) (q (q (w 0x26ba5e4c6270596 0x149a5f3c50706c6 0x1fc63f888390c36 0x2fc616b8237065d) (w 0x1f6c594cb290fcd 0x1c321f2c14907ca 0x201440f80cd018e 0x1f9c5f787cd0fce)) (q (w 0x32c01e86608e1b 0x38c24480e7017e 0x1e8c2af846d178a 0xc9432c47e787ca) (w 0x7642b5856f0c3e 0xc9c1f284c703b6 0x4e44bb87e70fb6 0x49438647e78016)))) (q (q (q (w 0x1b6440c876e900b 0x1c343f38787100a 0xf401d88e88db3 0x1b6636c87cc8e1b) (w 0x13fc27e845f0939 0x201601f83088fcf 0xd4c2b9835d0fe1 0x15a40ed81d91446)) (q (w 0x2c36c80b10ada 0xc442b9830e8ad3 0xa3419f81511072 0x48c3c382a105f2) (w 0x76405c80c70e52 0x1b64058803103b6 0x1f6c40f81190016 0x84c4fc86928063))) (q (q (w 0x17342ea862715be 0x1b0c1748579171e 0x103438686670cc2 0x2fc065848901ce) (w 0x11b41f287a30abe 0x2c36c876f0ad2 0x1dbc3ed803101c6 0x15e431c400b8f9a)) (q (w 0x15ac3aa881a8063 0x2ca400583e5098e 0x2c26783e48017 0x1f6c30f864e8017) (w 0x131c2b5856f0016 0x11b45c7400b87ca 0x76625e8aba8163 0x14c20edc1e10501))))))) (q (q (q (q (q (q (w 0xc445b0430f8bd2 0xcbc0cc888287cb 0x82c10985308abf 0x15ae1b189788ad3) (w 0x5641b18b851111 0x22242f7847a8adb 0x7ac2ea456f86c6 0x22641b188308db3)) (q (w 0x1dbe1888bd48e53 0x6923c3c0d30cc1 0xe343d1c03d007e 0x104c20485d28f9b) (w 0x1fc609a887e8fb7 0xcba418c025034d 0x59241cc33301ee 0x6940d080e103aa))) (q (q (w 0x173c1f68b8a83ab 0x1a040ea852d0ba6 0x11b424483890cce 0xfb611d80bf0196) (w 0x14b618483890911 0x222617485790ba9 0x27ca55dc36908f5 0xe2441149f3897a)) (q (w 0xf0c22e849a9047 0x1e8c2444b29878a 0x2e841e947a38612 0x2e1630c8ac696c3) (w 0x2de434781550d31 0x198418983170ac6 0x60e0c18bcd1326 0x32c2068be91229)))) (q (q (q (w 0xcac0d24b79817e 0x27140bf8057053e 0x32c05f818316f2 0x12242068a9f103e) (w 0x266a0c1c5ff08da 0x1b245ce899b862e 0x17d45c282710eb2 0xf4c5e284a50e9a)) (q (w 0xe242968abb0cc2 0x12242068a9f0a0e 0x2fc06585ff08da 0x1d4c40f80c70e26) (w 0x226448a46c98306 0x11b4244840d153e 0x207c05f80cb0bfe 0xe141b54bc58d92))) (q (q (w 0x1d4c3648bc517ab 0x12242ff840d0306 0x2ce20c1c46d153e 0x12ec37346c985f6) (w 0x15c0724b39896a 0x122401f81a2978b 0x2aec5b04be980ae 0x11b4244840d0a5a)) (q (w 0x207c05f80cb0bfe 0x2aec5ea8b789577 0x11b4244840d103e 0x18e44014abb8bfe) (w 0xbe413482950c32 0x1e1439385f502a2 0x15842b3856513ba 0x207c05c80c71576))))) (q (q (q (q (w 0x60e0c1846d147a 0x50425e8b7f1375 0x2f562e687fe96f3 0x6925f7c4bd0f15) (w 0x2e445f44bf38476 0x1e8e34187a30612 0x1c5c3c5861b1591 0xabc08a4ac98f02)) (q (w 0x21dc04583150662 0x2f3448a4bf58452 0x2e9418c89c500d6 0x78c0d34bf78246) (w 0x190431382e303ce 0x2e443e64bf9971e 0x196c33f838917d2 0x1e8c35e86a10d4e))) (q (q (w 0x28645c881a28cff 0x199c48a86810302 0x1c5c5f78ac88f9b 0xfbc5fc4ac98efe) (w 0x17525f7c46d08f6 0x189c171878903c6 0xf0c5c786410a9e 0x14c03286f908be)) (q (w 0x1de433f8ac917de 0xf4c1af83eb07de 0xdf43c087850efe 0x9f454f87a30912) (w 0x11b45d0847b06ba 0x2ca62a78b289593 0x60c2678bf71591 0x207c05f80cb018e)))) (q (q (q (w 0x11b4244840d153e 0x2de43fa4ac98bfe 0x2fa25f7c7230fc2 0x2452469cb4911a6) (w 0x186c17c88d31316 0x158c2b287ef0e4e 0x68c5c881a491a7 0x8ac4fc82b09317)) (q (w 0x186c14a4b498baa 0xb940f68bef02a2 0x16845a482330e72 0x9a42f886930a62) (w 0x199c14e831f063a 0xdac1c48181179a 0x234c1f583ef07e2 0x122424183710cfe))) (q (q (w 0x2a7c3d186eb0d6a 0x11b423d832704fa 0x13f425e880283db 0x1c9c35482e30c7e) (w 0x159c0e681c50fca 0xf4c33381190ac2 0xd7c1c2849d01ce 0x11ec0f683a500d6)) (q (w 0x2e426384831742 0x1e8c244840d018e 0x9f406580bf153e 0x2b24267832708da) (w 0x7160c185ff103e 0x73600f83a90d59 0x1d44284861d157d 0x1ab40f6c0390712)))))) (q (q (q (q (q (w 0xdf43a787430e8e 0xfc611f85d485cb 0xfbc594806d0eae 0x7343a3866f07d6) (w 0x14c01e83a90cbe 0x1d0c241835d174a 0x2fc06581830e9e 0x11b4244837d103e)) (q (w 0x11b423d81c50e82 0xe141848b608c7f 0x32c3a9874305ca 0x11b4244840d017e) (w 0x71440f81830bfe 0x7b2172c46d08f6 0x17b45c741ed86fa 0x19fe23681130536))) (q (q (w 0x175431381e305c5 0x2ca43ab80b10c82 0x1d6433f80e700a6 0x7b433386a9170a) (w 0xd7c1f583ef0e8e 0x1d0c13e848306ba 0x12241be80bf0196 0x1d3c19385ff08da)) (q (w 0x1c4c31f874d0306 0xb940e2881f018e 0x17fc267846d08f6 0xb9c0e786a68307) (w 0x7b600b875e838b 0x2aea172c30116f1 0xb9e066876d0eba 0xe3432183ed104d)))) (q (q (q (w 0x2e9403580570c52 0x1e8c35e8489081a 0x12f423680bf0eba 0x1dcc30b889b0ece) (w 0xfb606682e70ed2 0x2a4c340817d03a9 0x19d4333838d17ea 0x27c4035805700ca)) (q (w 0x48c5d28a090912 0x3343d186bd09aa 0x1d6c1f6846d017e 0x1d742ff82e70eda) (w 0x5f640f8183019a 0x111422f8011010d 0x7fc2c9862b093a 0x191c27f810f09fa))) (q (q (w 0x12f40ec83010c2e 0x7b2043c00b0282 0x2ca20eac011002a 0xe243b887cd00a6) (w 0xfbc3b0836b1692 0x11ec1ae835f07d6 0xdf42068ba107a6 0xc9c04387730912)) (q (w 0xb9c3b487a302fa 0x2fc3ae876d0ece 0x2e4066889b018e 0x60c2368483103e) (w 0x3920bec5ff098e 0x5f40f6c0cb00be 0xb9e180882a82fb 0x1cfa0beca7b02f9))))) (q (q (q (q (w 0x60e0be8183179e 0x179a1c6c4510ddd 0x1dc21f6c5870a9e 0x18fe3b98769103a) (w 0xdfe1b2837f1761 0x20f233ac2fb0691 0x2154391467f8476 0x69a35ac629103a)) (q (w 0x17d2375c01b0042 0x2cd23d1c5670aca 0x103c2e647cd8a92 0xb3c1434827880e) (w 0x142459948d382a6 0x1a3a55dc5430b5e 0x1c8a55fc2330456 0x1c6a564c7e1097a))) (q (q (w 0x148a594c7b5097a 0x1a3a5a4c5870a9e 0x26d25b0c3150636 0x83410a49b58462) (w 0x34c0ab883e841b 0xa6415a85f4842b 0x2de62f68638856b 0x210416184850b81)) (q (w 0x12f439344858b0e 0xe141bf4b858fca 0xadc423438586be 0x7d4301895f10e6) (w 0x185c2a78b490a3e 0x2c31489370b0e 0x1bf20facac91652 0x16bc5ec48478b5e)))) (q (q (q (w 0x752594c61d0a12 0x1dc425984b90d6e 0x75600587670c7e 0x21ca31fc6090a3d) (w 0x147a5a4c61d0b7a 0x2ca43b84b918a86 0x24525d0c7690ed6 0x2e425ecc023070a)) (q (w 0x2c1904b918a12 0x77600581dc8643 0x22823c7c00b0f1d 0x2c17a48a18016) (w 0x231600588c485eb 0xbb2461c00b1185 0x2c17742ed8016 0xbce00582f285df))) (q (q (w 0x42483c00b120d 0x2c48440118016 0x215e00588569213 0x52127c00b049d) (w 0x2c00b40158016 0x1a8e00586a2802f 0xafa275c00b09d5 0x2c50b42bf8016)) (q (w 0x24960058924942f 0x2992182c00b0609 0x2c3624a658016 0x2cfe0058b3e8d8b) (w 0x2cf241dc00b1075 0x2c1aa4b3d8016 0x2476005891c86ab 0x2cc2459c00b1165)))))))) (q (q (q (q (q (q (q (w 0x65c0be400b8016 0xad613882b482fb 0x592598c73d1005 0x443af4be983d2) (w 0x2fd618b86928ebf 0x15cc48d891f0c81 0x22e0458114923f 0xcd208ac66513a5)) (q (w 0x5c3764b5d96ba 0x111459e80110ddb 0x543a24bf788a2 0xf4a3a2c011002e) (w 0x266405f83690a5a 0x11b452b847d08f6 0x2fee304864e97f3 0x2ff617c81410421))) (q (q (w 0x2a7c44c8bf906d5 0xdae26984d508da 0xeba542ca850eb5 0xc8254fc40d0812) (w 0xd1c1a48bff85ee 0x230c19083429803 0x3006600824904a6 0x2af406382f90e55)) (q (w 0x1ce2601c0b90fe6 0x30163fa8abd018e 0x31c3f08aeb0e41 0x189c08a4aeb8172) (w 0x17344fc8209180f 0xfac44480b10c82 0x12241c289670e32 0x266401180c7017e)))) (q (q (q (w 0x1c6613e846d08f6 0xa4c17b860709d5 0x1c8c0b6861b157a 0x1c646018bfd018e) (w 0xa8426384d509a6 0x30140c18aeb0172 0x133c0c1836b0172 0xcda38cc46d08fa)) (q (w 0x1904101862707de 0xcde16182ed0c7a 0x5c3afc0150ebd 0xe143b08a711113) (w 0x2dfc5cb84b509a6 0x131c241825f0aa2 0x173a575c1410eba 0x89c0da81af14d2))) (q (q (w 0xb0c39b8336835f 0xd241298320836b 0x168c0d743378686 0x1ab20d7c655068a) (w 0xfc05884d306fe 0x6bc188829f15be 0x2bac3b881b5066e 0x11ec244835d081a)) (q (w 0x1dcc3b387690282 0x32c05f80cd0eba 0xdac26384cf1136 0x11f423687190306) (w 0x24e43c141af88da 0x1e043a088330a8e 0x15c45168294836b 0x6d429285230c22))))) (q (q (q (q (w 0x1e2c05c847b06ba 0x186c0be874102da 0x6bc3c0846d150a 0x6be236847d06d6) (w 0x1da43b380871135 0x2fba0dac0cd0172 0x31c0da82fb157a 0x133c23e86350172)) (q (w 0x6bc263846d0906 0x20ea0dac36b0306 0xa34148878f04ea 0x212a1bfc61905f6) (w 0x5c36a4719860a 0xbec38c478f8022 0xbac316814c8e33 0x9241f3883b10ae))) (q (q (w 0x186417d86750422 0x2f645fc8832829b 0xd74029870d078a 0x12241c2877906fa) (w 0x1dd405f846d08f6 0x20cc5fc87828423 0x1be403c83c50a9a 0x1de410880e7026e)) (q (w 0x12241ae837d070a 0x126c40f80bf08f6 0x120c27384cd0992 0x11b40be87410eea) (w 0x21a44c687168423 0x11b454282110efe 0x6be0d781b50c52 0x6d6303827510a1)))) (q (q (q (w 0x185c43985d91375 0x18a432386490bee 0x1fc01b421189fe 0x126e169864087cf) (w 0x19d6184803d0911 0x11b409c80bf01ce 0x20ee2f682809067 0x27ac41983eb07a5)) (q (w 0x11b423d80231332 0x19d45d24833903e 0x28f41e9846d017e 0x11ec01184d50ceb) (w 0x212e40f846d035e 0xc5c19a8be30d25 0x9c440387f1047e 0x1b41e185f50aaa))) (q (q (w 0x24543368bf70a0e 0x196c33381cd0f82 0x39c029870d0752 0x19b6244837d06ba) (w 0x175242bc99b0d1d 0x9c442b82370aee 0x1b442fa8661087e 0x201c29685071046)) (q (w 0xf0c40885550ffa 0x226432b8bf700f2 0x12241be835d0a1a 0x2fc33681350e22) (w 0x11ec40f80230fd6 0x212a296c46d02fa 0x201424446d189a6 0xf4c18c88dd134a)))))) (q (q (q (q (q (w 0x135626a84d3100b 0x2c605885ed0f3d 0x204614a86110a49 0x2c60d780b10da1) (w 0x154c5fb80790785 0x208e2a38afa8da3 0x1b443e083830ffa 0x1fd4388816d0c36)) (q (w 0x1294336852d026a 0x28f40d786750942 0x1fac23d802306ba 0xdf440f80bf099e) (w 0x5f43ac8489081a 0xa52252c46d0162 0x154c292861115e2 0x1fd43e0816d0c36))) (q (q (w 0x1d64252836906be 0x2e423d835d0162 0x6bc0be846d103e 0x4400a86ec894b) (w 0x2eac0f0832e8a5b 0xb3c349466d8502 0x1e5c3b94675858a 0x2c60d784a50162)) (q (w 0x1d9a252c2d90e25 0x20ec31e46d1819a 0x133426488328ddb 0xc1c2a988108993) (w 0x1f8439087b502da 0x180c43944cd8c32 0x5b42e685250b46 0x1c6c391872b0aa6)))) (q (q (q (w 0xfac1f784cd10d2 0x6bc2638805070a 0x11f401180b90c32 0x18a4236847b06ba) (w 0x7d435a44cd8162 0x12242698385099a 0x132451e80b1098e 0xd7423e80bf018e)) (q (w 0x7d623681af08f6 0xdac0fa840d0911 0x14620c1c18308da 0x3343b841f58a0e) (w 0x11b41b484d486d7 0x3343b443858046 0x185c578882a899b 0x11ec51e8385099a))) (q (q (w 0x1324368889b097a 0x11b40d7818308fa 0x168c32a40b18162 0x6be17a82108307) (w 0xe1630d816d1045 0x39a264c4cf0ecd 0x32c05f830900aa 0x93412b81dc899b)) (q (w 0x135633c816289a7 0x1b9a058c0b10bfd 0x86c17946b5896e 0x114c5d786450bce) (w 0x62402c6190b1a 0x660088017002a 0x1dbe3e6876f16b5 0x129a3e6c1510a2d))))) (q (q (q (q (w 0x89c42c44a78c4a 0x11742aa85e49023 0xb3c0ae82809067 0x12f45a481ae9097) (w 0x1e3e00a878e835f 0xcca42bc5a70ba5 0x62242cc317045e 0xd945e549158416)) (q (w 0x2fc06583089337 0x29a60f38162945b 0xb920edc1e303b5 0xe143f74087810e) (w 0x158c5c087f706c6 0x5f405887530aca 0x1cf405842e586ba 0x1fbc05c8af4950b))) (q (q (w 0x1ab255ec53308fe 0x2e401182930f9a 0x186455e82e5103e 0xf342b08a851006) (w 0x1db40be87530f42 0x159c2fa827304d2 0xb9623680b10aca 0xb94244803f11b9)) (q (w 0x23d41bf42e588da 0xb943c2873d1006 0x1db40be875308da 0x27743f742e58162) (w 0x1c9a1e6c15102da 0x2e40638295060e 0x2a144018bbf0c32 0x17d413482a10f0a)))) (q (q (q (w 0xf342b2846d0ace 0x5f43a9876d05ca 0xf0a058cbcf0162 0x31c390417d86ba) (w 0x11441ba83c085cb 0xf360f5811486eb 0x14ea236c5050a79 0x16540ee44898b66)) (q (w 0xcfe09e833e8beb 0xa6a3d0c8c111f1 0x28b41e947cd93d2 0x14840198b629183) (w 0x61429840338a4a 0x12ec00b49e98b4e 0xc043ad4a85896a 0xec5d44abd8e2a))) (q (q (w 0x175420585ce95d7 0x2bd601d868895e3 0x293257dc22305e9 0x18744394a4d884a) (w 0x131c5564b498b76 0x12d4542875e96c7 0x1bda5bfc4bb0ebf 0x4fc0738b8180ce)) (q (w 0x12e44444bcb8232 0x1640724bcf8966 0x2fbe2d1853e97b3 0x6525fbc0251301) (w 0x144423f4bf9842e 0x20b6416858097fb 0x21ba539c13714e5 0x115c2814c03826a))))))) (q (q (q (q (q (q (w 0x302622985e6980b 0x179a605c1231031 0x61c5a14c0d8b16 0x2fbe1be8bee981f) (w 0x19ba608c80d02c5 0xc4c5fa467b8cf6 0x12f417a882a97eb 0xdcc31f86429827)) (q (w 0x71231fc6170b26 0x1e40e04c1583ce 0x1ad625f86b4982f 0x194c560cac10641) (w 0x194420f89829833 0x79c6084c1b8c52 0x266e1a6899a983b 0x1e4e1438a770f25))) (q (q (w 0xc8260fc37b0785 0x16bc5ad85df0b1e 0x5cc2924c2194ca 0x13429e4c2386ee) (w 0xd5422385e6984b 0x147c3158a1706e6 0x185c56c43558a42 0x2614304835495b3)) (q (w 0xd562c38617126e 0x14ea5acc5bd16b1 0x5bc4114c278b7a 0x9ac477482386ee) (w 0xbfc1908b5891df 0x153c1aa4b5985de 0xfb622e83ec86ab 0x204a38cc2a10e31)))) (q (q (q (w 0x285a534c8b514d2 0x22cc6134a17930a 0x21f2459c61d03ba 0x12dc323487d86e6) (w 0x30a62c781dc984f 0x17f42fc80ef0961 0x2aa62d88aa89857 0x7be59b81ef0a41)) (q (w 0x29fa59bc17917dd 0x87c46f4a7f8a86 0x17d631685f497df 0x30b62c984bf0c85) (w 0xbd432385f50c91 0x2fbe60d8bee8beb 0x17d2185c2b70615 0x16940d44c2f897a))) (q (q (w 0x115404184028353 0x30c62c98373097e 0x692140c1530501 0x12645cf4c3380b6) (w 0x2e262718b88973f 0xdfa4fdc62113f5 0x186c611437f8542 0x2aa62a48aa89847)) (q (w 0x25c2616c6171859 0xd34356497186a2 0x7361a781cc8d5b 0x5321a7c2a11801) (w 0x185c2fa414d8542 0x300630b8c2e8beb 0x1dca1a6c34d12cd 0x158c0d441d583aa))))) (q (q (q (q (w 0x22e60c288b88353 0x2e2a108c4bd0421 0xc1c424496792e2 0xf40e64b8b8c32) (w 0x2f1e16f8bc6839b 0x30a2617c36308fd 0xbd432386490c5a 0x111c2dc85e4986b)) (q (w 0x16e603380e8888f 0x2d9c1a44c37826a 0x7ac2e74b678c8a 0x114422280109873) (w 0x26de4db88369877 0x39a4cbc9970781 0x12a432a4c3d826a 0x20142ef84c30432))) (q (q (w 0x2c3c53185870a9e 0x18a449b82f30b6e 0x18b40fc81f6900b 0x7de5bd864913c2) (w 0x1c924f0c0c70e25 0xadc1924c3f81a2 0x21525f7cbc117de 0x7de18384bd03ee)) (q (w 0xde2620c0c70e49 0x1772621c3b707e6 0x24dc22e82f30b6e 0x20162c38629100a) (w 0x223e269888f1165 0x179a459c2c310f1 0x311619a8227113a 0x311e30485fb0c8d)))) (q (q (q (w 0x1bba624c37106a5 0x5643c94c4b89b6 0x313631586428f27 0x2cba627cb591055) (w 0x772628c4b30972 0x12f438e4c538432 0x315e3048b3e98ab 0x316616382d50d25)) (q (w 0x1a2a136c26d0505 0x1a2434384730f46 0x1c340f382ab0312 0x3943d5820b003a) (w 0x9ac41f881b053a 0x20fc5078189947a 0x2c43b1468784d6 0x1a1e29580e50d0e))) (q (q (w 0x26ea3d1c13f154d 0x127429c8aa90a8a 0x2cbc5b2841b083e 0x42408784af0802) (w 0x5040ec8087188e 0x106e38e830118aa 0x52e0ac81530295 0x2b6a20fc12d0ded)) (q (w 0x9ac0a544af826a 0x1164597414b947a 0x6bc5b2850309b6 0x2e940338701027e) (w 0x187462a841b0ef6 0xe9438e87c5093a 0x31405c80b10906 0x19d419a4a0f8d0e)))))) (q (q (q (q (q (w 0x199c5d4823f045a 0x19d60768016845b 0x1f9a553c2cf16c1 0x122c38084c7027e) (w 0x2aa6241803d00aa 0x8ec19a8aa70665 0x2e945548661045a 0x1dec3e5878d0246)) (q (w 0x1f3c30e8c550836 0x120c507871d0f8a 0x32406280b90162 0x3e2116c687017a) (w 0x2d6c5568311098e 0x8b64b5822d0c52 0x121a20dc0b10ec6 0x8fc37a447388e6))) (q (q (w 0xb443d544878476 0xfcc20c80148d0f 0xbf62b882fc941f 0x25a2553c61714fd) (w 0xb0c4b44aa984d6 0x311e0ae8a4892d3 0x1e4a62dc1810539 0xc8400547938172)) (q (w 0x74c1924c5d85fe 0x136c5564c5f83a2 0x56c1b3851898c3 0x31961918ab298c7) (w 0x1eaa633c12d15b5 0x1c343334c69818a 0x1a4c05e80c918d7 0x38c07383170626)))) (q (q (q (w 0x31b6135881b1096 0x60a2dfc5bf18c9 0x241635589050622 0x122a632c44509f1) (w 0x2d22482c905098e 0x17cc49c4b4989c2 0x9ec38e49398f3e 0x1a640cc894e98df)) (q (w 0x1b263648abc98e3 0xcd4198823717e9 0x18c1b38974957b 0x264602f899086cf) (w 0x1ffa475c05f11d5 0x14242ad467f8cfe 0x15c40a885270a46 0x25242ea81a706ba))) (q (q (w 0x25261d2823d00d2 0x31ce22a84490f1d 0x238263ac5450a3d 0x158c5ea48e182f2) (w 0x316455e4bd58ac2 0x1ee03d810e957b 0x241263bc2d10661 0x9428a49058706)) (q (w 0x24dc1618c4498f3 0x147a622c6290b0e 0x5d263dc3f707e6 0x30c62c402d805a) (w 0x31660978c7682eb 0x13ea63bc0610d95 0x138462544fb827e 0x31f603083b09897))))) (q (q (q (q (w 0x289a63fc11b01cd 0xe82640c6070c22 0x320e29c853b00a2 0x238e06188e30ccd) (w 0x287a642c3fb0c95 0x12642464c8786c6 0x10dc5ea4c8989be 0x4940714c8b8ffe)) (q (w 0x4400b86ce991b 0x296c3c24c8f802a 0x158c2984c918eda 0xd8c2994c938aca) (w 0x16c62d8895c992b 0x38a4aec5fd0919 0x12e46474c978226 0x158c2974c8f8966))) (q (q (w 0x21c423e4c998aca 0x20060bd880090e3 0x13ba64dc3ef0b01 0x200414e4c9d8276) (w 0x9ac05e80c9193f 0x14e402881929943 0x3ec0784ca38a76 0xda652c0b30572)) (q (w 0x74c0ff81f9015a 0x142c1db83bb06ae 0x17dc30b848d009e 0x2cc65286470c92) (w 0x2b643787dc806f 0x2c8a1dbc3f10fb9 0x19242b883b7006e 0x17dc2fe84b101f6)))) (q (q (q (w 0x2c421283d90f4e 0x2bfc05640378c56 0x185c32382c301f6 0x2c408c862b006e) (w 0x13e422f814508ba 0xde25984fd064e 0x38a056c3391305 0x213c0a083b79136)) (q (w 0x13f408c862b0efa 0x28c21ddc0b10966 0xdc1dd87a7973e 0x12cc27c845d07be) (w 0xdc3d38702806f 0x13e41ef845d08be 0xe8a01bc0b10966 0x3294078848f0026))) (q (q (w 0x17dc58d42b98572 0x260215cc2b90c8e 0x2c8a1ddc0d105a2 0x3ec32385f713b2) (w 0x3b427e847515fe 0x1c0a3d3c4b30c56 0x1d9406687b30b72 0x51442a87a70162)) (q (w 0x18ac01b84fd0232 0x1e9e25984f908c6 0x2c8c02780b301bd 0x11d457f82b90c42) (w 0x13f40a0862b07be 0x19c4d649d98966 0x276438187d50f66 0x18ac53184630f4e)))))))))) (q (q (q (q (w 0x2c425984f9084a 0x284c38f47a7806e 0x185c28549ad8162 0x191c32481d313b3) (w 0x2c8c0598ca501e2 0x11d457f82b90c42 0x1e9c234813f135a 0x18ac1ec83df006e)) (q (w 0x12cc27e811909f2 0x3c656d87b0806f 0x2a9432342b98e02 0x50c3bd862b1086) (w 0x12cc27e81190572 0x2a6438e47a7806e 0x46415c813f0f4e 0x1e9e01b84b309fa))) (q (q (w 0x464437c86f0ef5 0x31a43b149ad8e02 0x3ec38e89ad109e 0x117c3e784fd0962) (w 0x13e43d3845d006e 0x18ac25986470586 0x2b60568144935b 0x464056814110dd)) (q (w 0x1814056c2c30e02 0x13f43158647135a 0x1e9c22e845f0f9e 0x181601b84b309f2) (w 0x17dc3e780ad09f9 0x1e9c22f860508ba 0x2b601b84b309f2 0x31bc0a083f10ef5)))) (q (q (q (w 0x210c05686490ae2 0x117c38087cf0c0a 0x109401b87a708ba 0xde25984fd09f2) (w 0x26ec04382c310dd 0x1f3c24c80e30172 0x12cc1ec83df08d2 0xdc27b87010242)) (q (w 0x21c22e80f0810f 0x3c2043c7010242 0x31b43e140ad8242 0x1e343e580ad0932) (w 0x13fc0a0877b0242 0x1d8c01b87c7010e 0x1c0431584b310aa 0x1dec21283f0810f))) (q (q (w 0x3ec180857109fe 0x185c3e786470c86 0x18ac259808714c6 0x258419840878e02) (w 0x191c16183010ef6 0x12cc04384b10bfa 0x21e38081210c56 0xc04056caef0ef5)) (w 0x21c2fb86470586 0x43c62b0966 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(4,515045322516465967765447049350),(5,9335160519309470974141),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,981897982155915292),(22,810742502202318989),(24,68727664943181),(25,73753035317191153793925269),(26,112163609419941),(27,1139534415682822360),(35,999917878961578119),(37,13825794191),(39,9076798002144061571207),(46,5704687624),(61,8117414157133615890445),(67,76472860125377988935155796),(69,668511197555191282031208300550),(86,12885590076),(87,102266997989525),(88,712789),(91,122060220817563),(97,1823994134915096582),(103,782403796863485137507091390469),(106,8892371097102147199144),(109,121506840617095),(118,9224371956933029240979),(124,6308945982),(129,62870636581021727692275848),(138,262462633392378466706752110620),(164,794718),(165,262460819708447090340190633988),(166,9335065917328211648672),(167,3800484178484821090336),(176,10773132750418941878276),(177,10773348923201055662084),(178,10773348927599370608644),(181,40135395975204),(186,262463238002875734110222065670),(190,8560226109437932273733),(193,14899724399),(196,459414994304696340),(206,609133602644441523650890629287),(212,279808000370424893023302664236),(214,382843355815911461),(215,76473081499819321800761492),(216,563012082741321764),(218,1139532764401803443),(226,307041168638452088749129302044),(227,1135039613288546406),(230,3689691127350883926025),(231,1806001728584532012),(234,74355579292674162839781428),(236,1139540463197888669),(237,29140413980717),(238,12483674284),(246,5704589317),(247,604186074354943536044875063464),(250,56631627382820),(251,76472970819332340091953300),(262,4058562946884010631206),(264,76472860125360946706358420),(266,46732801286149),(271,1080995317645164718),(278,1139537711398051893),(295,106115355779217),(306,17614360195764928003663795611616059396),(310,32989308690452),(311,2150098844208105591415719610859524),(317,434205),(320,270245118056177705),(324,120411020517574),(326,846777897163456660),(331,1108016365452378302),(344,37782916647936049514119196),(346,53881573171238),(348,109960827142176),(351,9335160519309470924981),(358,8389091357),(370,1008892084881104917),(371,1139544860908855453),(372,68725181653069),(373,1031430430090764457),(374,106115557081245),(375,139101174472878),(377,139100905971886),(378,139100905914525),(382,9003042556540749717573),(386,1139543209829458101),(388,1842008532686258180),(389,7084410015749225414812),(390,1135012671898681500),(391,67627347927078),(400,12953575596),(411,869298094524932256),(413,56631157776425),(415,58337681405931764137042065),(421,80273342496835),(422,262473514794756239832910438404),(423,106115020169376),(425,6107603012),(426,9335137994714801250492),(427,109411205955716),(428,116008275722372),(429,15436906723),(432,508962288800735305),(435,4169419077551936315397),(437,1080962874132307989),(438,454917444138770437),(439,11953868503918762827780),(440,11953940561512800755716),(442,68010047270111171421732997),(444,112163609419908),(445,125358017388676),(447,1139516820744904852),(450,1040457421158785193),(453,12027664488512367419398),(454,72543851193610551338541168),(455,12027736550504854511622),(464,963883583378350214),(465,1035941177416278150),(475,98966516178976),(477,382843356084346909),(486,269902967459890680502558244892),(489,15053020595190753755202),(491,112709740839044),(493,53331481927712),(494,113809252466820),(496,88255311515560969450618884),(497,120406322233476),(498,15972687935),(499,59243416400319521383055493),(502,9335137994716411928752),(525,139103724535895),(527,810727101253820445),(545,2271892347914856037619194541916176),(547,8892375592454497632431),(563,6509895697),(566,9076843046385531273315),(569,6308945939),(578,76473450452714097404715028),(579,756683909819277361),(580,74357830281905344559308966),(583,999917878962077846),(586,1013428127551529110),(589,68726725025845),(593,52232909922324),(594,6198808639032118452264),(595,563001636575395866),(599,4899479569),(612,1008905278953545780),(614,15089819494548771086353),(617,132503634845865),(618,14315123785353289572356),(629,1108018014384038060),(637,68010268698602296885616785),(645,1080994217999302828),(657,1062977070777794724),(660,15973728467),(662,1135026966690889852),(665,7181475908),(671,1071984270166769830),(684,1049465172316979241),(687,2398355985748044619813),(692,56631426015279),(693,6936804533558808584265),(694,3726625148993387438100),(695,454910296507981865),(704,13429734148748914294828),(705,13429788193594314162220),(706,13429788191944442740780),(715,73752924623204367514050724),(717,1135039063399366828),(718,1135039063399170220),(719,1135037413527748780),(720,1648379043718479918),(725,110620881945344067928195118),(726,9335097462319832735908),(728,74357830281905344760897734),(732,40134322061329),(735,123708951240879),(736,9335115476717939490980),(739,508942496047636512),(749,55528894308372),(762,1139536614571491485),(767,6308946005),(793,74357940935341590908985522),(799,9335097462319430082761),(804,139104060407996),(806,46733271195701),(810,15973728446),(811,9298185943824139460677),(813,1751936540138848260),(814,16845750444),(815,1769950938648330244),(816,1787965337157812228),(817,46732801245204),(818,1751958533056086060),(819,1823994134176776196),(820,59380406575172),(821,59380406591556),(822,16616688747296235092697038377055305734),(826,75566055071188231870718099),(827,46731995906053),(829,2400521),(830,3252517),(831,131948576514089),(833,3350821),(834,3186983),(835,35737684910100),(836,252559716987521837668862312452),(837,1769972931565568044),(838,14352044320389790793794),(839,1783483730447679532),(840,14499618272979467206722),(841,1819512527466643500),(842,1842030525603495980),(844,59380540940324),(845,18610368442077862137924355328336510980),(847,3350833),(849,1108018015457779889),(853,5839044670),(854,30225949719762040749342724),(855,3219781),(856,3252549),(857,3318085),(858,9335047910077265846336),(859,1139545961830031567),(861,3252551),(863,14942340130748496445506),(864,981902380337037398),(865,14610298737421724516418),(866,8043748802220925706372),(867,3318097),(868,1139514613868953628),(869,454903699236519941),(871,80273342496875),(872,1008905279020638229),(874,756685010740740136),(876,508950742452011053),(880,80273342496852),(883,981897982156210240),(885,26391030702085),(886,68723503702052),(887,1080983771162443888),(888,963850593599782998),(893,2271899778577775274351287710793772),(894,137454927274174),(902,5838544903),(908,1139543209829376169),(916,55531042054180),(919,60480052248614),(920,463924644199129120),(921,144294678971646624732480153884450944811036),(922,56627600588808),(923,8389353532),(924,869298644079050780),(925,507963),(926,1024107),(930,1035947774888738918),(938,15973728319),(943,68010231742057156204273716),(951,9335137995814312919093),(955,1008926177124515936),(963,119989023840511190087385094),(967,981897982156013608),(969,9335043375135449325609),(971,532533),(972,9076883578784056942758),(973,454900949786730537),(975,532530),(976,563012083076866116),(977,8892344075504718160017),(978,8892402627798036652237),(981,4026966036),(983,1085497268071956649),(990,4161232934),(998,59380406452286),(1005,62128782958640),(1011,8302034753247216140433),(1016,62126769553425),(1020,98530627489892762130653190),(1024,262463237744544753136515039236),(1026,9335137996365947805877),(1028,4362567712),(1029,4362567709),(1030,1319612968828518444),(1031,68726725189700),(1032,105015239254048),(1033,5704745013),(1034,972895731106570438),(1035,6912786470),(1036,5704687648),(1037,507957),(1038,139104396026076),(1039,5839167508),(1040,999917878962176150),(1041,9003051565391755419781),(1042,32988906012701),(1043,62129655373895),(1044,60480052568134),(1045,139104597278908),(1046,277331515939669825596911108140),(1047,139102986444981),(1048,310774765319159813),(1049,8892402623947866505385),(1050,74357498236005668642955430),(1051,139104597409980),(1052,292768063861006357),(1053,67623992074276),(1054,7584178224),(1055,3557064724),(1056,1139543212245614780),(1057,139104663273524),(1058,262470492037476332793191841836),(1059,137455128600766),(1060,9002857885867424587923),(1061,454899300049502253),(1062,968384434159108228),(1063,1139548159443738805),(1064,1139545960554692794),(1065,14942340133497879494722),(1066,1139548159443640477),(1067,508963388110798895),(1068,62126769430560),(1069,4990067045656851374555240179499174),(1070,1139543211641512124),(1071,1139543210634739869),(1072,139102986403949),(1073,9335052421375286984858),(1074,9335065933273479381197),(1075,46733808001044),(1076,1139548159779184797),(1077,68727060865084),(1078,74357940935342691024781490),(1080,46733271146516),(1081,139104731644126),(1082,56631627472937),(1083,14905446628855839596585),(1084,4026966052),(1085,8389099579),(1086,76473561146694288360972489),(1087,508942496181780497),(1088,76473634987712128386293907),(1089,4161183782),(1090,454892702644117542),(1091,76473634987712128990462130),(1092,981897982156111924),(1093,8412616123095850721344),(1094,62128917127200),(1095,4888650044064973364526061398212777),(1096,1085498367650955437),(1097,508942496181854240),(1098,9298244508218461790415),(1099,14966071328),(1100,55531042127945),(1101,98966516178965),(1102,14026547232),(1103,15905824890),(1104,76171219038349435975631020),(1105,8855464086055177527368),(1106,1085494517548261552),(1107,74357940935341591244529842),(1108,40136872591401),(1109,8412616116498780954676),(1110,68723839246356),(1111,68727664648261),(1112,9999917124),(1113,12684009508),(1114,5704687652),(1115,62871263824369476659413128),(1116,6912614447),(1117,68725181521973),(1118,7084360464604760547368),(1119,68726725189652),(1120,262470492295739762522475110406),(1121,106115557138606),(1122,103915996954781),(1123,8389287996),(1124,68725181546556),(1125,454910296977907782),(1126,900805693085909013),(1127,9002839869819446468756),(1128,46732801359908),(1129,292763115857453076),(1130,92368641007625),(1131,4899282976),(1132,963849490866184201),(1133,1220640),(1134,532518),(1135,139104731644094),(1136,1564839),(1137,122406432757871135072337926),(1138,434214),(1139,679974),(1140,5839044646),(1141,29139809861637),(1142,68723503702036),(1143,46733271146525),(1144,562996686222671901),(1145,4362510374),(1146,9999917138),(1147,6510329885),(1148,68727664943205),(1149,563017031214342189),(1150,7084252354570109820981),(1151,8389140509),(1152,1085498367650930864),(1153,40135395975206),(1154,6912925769),(1155,7121298997548305088657),(1156,869298094524858513),(1157,62125158727697),(1158,8523413684433733386406),(1159,74357239914028594649227462),(1160,9076811514592278274246),(1161,109960826789897),(1162,10847144917140509089798),(1163,68916151280401209981665300),(1164,1085495069048963248),(1165,68726725320740),(1166,8301904129064263073949),(1167,6789217052029919043685),(1168,623989790068521253647259631772),(1169,73753367372096930460377261),(1170,1085473625417883808),(1171,9335065929974206242976),(1172,8892344072205848141984),(1173,563017031214735420),(1174,9076870067985173766183),(1175,508946894630821896),(1176,846777897162416149),(1177,95668787273879),(1178,105014636109975),(1179,1139548160853319868),(1180,56630687899713),(1181,9076843046387410083975),(1182,1071983718196297894),(1183,1022420481855627428),(1184,9335065929974206136480),(1185,8892402626148500578480),(1186,46733808074805),(1187,1013428677844189334),(1188,4949502223727066353872110811947025),(1189,869295893890195517),(1190,508966136420106257),(1191,60480052568102),(1192,70126220906302428157116551),(1193,1013428677844287638),(1194,1126035161671917631),(1195,56631627399206),(1196,1085494517548261569),(1197,1080943081043664937),(1198,9076901588234093125830),(1199,1108018014384013484),(1201,137455464071218),(1202,16510599291),(1203,17614299395583884019244364937715302404),(1204,851235858467405865),(1205,794711),(1206,1466430),(1207,62128917127233),(1208,32039670540121858879045636),(1209,55531042054173),(1210,508960089106317320),(1211,62128917159968),(1212,6936804533558808584260),(1213,1080994217999442085),(1214,59380540940356),(1215,4362469408),(1216,382843355748802580),(1217,139104731513022),(1218,1139543212245352635),(1219,14160666644),(1220,7121289990348714803263),(1221,88255274414892394825711620),(1222,5704925213),(1223,123314603042287727034376258),(1224,22542136090629),(1225,60480052568105),(1226,6510305312),(1227,564567459035597412695129890952),(1228,696387),(1229,262470492295739760873408970758),(1230,307042076661112988414421516332),(1231,59929088598036),(1232,5704515603),(1233,35738289037344),(1234,507923),(1235,1318932),(1236,139104597016685),(1237,139103120842942),(1239,563012082607079492),(1240,679998),(1241,307041168527758110209454997532),(1242,292758717542432797),(1243,1139548161054449852),(1244,972895731106570441),(1245,626470203840285489743847989396),(1246,62128917176352),(1247,454910296977907753),(1248,1126030763626258622),(1249,3355779079),(1250,2751725575),(1251,7584178256),(1252,139104060186805),(1253,15053052129185513357344),(1254,139103120842815),(1255,401455),(1256,16912310332),(1257,117268165960611931365933084),(1258,307042983687519092713074475052),(1259,68727060865060),(1260,9335156015163040694444),(1261,53331683303456),(1262,7181475876),(1263,56825417187140972093513861),(1264,756690505009790997),(1265,277330607695589446404865884176),(1266,18611342116591660544963595480997298192),(1267,7084396500551491420308),(1268,62129319985199),(1269,6510215233),(1270,2271892346101135253292025345753104),(1271,55531444805705),(1272,1787975785739788320),(1273,9335065910730000933012),(1274,132506655113406),(1275,25390246441303524251942918),(1276,8389009453),(1277,1071983720276877513),(1278,68726255427661),(1279,8389140539),(1280,1085494518957662409),(1281,43985364631593),(1282,563009333827764284),(1283,40134926139412),(1284,68723839295520),(1285,563012082606932016),(1286,1026906483659022357),(1287,1076480171736342663),(1288,134702322122836),(1289,5704515613),(1290,53331481591825),(1291,9335137994714264338609),(1292,56628070391816),(1293,55531042119757),(1294,6789217039383924482121),(1295,563012082606972996),(1296,123314603042287727034253344),(1297,8389492827),(1298,563012080190726176),(1299,74357498236005667501834374),(1300,8560262142083443769477),(1301,70126110225837986101665990),(1302,1842018981268070406),(1303,9224480054319941140686),(1304,9335133491666339160270),(1305,8523395679932774531204),(1306,1126035162947633327),(1307,436892599463739424),(1308,15089670863666976956420),(1309,563005485335814217),(1310,67),(1311,12027664488512367419431),(1312,13466573575556983988228),(1313,277331515718200808123054522372),(1314,56629211316271),(1315,6912622599),(1316,2150190453584585924434242635448324),(1317,56631426162767),(1318,114912320364612),(1319,35738154803217),(1320,15905824828),(1321,53332622835729),(1322,454899299512557576),(1323,6778691589),(1324,74357129116421076875182118),(1325,563017030878896181),(1326,1076486768202145926),(1327,53332622778385),(1328,8302034751047723458720),(1329,1139548160853319900),(1330,132506654875825),(1331,454910296508121096),(1332,10773348945741916471300),(1333,8892375604549595537584),(1334,130298906689604),(1335,508960090515644448),(1336,1085495067438293168),(1337,7584096273),(1338,508963389319012425),(1339,139102985756733),(1340,1260136400224025736392056744787298702562992160),(1341,6510272597),(1342,56629010014249),(1343,9003096605238333579428),(1344,6678478045741919027240),(1345,7121199905710507622416),(1346,1013431426018943123),(1347,307042983687519092713074475045),(1348,10810269458237556883522),(1349,62127306473489),(1350,8892393620598513279152),(1351,486444290798026772),(1352,55531042054164),(1353,68723839180832),(1354,8892344075504382976160),(1355,139272),(1356,3557031965),(1357,6510092308),(1358,132506050871471),(1359,52232104517700),(1360,237588),(1361,8892344075504718635209),(1363,9335137998565105508516),(1364,55529364168745),(1365,1044962122311262409),(1366,137455128600798),(1367,8781695141208057897161),(1368,55531042054197),(1369,130856984895678),(1370,132506252337342),(1371,292763116192899092),(1372,46733606690845),(1373,132506655170758),(1374,122105677222655502720434205),(1375,14610330271413866733609),(1376,139103590424767),(1377,1564722),(1378,1139544861244358813),(1379,1139544861244301469),(1380,9335079443514820132892),(1381,8302034751047723122833),(1382,1040450275608510671),(1383,6510329921),(1384,508942496182009897),(1385,8302034753246813757597),(1386,53330676531248),(1387,6510092336),(1388,9335137996365948010660),(1389,4899209233),(1390,8892402627796626907281),(1391,1007678),(1392,1130525566757953671),(1393,7583834129),(1394,696349),(1395,68010268698602297154412704),(1396,1085491219684466848),(1397,178283314409033577145766584324),(1398,4362584124),(1399,532540),(1400,62129655373872),(1401,8892393620597372362921),(1402,252559716987521837668862337028),(1403,22542136016913),(1404,8892402629995650343087),(1405,1139542110183596189),(1406,1013428677843787923),(1407,1139534415481462938),(1408,1139544861982818492),(1409,8781695141207319584934),(1410,1135039063399170237),(1411,9076798003793396162695),(1412,508967236401635369),(1413,562985691106394148),(1414,62871706577752443885592712),(1415,1139543212245295261),(1416,131957302001805),(1417,122602056712224),(1418,1062977070777794597),(1419,436884902144081949),(1420,1085495067505451184),(1422,53330676531260),(1423,1108005919353659542),(1424,91812442480648),(1425,9076798003793396162710),(1426,508960088569397265),(1427,1648379043718479911),(1428,132506655170726),(1429,562985691710398496),(1430,6308945958),(1431,119860593524820),(1432,2064491),(1433,1071984270166999238),(1434,1085495069048881318),(1435,1044962114592628775),(1436,8302030241949530955840),(1437,15089819494550180372486),(1438,1013429776953188487),(1439,9335178535359059845294),(1440,131948911960085),(1441,262463237744553761983627837444),(1442,68723033915437),(1443,131957436235919),(1444,139103724904655),(1445,454917444139032612),(1446,4362313748),(1447,4362584112),(1448,1085494519158989001),(1449,12684107805),(1450,139103322169534),(1451,9002961468658854166676),(1452,139103724642493),(1453,139104396042430),(1454,626473226745202411855338143776),(1455,62128917061649),(1456,1783483730917580844),(1457,137455128600671),(1458,1013430876934627488),(1459,42041906573286160531265475046471565472),(1460,53330676514864),(1461,9335137996365679403184),(1462,14966071361),(1463,1139543210634780829),(1464,135254829940859),(1465,137454457438398),(1466,134705678393551),(1467,6912647209),(1468,8389492787),(1469,139102919237789),(1470,121509458256037),(1471,8302030241948725649460),(1472,810727102663262217),(1473,6644473876),(1474,1139532208941039644),(1475,508962289807368260),(1476,120410953269398),(1477,1139511872942481555),(1478,311315),(1479,563017029335531597),(1480,9003096605238333579460),(1481,76473782561670216627486877),(1482,1013428127752831126),(1483,8892344075503711551645),(1484,62127776063527),(1485,1013430876330598560),(1486,68727664549933),(1487,1040455223679312073),(1488,6641575525653079162932),(1489,563012082606972948),(1490,532488),(1491,8412679160296561352741),(1492,178283314408939000453610389508),(1493,2028404386586195586886435954900998),(1494,508967237542551600),(1495,9335137999664684048585),(1496,262470492037476332790507159556),(1497,7121298999746992775313),(1498,7382818854),(1499,7382818857),(1500,1564725),(1501,454892702778335252),(1502,10469416981),(1503,532500),(1504,864795044384989340),(1505,8560329705974398263431),(1506,2751627271),(1507,68725181423645),(1508,68726724976693),(1509,8301845569623447642164),(1510,6912720937),(1511,9335065932723052249140),(1512,563012083211083824),(1513,9076870067985174806567),(1514,16107003984),(1515,563012082606833700),(1516,4899110919),(1517,10773132750418941878293),(1518,6510215185),(1519,163857),(1520,20771337592410081520240230993746149422),(1521,55531914371117),(1522,262460819671553603842240454660),(1523,4612194981816908292169),(1524,10773389486384832880644),(1525,12818636841),(1526,109406306467881),(1527,626472017671781807653882593436),(1528,563012080190865453),(1529,508942494772543496),(1530,1819512527936544812),(1531,3136216737647807332357),(1532,126455716831366),(1533,135255903985886),(1534,3726688205987186515988),(1535,106115691421877),(1536,1139536614907035805),(1537,62126769537041),(1538,8892344074404938490016),(1539,2535605765745018684318307206922268),(1540,8892393620597171101872),(1541,5704785973),(1542,8892375604549595300013),(1543,2150190453584585906418744278794244),(1544,262473513614020486333089488900),(1545,1139544861244244125),(1546,307041168638452088749129244700),(1547,70125113957525223174865041),(1548,9335178536459175706817),(1549,139104731390142),(1550,262473513724754995070386872324),(1551,574473094674898860917516206212),(1552,1139543212447031489),(1553,8560320698774204096645),(1554,74357498236005667501695111),(1555,9335178535358992711837),(1556,1139543212782207150),(1557,9039904516195933970589),(1558,1139548160047816861),(1559,454910297112125460),(1560,9335083938325132976273),(1561,328789163828887559),(1562,9335151512112028041373),(1563,40136536653841),(1564,508967235126427693),(1565,1013429776953188485),(1566,4362215432),(1567,8486204891529061244949),(1568,1035913683047981077),(1569,114912321380484),(1570,76473450466229837445472288),(1571,144296839433610434885718817571138760228868),(1572,97926681147474005497282564),(1573,1080987620593991792),(1574,1139544861982818523),(1575,1139544861647274177),(1576,1139534415615606868),(1577,105015844151468),(1578,1139534415614607388),(1579,9335151504415446786222),(1580,35738289086493),(1581,6912622633),(1582,1139545961829769405),(1583,12886466733),(1584,1126032413497762011),(1585,454917443333464069),(1586,8302034753247350743241),(1587,4899184657),(1588,4026966045),(1589,14942254549157409792004),(1591,10469670965),(1592,4058770141607484596265),(1593,8043721778971679006760),(1594,73753182900152593737654468),(1595,55530236723205),(1596,486444291670188037),(1597,9003056068993060839629),(1598,40136872591365),(1599,237576),(1600,8560329690578819547270),(1601,609138438975003871660595593416),(1602,76473782561661419192361148),(1603,563012082606973001),(1604,9076811512392852250822),(1605,131948576776265),(1606,794644),(1607,1139534415615606891),(1608,7084360440965059412075),(1609,7181492262),(1610,58830650777673),(1611,6375858196),(1612,7181492294),(1613,13429734148748914237484),(1614,436900846270685201),(1615,262463237744571776383680921604),(1616,32038969451243321189277717),(1617,74357719601440902301991080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080911,get4 s2080911 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080911 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c607f81af1461 0x3401380910139 0x7440f981ff01ba 0x192430b850b1376) (w 0x1e8c57f80f10c8e 0xf7c043813f0fce 0x12cc42a80ed07b2 0x1f9c38040278c56)) (q (w 0x1d8a043c119025a 0x202204ec02718de 0x1dec013871d010e 0x284432382c3109e) (w 0x18ac2598635013a 0x2764e68330810f 0xb0c16888430c8d 0x2a643b1409d813a))) (q (q (w 0x46c04e877b109e 0x18ac01380870e3a 0x2a3c3b440278966 0x48437c40879156) (w 0xbfc324409d8246 0x1d92078c58f01bb 0x1ec207dc7630162 0x1b8207fc70100ce)) (q (w 0xe4424641af8162 0x170417f802c87e3 0xdcc2c984030c92 0x1374632402d88a2) (w 0x11a61b1897c85ff 0xfc626e849907e1 0x17061be85a310b5 0x2982016c4b90059)))) (q (q (q (w 0x2a5a302c49909ba 0x2c459746e180ca 0x183c2a047a78d82 0x1232404c621091a) (w 0x187c439484f8c1e 0x105400a83a290b7 0x258626f850090df 0xda4d6c4dd1595)) (q (w 0x17dc4ae49cd89b2 0x2a3e30f8c8892bb 0x2cca54cc00d01bd 0x31a2552c5bb073a) (w 0x6c0714acb85be 0xe244744b1b81ce 0x27fc3474389830e 0x1445944c659526))) (q (q (w 0xb7414040519576 0xec01e85348503 0x2f82634c0e7007b 0x2d0a5f0c8c913fe) (w 0x2c6c07382710076 0x26944d1829b053e 0x181c309848c9687 0xd5c1ac848c98db)) (q (w 0x1904603863898df 0x1dec058877c980f 0x252621d89489913 0x2222652c0b10f89) (w 0x354653c4e509c6 0x32ae15a868a9953 0x55434c81e50341 0xa74138868a995b))))) (q (q (q (q (w 0x2a9a345c5a10dc6 0x137c42d4aa78b0e 0x292c1c083ae995f 0x32ce31489369963) (w 0x1e1a573c4bb15cd 0xe1c29b47878182 0x11c423e4cb5830e 0x13a408984f0996f)) (q (w 0x32ee463847c9973 0x235a65ec4d109d1 0x15e44074cbf824a 0x37c24b4cc186be) (w 0x14c451f852e9987 0x33160638cba947f 0x2812663c42912e1 0x2de2664c57306c6))) (q (q (w 0x218428a4ccb8ae6 0xd2c3678b4290c3 0xc640918333046e 0x2fc06586668697) (w 0x1b0c35d8a3e8d9f 0x333e035805c999b 0x1dda668c1251031 0xf7426384df0292)) (q (w 0xd5c66183d707c6 0x1b02661c61f06b2 0xf5c1f18cc3035e 0xcb460341af87ba) (w 0x17342ea89f90412 0x137402743d78c6e 0xf8e26c804e87bb 0x18bc318888f1665)))) (q (q (q (w 0x2ab42d7854b0c12 0x18241fc8c848c6f 0x15a40a7488f8bf6 0x19ec036414f8a0e) (w 0xe003800302c2 0x1cd2003c39d0b61 0x3094513456980d6 0x18841ce890e8b63)) (q (w 0x1cd61f985e28cf7 0x7960f581e50669 0x41a487c05901cd 0x3ca055c0ab0166) (w 0xb2c40044ad895a 0xa0405e80c91667 0x9ac14e883f10f2 0x30962bd8640980f))) (q (q (w 0x9ac5854c8585c2 0x13b420484409617 0x17bc430444189e2 0x21864a2847f0586) (w 0x6e2661c4d91645 0x2c12669c2a104be 0x2d841994b0585f6 0x335617484f096c3)) (q (w 0x42604c5911811 0x2222362c6c50722 0x105e254841707ea 0x335e22c844d1111) (w 0x1502048c2250121 0x2de414e422597f6 0x25dc3988ccc97f7 0x25d402d838e999b)))))) (q (q (q (q (q (w 0x222266cc4371196 0x27344948bcf180a 0x112c22b8888980b 0x1c544d6841e99b7) (w 0x107e08c84bd179e 0x140c66b81210ded 0x107e4e68119083e 0x13f428184d919ad)) (q (w 0x26b425d888899bb 0x26b609f8cdd096a 0x24a45cb875f09f9 0x24a61be88288ebf) (w 0x2bda66ec2ff1111 0x50c0a086f71136 0x11c1ac4af78232 0x3386176834499bf))) (q (q (w 0x1c52671c2711001 0x8cc2ea4ce585da 0x33a647c876899cf 0x229653288a51951) (w 0x1b0a654c60b0ca5 0x131c52c4ceb93e2 0x2bdc3b9876709da 0xd1c161800b0232)) (q (w 0xa940c08beb0682 0x65c05887650c3e 0x19450c400b8ed6 0x2c11382630dee) (w 0x5243b3400b8ed6 0x1d9426384df00cb 0x33941a44a598162 0xa9407381190236)))) (q (q (q (w 0x1ac52c84eb03a2 0x2c53288a50ec2 0x2c43b281970c3e 0x22962298a6a8017) (w 0x285e12882ef142d 0x2e42003c621000d 0x2c1c1d14a598b12 0x10840484a6b8512)) (q (w 0x18402c86608123 0x106420b88728843 0x13c257bc0fb0c3e 0x12dc38a8425023e) (w 0x2f3c3b383f51112 0x4942784af795ee 0x2aec02883a099cb 0x11145cf88888743))) (q (q (w 0x33b4672876699db 0x10943b180b10eca 0xf7c2604cef87ea 0x2bdc1fa846588ca) (w 0x14a433d4cef99de 0x13cc20b841901f6 0x226c550467b99de 0x33ce3b18cf18e2a)) (q (w 0x33bc33d8889096a 0x11c464f467b87ea 0x12ac5564c9f8be6 0x19ec20b8cdb0957) (w 0x33bc25584c099df 0x105c33d8af707ea 0x13062128ce48957 0x6a429781cd01d1))))) (q (q (q (q (w 0x11c431c88f90af2 0x11f424085eb0bde 0x226c1668c85025a 0x128425a87630e2a) (w 0x111422f88890dee 0x1d743b884c10ece 0x1dac57b877307ea 0x2f743b3467b8956)) (q (w 0x19ec230845d0dee 0xe044cd467b884a 0x12041d98471070e 0x1d8c44d806708fa) (w 0x336c3af86f70942 0x1d9c27984f508c6 0x105c212876d0982 0x19ec3b084ab0ed6))) (q (q (w 0x14bc44d8b828983 0x32140d4828906fa 0x1d8c38a8cc1059a 0x1dc43ae84a1096a) (w 0x1dac33d87610982 0x13d657b87730956 0x10643afc5291029 0x105c27a888910de)) (q (w 0x1194255867b07ea 0x2bdc33d84c107ea 0x105c2798464882f 0x2bdc1fa867b0982) (w 0x10543af441781f6 0x6a429744658832 0x1c5444d8b4c8957 0xd5617783548983)))) (q (q (q (w 0x2f3a27ac1391889 0x3ec27a876707e2 0x185c0f7860f0c06 0x285c3ad85870a9e) (w 0x185c0f7860914c6 0x2d720f7c54f0b0e 0x51227ac5870c2e 0x1d9c24c8c05097a)) (q (w 0x4d427a8c4501f6 0x98426986f70c5a 0x89c50b875b03de 0x153c62241458a9e) (w 0x7be0a283ed0ece 0x5141f6812b0ecd 0x18b6011834c89eb 0x31320f7c4f503dd))) (q (q (w 0x179c2238889082e 0x7bc3ad8355114a 0x185c2c3854f028a 0x273431f8cdc828b) (w 0x306a0f7c0fb0932 0x3ec1aac61f1582 0x28c2223c8890eb6 0x47c27684c7189e)) (q (w 0x1d6c07d81450d92 0xf7c30b882b0c2e 0x7bc3b3863f088e 0x111e30f8c1883df) (w 0xf1c029812501cd 0x11ec316847c89eb 0x19ee47b87148c7f 0x111c2638ca7097e))))))) (q (q (q (q (q (q (w 0x7bc3ad80fb0c52 0x2b0608c83b690df 0x12f45e786050ec6 0x3ec0f7886f0ece) (w 0x27341aa888883df 0x1d6c07d8499005a 0x19ea016c1ef0aa6 0x111c2638ca7185a)) (q (w 0x1d6c07d81ef8c52 0x18fa016c02d0ece 0x18fe4bb8ccd0bde 0x6ba0bec17d08f5) (w 0x13405a8c811046 0x222423a8b890c2a 0x151429e85bb10fa 0x185c1cb89fb0a12))) (q (q (w 0x2d631480fb0c3e 0x2ea233dc17911b9 0x39c0c08187017e 0x1d745da8b1b01c6) (w 0x2d7c09c8763074a 0xb407d84990ece 0x2d43b581450ee2 0x21be1c88a2e9047)) (q (w 0x8dc4d982ad0f3d 0x19641888b1d15aa 0x1bdc07a8c31194e 0x18a42d38b5f0982) (w 0x168c4fd876b0c3e 0x12643b387631046 0x1dc401680fb0eda 0x1962260c635028a)))) (q (q (q (w 0x17241998311112e 0x1d9c314861f09e2 0xb407d85a3195e 0x1d9c09581450ee2) (w 0xb407d85a3195e 0x13c4215863e8b93 0x128425b87150266 0x3ec241876d0eba)) (q (w 0x1d8c2e4850d074a 0x1dac0a28771005a 0x265431f4823816a 0x1c5409984f10856) (w 0x1d7441188891862 0x14341d284830eda 0x2d7c37b87630b92 0x1dac0a28771005a))) (q (q (w 0x130407d89b9016a 0x131c18586588c7f 0x100c09984ed03f6 0x30c422a864b0e2a) (w 0xc9c30b859306e6 0xb431480fb0c3e 0x14bc2f8829a83f7 0x1964246831106fa)) (q (w 0x130431f81fb194e 0x1bdc07d861f0b92 0x1dc4016862916be 0x7ee05a876b028a) (w 0x154c39f812b1125 0x196422484f50622 0x130465388890d8a 0x18a45af86f70c3e))))) (q (q (q (q (w 0x11d40a28771005a 0x11f227ac0fb03f6 0x13d461888939136 0x1bdc3b181fb08d6) (w 0x5143b8802d16be 0x1d8c618889a83f7 0x1d466f44f58dee 0x13d465386c50782)) (q (w 0x11dc23e847b06ba 0x105c411863f08d6 0x1bdc3b184c101f6 0x5143b8802d16be) (w 0x14c09c80e689eb 0x7944ce463f805a 0x173c219842b0232 0x86c11d8b09014a))) (q (q (w 0x154c10f84a10e7e 0xf041e483910d8a 0x1724260850d0eba 0x1dc40168b5f0dee) (w 0x51405a81fb168e 0x128631a80fb0c7e 0xd74250842513d5 0x1286016876308f6)) (q (w 0x17bc246837d0a5d 0x329c250863f88d6 0x3ec30f85c90982 0x192a250c0b50ed6) (w 0x164c618821f1782 0x7ec27a84a107aa 0xc9c30b8b5f0dee 0x5143b8802d0c52)))) (q (q (q (w 0x3004449402d816a 0x2d5426f82230c7e 0x13040168767195e 0x1d8c07d861f0b92) (w 0x6fa016c0b50ed6 0x89c19382a30cf6 0x8ec39f80790a9a 0x25fa05ac23f0dee)) (q (w 0x2d605a81458246 0x1464357857506dd 0xc4d0866f0d32 0x2c6c6348ba900da) (w 0xe943ae850701ce 0xb405a876b0ed2 0x48c11d823f046e 0x1a4c06189b28007))) (q (q (w 0x38c63482ab17c6 0x48c1998335029e 0x2d43b585070006 0xb43b4876d0eba) (w 0x137c51840038c6a 0xbfc4938888816b 0x12644e684bd0282 0xedc3b140c381f6)) (q (w 0x30c07d8499083e 0x21ca001c0030eb6 0x33342d1861f112e 0x1dac2838125132a) (w 0xe94241876d0eba 0xc3b3802d0ed2 0xc03240c381f6 0xa7c01d8a2c837f)))))) (q (q (q (q (q (w 0xf4c18880e701c6 0x6fc26384d11306 0x1db43ae8977132a 0x49406186210ec6) (w 0xe001876701f6 0x117424c8bcf09f1 0xc3b880fb0ece 0x1cfc2aa8af28187)) (q (w 0x11842aa8adc837f 0x1adc26f80c283f7 0x1dc407d87670c3e 0xfc4b840c38006) (w 0x295c3988829129e 0x1d8c2788a1b1126 0x216c2d180c30eda 0x2ab43b5850701f6))) (q (q (w 0x1da400187710c52 0x30c38a811f005a 0x19246158c28805b 0x217c44484b7186a) (w 0x88c016836f85ea 0x1dc407d89ab10b6 0x2c0df402d8006 0x30a0dfc0030ee2)) (q (w 0x6fc3ad812b09da 0x329c229858d0ec6 0x1dc407d802d098e 0x2eca016c0c30006) (w 0x16d442d40c384c6 0xc3b8802d01f6 0xe01680fb09ca 0xb62da84e510b5)))) (q (q (q (w 0x5941b2802108fd 0x6fe1af847a82cb 0x2c72003c543000d 0x109c27443b78632) (w 0x14242a38bc2883f 0x140420b84fc8943 0x32c4b8847a8983 0x17262658bb089eb)) (q (w 0x130233dc61f09d5 0x2f8c5f244c189be 0x208e2a885e08d5f 0x22da42dc1e70a35) (w 0x78c19948938286 0x4de09b8ada916f 0x2224493c62f145d 0x2cfc11188729463))) (q (q (w 0x276a52bc6290ca6 0xff41bc49db884e 0x15cc043402f805e 0x19a461740878ed2) (w 0x314a1fec3630ae6 0x37a0f8c2b703e2 0x137c246894708ee 0x17dc3cc46698c3e)) (q (w 0x7441f47998bf6 0x31438f4adb8192 0x1bda579c76515bb 0x2bde062876118ce) (w 0x18ca436c47910d9 0x186c491447988f2 0x221e23a88868c67 0x248e035812f01d1))))) (q (q (q (q (w 0x2c263a58bf30fb9 0x165e30d81710b2d 0x6ba59fc9e11975 0x1d2a06bc0d701b2) (w 0x2ec63a48b5d8162 0x1c1247ec8fd0f15 0x1b7c64d4bb3824e 0x1f04478871a9783)) (q (w 0xd8c33548f18f62 0x129e23784a69787 0x3721e6c2ab0799 0x271433040dd8b32) (w 0x2df455345999322 0x6ba4c8c5871722 0x186c0b9829104ee 0x18dc3a04aa7851a))) (q (q (w 0x2c9c4144b7d8f12 0x86432e4b2792ae 0xa7210cc919155a 0x30ba48ac29b122a) (w 0x1a0432d86cf08e2 0x2f7602c80610cf2 0x2fce25e861714ad 0x48c5b0c9f116c1)) (q (w 0x30660358ba4980b 0xa6a27ac4f50901 0x82c5a74c298556 0x17c4614868f05c6) (w 0x172c2e285370a5e 0x30ae511857b0eda 0x319442bc22f10ad 0xaac157808a9863)))) (q (q (q (w 0x38461882e30392 0x18f461583b300ce 0xf3c51186250af6 0x1aa433080c70eda) (w 0x1d7432f86730d9e 0x902045c0cb017e 0x3844fc8b991862 0x280c2e9853700ce)) (q (w 0xf4c21485a50766 0x28b4660876d0116 0x1a7406580bf0cc2 0xda045c75d0d9e) (w 0x185c43e403789b6 0xabe2fd8c568393 0xbfa1e7c4bd0f45 0x11d41f142ff8932))) (q (q (w 0x19ce2a788a487c7 0x33b2232c4e508c9 0x13943af487d88a2 0xf362b083cc8ebf) (w 0x268a402c54f1009 0x19c54b48a5862e 0xc365f7830c9347 0x327a54bc73d18c9)) (q (w 0x334430435186a2 0xf5e4e383d690c3 0x24624a4c1971291 0x3343b949c788ba) (w 0x1bb42b88b149733 0x2fbe169835d0936 0x11ec23e873d0c59 0x30ae2b08c908c5b)))))))) (q (q (q (q (q (q (q (w 0x328a52cc37314b1 0x30c62f0853b042e 0x2d0a61ac62f18c1 0x49c1994c4d85ae) (w 0x2a3262bc31118a7 0x2462630c58b04ae 0x85c29d4c6594ca 0x85e30e86090cba)) (q (w 0x187432a88e10a75 0x319e00881ae91c3 0x32063ea80b10f8d 0x164648ca2d01c5) (w 0xb7c4124c9f81ce 0x15141bb8524904b 0xab61568c28994f 0x188428485451069))) (q (q (w 0x187c26f804e906b 0x5b46218c309853 0x1424310853902e6 0x186c2a18b9114fe) (w 0x310e22c874494ff 0x310a65dc0b10f91 0xf5405a4c43889a 0xf3a666c0b10fae)) (q (w 0x2c43eb8ccd09be 0x1d1426e84fe999b 0x4fc25e8c43199a 0x2d2621c0b10fae) (w 0x310c1ef84d9079e 0xf3e3e480b10fae 0xe8a621ccbb0fad 0x13e4570848d08a2)))) (q (q (q (w 0x1806305860107aa 0x2d265dc4df1885 0xf5465d84f908ae 0x13e265dcc43097a) (w 0x32ec3a284dd08ca 0x1d1662184bd139a 0x1ee261bc0cd186d 0x1d1462184991346)) (q (w 0x1cca1e7c3cf0e12 0x18e415681eb0af2 0x75c13347338c7a 0x84c29b426783a6) (w 0x2c43ef47458416 0x252c1414cbb8fa2 0x19724a5c26b0536 0xfe45154ccd8b7a))) (q (q (w 0x60440b43bf877e 0x337e57386c499bb 0x2d5a672c2cf1019 0x261c6144b578bfa) (w 0x11bc238899a99db 0x1b0a677c48108fa 0x2ca43fe4cf589a2 0x305a67bc1790302)) (q (w 0xe541e34c1782da 0x2546658246872b 0x68c14e81e1139e 0x1a7c64f817f034a) (w 0x101c36183d30cc2 0x27f44f789bf1152 0x143e981f70fbe 0x14340cb87d90f22))))) (q (q (q (q (w 0x32c05c806b06c6 0x1c7c0668765017e 0x30f42214095818e 0x27f44f789bf080e) (w 0x91e03583631152 0x143ec87911992 0x110e286856f0eca 0x240c1078bd1048d)) (q (w 0x110c16488770d1e 0x1f643c886cf0cc2 0x14342b78765000a 0x32c05f806b14aa) (w 0x170c01f8b088887 0x1f643c882471152 0x140358363032e 0x110c286856f0eca))) (q (q (w 0x110c1fe82468887 0x1d9400287d90f22 0x1c7a221c50d0ade 0x186454880c7158e) (w 0x143e984430fbe 0x254286856f0eca 0x1ac08d80e8812b 0xe1c51d88c08887)) (q (w 0x254548469f8a0e 0x7fc200859e812b 0x1ba459386fa83ff 0x224410c46e98d7e) (w 0x16bc61a865519b6 0x22241d189108433 0xc5e187608747 0x226c54846fb8ee6)))) (q (q (q (w 0x1d8437d857103b2 0x7663ad87730006 0x1dac28c862108d9 0x66e0bc81810336) (w 0x1aec15a81a919b1 0x2eb420786c312e2 0x15dc394819f0a1e 0x120c3ae876d0aea)) (q (w 0x66c02d836706a6 0x25d421b83af06fa 0x1d841b181d90ece 0x1dcc001855d01f6) (w 0x19ac0cb85c30a1a 0x1dcc001876106c6 0x1dcc00187611832 0x766643819b8ec6))) (q (q (w 0x168c0298b211011 0x19ac1ae8bd10782 0x12641cb823b0ae6 0x1d8407d84df10fa) (w 0x193a0ecc19b03b2 0x2f4431185a316da 0x1d8c0ec876711f2 0x8ec0cd876b0c3a)) (q (w 0x2f4420585d483b3 0x454350822b0d1a 0x55431380c705c6 0x246c47c8641117e) (w 0x1d743b689fd1446 0x7660cd81d90ae6 0x1d8a15ac2a51211 0x31c45e841d983b2)))))) (q (q (q (q (q (w 0xda43b143678ae6 0x23e431286270352 0x1a640aa897d0eba 0x66c0ec83670ae6) (w 0x15cc511898e8337 0x11b65f5865486cf 0x56c2828bd30345 0xf8c1d1415b98c6)) (q (w 0xe8e66b8459089a 0x2f02287c6cf0d25 0x160451145758d2a 0x19822bbc6df07a6) (w 0x17bc1f0466b80aa 0x3a4617806117ba 0x1b2e03186ca8d43 0x1b2c031837d02b5))) (q (q (w 0x137c567876680c7 0x1084073415b898e 0x1b2e4d086c30843 0x814104830f0c71) (w 0xc6c0a783330b02 0x1b745048a93108a 0x276c365414f8d7e 0x208a187c99507b6)) (q (w 0x82429b45818b16 0x8163a28333040a 0x5aa104c125061d 0x11bc2554537844e) (w 0x11f45c18c85059a 0x33043ae87151136 0x1cfc00587628957 0x17b45ce868a8d7f)))) (q (q (q (w 0x337414e8317081e 0x1d6c3b68bb5053e 0x1d8406a876b0302 0x3ec39f815b0b86) (w 0xe9c4f546cb8eb6 0x18e45ce85748dbb 0x14d42f885e9148a 0x239c44c847b0dba)) (q (w 0x1d8c4ff876d0302 0x188c44f8b908a6b 0x328c10e86590bf2 0x2e841ae85430a12) (w 0x1d8c44c847b0ed2 0x15d63b585af0b86 0xa6436ec3170cc9 0xd8c64d88010dae))) (q (q (w 0x293461846df86ca 0x16bc2a185091576 0xca451b88448df7 0x18c4008299062e) (w 0x1b7c37d876913fa 0x231c31c8b9d0ae2 0x17cc2f5846f08e2 0x14d43b585af0aea)) (q (w 0x1db430f815b0d96 0x27fc07d85c30eba 0x18e3ad873f0ec6 0xc3b08139061d) (w 0x1afc3ad80630ee6 0x1d8c3b3875d0eda 0xc4b7876080c7 0x128c011837082b7))))) (q (q (q (q (w 0x1a54358898f06a6 0x13b42788a25152e 0x25bc09c885912ee 0x1db40ad877313fe) (w 0x1d9c3b8819b0eba 0x1cfc03187630eb6 0x5fc02d898a82b7 0x16e3ae867d0cc2)) (q (w 0xaac34a81131395 0x18f431c81eb063e 0xc3b9875d0eda 0x1ac455f430f8ec2) (w 0x18b401187db06e2 0x1894313847d08f6 0x7c41843178bd6 0x60441a876a803f))) (q (q (w 0xc3c14f437182f2 0xc3b9876d062e 0x66c3b4876106e2 0xf5a187c73f0ee2) (w 0x18e432088bf01ee 0x3de66a82e90af2 0x288c31c85eb0c59 0x1a343598c48862f)) (q (w 0x745f486790d02 0xc5c2e581a50342 0x3dc18784e90856 0x1d84001877306e2) (w 0x66c3b4875d0eda 0x13a207bc73f0ee2 0x1cca187c4370996 0x1db465c811f15be)))) (q (q (q (w 0xc3c26884f10eba 0x339a08fc43709d2 0x47c3b9430f8af6 0x56c19380f703de) (w 0x1dc40cd80fb0ed2 0x1cfc3b3876300c6 0x3de2c485e080c7 0x47e26485ff0ec5)) (q (w 0x1db400182090ec1 0x56e3b387630eba 0x1dac2f9839702f9 0x39c01d8bb5053a) (w 0x17143b489670aa6 0x1e4212875d0ae6 0x29cc37b888d0ec2 0x38c05f80cb00c6))) (q (q (w 0x1db403284f10812 0x1d8c0ad877319aa 0x47e08f87650ece 0x275c1b38be31471) (w 0x18e432083170bd2 0x102407180cb023e 0x1db466a84f1111a 0x19403181970eba)) (q (w 0x1d9c3b1815b0ee6 0x47e0bc883480c7 0x18e3b3812500c5 0x27b20bec1250ecd) (w 0x132c10483d3099a 0x3354278840901c6 0x1d8c3b9806302fa 0x1d9c3ae876d02b6))))))) (q (q (q (q (q (q (w 0x152c48c406380ca 0x213c557406584be 0x137c07c876482b7 0x1d8a0bec063098e) (w 0x150c3b08769048e 0x1db40be82190a92 0x170c03184e70eba 0x3ea0bec73f0eb6)) (q (w 0x5f20cdc063195e 0x16bc0cd87730632 0x60446e417d8eb6 0x1d6c39f817d0ed6) (w 0x7be09786a082fb 0x1d8c38a889b1156 0xc1b7850d0ec2 0x139c3ae877303aa))) (q (q (w 0x5f40cb875b0b86 0x18c26f85b50b6e 0x22ac27a41d58c3e 0x28ec41483810ec6) (w 0x1db428682198a0e 0x91e3b58761196a 0xc5e57781231899 0x1d743b6895f0622)) (q (w 0x1d6c30f806309be 0x704022819486cf 0x95c2a881690372 0x12641df84f8808b) (w 0x91c1be845d0aaa 0xd9c02287691052 0x16dc2d1817d0546 0x1dac0ea806309be)))) (q (q (q (w 0x1dac49c876083ab 0x75407d42478eca 0x89c62986f683ab 0x5f4123883303f6) (w 0x1d6c0ea80630632 0x1da42348762848f 0x178c3b085510ae2 0x134c66d88330bca)) (q (w 0x187c32786310c5e 0x18c0ea824709be 0xed20eac76b02fa 0x178c21284631702) (w 0x1da445584690ae2 0x2d3a123c76100c6 0x336c18c85e5044e 0x7542a58c350b5e))) (q (q (w 0x5f6031875b02fa 0x32c4374869f1521 0x1db4455846913de 0x1d8451d85c30eba) (w 0x1d8c3b587690a0e 0x18c26f867b03be 0x268c37b41d582fa 0x7521b3c06308c6)) (q (w 0x137c33d825b181a 0x1da20eac17d00c6 0x1d8465a876d0432 0x24a41df42198ed6) (w 0x155463085a30ed2 0x2c43b284991066 0x5f412f80630ec6 0x154410c436f882e))))) (q (q (q (q (w 0x16d45e7877303aa 0x1dac1b784170b46 0x1d9426f867b0c6e 0x1d8c005873f0162) (w 0x91a0eac06302fa 0x19ec1b781d50b02 0x137c31b876b04be 0x2c39f80b10eca)) (q (w 0x105c031817d0ec6 0x2b4c56084fe8017 0x2c551876106ce 0x1d8c058876509be) (w 0x1d6a005c06302fa 0x2bdc0a1817d91fe 0x4645e580e30e2a 0x2d0a0eac76100c6))) (q (q (w 0x86618c812317e2 0x18f435282ad05c5 0x39405f80c700b6 0x76403581ed061e) (w 0x16e00587711832 0xc840ecc2190eb5 0x148c2fc81690ca6 0x1dc43ae876d0a3e)) (q (w 0x187c03184df0016 0x37c5c4421981f6 0xebc444800f06fa 0x8641ae83f306f2) (w 0x2a942d185cd0ae2 0x1424250854711c2 0x25943b1805b0e7e 0x2c3b8861f09be)))) (q (q (q (w 0x18c07d887d0ec2 0x58210cc4250a56 0xed42ea81e317ba 0x15cc6648bd70196) (w 0x8643b480871156 0x10943ae876300b6 0x137c4b287610a56 0x18c07d887d0c3e)) (q (w 0xe8a02dc00b0ee2 0x3ec30f806308be 0x11442228a30810f 0x21c37b89a30ec2) (w 0x3ec30f806309be 0x1d82043c00b00b6 0x18c04384991346 0x1134493408781f6))) (q (q (w 0x16c04386f719ae 0x187c03184df0016 0xf7c493405b81f6 0x3941d48480810f) (w 0x2c3b8889b0956 0x2fc0e6808a8433 0x1db402c8cef09ea 0x736005877117ce)) (q (w 0x1aa4349885705c5 0x1db41c383a70d9e 0x91e00587710eba 0x1dc440b81870115) (w 0x91c27a408b8016 0x734072808b070e 0x3d425d8889080a 0x18e4156857b0432)))))) (q (q (q (q (q (w 0x75466084ff0c7a 0x1db424c87630ec2 0x1dc44b2876b00b6 0x3ec26f861f010e) (w 0x1c52045c00b00c6 0x14044d6814302fa 0x18c07d84df0116 0x50c0ec417d80b6)) (q (w 0x1dc43ae876d0a02 0x18c07d84df0016 0x151c0ce41cd80b6 0x23842a086550a52) (w 0x142430f85bb073a 0x6745bf8cf0833b 0x1d8c0ea84ff19d2 0x137c4b281cd0932))) (q (q (w 0x1dc407d861f00c6 0x5f60be805b0016 0x13e427f849903a9 0x16c03180fb09be) (w 0x2c571877080b7 0x22a0e6c17d0dee 0x50444484c1033a 0x23e43b484bb096a)) (q (w 0x1d6c30f84df12ca 0x16c03180fb039a 0x38a005c00b0ee2 0x2c38a889b025a) (w 0x2e0be86f70ec6 0x210c2b883630f99 0x304c17a86490ed2 0x88c67984bd1802)))) (q (q (q (w 0x2d540cd87610622 0x18c00587730006 0x126466f400381f6 0x16e063872a8017) (w 0x18e3e988f70e3d 0x1a42045ca1707d9 0x28fc2e886b907d6 0x19541a285a3044e)) (q (w 0x26a207dc7910fb2 0x2b0c60d80fb0bee 0x11f42f985ef08de 0x1f5c38f80c70902) (w 0x16fc5a484bd05de 0xe942028b9b09c2 0x3345ef40fb8f86 0x1f9c41787030006))) (q (q (w 0x3ec36084db0966 0x1c0a07dc7c30fba 0x224c0bec0e30242 0xd1458882a50366) (w 0x2d6430b86490686 0x1c0a0cdc82f189e 0xb0c090834504ba 0x2ddc14180e30e96)) (q (w 0x9ac066819b0fae 0x37441783210006 0x1f0c07d84b908a2 0x7c42f140fb8fa6) (w 0x13842da844b0caa 0x24dc25984b90d82 0x66e3148a630b0e 0x1f5a0d9c31d04c9))))) (q (q (q (q (w 0x150c65141cd979a 0x75630e85af0a12 0x89c13188d91431 0x866461800283b3) (w 0x7363a581d50399 0xb0c1808add0f55 0xc4453e87d683ab 0x22c42083451322)) (q (w 0x22e0ea8617142e 0x22c5d388d10f85 0x3192045c26b0e96 0xa123c45d0a92) (w 0x2543e1426585d6 0x12cc25c86c0812b 0x19e439d866485d7 0x14540f0802502c2))) (q (q (w 0x9a177c5070a2e 0xbec001402789b6 0x1eaa0eac1d5061f 0x230c176800315e6) (w 0x138436043438586 0xf7400a436789b6 0x150c319436f87c6 0x9641a243718a12)) (q (w 0x18bc329438185ee 0x12640ad43a38c3a 0x1ea0adc621072e 0x2e4601809b0586) (w 0x8fc09a806701d2 0x1ee18f8af480cf 0x338a04dc6970481 0x2984377413584e6)))) (q (q (q (w 0x8fe25d84b51896 0x13f428184d90719 0x138c04342418c0a 0x8b462d87c8871b) (w 0x9f43a487c304d6 0xe9e05887ce845b 0x9021d4c3ff0ddd 0x12640a0823f847e)) (q (w 0xf76165887a87af 0x301a1f6c3a70fb9 0x2d04646441782b2 0xf5c13d872a8943) (w 0x1efc25087e907da 0xab41058c1487af 0x290a250c29d0536 0x1bb4320851307de))) (q (q (w 0x17ac069847b168a 0x128e135863d11da 0x290a255c0b10fb9 0x22fc24080250a26) (w 0x131c47b44c1907e 0xa741058c0e8993 0xe32266c26b1036 0x187c58f44d38c3e)) (q (w 0x14d63628a8e89b3 0x12d4395805b1541 0x9043e784770a6a 0x14d622889608483) (w 0x136400842418482 0x6bc06f8535092a 0x1efc1d387dd0482 0x1f3c02d8cec8483))))))))) (q (q (q (q (q (q (q (q (w 0x1efc12083ed047e 0x1f3c02d80e2847f 0x16e11f81190282 0x1efc02d849907d9) (w 0x1fa453d87dc80b7 0x1caa11fc7cf00b6 0xbec17c8807198a 0x4c450942418586)) (q (w 0x15464883d2874f 0x39c4ca8a1509a2 0x4a43d487ff09da 0xe9c3e741298f9e) (w 0x4a609487e887db 0x20dc1aa84a90751 0xea64158629088e 0x1b344038cd50881))) (q (q (w 0x1f3c12089f10752 0x8fc09281290f52 0xc30d805b0fd2 0x305a120c75707ae) (w 0x904150825d0aa6 0xc02d81290e1e 0x1d5a120c7bf07ae 0xc1208005069e)) (q (w 0x120c02d87e907ae 0xfb4395423f847e 0x8fc02d87e9027a 0x8fc094870e847f) (w 0x25ec146405b80b6 0x4a617d8837105e 0xbfa11fc3ff0b3d 0x9061ea83df098a)))) (q (q (q (w 0x1c7217dc25b1811 0x1f4a1d4c71f0162 0xfbc4fb43d7994a 0xb16162864c87db) (w 0x2eaa23cc479002d 0x296a24ac283017a 0x136c1d144c58bda 0x140e22c85028747)) (q (w 0x1de2262c4c50505 0x14d63c0877b0ade 0xa2bac8c50521 0x15d44f04581800a) (w 0x12b408345758172 0x12ec25a80108b3f 0x174645d85808b97 0x1e822fbc2e91089))) (q (q (w 0x283c1e345ff8ae6 0xa7a302c3c50a7e 0x4d651e829b026a 0xd2a312c5bb1565) (w 0x12e40088015002e 0x28f416e8b328697 0x18de4bc80028c5b 0x19364848bff120d)) (q (w 0x18b606080d30c59 0x21e234fc93b12a1 0x64448646a182a2 0x1d1c1b187488323) (w 0x1ac661d8a288d53 0xd62359c1ed0269 0x12943ac46bf8022 0x10c0268604894b))))) (q (q (q (q (w 0x16002874a8c0b 0x231418182f10321 0x129625287408323 0x1b2e3be82d90e3d) (w 0x1f4a36fc01518cd 0x31c49146e9800a 0x4bc0fb83a88ddf 0x2a1425a86de83ef)) (q (w 0x2543ea46f78976 0x1b7e00b86de812b 0x1e9a281c13f0a05 0xb0c49846fb8c56) (w 0xd8c66483fd17ae 0x16ec27288728e2b 0x1cfe1be893c8e77 0x1afe23c80150d7d))) (q (q (w 0xa6c09a857b16f1 0x1ab635684f48e8b 0x1d6e25b84bf0dbd 0x11e2144c2890dbd) (w 0x114436f427984f2 0x11e60bc8b3488a3 0x13fa3aec3191655 0x136c36f476188b2)) (q (w 0x140e28184fd16ca 0x193c1ea84191241 0x20a23b1c087145e 0x2cf41ca4765904e) (w 0xc4c36e43958dbe 0x1d9e09187408dbb 0x191a043c61f010d 0xa3b4c64913b2)))) (q (q (q (w 0x138c3c7476b85f2 0x1dc623286f68edb 0x17e44dc84df145d 0xbdc14747738bfa) (w 0x1a0453447a182e2 0x18c412746818cce 0x205420e88728f4f 0x260a3e6c61f09ca)) (q (w 0xe9c3a447db9772 0x20564f080e28fcf 0x168c4f482ef0b9d 0xc443a788730a0e) (w 0xd5427287510eae 0x1e3c39d802d1836 0x20bc5bd8571097e 0x187c3a9827d1392))) (q (q (w 0x2ee460d42ef9762 0x187c25f84b70f1e 0x208e17780031762 0xd123edc61f0fb5) (w 0x1734113843d1506 0xc8446f85a30b9e 0x1394271878f01ba 0xc5d8861f0fb6)) (q (w 0xc04324857105de 0x1db427542ef9046 0x1d5c016858f0b1a 0xc04411864905de) (w 0x1b0a177cbb10c3e 0x268426889ed0cd6 0x13b42788209132a 0x2e44d3443d824a)))))) (q (q (q (q (q (w 0x178c311889e8cd7 0x2c6c21e476d8c9e 0x10f609280e719aa 0x1d643a987430e92) (w 0x2c323edc71305de 0x1d22131c13d04c6 0x208e3a987430412 0x1ccc01d85ed0539)) (q (w 0x26844ca8a731752 0x49458d80e719a2 0x209e092888c8e67 0x13b427884090e65) (w 0x1d0c09288270e92 0x1d643ed83270ea6 0xbbe3f3871305de 0x1cce21b8cb91035))) (q (q (w 0x2ec23edc0b10e91 0xbbc3a687e789be 0xc7c0c2829e904f 0xa943a8827d022a) (w 0x7ac3a78909033a 0x18e447c86f5055a 0x1d1c4b289a30c7a 0x1d2c17684990c3e)) (q (w 0x1bdc05887590b7e 0x140427f8749097a 0x50407a83270ea6 0x1d343f382ef0e9a) (w 0xbe4152419d85de 0x1d3a17cc345068e 0xa2c61786150a12 0xad413485f30172)))) (q (q (q (w 0x247414d8081021e 0xc44190824f05da 0x194c32780ef0b7a 0x11d431784b1071a) (w 0x1bd422c844d0f1e 0x13cc24c87471346 0x1d2c30f88270282 0xa2e177874d0162)) (q (w 0x1d2c145877109f9 0x67441387490162 0xbbc3a681410b86 0x1d244f08aa0833b) (w 0x6760ce828b8e26 0xd1a15ac9a30e8d 0x143a1a3c381054a 0x1d42258c185030e))) (q (q (w 0x12c40bc874f1652 0x17cc138847d1132 0xd1c188829b053e 0x1d0c15a86f50286) (w 0x96c0ef87470ea6 0x2c43a584df0cf6 0x1d340ce87570e92 0x2ba43a542b585de)) (q (w 0x20521a3c7490162 0xad41a381410232 0xbbc3a6819d0eae 0x129c422419d8e92) (w 0xbbe2a48b02856b 0x17c42f78bfd11a1 0x28841224347819a 0x19944228697142a))))) (q (q (q (q (w 0x134426582050d2a 0x1d4450487530e86 0x15244e342058246 0x2cf44cb84f8848b) (w 0xe661f18399008e 0x21921f1c319062d 0x137c016878f08ae 0x13ce0ce87408963)) (q (w 0x143e2db8af90ca1 0x16fe1ef84e314d5 0x20ba13bc2770005 0x106e5a4841b18a2) (w 0xcd452d81e11075 0xa0f2c2cf03ca 0x59c00142cf8606 0xa3e147800282cf))) (q (q (w 0xa149c2930005 0xbdc00142918522 0xa5614a800285ef 0xa146c28d0005) (w 0x186400140d981b2 0x186630d80028607 0xa150c2a10005 0xbc4001427584ea)) (q (w 0x5b60b6800285e3 0xa0b8c1710005 0x9f4152417382e6 0xa8e13e82a2854b) (w 0xa183c3070005 0x9f445e461b90aa 0x1dc646280028d2f 0xa3f3c8cf0005)))) (q (q (q (w 0x24fc00142f385e6 0x20c65088002904f 0xa419c9e70005 0x1ce4001482f905e) (w 0x20ee43480028e73 0xa15fc2bf0005 0xc140014843924a 0x213e5408002860b)) (q (w 0xa42acb0f0005 0x2874001485796f6 0x21a64f9800290b3 0x1b4243dc91f0005) (w 0x6d400146d184fa 0x21f613e889a836b 0xdaa1c2c3850005 0xd3c001436b84fa))) (q (q (w 0x5360a68002869f 0xa1bfc37f0005 0x212400147198e32 0x22265c580029093) (w 0xc32449cc230005 0x2014001430d84fa 0xc2e13e830a900b 0xa44dcb050005)) (q (w 0x9f4615489f99a6 0x9f613e8b989157 0xa2cbc5970005 0x35c00146338c66) (w 0x22f6553800281af 0xa461ca7f0005 0xe0400148c596ae 0x15d62ba80028703))))))) (q (q (q (q (q (q (w 0xa467c9c90005 0x4a4001437186e2 0x15ae2b580028253 0xa326c64d0005) (w 0x1400141918322 0x1ba63748002800b 0xa0fbc1f70005 0x1e8400147158e2a)) (q (w 0x4f43cf877c8007 0x2ed42d1846c8f43 0x1f2426f846d8302 0x69e11e81a691b3) (w 0x191e5b286fb0c8d 0x1f0a37dc509194d 0x12f4470c3a915ca 0x23fe57283a891db))) (q (q (w 0x3c412f83210689 0x139c07d81d50116 0x22e476882f11da 0xc3c24e89410c8d) (w 0xd9c27e40f18606 0x3ee045849d11da 0x22c07d849d1281 0xc0447783a881f7)) (q (w 0x22c07880fb0586 0x23fa045c7c311da 0x22e3e1808b0282 0x5f2078c14111c1) (w 0xb0c561834504ba 0x3c41358813019a 0x3ee078834f0f86 0x2f1423881ed0ccd)))) (q (q (q (w 0x11f20bec0c7131a 0xa6c09a85f3019e 0xc9c0bd81cf0d4e 0x3ec3a587c30fb2) (w 0x33e14f81eb055a 0x32ec0678adf0c71 0x2b7c31e40cf8116 0x33e0458cbb019e)) (q (w 0x1f74367857b0d25 0x82c3eb86fd0b5e 0xa7423e817f0302 0x17b431185eb0c4e) (w 0x1e443ec863d0c82 0x1d2c3e1808b1976 0x73e067831101f6 0x20fc0ab835108f9))) (q (q (w 0x259a0eac2dd0c5a 0x246c0b580bf0816 0x79c45f85d50b9e 0x5f4349440b83d6) (w 0x7540f6840b022a 0x299436087dd07d2 0x82c3eb86250746 0x1f64193817f0302)) (q (w 0x1f0c0458cbb0f22 0x89c15580fb0e96 0xc440e782c3068a 0x274a045c0f1019e) (w 0x68402b81e70cb6 0x9cc0f6898d034a 0x22c14e85f304d6 0xb0c1558345044e))))) (q (q (q (q (w 0x3c43c88327039e 0xc4407d874b0f86 0x7643eb408b819e 0xc7c34940cf94ca) (w 0xa1a078c667063a 0x148a07dc0d317ee 0xecc2fd81790b82 0xd740a885710ba6)) (q (w 0x253421d8949034a 0x8f4034892f034e 0x5f60cb83a50b86 0x16242f383f30a45) (w 0x20dc18682f28343 0xf041bd851d06aa 0x19a40068047072a 0x11141ea89cd09be))) (q (q (w 0x1dcc60980b5083a 0x32bc111861f0932 0x9d430a404796aa 0x111422841a78c62) (w 0x21141b485fe839f 0x21a0eac5731446 0x140454a81cf173e 0x24d432c408789be)) (q (w 0x2aac2dd854d1012 0x1234307860b091e 0x199a0ecc3970c42 0x2fa2186c8011866) (w 0xe562b9857b101a 0x6c21d9c0b901c9 0x12d43d141b182ba 0xb6431e43f389b6)))) (q (q (q (w 0x10762dd86548817 0x37c66186c50925 0x1e221b7c49906de 0x106c3e4444580b6) (w 0x1f0a228c7c30837 0x236c1bf448f92d6 0x123c3e2814d0232 0xb340128be486ff)) (q (w 0x124e2b9891b0bfe 0x131c26f81490f89 0x193a26dc7cf0cf6 0x13f630f862f09c6) (w 0x181c309827706dd 0x232c1b08cc686df 0x1e143c0891718ee 0x266c63e43618ef2))) (q (q (w 0x11c4214843112e2 0x1a041c2451d88de 0x14741d7835d06ca 0x245228ec50d08e2) (w 0x9ac53486790d0a 0x11fc1ae8365070a 0x1e143ba87410a3a 0x14762868bd90a56)) (q (w 0xd8428e806b01c9 0x1e2a1b0c77917b2 0xb0c364899b0e6e 0xa9c50188bd0852) (w 0xd7444583850e82 0x1e241cf837d0f0a 0x31c05c83970ef2 0x13d228ec0bf019a)))))) (q (q (q (q (q (w 0x14741d784290862 0x1e241b087790f0a 0xebe3bd837d072e 0x81c15982331019) (w 0xa7c14e81a51316 0xd741c2874102fe 0x16453383b10f02 0xd8406680cb075e)) (q (w 0x1e241be87850ef6 0x135a103c3970ef2 0x1302159c6910da6 0x3c21b0c8bf133e) (w 0x17cc2388299148e 0xe162cf810e81e3 0x147a1d7c1110535 0xec61b985890a9e))) (q (q (w 0x1352218c2510681 0x34c58e88790dba 0x237c0f885de8983 0xb4c5f788c883e3) (w 0x135e0a8829289ab 0x83e10782131105 0x1c0a28ec1710a4d 0x269c56e87a1026e)) (q (w 0xd0c1a2459f84d6 0x167e1358ac30b3e 0xa843ef88590f85 0x22c3e9859f0e32) (w 0x167e3ee825f0f66 0x227c1a081670641 0x170612f82a10432 0x20fc0fa80bd07d9)))) (q (q (q (w 0x9ac28388d10a2e 0x25c096807c87db 0xf2c52584110132 0x19c435e8243147e) (w 0x199c33083090d3a 0x1cc38186f10152 0x6ec029807700f2 0xfb40a8815d02be)) (q (w 0x167c1d285550b82 0x20a40bc8185030e 0x65c3c88507129e 0x16dc2d1877d04be) (w 0x1f63ee85af0fae 0x5043e9843d0f85 0x32cc3ef88250e3e 0x1f645618343068a))) (q (q (w 0x25e13587dd0f22 0xa84132804503b9 0x16dc03e87d5012e 0x1f743be825f0b5e) (w 0x1f644b8654808b 0x25e1a781190642 0xbdc04cc8db0519 0x22c3e9809702ce)) (q (w 0x25e1a781190542 0x1794381842514a5 0x13ba054c55503f6 0x17940fdc425024a) (w 0x7ea121c655098e 0xeb407341fb898e 0x7ec2f1857112fa 0x195426384ef0fba))))) (q (q (q (q (w 0x9942a887d484cb 0x90c2a587d7024a 0x195426380a90f66 0x1f4c04b826b1586) (w 0x1df412f80450116 0x9ac00240458fba 0x161908ac30b16 0x46409882f90e3d)) (q (w 0x162f1800500fa 0x29c38f805318fd 0x1b84381814305f2 0x1d2c32a83670802) (w 0x1600287d30bc6 0x4d43ea8c790a2d 0x2b0c0ef858b0be2 0x1f6400283110642))) (q (q (w 0x162f185710e96 0x7ec3e9845706cd 0x734374407d8caa 0x1b8438184631036) (w 0x1d2c03e83110646 0x25e067874a80fb 0x1604b807d0009 0x168c2d78bb70fad)) (q (w 0x1df4022874b000a 0x180c14b40058fba 0x1f65288522808b 0xa5204bca8902c5) (w 0x10e464e40a982e2 0x28611380a0819f 0x1d020e6c1cf09f1 0x295a0fdc19d159e)))) (q (q (q (w 0x2ec430b861f09be 0x4fc46a80e68487 0x13fc08c840b0e26 0x12643a3855b18f6) (w 0x28bc30486230c02 0x137c30f82430eb2 0x12bc37a426587aa 0x1d1c1a1c7a3052f)) (q (w 0x10062528b3e869f 0x1d241328aa3069e 0x137c12187590e82 0x10043a442658a56) (w 0x1d1c1a1834f8eb2 0xd0e26f87411546 0x113427b80670de9 0xbfc3a3842508ca))) (q (q (w 0x13fc09f829680cf 0xbfc3a384df00ce 0x1d5c1c6878f069e 0x1d0429582650686) (w 0xf8a033c61f0486 0x1d043a182658ea6 0xbfe39b8844852f 0xa5e12182970eb1)) (q (w 0x7ec3a6819d00cd 0x49e093875c8687 0x137c24c84fb069d 0x1e8c2ad84d4869f) (w 0x1bd41a78bc70e26 0x137c1a18619024e 0x6743a0852b0e92 0x7ec3a682430eb2)))))))) (q (q (q (q (q (q (w 0x1d62093c74916ba 0xa5a132c74304ca 0x4e42794343833a 0x1d5c1a1874d14de) (w 0x1e943c7434f8e8e 0x1c2a185af186a 0x1d343a480b10e96 0x49c3a8834f03f6)) (q (w 0x1d04567874c83f7 0x73c34f8a26869f 0x15142848b9f0932 0x1e3a1c6c3970c42) (w 0xd3a200c1c9154a 0x7ec0ce8bb1071a 0x125a093c1270ea2 0x142426384750b62))) (q (q (w 0x7ee1cb85450c42 0x7ec2a285090801 0x15d423e41fb824e 0xa9c24b861308d6) (w 0x67434b86190b62 0xe5c11081fb0eb2 0x131c2a289fb106a 0x1d243108509024e)) (q (w 0x6744f5874083f7 0xd0c411874c8443 0x2c920fdc1fb0e8e 0x222438943438eaa) (w 0xe3645b8330869f 0xf141e48c7b0d89 0x183c2fe85250052 0xcca014c37708ea)))) (q (q (q (w 0x1d3409d85d312aa 0x31cc0e786f5090e 0x21ba09dc757084a 0x187c30580290a9e) (w 0xf1609384c703f6 0x14c03a8c3d0de9 0x153c09d83c50782 0x49c26383770052)) (q (w 0x182c0ce87410c3e 0x8d45d4402988ea 0xccc5a180e71636 0xe418c87671342) (w 0x1d4c23b802906b2 0x6743a087490e86 0xd3c3ac4029874a 0xc6418b8c0b15ca))) (q (q (w 0x1d243a18753054e 0x8143a6413b8e82 0xcd45278759052e 0xf9c16183070dea) (w 0x33402981731066 0x38c07387130172 0x1d04093876715ca 0xdf40fd8749033a)) (q (w 0x4ec36a8377091a 0x131c014804f033a 0x1d22014c61f024e 0x8843a6413b902a) (w 0x8860148499040b 0xba43ab881d0eb1 0x17bc01e42358866 0x28b41a6847b01ce))))) (q (q (q (q (w 0xf61e980e30196 0x1d4c2658221046a 0xe94093850d0e86 0x1d0424c874d0272) (w 0x1d440148749033a 0x13443a6422183f6 0x88409380290932 0x53e095814e8053)) (q (w 0x1d043a187530996 0x27aa110c759033a 0x25bc1104235885e 0x7ec3a88127046a) (w 0xa43a3819d0e82 0x20744b787568443 0x1d0401482210e8e 0x88609384d1033a))) (q (q (w 0x18f4169861900cd 0x90c3ac819d0e82 0x7ec3a882210e9a 0x7ec3a8852f0bd2) (w 0x8d6093840d0826 0x251439b835f0565 0x1d4c033861905a6 0x1d0424181270e86)) (q (w 0x1d341218759033a 0x7ec3a882350442 0x2d7401487470e92 0x12f413240298e92) (w 0xe467740298052 0x1d243a980b9109e 0xa6014828a8073 0x58c237835f1511)))) (q (q (q (w 0x22d423e8481004a 0xa42794067819a 0x9ac5a284c08053 0x53a093c2d3115a) (w 0x8220a7c4cb09a2 0xa43a687430ea6 0xd320fdc7490e8e 0x11ec23e83eb0196)) (q (w 0x25fc0498aea8443 0x2fc0658ba511ba 0xe943a1813901c6 0x24e4f5874903f6) (w 0x1d240fdc12b1031 0x90e4588294846b 0x1d32049c09309e5 0x29e2014c0930052))) (q (q (w 0x287c4eb8a250936 0x1bb2049c12b0ae6 0xb4c24d88c90a26 0x217c28782f48517) (w 0xa5e3c784530b1a 0x13c450d8a4b13c9 0x141c3a487430ea6 0xace014874f0ea2)) (q (w 0x187c0168629052d 0xacc50a814e852f 0x13b426380d50ea2 0x1d0409c85c3074a) (w 0x3563a98743033a 0x138c43180ef10a1 0x53e25b847501df 0x187c06a8759052e)))))) (q (q (q (q (q (w 0x16d43af40d5833a 0x12d43c782978d8a 0x117426f84f90976 0x35606a874d0932) (w 0x1b140ec8557077d 0xa425d84b50dee 0x13e426f849901aa 0x1d62159c4df0932)) (q (w 0x73c24380371416 0x1264159842508be 0x3543ab80290e9e 0x814159c19d0e82) (w 0x155c5154205884a 0xe441ea802903b2 0x28fc2e2869885d3 0x28b441986bd02a2))) (q (q (w 0x13c407188190172 0x1d242838c690e86 0x1d0409c80290e9e 0xc5e20283a50906) (w 0x265442282a90649 0x2b5437a808f045e 0xc441a18423071a 0xc5c3a8841d0b76)) (q (w 0x25dc10287430ea6 0x1d3409c80d50eae 0x10140ce87410566 0x2064183408f8722) (w 0x4e43a4808f062f 0x6743a082b30e9a 0xc5e09c8316811f 0x3cc0eb82670011)))) (q (q (q (w 0x3c006807507b2 0x4340fc81770a16 0x2c4407180b91066 0xc0c5af864b0dea) (w 0x18a4047875b062e 0xa411a87490272 0x1d04159874d040a 0x225c06a8757033a)) (q (w 0x1d3409c80930eb2 0x1d4c0ce87410566 0x1d24014874f0e86 0x1d32004c0d50eae) (w 0xc1c1818b9312de 0x2bec32440758e8e 0x23e25e8caf16aa 0x1d643148ab100e9))) (q (q (w 0x1d1c3a485710ae6 0x1d04014874f0012 0x1d1c3a48bc3033a 0x1d6014874f0012) (w 0x20ac42f84b70f1d 0x35616183b68127 0xb40ce87410126 0x1d02049c0750eae)) (q (w 0x3ba06ac19d01aa 0x35442f878f096e 0x1d5c01680930bfa 0x24e0ce861f00ea) (w 0x19e43468a9f083d 0x1ca416b802102c2 0xa2c46489fd0902 0x1d041a980930eb2))))) (q (q (q (q (w 0x1aa43a18753033a 0x243a380290e9e 0x7ac42d40938e92 0x3be0d6872881ab) (w 0x3ce2c187870db5 0x1d1c3a480ef1289 0xa43a780090d52 0x1ca40a8886881df)) (q (w 0x25f42be87590072 0x2435487470e92 0x24c3a680290e9e 0x27f43ac40398796) (w 0x1d3c3a485af195e 0xe43a8410d8052 0x1d43ab80ef021a 0x275201cc0930e9a))) (q (q (w 0x260423f82d308de 0x11bc46389d481df 0x7a4077827f08f6 0xf84010848081df) (w 0x3bc1a983d30d06 0x141c4be81f51962 0x1d1c3a487430ea6 0x1d4014874f0d52)) (q (w 0x299a03ac0390012 0xf84000801d071e 0xf4c34886830d72 0x62f78b4b08de) (w 0x3be1da840714cd 0x19e432d803b0539 0x4077801d02c2 0x11c45a5851503d2)))) (q (q (q (w 0x1d0c3a985f30bde 0x1aa43a384830e92 0x1d401c80290e9e 0x1aa43a4847b0012) (w 0x600480290e9e 0x1aa43a482d31191 0x400480290e9e 0x1d6425e88608073)) (q (w 0x1aa43a480010072 0x24c3a680290e9e 0x1d245ae84f30012 0x12944b2863c8003) (w 0x1d2c30f80010eb2 0x273425840098fb6 0x67424c84df0012 0x1afa004c7db0e96))) (q (q (w 0xd6c0d388a70972 0x6d42d7885114ae 0x187c35b8caf0606 0x1294464403989be) (w 0x1d041dd80390eb2 0x1d2c0008713033a 0xa43a786a90fb6 0x7ba004c0090e92)) (w 0x4cc09d4075818e 0x1d34049c0010e26 0x4c4f30012 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11275575336),(1,73752924474574033730773044),(2,117655261069376),(3,1085494519158989007),(4,16174612520),(5,557140121105158536195325821085),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,981897982155915292),(15,37936372719621),(19,139103322202196),(20,15369306152),(22,139104395911375),(23,13423386765),(24,68727664943181),(25,73753035317191153793925269),(26,112163609419941),(27,139103322202328),(28,76473450448213247832621108),(30,17614360279954523262344309339685666848),(34,130857119236286),(35,9335133491666540486857),(37,13825794191),(39,9076798002144061571207),(40,132506655170695),(45,131954348261448),(46,5704687624),(49,1008923974744916054),(50,1085494517749522601),(51,2150183031687485828678817352613928),(58,2048733841840902489899725192757277),(61,252559717614711136174987091972),(62,8560320682279046193212),(67,1013428677844213920),(69,123709421002838),(71,1139540463198068893),(72,16040190086),(73,92365486825512),(74,1026938368556605481),(75,17614299407963284412071133995791065092),(76,846777896021688352),(77,117268165906562138230816784),(78,12886081569),(80,7674498634683864121393),(84,73752924452052736723288116),(85,6936696433976968110220),(86,12885590076),(87,102266997989525),(88,712789),(90,9335133491666540486862),(91,122060220817563),(97,8892199942722308776081),(103,436900845800923153),(106,55529901105197),(107,86321663098932),(108,86321663090740),(109,121506840617095),(110,1139531665762689197),(118,9224371956933029240979),(119,3726625152293264719880),(120,262474421304676022566395363332),(121,20605305834438426059178568243730358278),(123,72846562326921515114274992),(124,6308945982),(125,46733271146501),(127,109960827142153),(129,62870636581021727692275848),(138,262462633392378466706752110620),(143,1040457422434017319),(147,309517050045350567037282721832),(148,626471413208862993689460506676),(154,477415648314859524),(155,6510157841),(162,532528),(164,794718),(165,262460819708447090340190633988),(166,9335065917327406268468),(167,9335160507216319479965),(173,71939646596775861007605961),(176,10773132750418941878276),(177,10773348923201055662084),(178,722987209224468274106188791845),(179,95119098552372),(181,40135395975204),(182,125905424130100),(184,125905692565556),(185,125905155432500),(186,262463238002875734110222065670),(190,9076829470707073490961),(193,14899724399),(196,459414994304696340),(200,69823804902882792161992756),(205,9335137994716412035158),(208,8892375604549393973412),(212,279808000370424893023302664236),(215,9798992004),(216,4612194981816908029997),(217,17614360195766439160938313898084442116),(218,1139532764401786932),(223,46734747738185),(226,307041168638452088749129302044),(227,1135039613288546406),(228,9335097462319832735945),(230,8302034753247485034697),(231,123709689569481),(234,20771479608898339994623588610886451244),(236,8523395679932774998217),(237,29140413980717),(238,12483674284),(242,562985691106353184),(246,5704589317),(248,76473634974207928319148221),(250,56631627382820),(251,5132014198391760067136552962523169),(253,53332018733109),(255,138554371768461),(259,8855477605105363583040),(260,477434892520071234),(262,4058562946884010631206),(263,7449518127),(264,76472860125360946706358420),(266,46732801286149),(267,9261337509272361509036),(268,106115557081140),(271,1080995317645164718),(272,262473514794787768329440968776),(274,9076870067984906371238),(278,1139528364743884853),(287,1135037413527888044),(288,9298172441277165543580),(289,73751411773994993778720820),(290,1085494518890438832),(291,1085494518890438849),(295,106115355779217),(305,72845455400660107969831048),(306,138549739921448),(310,32989308690452),(311,2150098844208105591415719610859524),(314,12550823988),(315,12013690932),(316,74357940935334443680751763),(317,434205),(318,1134975281522974741),(320,562979093835259945),(324,972895730838110406),(325,563005484463300661),(326,846777896022474804),(327,9002857885867223318580),(328,9002857885867223187508),(329,9002839868169239298100),(330,9002857882567748780084),(331,72845824385093276045770953),(336,106115288604724),(337,12886417461),(338,12416516149),(342,499771),(343,1139535515060002990),(344,37782916647936049514119196),(346,170158797638170357993796498511144381939738),(348,109960827142176),(351,9335160519309470924852),(354,46733606740021),(358,8389091357),(359,103915459944500),(370,1008892084881104917),(371,1139544860908855453),(372,4868328015543770906593601497923624),(373,9335065932723589333078),(374,106115557081245),(375,8892402627247341117606),(376,103916399468596),(377,139100905914420),(378,139100905914525),(379,106115557072948),(380,7121298993149386162333),(381,8892375591354986143917),(382,9003042556540749717573),(383,2535563667321644988466722431680556),(385,16980549684),(386,1139543209829457972),(387,139100905775156),(388,1842008532686258180),(389,7084410015748688412725),(390,67294317402788548294547841876412743684),(391,139101174472756),(400,12953575596),(411,869298094524932256),(413,56631157776425),(415,58337681405931764137042065),(419,55531981676597),(421,76472860120873842840051777),(424,32039670540110861615570948),(425,6107603012),(426,1139536614236217537),(427,109411205955716),(428,116008275722372),(429,15436906723),(432,37783064316475226951352340),(435,1013432526067826774),(437,1080925488924762133),(438,454917444138770437),(439,8302003219252859265076),(440,1085494519158644788),(442,68010047270111171421732997),(444,112163609419908),(445,125358017388676),(447,9335016377731504570420),(448,7121298991499581726772),(450,56826376431345253139759244),(452,6912925703),(453,12027664488512367419398),(458,2535581007852476854415173825634308),(460,4990037331166493738283726437261447),(464,8892371100950370828488),(465,127008694296766),(467,6510256157),(468,14362574876),(471,3355713563),(472,9003096601389707141321),(473,1220616),(475,6510092348),(477,382843356084346909),(486,32945590051500394952376348),(487,1139537164662710374),(489,15053020595190753755202),(491,15034138720),(493,53331481927712),(494,8389091381),(497,68726590816321),(498,15972687935),(502,3800484182332507717638),(504,9076811512392852299977),(505,1085491219952541841),(510,4612194980716322824212),(523,4612163455517655998505),(525,9335065917322909376596),(528,1787969188669947922),(536,8892199942722308997295),(542,4612190479866279927874),(544,101553901355192311743774736),(545,40134926114836),(546,131948912115776),(547,9335178527112857051329),(552,9335065928873888497748),(563,6509895697),(564,486445391383535689),(566,14899011625),(569,6308945939),(572,1085495069048881191),(578,76473450452714097404715028),(580,74357830281905344559308966),(583,14362091604),(585,2535581006945597995238568415789085),(586,247607957346947703477348139014),(592,37480611406061045452939292),(593,4612190468319729909813),(595,563001636575420442),(597,131955757547605),(598,121508518387858),(610,4612172442925298786324),(612,14966071325),(614,262474420603587150627922395140),(617,131956832166103),(618,8560320643241081315381),(619,9002839868168164769829),(620,120411020517526),(621,968380034300379220),(629,1108018014384038060),(633,11274813480),(634,3911092592480805748742),(637,68010268698602296885616785),(638,15973703895),(641,8302025743845314240657),(645,1080994217999302828),(647,9224480054870099493039),(654,73753182891143743201976372),(657,1062977070777794724),(660,15973728467),(662,1135026966690889852),(665,7181475908),(666,8412616123094441304105),(667,97311678341156),(671,1071984270166769830),(684,1049465172316979241),(687,2398355985748044619813),(692,56629748113444),(693,6936804489577269633076),(694,3726625148993387438100),(695,454910296507981865),(699,8275532637153536987395295413813292),(704,1026874047126208553),(705,13429788193594314162220),(706,13429788191944442740780),(715,8449626711987856973876),(716,14647012054642926526482),(717,1135039063399366828),(718,1135039063399170220),(720,1648379043718479918),(725,110620881945344067928195118),(726,9335097462319832735908),(732,40134322061329),(735,9076834032590415126728),(739,508942496047636512),(740,2150175607069564678944537427623940),(741,1013431426018943109),(744,68913383840948738905874473),(749,55528894308372),(762,1139536614571491485),(763,20771337592412197324946041076980236332),(767,68727060865092),(770,574474001738252496559116836999),(780,16443547700),(781,1139548159443443764),(786,127008694198462),(793,8892375604550803234868),(795,6936804489577269592116),(799,74357129233564145680179283),(804,139104060407996),(806,869295893890867252),(810,15973728446),(811,9298185943824139460677),(813,1751936540138848260),(814,16845750444),(815,1769950938648330244),(816,1787965337157812228),(817,46732801245204),(818,1751958533056086060),(819,1823994134176776196),(820,1013428677844189318),(821,1319061),(822,16616688747296235092697038377055305734),(825,1085493418036633776),(826,75566055071188231870718099),(827,46731995906053),(829,1085489570416959660),(830,3252517),(831,131948576514089),(834,3186983),(835,35737684910100),(836,252559716987521837668862312452),(837,33854018603818424954355750),(838,14352044320389790793794),(839,1783483730447679532),(841,1819512527466643500),(842,1842030525603495980),(844,59380540940324),(845,18610368442077862137924355328336510980),(848,11073454133),(849,1108018015457779889),(852,900812291229392936),(853,5839044670),(854,2150183031687485842192912420487172),(855,17614319710174790093428444218620420100),(856,70125999554385140944257157),(857,477428293906563113),(858,9335047910077265846336),(859,1139545961830031567),(861,3252551),(864,981902380337037398),(865,14610298737421724516418),(867,3318097),(868,1139514613868953628),(869,7896071240446439505981),(871,1824004582758588422),(872,1008859098793811989),(876,508950742452011053),(879,14631420108),(880,335889),(883,981897982156210240),(885,26391030702085),(887,382846104863318045),(891,123709890871453),(893,9003051565391755378821),(894,137454927274174),(902,5838544903),(906,55615199897253658359308340),(916,55531042054180),(919,60480052248614),(920,463924644199129120),(921,62128917127221),(922,8892402629995449065648),(923,8389353532),(924,869298640253255708),(925,1139545961158861007),(926,1024107),(927,1071983717659230279),(930,4612194983463558127620),(941,139103053660317),(944,8302034753246612160657),(945,5111786264497657016378855968669852),(946,4169459615997910360143),(948,76473782543647020615696556),(949,106115556941876),(950,74357830308921993313255549),(951,9335137995814312919093),(952,103915527053364),(953,609140554890331598291755262153),(955,1008926177124515936),(963,14647097636781151133702),(969,9335043375135449325609),(971,532533),(972,1103514415360712870),(973,454900949786730537),(975,532530),(977,8892344075504718160017),(979,138001662746769),(981,4026966036),(983,1085497268071956649),(990,4161232934),(998,1139529467410661583),(1005,11275001896),(1011,9002839868169843277876),(1016,62126769553425),(1020,98530627489892762130653190),(1024,262463237744544753136515039236),(1026,1139543212245458996),(1029,4362567709),(1031,68726725189700),(1032,105015239254048),(1033,5704745013),(1035,6912786470),(1036,5704687648),(1037,507957),(1038,139104396026076),(1039,5839167508),(1040,999917878962176150),(1042,68723033915421),(1043,1022420481855488052),(1044,60480052568134),(1045,139104597278908),(1046,277331515939669825596911108140),(1047,139102986444852),(1048,134698496589876),(1050,1040457422434017446),(1051,139104597409980),(1052,292768063861006357),(1053,1139548159778988084),(1054,7584178224),(1055,3557064724),(1056,1139543212245614780),(1057,1085473625417711668),(1058,262470492037476332793191841836),(1059,137455128600766),(1060,9002857885865813893172),(1061,454899300049502253),(1062,968384434159108228),(1064,1139545960554692794),(1065,14942340133497879494722),(1066,1139543212245098548),(1067,139102919041076),(1068,6788964824609578360884),(1070,1139543211641512124),(1071,1139543210634739869),(1074,9335065933273479381197),(1075,46733808001044),(1077,68727060865084),(1078,74357940935342691024519315),(1080,46733271146516),(1081,139104731644126),(1082,56631627472937),(1083,14905446628855839596585),(1084,4026966052),(1085,6789068420597026693172),(1086,85767611654165),(1087,508942496181780497),(1088,76473634987712128386293907),(1089,4161183782),(1090,454892702644117542),(1091,76473634987712128990503090),(1093,8412616123095850721344),(1094,62128917127200),(1095,1139535514053419196),(1096,1085498367650955437),(1097,8560320698774203703348),(1098,9298244508218461790415),(1100,55531042127945),(1101,8855504620655411175476),(1102,14026547232),(1104,76171219038349435975631020),(1105,8855464086055177527368),(1106,4362461216),(1107,74357940935341591244529842),(1108,40136872591401),(1109,864759856120029237),(1110,68723839246356),(1111,68727664648261),(1113,12684009508),(1114,5704687652),(1116,6912614447),(1117,68725181521973),(1118,8449455563653923258420),(1119,68726725189652),(1120,262470492295739762522475110406),(1121,72846562344937014544752692),(1122,950360687451996212),(1124,68725181546556),(1126,900805693085909013),(1127,139104060186676),(1128,46732801359908),(1129,292763115857453076),(1131,4899282976),(1132,1035951623782432809),(1134,532518),(1135,139104731644094),(1137,122406432757871135072337926),(1138,434214),(1139,679974),(1140,5839044646),(1141,29139809861637),(1143,46733271146525),(1144,9298059818841827352626),(1145,4362510374),(1146,9999917138),(1147,6510329885),(1148,68727664943205),(1149,563017031214342189),(1150,9298023790044271583285),(1152,1085498367650930864),(1153,40135395975206),(1154,6912925769),(1157,62125158727697),(1158,8523413684433733386406),(1159,4899209223),(1161,109960826789897),(1162,1324114368895713286),(1164,1085495069048963248),(1173,563017031214735420),(1174,9076870067985173766183),(1177,95668787273879),(1180,56630687899713),(1185,8892402626148500578480),(1186,46733808074805),(1187,1013428677844189334),(1188,73753330465034202215948305),(1189,869295893890113556),(1191,60480052568102),(1193,1013428677844287638),(1195,56631627399206),(1196,1085494517548261569),(1197,1080943081043664937),(1198,1103503968993730758),(1199,1108018014384013484),(1201,137455464071218),(1202,16510599291),(1203,17614299395583884019244364937715302404),(1204,851235858467405865),(1206,1466430),(1209,55531042054173),(1210,508960089106317320),(1211,62128917159968),(1214,59380540940356),(1218,1139543212245352635),(1219,14160666644),(1220,7121289990348714803263),(1222,5704925213),(1224,76473561187227784720392392),(1225,60480052568105),(1226,6510305312),(1228,696387),(1230,307042076661112988414421516332),(1232,5704515603),(1233,598033),(1234,507923),(1235,1318932),(1237,139103120842942),(1239,563012082607079492),(1240,679998),(1241,307041168527758110209454997532),(1242,292758717542432797),(1243,1139548161054449852),(1244,972895731106570441),(1245,626470203840285489743847989396),(1246,62128917176352),(1248,1126030763626258622),(1249,3355779079),(1250,2751725575),(1254,1139534415481471191),(1256,16912310332),(1259,68727060865060),(1261,53331616145440),(1262,7181475876),(1263,56825417187140972093513861),(1265,277330607695589446404865884176),(1268,62129319985199),(1271,55531444805705),(1272,1787975785739788320),(1274,132506655113406),(1276,8389009453),(1278,68726255427661),(1279,8389140539),(1280,1085494518957662409),(1281,43985364631593),(1282,563009333827764284),(1283,40134926139412),(1286,1026906483659022357),(1289,5704515613),(1292,56628070391816),(1295,563012082606972996),(1296,123314603042287727034253344),(1297,8389492827),(1302,1842018981268070406),(1305,8523395679932774531204),(1306,1126035162947633327),(1310,67),(1311,98531513046213137300832328),(1312,13466573575556983988228),(1314,56629211316271),(1315,6912622599),(1316,2150190453584585924434242635448324),(1323,1139545962031333596),(1324,9003096602489420095689),(1326,1076486768202145926),(1327,53332622778385),(1329,1139548160853319900),(1330,132506654875825),(1331,454910296508121096),(1332,10773348945741916471300),(1334,130298906689604),(1335,508960090515644448),(1336,1085495067438293168),(1337,7584096273),(1338,508963389319012425),(1339,139102985756733),(1342,56629010014249),(1347,307042983687519092713074475045),(1349,62127306473489),(1350,8892393620598513279152),(1351,1013428127752855750),(1352,55531042054164),(1356,10134634629),(1357,6510092308),(1358,132506050871471),(1360,237588),(1361,8892344075504718635209),(1362,1044962122311327951),(1364,55529364168745),(1365,1044962122311262409),(1366,137455128600798),(1367,8781695141208057897161),(1368,55531042054197),(1370,132506252337342),(1371,292763116192899092),(1372,46733606690845),(1373,132506655170758),(1374,122105677222655502720434205),(1375,14610330271413866733609),(1378,1139544861244358813),(1380,9335079443514820132892),(1381,8389042205),(1382,1040450275608510671),(1384,508942496182009897),(1386,53330676531248),(1387,6510092336),(1388,9335137996365948010660),(1389,3556843525),(1391,1007678),(1392,1130525566757953671),(1394,696349),(1395,68010268680581851062206621),(1398,4362584124),(1399,532540),(1400,62129655373872),(1406,1013428677843787923),(1407,1139534415481462938),(1408,1139544861982818492),(1411,9076798003793396162695),(1413,68723839246372),(1416,131957302001805),(1417,122602056712224),(1418,1062977070777794597),(1419,436884902144081949),(1420,1085495067505451184),(1421,262149),(1422,53330676531260),(1425,9076798003793396162710),(1428,132506655170726),(1430,6308945958),(1431,119860593524820),(1432,2064491),(1435,1044962114592628775),(1436,8302030241949530955840),(1437,15089819494550180372486),(1441,3911007016940120408096),(1442,68723033915437),(1443,131957436235919),(1444,139103724904655),(1446,4362313748),(1447,4362584112),(1448,1085494519158989001),(1449,12684107805),(1450,139103322169534),(1452,139103724642493),(1453,139104396042430),(1455,62128917061649),(1456,262468980437430407245248929824),(1457,137455128600671),(1459,42041906573286160531265475046471565472),(1460,53330676514864),(1461,9335137996365679403184),(1462,14966071361),(1463,1139543210634780829),(1464,135254829940859),(1465,137454457438398),(1466,134705678393551),(1467,6912647209),(1468,8389492787),(1470,8523395666731722080296),(1473,6644473876),(1474,1139532208941039644),(1475,508962289807368260),(1476,120410953269398),(1478,311315),(1479,563017029335531597),(1482,1013428127752831126),(1483,8892344075503711551645),(1487,1040455223679312073),(1489,563012082606972948),(1490,532488),(1493,2028404386586195586886435954900998),(1494,508967237542551600),(1495,9335137999664684048585),(1497,1008885487811174433),(1498,7382818854),(1499,7382818857),(1500,1564725),(1501,454892702778335252),(1502,10469416981),(1503,532500),(1507,68725181423645),(1508,68726724976693),(1510,6912720937),(1512,563012083211083824),(1514,16107003984),(1515,563012082606833700),(1516,4899110919),(1517,10773132750418941878293),(1518,10810246937490305335305),(1519,163857),(1520,20771337592412197214256570535516839982),(1521,55531914371117),(1523,4612194981816908292169),(1526,109406306467881),(1529,9335160512714548953245),(1530,1819512527936544812),(1532,126455716831366),(1533,8389492774),(1538,32039670463553516509429801),(1541,5704785973),(1544,262473513614020486333089488900),(1549,139104731390142),(1550,262473513724754995070386872324),(1551,574473094674898860917516206212),(1552,1139543212447031489),(1554,68727060529197),(1555,9335178535358992711837),(1556,1013428677844287623),(1558,1139548160047816861),(1562,132506655138011),(1563,382846104863416337),(1564,508967235126427693),(1567,8486204891529061244949),(1568,1035913683047981077),(1569,15436791910),(1570,76473450466229837445472288),(1571,144296839433610434885718817571138760228868),(1575,1139544861647274177),(1576,1139534415615606868),(1578,1139534415614607388),(1579,105007722922001),(1580,35738289086493),(1582,1139545961829769405),(1583,12886466733),(1588,56631425761287),(1589,14942254549157409792004),(1590,999917878962077875),(1591,74357129233564148096352388),(1592,4058770141607484596265),(1594,73753182900152593737654468),(1599,237576),(1600,15302574180),(1601,609138438975003871660595593416),(1602,68727060406301),(1603,563012082606973001),(1604,14362869824),(1605,131948576776265),(1606,794644),(1607,1139534415615606891),(1609,7181492262),(1610,58830650777673),(1611,6375858196),(1612,7181492294),(1613,13429734148748914237484),(1616,32038969451243321189277717),(1620,135254830112958),(1621,118780872928278789386240038),(1622,463926289976598566),(1623,139104194666711),(1624,463924642991120452),(1625,139104396026044),(1626,60480052338695),(1627,5704417299),(1629,16913186940),(1630,6510215247),(1631,6510157865),(1632,563012081533165641),(1634,68725181480989),(1636,4612194980716322824252),(1638,138004750196908),(1639,46734143561769),(1640,6510256181),(1642,563003285440143392),(1646,6912786473),(1648,7121298993149788815517),(1650,88557727289282728248647726),(1653,262470492295739762522475274272),(1655,3911092592480604028934),(1658,119687567288493311418531906),(1659,9298244506562213519399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080911 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c3a5841905d1 0xd2c27c410d8012 0x32bc01b810d039e 0x12643ab84df04ca) (w 0x1f6c3a580930e9a 0xdc0e640098012 0x1d201bc49909be 0x243a386a90776)) (q (w 0xa43a780010e26 0x627987430e92 0x12cc67784050dbd 0x12e442e40098972) (w 0x12e42dd86de8053 0x24e01b8caf008e 0x38c141811b0941 0x31ba086c26b107e))) (q (q (w 0x219400b80150022 0x117430f84df005a 0x27340498499139a 0x2c404540938932) (w 0xb0c5de87aa8277 0x20ac41782e7033b 0x6b65de8aa0834f 0x6b41bf846d0001)) (q (w 0x12f46288c5509c2 0x24c045813b0836 0x32462383ec835b 0xe2418e831f017a) (w 0x185c640881b021a 0x6b441781a704d6 0x4ec04587cb0836 0xc9c31a8a3d0126)))) (q (q (q (w 0x3c54c4093874a 0x6b6310873a834f 0x50418084e10421 0x18d408680b9177a) (w 0x13fa0e6c7cb064e 0x46408d844d170a 0x4344d180e30e16 0x73409d80cd09ba)) (q (w 0x736193863509ce 0x1eec19386350219 0x24c0e687b1019a 0x137c19089aa839b) (w 0x2dbc0ce864883af 0x2cba0cec4b90b1a 0x32543f74027804e 0x210408681ef8f76))) (q (q (w 0x33404983270c6a 0x432102c8130586 0xc9c31a8205191e 0x67401380cd039a) (w 0x3740eb419d839a 0x16543f7810c81bb 0x12cc31586490ed2 0x73419386350dbe)) (q (w 0x204c16180cd033a 0x67425c80dc833b 0xd8c3dd810c833b 0x75e1a380cd0a2a) (w 0x6740eb85610219 0x24c1938635019a 0x314406e8026821b 0x4ec013c1cd021a))))) (q (q (q (q (w 0x1ec4482845081bb 0x24c01380dd0f86 0x20ac08d8c54804f 0xc0c000806b01ce) (w 0xae206ec30f0f62 0x3740a681190286 0x39a06ec093004e 0x268c379410d9226)) (q (w 0x67646680c7029b 0x26c444c8a0d08f9 0x2334550871a839b 0x37425e8311039a) (w 0xc3434940938126 0x24c5aa41cd947a 0x2b9400c409386aa 0x12f425c84b30126))) (q (q (w 0x4ec013882f01ba 0x2b141d4401981ba 0x28f43e1836300ea 0x9e00c8c890606) (w 0x243c452817515dd 0x20ac62a812f169a 0x320401380b10f96 0x65c00c8a3d1912)) (q (w 0x202c1d440278606 0xc1c16180190ef6 0x1c7a03ac0270162 0x6403a877d1016) (w 0x9e01383070586 0x1d601d803f14cd 0x9c135879f1911 0x67c07740278032)))) (q (q (q (w 0x9c04a80008127 0x39405c81f6812b 0x2c4035822d01ce 0x9c0008c89012a) (w 0x9ac33640278032 0xc7440d4095947a 0x56e2a4815a81bb 0x2ada0bac2d310d5)) (q (w 0x2452062c26b018a 0x1a14472805d0076 0xa7202eca690cf2 0x137c5be419f82f2) (w 0xe5c54741d78efe 0x176135805c83ef 0x8161ea83df0985 0x84618182bf0251))) (q (q (w 0x20da0e0c1c10001 0xc0c187882f07fe 0x8d619b8000845b 0xb020b6c16d0001) (w 0x1834148426584ea 0x21ec3e742678bf2 0x133c3e242918f8e 0x6f60de80008567)) (q (w 0xe8453284150bc9 0xafe2a18abb0b5e 0x139455286091559 0x152c1fb87770583) (w 0x13f453287af00ca 0x24cc2a040658b5e 0x14a41918609092e 0x13941ce89f5155a)))))) (q (q (q (q (q (w 0x1c12173c61d0b5e 0x16442f1845b1346 0x46c17c872085d3 0x403580e70232) (w 0x1ddc4ac87b514ca 0x16bc27e806505ce 0xbe4174832085f3 0xb9c3bb89590f6a)) (q (w 0x29942d7806509fa 0x1772173c3d700cb 0x36414a42e987ea 0xdf40bc88e885f3) (w 0x11e2186c5390a76 0xc44355829f06fa 0x18742d7830d008a 0x19444088900808b))) (q (q (w 0xc5e36887c4861b 0x1b02192c25b0401 0x1e2a19ac4a907fe 0xe1219bc72d169a) (w 0x74c16780810156 0xd0e06b810e83a7 0x1c021a5c12b1765 0x2b121a6c7030162)) (q (w 0xf8a1a7c3070606 0x18a44db435f8f96 0x21142d18c3886ef 0x13b426384cb0cb2) (w 0xdfe278842b0866 0x138c1c2c4e50dbd 0xe362aa80008713 0x22aa1b3c4df06cd)))) (q (q (q (w 0x187c2df438f8ace 0xe30c80028723 0x762131c45b04c5 0x126404341d989ca) (w 0xe861918430810f 0x26421dac3231469 0x18a422343bb8c2e 0xf062b0882c877f)) (q (w 0x140a094c3030251 0xb4c26243c5827e 0xe562b083948793 0x52a1ccc4990731) (w 0x141c634414b82ae 0x94e129800082af 0x212ac2550001 0x59c000425784ae))) (q (q (w 0x926124800082cf 0x212ec25d0001 0x1544000425f84be 0xf562a380008797) (w 0x21ecc5530001 0x153400043df8a96 0xa86150800087c3 0x2130c2610001)) (q (w 0x92c000424d849a 0x6ae0d580008497 0x203cc0790001 0x1cc000406f80de) (w 0x62e0c5800080e7 0x20c6c18d0001 0x5a4000418f831e 0x5be0b7800082d3))))) (q (q (q (q (w 0x203bc0770001 0x6dc00041b98372 0x60dd8000836f 0x5da0c9c1970325) (w 0x65c1534177832e 0xa9e0cb855c8377 0x25220cbc1970549 0x78c5a142a58b86)) (q (w 0x2e52198c3330662 0x9c44f143e781be 0xfae4d188dd053a 0xfde30c816d0a49) (w 0xd5e1ac835707cd 0x2a421f3c21d0325 0xd8c39488c904fe 0x39400e828484ff))) (q (q (w 0xd2c074401d8192 0x2f6465b865a850b 0x15040c983de8697 0x2ab42d786090a72) (w 0x100665b86668327 0xc0461344078d9e 0xa841a0440b8c56 0x10bc21a806c8823)) (q (w 0x28b432f83d30cde 0x77201dc0cb0076 0x2622036c257049a 0x9a413a829b049e) (w 0x29c02080a28197 0x195466686528083 0x86c2fa89ba8147 0x237c60d83450eb6)))) (q (q (q (w 0xfd432440a78602 0xc0611380008437 0xe6e1cd818f0a7d 0x104e0e08bf90379) (w 0x20fa124c24903b9 0x52a011c0250046 0x52e41f87ab0596 0x1ef2136c2cb04d9)) (q (w 0x1056118887717ea 0x106e2bf815d0a2d 0x1fa43bf80650fc5 0x17740f8821a80cb) (w 0x16bc27187770b1a 0x6b4314861d155a 0x10760bc88e48437 0xefc1bb84e30eed))) (q (q (w 0x107e5ac81ad0c2e 0x215c2f982e508f9 0x26ac188881b0536 0x2eea211c3d709c6) (w 0x5e429e83e1062e 0x107c3f0861f11ca 0x8b413583d7072e 0x108c3bb83770bf6)) (q (w 0xc5e5ac83d7035a 0x29c3ad879304b9 0xc44390813d068a 0x268c40d827b0e0a) (w 0x1f845ac81ad0c3e 0xa3a053c3d7083e 0x168c5db82a112da 0xc44190887303f2))))))) (q (q (q (q (q (q (w 0xc3c3bb8c1b09ca 0x187c467822d0606 0x187c62e441f87ae 0x38c17287c4885f) (w 0x10c63b587210236 0xf2c524815d0fc1 0x206c4808b77063a 0x2a7431784e50eee)) (q (w 0x94419183b50b6e 0x32439082ed0406 0x9ac5658879017a 0x1e5416184310f56) (w 0xb9c3f187eb0fca 0x1a8400042518c3e 0x14c524838d05ba 0x39c18e87b5017a))) (q (q (w 0x1c1408c89a301c6 0x5e410580c3068a 0x239400e831104be 0x1f943ca881b16ee) (w 0x1f8c13588250e42 0x59c04c42ed85ce 0x104442183210232 0x197a04cc25f0542)) (q (w 0x1b8c08c8b1b138a 0xc4435185a1068a 0x168c207821304e6 0x33745db829d053e) (w 0x264109c1810b86 0xb9c3f1879505da 0x1fac12880998c3e 0xbcc1fa850e84a3)))) (q (q (q (w 0x18a42c683770c86 0x26141ad42ed8606 0x214444389ab056e 0x1ddc2718aad036a) (w 0xb4314830305da 0xed63f583d70c3e 0x2ab41888a7d0fc5 0x18a41eb84e31356)) (q (w 0x103e55c87c487eb 0x30b41618aa90fc1 0x1ddc207872110be 0x18a43bf83b507ea) (w 0xed63f583d7005a 0x53a10dc3df0435 0x11a43da414f8c3e 0x1e1c36d84530b06))) (q (q (w 0xb0c17a87ab0a1e 0xfa42c6885f0f8a 0x291c425814f0eee 0x170c3ca872104d6) (w 0x1dfc30f802d0c52 0xf5c1da821b0fc6 0x1dfc3f0840f0fd6 0x1c842db82f4829f)) (q (w 0x32cc55c83cb03e2 0x187c3bf814f0b0e 0x1fac1eb87c5076a 0x1b9c2db84fc829f) (w 0xb430f82ed05e6 0x23bc3bd421b885e 0x207435a87170586 0x32cc10d842f005a))))) (q (q (q (q (w 0xf5e24f839085eb 0x19221fac88b0901 0x13f4373858d03e2 0xb430f85af07be) (w 0x564068866283e3 0x10c65db87c8881f 0xee626c83b91711 0x1dea21ac00f01bd)) (q (w 0x32c4543443999a2 0x7d6283846903ea 0x103c32483df05d1 0xba62c687170616) (w 0x12fc42f896903e1 0x1dec62f826b05d2 0xbb42d78b5b0f02 0x2ee418241f18c3e))) (q (q (w 0xc82174c4e31356 0x162c60f430b82ce 0x138c5c4867b0086 0x4c006884d002a) (w 0x149a009c5d90bae 0xe6a223c5890e6a 0x14b21cdc38d0b5e 0x11462d7895909fa)) (q (w 0x1e6c06a89c301e5 0x195c0ac856d0a36 0xfa448085430fea 0x1394500852d0f82) (w 0x1eb437e89f50c12 0x16bc27e8a6504d6 0x1a438840f39976 0x178c0a8845b0346)))) (q (q (q (w 0x19cc2c484470f82 0x17e430484e50a5a 0x1a8c27e86510caa 0xc2c14640698c3e) (w 0x1222223c2a10822 0xa3a229c3df031a 0x160430981670542 0x306c1aa87cd0642)) (q (w 0x119618783030c3e 0xd5a236c1810e5d 0x12cc0088015002e 0x2dac01a40118972) (w 0x1824036851f15b2 0x161c4208a630576 0x177a00ac3cb0c2e 0x114c126850514da))) (q (q (w 0x1e0200bc3df0b66 0x333c03340358032 0xaee00c877a849b 0x1214161835d1289) (w 0x3341fa80cd1082 0xb6c4b9824c86af 0x93216dc0c710e2 0x2ac438b8b39080a)) (q (w 0x33443882df05ba 0x255a126c7850eea 0x32c427a8075070e 0x222c3c0850713fa) (w 0x39a03ac7790f0a 0x85a16fc06b0232 0x85e2d789191122 0xfd63e88ab10fe9)))))) (q (q (q (q (q (w 0x1fca238cbcd0ff9 0xa8400144798ade 0x11ee0a1864c8007 0x77410c82530681) (w 0x194c32a86310b7a 0x50c1c044858542 0x18941d186de8703 0x121e0a08b968747)) (q (w 0x2ad4329862f0dbd 0x1c92244c61f09be 0x2e5224dc7fd1596 0x50467044a58a52) (w 0x1ee44d187088953 0x240422586de895f 0x30d41ef825f1232 0x1345ca44b18b5e))) (q (q (w 0x14a430e81930a82 0x137c55686090b5e 0x115c2c885e28327 0x64c1ce84b38dbe) (w 0x12741ce81928973 0x1834147833d0a02 0x2dd42f18aad03f2 0xc8c2d7844b09c2)) (q (w 0x64e25982f704b6 0x6e2259c9a30e21 0x4c2448195067a 0x137c33d82fb03f2) (w 0x16dc5388a8d048e 0xe3422e825f0bca 0x194c19e87e68027 0x30a457085fd0c26)))) (q (q (q (w 0x126430f84df0732 0xf9414f42fb810e 0xcf621885a3165a 0x185c2ca81690a41) (w 0x7cc0fc81c082d3 0x1ee410487c883f3 0x8243bc43998f3a 0x1eea218c77b07cb)) (q (w 0x8243e044899916 0x78c36c44bf8f5a 0xc7418f81c48983 0x49e1458126838b) (w 0xa2e06980230901 0xd2e534834b0cf1 0x13162448a3d0411 0xcc651e83190661))) (q (q (w 0x2d0a265c4890272 0x28f456b8319046e 0x1e1421842378272 0x1232218ca3d0996) (w 0x19543058ae114ba 0xcc2265c61f0ca6 0x1dfc091877f0fca 0x7d2218c431099f)) (q (w 0xf2c62244d186a6 0x13461b184d089b3 0xe4426ec2ed0dbd 0x3202270c61f005a) (w 0x4e426c83db09a2 0x13843eb87b30f22 0x10c42e1863503f6 0x12fa268c0b1093e))))) (q (q (q (q (w 0x170c21e44d99006 0x13ce39e84ef947a 0x134621884d109b2 0x134409c87cb0661) (w 0xfa41eb86e689a3 0x222c3c0835303ea 0x170c31a802d05ea 0x1e0c64487750862)) (q (w 0x7d626887790ef6 0x1e2a1ebc4271979 0x1dec0fa843d887a 0x170c26887750f0a) (w 0x61c04a41f58862 0x135204ac8f30632 0x53c55887e10796 0x1f941f1414f8efe))) (q (q (w 0x1384268c7eb0f2a 0x2c43e9849f029e 0x7d43e287b50efe 0x30b41b3414f8862) (w 0x1a1a0fac62917e6 0x1ff41e78725187e 0x12f420c84fe86cf 0x10c626f80b5195e)) (q (w 0xb144098ce514d1 0x14340fa88030516 0x2ee45aa44f58162 0x187c27a83f509ef) (w 0x30721fac26b148a 0x1eac1628ab10516 0xfd443e8727107e 0xfd655c826b148a)))) (q (q (q (w 0xfd43fe83cf0e49 0xf121fac14f1572 0x3141d443c5897a 0x32ec61b834d078a) (w 0xf160a783f5093a 0x10a411785a90ba5 0x58c33c868d0cca 0xb141e4828703d2)) (q (w 0x1fec6648cc1019a 0x58e1698737147a 0x3041b58be70129 0x3ec0b182d3115a) (w 0x2561e2838f05a6 0x7d42b884690069 0x1c5a01ac61f011e 0x2d4202803505b6))) (q (q (w 0x1e0c3c28a3d0162 0x23ec53a8096806b 0xa0c14385ed0be2 0x330451e80fb0e6e) (w 0x25e5c18a74811f 0x2f9c04782dd00ce 0x1e2406680350f16 0x2543c28c890f06)) (q (w 0x10c201ac14f147a 0x1fc438d86ff027e 0xc443df877918b2 0x2c43d987c116aa) (w 0x53c01a87791176 0x5b40da8294806b 0x11a405c80c71592 0x191465a85710012)))))))) (q (q (q (q (q (q (q (w 0x32bc181882b0b46 0x19e26f84e70c52 0x2e92047c1230661 0x23c5ea8c990756) (w 0x3a402c8008812b 0xc0c620812f14ae 0x1ff43fb83cf0e4a 0x2626f861f012a)) (q (w 0x20ec1d480c71699 0x53c0048cbb0c52 0x23436f4009806a 0x23602080a50106) (w 0x23422c844d0dbd 0x25603784d3011b 0x252052c4210d1d 0x27a04ac0d7027e))) (q (q (w 0x3f45a3821f0832 0x77432e82651382 0x25412a824b0ee2 0x35c26f813f00de) (w 0xbfc21485d280df 0x1cdc31a89d10352 0x14ba04accc1147a 0x15945ea87f70756)) (q (w 0x28f41f18ba50ac6 0x2f6404b8cee81f7 0x2607d800881fb 0x32bc11182f300cd) (w 0x252033c78516aa 0x309404ac6650136 0x1e144d1831d063e 0x1e243c180670f16)))) (q (q (q (w 0x18ec2bd80948137 0xa7c56f8271030a 0x1e2c04d89a30536 0x1e0c3c4878500ce) (w 0x168c30689c0812b 0x78c03785cf052a 0x2b9408a83cd0e2e 0x1e144d1831f0df2)) (q (w 0x1e0430c816d09be 0x1e0c033878b17ce 0xaac18882c30f12 0x31c07e406f812a) (w 0x13041d6847e8137 0xa5408a80b90766 0xa7c13485f3030a 0x1bc161829b055a))) (q (q (w 0x1e040b686190136 0x254033878b17ce 0x1e1464487830f12 0x2601a814f0012) (w 0x1de401ac7bb011d 0xc4457640098012 0x2f4052406796aa 0x2efc18a831b03ca)) (q (w 0x1e343e587b10246 0x19e57680670fa2 0x46409f887f0e01 0x1c745aa84310622) (w 0x19c16982d10fa2 0x2405640678f9e 0x238c1178abc80df 0x269465a812f0b9e))))) (q (q (q (q (w 0xc442d18c550ae2 0x2d54657882b0c8a 0x1f2c3e888310c52 0xb0c07d87cf0f1a) (w 0x1ec40a7806700de 0x19e00487c90ef6 0x1dec3e489390f61 0x2600480670f86)) (q (w 0x19e52b86b70021 0xb42c780110c91 0x77415e8afe80df 0xa403785b70dbe) (w 0xa65aa8caf005a 0x52037c19b004d 0x5601c802d0022 0x5401cc803011d))) (q (q (w 0x2566058009029e 0x1b7c2c880850401 0x257c32981670c5e 0x21630f84df156a) (w 0x68436f844b1631 0x1a6a052c3cb02da 0x5140e5806100b2 0x28f41f18ba51346)) (q (w 0x1862da876c80b3 0x170c18889a500b1 0x257c12b808480b3 0x16630f84df00b2) (w 0x28f402c872707c5 0xb0c16b82d90592 0x302c0a7800915de 0x23a01ac035012a)))) (q (q (q (w 0x1f6404740598fee 0xd60588035010b 0x19a04ac01114ad 0x23a033c61f09be) (w 0xd601a80ad8f96 0xb400a801106ad 0x16e200ac77b1912 0x1c5c3d186f9013a)) (q (w 0x137c5e380cd049a 0xfcc052807481f7 0x1be457282610e2e 0x1e2c07d87791346) (w 0x32243c18779002a 0x53c00480350ef6 0xe1c0c388168013 0x6fc0c280f0802b))) (q (q (w 0x199c2bb82cb0d26 0x3040698b3b1756 0x9fc1eb8b4519de 0x9ac51e87e90ffe) (w 0x1d647b8724806b 0x1282069c4890411 0x1f9440988b515ca 0x1faa07dc26b098a)) (q (w 0xc9c07d80d3083e 0x11943ad40fb947a 0x18a438d88190c36 0x1ed43e083a7024a) (w 0x1b7a07dc48301f6 0x12fc241822d08ca 0x3ee1c880fa81fb 0x1f8c3fb82090f71)))))) (q (q (q (q (q (w 0x127c0048a3d01f6 0x54399803481f7 0xc7c64b82b4806b 0x9b41d782dd012e) (w 0x38c66088131036 0xd43f287e90da2 0x1ed201ac26b147a 0xa3a01ac03519a2)) (q (w 0x1c8409e876b0196 0x2b94382816d0c32 0x1fa45f389a30fc2 0xf204bc2a1098a) (w 0x33544ca80b910f6 0x111409289bd191a 0xa8404b87b50f76 0xd651e8327006a))) (q (q (w 0xd43f187f70731 0x136201ac00901f6 0x127c2798cd109c2 0x2ac43f04097806a) (w 0x94421784e11966 0xd424f80970f6a 0x1dac11a40358012 0xd2a04bc2a10282)) (q (w 0x2ac414580fb947a 0x11ec259414f84fa 0x53e00c814f0542 0xd1431882530491) (w 0x6865dc81638ca6 0x204c06682c3134e 0x18f41908b70837f 0x26a0e5c2c305ee)))) (q (q (q (w 0x6141e0409b8e7a 0xb344c6809b11ce 0x22fc1f78cc505c2 0x1c220c2c0c70902) (w 0x21640718185025a 0x25c23d814d018e 0x187c0a781bf0542 0x536004803509be)) (q (w 0x23c416181410341 0x53e00c826b1026 0x11ec4668bdf0dfd 0x5340a782a1012e) (w 0xd426f80090c3e 0x5362178028806b 0x25d20a7c5a31381 0x17220c2c02315b6))) (q (q (w 0x29bc4ed83db017a 0x6140928c8d002a 0x1f143c687cb0f9e 0x68601a87c90f62) (w 0x14c26582630709 0x1c040738311177a 0x4944d1829b191a 0x684135849f0722)) (q (w 0xd43e287b10012 0xa8409e864c8343 0x1c74098888c827b 0x1f3c09b8701027a) (w 0x1ec400481a10f8a 0x13242754131806a 0x111c09e82f70e3a 0x38c4d180b90e02))))) (q (q (q (q (w 0x4c412f88430232 0x243e281a10542 0x4c601a87b10c3e 0x23ec161892b0929) (w 0x54188896502c6 0x1c740a0826b1036 0x1e3430f87cf1596 0xc9c15d87d109be)) (q (w 0x1c745dc84a8802b 0x19ec0e881379596 0x1ec43e4801504be 0x4c415d87d109be) (w 0x5601a8009064e 0xa8423d89a30e01 0xd43d88131002a 0x2ac407d40158012))) (q (q (w 0x1f743d98185019a 0xd600a80b10fa6 0xd42e180b10009 0xd600a8009064e) (w 0x1ec41c182b30915 0x5401a87c90f86 0x2c448287b0806b 0x2401a8c430116)) (q (w 0x1e441044035802a 0x2c43e987b30fb2 0x24143e140fb802a 0x5407d87b10f92) (w 0x3fc09680e681f7 0x2c41d4847b069a 0xa8407d808b012e 0x260048015006a)))) (q (q (q (w 0x561358b4506c1 0x1dfa01ac1fb0871 0x261a01ac0350f2e 0xdc25e83f110fa) (w 0x4205ac61f016a 0x11ac1f840fb805a 0x38a07fcb3908fa 0x137c24c84fb013a)) (q (w 0x1e2c5e3871701fe 0x2d6066861f016a 0x3ec07f88fd10e1 0x1e5c06680b51546) (w 0xd426f861f0012 0x2d63cb877a806b 0x302c6444035806a 0xd605a803501ff))) (q (q (w 0x221a05ac2d91989 0xd6c36f84e3036a 0xc0c016880505da 0x28b45df41318c3e) (w 0x14c451f81870d7a 0x2c41e885630aca 0x241d2808f147a 0x58e3f2808e827b)) (q (w 0x1aba09ec13d00b1 0x141c4d7802513d2 0x6163ff808e804b 0x18d40d0cb31011d) (w 0x61c134829c836b 0x2e43618661052a 0x26544de89a11636 0xc0c4bb8a3d191a))))))) (q (q (q (q (q (q (w 0x1e143bf83a70d92 0x61e3bf812502da 0x28f464689951181 0x25dc0abc1570e62) (w 0x1e0428387850efe 0xda45c34187830e 0x1e2c092818683cb 0xf20c3c77f0f06)) (q (w 0x4944de8977132a 0xf63c18785074a 0x23e432086270049 0x61c01e89d70ae6) (w 0x1dfc3c18785147a 0x1e24098843c804b 0x4f43c2877f004a 0x9601a8009147a))) (q (q (w 0x15cc01ec0b9117d 0x23c644413d90f6 0x940c3c0b10fb2 0x7a60238008804b) (w 0x4fc1e384b50015 0x126422f807909f6 0x2bc42fb85d48017 0x184412141fb9446)) (q (w 0x1864291852106ba 0x7a40d042018ae2 0xc020d0c0250b86 0x10b45da85d302f2) (w 0x15e432042098b4a 0xa52111c7370d86 0x259c16183e906de 0x15433082090446)))) (q (q (q (w 0x2c6c07380b900a6 0x1be404e80e31342 0x1dd43c583a50016 0x5b41ec850d0f0a) (w 0x22bc0d4400b8c32 0x11bc31f82cd190a 0x31c4c684810bd6 0x19040f382b080ab)) (q (w 0x15cc283869913d2 0x15438b800b0f02 0x6843c587750f06 0x187c01a85c303d2) (w 0x24012849909be 0x2409881e88017 0xf8c4034035806a 0x1563c487a90ffe))) (q (q (w 0x12ec25a82970dbd 0x27626f8aa30932 0x4c639680c7066d 0x1cf41f18a130e2d) (w 0x46404e8a3d0262 0x2c01a8055010e 0x1902005c0250012 0x7e42ce40258d96)) (q (w 0xfdc2908373077a 0xd630c816d07b2 0x61a02ac0b10109 0xe9c396400b8016) (w 0xd7403e40858fd6 0x23c3bd407d9192 0x1b7a005c00b0f96 0x974000413189c6))))) (q (q (q (q (w 0xa7409081790e0a 0x9ac00483d901c6 0x1b4441f81510016 0x14c07241a199a2) (w 0x68666886d10342 0x185c26983770dbd 0xc9c250420986aa 0x16943b242238fca)) (q (w 0x88c165857303aa 0x20fc1a38be313d2 0x1f8c36887e10f56 0x16c07a8cd10fca) (w 0x32320eac26b074a 0x9ec390422f90fa 0x6840ea822f845e 0x68651e80090016))) (q (q (w 0x33440eac0b10fa5 0x90e1ec851e846b 0x4640a0887d01c5 0x684058808b010e) (w 0xcfa045c00b0012 0xc3c10441a184ba 0x21344dc82888493 0x224c01a861306e6)) (q (w 0x209c424828f07ee 0x5b41ec82a10ed6 0x1e40e0424b8c32 0xe9c379424d84ba) (w 0xb0c100425594e6 0xb943f58cc5117e 0x92c12682550e42 0x16c1ec816d0492)))) (q (q (q (w 0x22c1508009074a 0x41426142018016 0xc0c10884d316ce 0x18a4116882f061e) (w 0x4940ab41058c3e 0x200c3fa850703ca 0xc840d041578ffa 0xa3438381a182ce)) (q (w 0x29cc64680b910f6 0x55e150876b02ae 0x2141d3813d0e45 0x241d2805b02ae) (w 0x55e005808b0542 0xa843b5803d0519 0x1c846428492807b 0x27a428b8151007a))) (q (q (w 0x1fac3f085070ae6 0x4140ab87e50fc6 0x241d2805b0402 0xf6005808b0542) (w 0x72c3fe88290fe9 0x99c19c86550b46 0xdf406f824315fa 0x2a3c4a983ff07f2)) (q (w 0x182c57086df09f2 0x1dcc12081cf0c12 0x7a426980870ec6 0xf404b84df0932) (w 0x22c15080090c3e 0x29cc381403d8016 0xf6412680b1039f 0x75404582a102da)))))) (q (q (q (q (q (w 0xe94005805b007a 0x2c01e813b0012 0x2d9c06d80d683cb 0xc3c18181290e3e) (w 0xe9c314822d105e 0x4ec0ea82a102ae 0x22c01e81e50162 0x79c320403d8016)) (q (w 0x164c58a88788117 0x134c36f82c306e6 0x125206dc3550412 0x4a61358b45148e) (w 0x2f409482cb0999 0x1f445a28c8d0192 0x14343c687cb01b6 0x1f2413587c507b2))) (q (q (w 0x123c004800b007a 0x304206dc03d0f8a 0x1eac41f826d05ba 0x2d141658a4882af) (w 0x82c0ab80bd0252 0x9ac40d829d003a 0x14343e4878d0f96 0xc9c06d82bb0fa2)) (q (w 0x323206dc03d0016 0x57c135829b0366 0x27a452383ed02ba 0x141c3c687cb04d6) (w 0x16c3e280db0f8e 0x1f2400483a50016 0x325c2394129807a 0x2f44d280870f86)))) (q (q (q (w 0x27a438e8a490282 0x25f456580231792 0x1e343e5826b0362 0x1f442b987c90a0e) (w 0x1f1c19381290576 0x2c02d803d01b6 0x1f42011c009074a 0x1f1c08286990ae6)) (q (w 0xe9402d815102da 0xa8401e87c90012 0x323206dc00b0046 0x1dac14681298172) (w 0x92408241578542 0x253c2d38492820b 0x6dc1ec81790f8e 0x1c0412e8079049a))) (q (q (w 0x4143e88a73190a 0x1f2c06d81570e3a 0x1f2401187c50542 0xe94005805b007a) (w 0xacc0a440db8012 0x36c082c7c30f8a 0x62c10c40db807a 0x5b4209828d037a)) (q (w 0x1f1a0a4c2a107b2 0x14c0a4815790f6 0x4b407180e70172 0x11ec38e87d10e02) (w 0xc9c06d80970576 0xa8400483a500b6 0x8e01e800b0046 0x138c3178bb90ca5))))) (q (q (q (q (w 0x97c53886730dbe 0x65201ec61f071a 0xe840e081b900e6 0x1b7a06dc25f071a) (w 0x88a0a4cb6f05d2 0x9ac07a8cd10132 0x204c16180cd107e 0x2660058023045e)) (q (w 0x33404c881f0009 0x8c2e1800b064e 0x4ec00980868133 0x2c01180090132) (w 0x141c20d8a488027 0x1f1c105831d0fa2 0xf440d829d0292 0x38c00d8bbd017a))) (q (q (w 0x97c538812501ce 0x2c0118009071a 0x9ac3e4878d0f96 0x4c08280130f8a) (w 0x1f442db81368037 0x6c22e82bb0bca 0x97c004838d064e 0x4e009800b0046)) (q (w 0x97c208830b01b5 0x11840a3401b8542 0x16dc45085e51286 0x1dac18788430432) (w 0x97c150801b05ee 0x2c0118013071a 0xe7c04840098012 0x2e025853b0a7a)))) (q (q (q (w 0x23a009c26b0039 0x174286801b83de 0x4e004852b0026 0x4c011c4390efd) (w 0x7600e805c8027 0xf6135852b0a1a 0x1e042ff84f70f15 0x302c3c4803d1116)) (q (w 0x32ea01ec0130012 0x18741ea81f509aa 0x2ae41d480b10012 0x17601e80131912) (w 0x1f5401381751975 0x32243d987dd00ba 0x4e00980b1007a 0x22040d7816f0df5))) (q (q (w 0x5a436f81dd08ea 0x14241f081c90c2e 0x9e41a818d031e 0xf602980790509) (w 0x5e4441832901c5 0x20fc0a8803d037a 0xa8c06683e11026 0x8e00480130046)) (q (w 0x1ac423b860506b1 0x2e7c1cb81f7128e 0x8c07f803d8932 0x4e004801307c2) (w 0x23ca011c3bb1039 0xd8c464405d82f2 0x49c3da87e10123 0x2ca204cc2d3071e))))))))) (q (q (q (q (q (q (q (q (w 0x36e0048013083a 0xb40f884fd0dcd 0x9fc07fc5af0f16 0x1e5c3bc80db0f02) (w 0xbba06dc0090026 0x4c2d780db00ba 0x5407f405d8012 0xe945a8805d019a)) (q (w 0x2400985c301b6 0xcd41578c82802b 0x9842f285df089e 0xd8c00b80cf0e06) (w 0x21cc01184c70faa 0x32ec3e987b316b6 0xf7c2d7861d0162 0xf7c26a40178012))) (q (q (w 0x4c00480170132 0xb0c58e4017802a 0x1e6436f84b71056 0x2ae40bc83930752) (w 0x2ebc18888830ede 0x2c465d87d316b6 0x17600483df0b5e 0xe9402e82d30945)) (q (w 0x5400985c3002e 0x1b7a00ac0151912 0x182410b8aa508ae 0x5e61a84df155a) (w 0x54403e80910fa9 0x1bc65d82d31616 0x17600b80b10f66 0x9843288c570e05)))) (q (q (q (w 0x11741228217044e 0x2c42d7861d00ba 0x4c1ef8015002e 0x5400b8c890012) (w 0x4e004801307be 0x130a00ac36b1919 0x313c1bb84e30eb6 0x6b45ac8617077e)) (q (w 0x1fac643801c80bb 0x33443f487b5014e 0x4c004852b04d6 0x9ac0cf8834803b) (w 0x9ac13d822280fb 0x1f45d187e08123 0x1b44409883f0122 0x741d2805b19a2))) (q (q (w 0x7611a80130012 0x16bc27e82c10dbd 0x13a43118b6280fb 0x15c403e8cbb0c72) (w 0x177c4808c21084a 0x16bc1ef82e71232 0x4c004801d04be 0x2461f0803c803b)) (q (w 0x4ec30e84df037d 0x4e0048013003a 0x18742848aab004d 0x1094050401d87c2) (w 0x2c442e685cf0016 0x168c3ad8b010ae2 0xf8430e8aaf1556 0x7403c83070606))))) (q (q (q (q (w 0x15c41ae880e8017 0x5b430c85210a4a 0x13f436f40278a12 0xa4a04cc02d05da) (w 0x114c01981dd04ea 0x14241b8816d0c32 0xf5400d40a187be 0x33c0698778819f)) (q (w 0x23c3bf40cf947a 0xf540f780cf01b7 0x2c1c21a8b22819f 0x16b436f837909c6) (w 0x14240b68525154a 0xf9207fc3030c3a 0x49e51e801b0f0a 0x3fc09381ef01b5))) (q (q (w 0x24009849f019e 0xe601c878a819f 0x1fbc11b40cf819e 0x59c0c7800081b7) (w 0x3b428581f301be 0x1b7c58084e30772 0xf8422484550eb6 0x1e418383030c52)) (q (w 0xdec0a882f881db 0xf0c1ae888f0a32 0x2c308850501da 0xc0c1cb83e100f2) (w 0xc1c00480cf003a 0x1dc0d7400b8026 0x1e41e1407380e6 0x14cc385842506ba)))) (q (q (q (w 0x2d7c06d808f17aa 0x33c00e839707c2 0x1be203bc1850012 0xe9c38b800b14e6) (w 0x7403b87890f02 0xe42678009019e 0x761ea80268017 0x2f6c171867d0d49)) (q (w 0x190445f862717c6 0x287c2b988f90a22 0xe9c00e878113ae 0x4c00481b50f12) (w 0xf8c3bf401d8016 0x28f4005801d0fca 0x16bc04c80388017 0x2cc4277401d8c3a))) (q (q (w 0x7430e85af0132 0x76004800b0026 0x2c2d7809909a1 0x1dfc004861d0026) (w 0x6ba005c187003a 0x114c55581dd04f2 0x5b430c8a590df6 0xf7c30e850906e2)) (q (w 0x1dac042401d8736 0x186402e8033051a 0xa8428483d502da 0x9e009800b0012) (w 0x1fd439183030815 0xc0c205871a80ef 0x1dc31b865706c6 0x7bc1d380fd0e72)))))) (q (q (q (q (q (w 0x2c24f82a1004e 0x226c14640278026 0x1484292803307f6 0x14241ea816d0c32) (w 0x34c3db40778542 0x216409e87be80f3 0xa84013807700f2 0x24009800b147a)) (q (w 0x1741258084804f 0x1e6009800b0012 0x1dac067c1a10499 0x36e15080850e22) (w 0xc0c108866b16cd 0x36c314822d061e 0xa8430e807914e6 0x16c00483e10026))) (q (q (w 0x1e60058027074a 0xd455583fb0511 0x5b430c85210a4a 0xd61cb83e10a12) (w 0x39c110803b11cd 0x26844de84f101c6 0x4f43f78125132a 0x16c03c8635006a)) (q (w 0x28f41508027074a 0x9e00480130016 0x16bc1ef890100f9 0xc3c2b5403b84be) (w 0x1dc3f087150fd6 0x9c3f482a10f6a 0x24009800b0076 0x9c18b87ea80f3)))) (q (q (q (w 0x1e4004800b0076 0x1dac15080ce80fb 0xd409e87e0819f 0x1fa403c807d0c6a) (w 0x2c150803b004e 0x15aa013c0090026 0x1f541d388590e72 0xa8403b80b10f66)) (q (w 0x9c00480130016 0x1c7c06781ce806b 0x1ca03cc0b1074e 0x167400181f904ee) (w 0x1864290852507f6 0xf84150850902da 0xf8403c805a8007 0x4c0058035074a))) (q (q (w 0x9c0ea80270012 0x246408c889c804f 0x97c1ef82e71086 0x2400582a1004e) (w 0x137c04a400b8026 0xc0c5a48094804f 0xe401ac4df0c3a 0xe600480130016)) (q (w 0x19e45ee80ef0d19 0x67a010c02102c2 0xac14a800104d2 0x16740f981fd06f2) (w 0x1484292803307f6 0x14241ea816d0c32 0x24400d40018012 0x2f5c06a80208037))))) (q (q (q (q (w 0x330466489ef07fa 0x6c0eb87811116 0x2440f78a3d09ce 0x6c04787788037) (w 0xe4000809103de 0x4c0048091006a 0x2d4c38f40018016 0x2d24175834f1056)) (q (w 0x2c400980090606 0x1e441f1401b8016 0x322400d8cbb0fb2 0x1372000c0b10002) (w 0x6ac050401b8d6e 0x187459480a5003a 0x42c012401d986a 0x2c4644830d0232))) (q (q (w 0xadc22b85dd0ae2 0x8fc42381ff057a 0x224410b85dd00da 0x225436f84571202) (w 0x5c00d8cbb003a 0x42d783df186a 0x2c00980090c3a 0x111c33583488003)) (q (w 0x1214190825305ee 0x4150813b09be 0x2430e80130016 0x39c05e807a8003) (w 0x323440d829d1636 0x1e34004852b024a 0x2e00087c504d6 0x400587970575)))) (q (q (q (w 0x19542de84a88027 0x206c380831104ba 0x2c00080091346 0x2443d887970ef6) (w 0x1c74005800909be 0x400987d11596 0x39c089848a8017 0x82c344870d007e)) (q (w 0x62406480bd11ca 0x14ac00587c31036 0x2e000878d0012 0x1f143e787cb046d) (w 0x4a422340138002 0xc3c02e850b03e6 0x1dec3e2822d119e 0x4004800b0026))) (q (q (w 0xa8403b82908037 0x49407180b90fa2 0x1dec00487c50036 0x76000800b0026) (w 0x2e400e80030521 0x1f44150812501c6 0x2c009877b0036 0x123c00087c50012)) (q (w 0x2b2009c0010f8a 0xc0ab401b8002 0x4b407182b90172 0x1f4423d871d0e02) (w 0x1dec15d82a1012e 0x243e780130036 0xd7a001c00b0002 0x1f4401d877b0f1a))))))) (q (q (q (q (q (q (w 0x2c00185af0132 0x4e00080090c3a 0x10943e28b130089 0x210c48c84b10232) (w 0x6c3bd82a104be 0xc00987c307be 0x600080090016 0x1f8a001c0c1196d)) (q (w 0x260008cd116ee 0x2e09188d316c1 0x2009c08f0f15 0x22ec1b3401b96ee) (w 0x860a0894a803b 0x743c180190936 0x400d80cd032e 0x2bc42d540098012))) (q (q (w 0x763c3826e8037 0x19d45c4839f035d 0x9636f862f0dbe 0x1dfc05383170f69) (w 0x8ac18f820c8057 0xce135817b041e 0xc33083dd0d1d 0x8544e18033147a)) (q (w 0x1fac01cc26b0502 0x33443f2808f0056 0x1fa2015c0090002 0x173a00ac02b002a) (w 0xee11d8ad114ee 0x185c01d80190a69 0x9c2d18311006e 0x2d246578b550022)))) (q (q (q (w 0x400a80090c3a 0x2e11d800a808b 0x204c41f827b0941 0x9f4401800b04d6) (w 0x11600080450f5a 0x20f414e819911a1 0x4022803904d6 0x185c23c87be8073)) (q (w 0x2d240088027006e 0x843c440118c3a 0x2f1c39581971176 0xe4008880706d6) (w 0x260048001002a 0x4ec3be80cd0015 0x2c43c887d90056 0x2425580090002))) (q (q (w 0xd9440082988013 0x11f42408cb70be6 0x2b4441c82c705aa 0xc440a7400b8476) (w 0x460c0829f176e 0x173c0f5831b1365 0xc4415589c10b46 0x8ec09185c70666)) (q (w 0x18a400480010cfe 0x87c101837e802b 0x173c2b8864b040a 0xb1c18889c10b46) (w 0x28f42e383330586 0x187c00a80f50266 0x18a4000867f0476 0x3012010c0090606))))) (q (q (q (q (w 0x1e5400a812f136a 0x433f823b0042 0x5ac578843e802b 0x79c0f586cd1216) (w 0x1e5460289f10982 0x8609185c70476 0xe2409183e909da 0x433f8015098e)) (q (w 0x16145208352802b 0x173c21581eb133a 0x33aa013c5d3175a 0x9c2d2802b932a) (w 0x2da433b850d12ee 0x1ff43d685810272 0x8ec33f80150fd6 0x5600084830012))) (q (q (w 0x9e4bb89bd0055 0x4943c287750002 0x120c2c082490057 0xde00a80090002) (w 0x1f8c3bf84d3083d 0x11609280268073 0x2400a80370071 0x200c3d68026802b)) (q (w 0x400a87eb004f 0x2864070847c806f 0x1fac09280368073 0xc6c1bf4015802a) (w 0x28f419983110556 0x19fc11d861f0b8e 0xde09186290002 0xdc2c0805d0055)))) (q (q (q (w 0x5424180090002 0x1d6c17280e28057 0x16ec2e785710c96 0xb0c31486550b46) (w 0x8ec19983110b8e 0xe241f48020806f 0x48c01b40218fca 0xc0c00a80010042)) (q (w 0x1b7a01bc02b0012 0x1dfc11681ad0846 0x54004802b006e 0xae11d8144802b) (w 0x543f58125004d 0x143435640158002 0x38c33b89c5017e 0x10dc219873d0b02))) (q (q (w 0x120c27684f10812 0x540048001024a 0x142430c8c74804f 0xd4c17e8a22806f) (w 0x1af42d287f880bb 0xc2466e8bb701ce 0x1b633b89c51342 0x43f187950906)) (q (w 0x8cc01c4073804e 0x129c5c781a88073 0xc7408885ed176e 0x6045e6829d0226) (w 0x239c03980398072 0x5400087e30302 0x2fd2039c0270f2a 0x171c19982d7080e)))))) (q (q (q (q (q (w 0x1de33b89c50476 0x125c0bc81d31219 0x18443098275053a 0x1a3a03cc61f04d2) (w 0x1ee09a831d063e 0x70c119857b0035 0x19dc4f886e500f6 0x1f943ca80150037)) (q (w 0x9c00080730a56 0x1f6091877e80f7 0xe7c24f80df1041 0x32c0578079072e) (w 0x1dac309827504ee 0x142430c886c8123 0x20c08487e10dbe 0xdf405580b314ce))) (q (q (w 0x13c2468acd035e 0x2dc4ef404f8c3e 0x25630f84911466 0x74c02783211951) (w 0x1ac1d98095034e 0x430f849f0f6a 0x40a027c0090ed6 0x2f442e68227084a)) (q (w 0x20419040958ae6 0x2dc32988f5020e 0x187c24b860b08d6 0x892040c3970ed6) (w 0x20d43f080950b46 0x35c024804d0086 0xd12024c3970c3e 0x74c19086530f4e)))) (q (q (q (w 0x24402780810092 0x48439087050ed6 0x46430f80090236 0x9c039807b00fa) (w 0x17cc01c4049802a 0xe60c0806d053a 0x1363ca84830fc6 0x5ac0e683950115)) (q (w 0x68c6438164809f 0x2afc40083510cfa 0xc7418f804f0466 0x1ac07280bf0e8a) (w 0x354502404f83da 0x15cc18f835d03f6 0x1f842cd81170806 0x99441a80eb0202))) (q (q (w 0x12c19082a90c62 0x89c12c824f0112 0x35c0388041013e 0x1dac3f287950c6a) (w 0xac2020c4550106 0x12e2b989d702aa 0xc7c02580370fc1 0x43c1fc83ff0e8a)) (q (w 0x20c02787b50082 0x46438287210ed6 0x6c37081ed15ca 0x13429580210efe) (w 0x12426384e50712 0x5401387950fca 0x270200ac0010012 0x12b42dd8631057a))))) (q (q (q (q (w 0x137c1a181070b96 0x2a3a006c07f001a 0x3374008837d0c16 0xb3c054401189be) (w 0x14dc1a2401b8c32 0x6c14a832102a2 0x129200dc6190ed6 0x8626f85bb073a)) (q (w 0x74a013c3210145 0x76436f40378766 0x10624c8ae7173e 0x1cb43e080c70885) (w 0x1e2c01c87828093 0x2eda025ca3d0906 0x11c43fe83110306 0x9a43068962809b))) (q (q (w 0x554156811480db 0x5ac3f6817b1992 0x1c60358a191206 0x8cc1a283110269) (w 0x6c0f78071044e 0x1dac07a806b0766 0x1c401c87b880e3 0x12c0f6804d00da)) (q (w 0x187c24180090056 0x10c40008a3d09be 0x1ac50c404b802a 0x1c63fe87c1009b) (w 0x12e00a80870095 0x2b94393808f0e2d 0x2b9401c872480e7 0x120c03980190092)))) (q (q (q (w 0x1c9200cc001147a 0x1ee43fb87830016 0x28f45aa8311179a 0x1c94026871a8017) (w 0xe611d8071016a 0x1e2c3c1809b0ef1 0x2e00580390e2e 0x21c02580190029)) (q (w 0x35c45e4019802a 0x1bdc3b080248073 0xa32010c4df0042 0xac00040258766) (w 0x1e426b81a28057 0x64448680d702f2 0x186428482f1059e 0x23413a88a68093))) (q (q (w 0x89c0bc8043121a 0x5cc0b581a30042 0x9401c815102e2 0x186415286f90092) (w 0x1ac38a87810a12 0xac3c58779040e 0x426f861f0376 0x2400a8019006a)) (q (w 0x3c06c800c8057 0x2e41b28866801b 0x840e981350536 0xe0418881df001a) (w 0x2a2c0be8656801f 0xe400787108073 0x3e3b5861f1006 0x280c2e982a7166d)))))))) (q (q (q (q (q (q (w 0x8f421d817d1206 0x1c2c51e804e8073 0x3401b80208087 0x1ac00780390086) (w 0xe02006c76b0c3e 0x1bfc007c1350622 0x343dd86e103da 0x187c015802703be)) (q (w 0x6401a800109be 0x137c0208009002a 0x1e2a006c019002a 0x392010c72d0dde) (w 0x2bc41e9402b818e 0x7b40728395145a 0x941618ad10626 0x5fc0bd815100ba))) (q (q (w 0x142430c890302d6 0x1c9c38b87230476 0x8466087150056 0x3401a8a3d00d6) (w 0x6ec00480150032 0x2d43bc40218002 0xd401087c10e36 0x2400a8019001a)) (q (w 0xe0418886b28043 0xac0ef87270de6 0x9630f806b0072 0xd7428486190a39) (w 0x22fc24085711146 0x9c01287c1119a 0x426f861f0042 0x2400a8019006a)))) (q (q (q (w 0x3600a8087001a 0x2c08c813f0219 0x2e0008015001a 0x1f043dd80770ef1) (w 0x24005803505be 0x5451e800d0232 0x674074400b8002 0x2c0a081431226)) (q (w 0x3408c8001002a 0x1e0c03b87fc8017 0x3408c80470fee 0x400a800b0022) (w 0xdd40bb4019947a 0x2e402988c50fce 0x151436f80e301ce 0x2e7c0ec8c6d12ba))) (q (q (w 0x641cb803d03ee 0x137c00080090376 0x2c24c800d0232 0x151417d4019802a) (w 0xe5c01e80270cd2 0x8624c84df0c3e 0x8407180111881 0x46400580190282)) (q (w 0x240008015001a 0xf6c15688448017 0xedc4ed82290462 0x3656b812b132a) (w 0x2c3ff808f0f11 0x16c1d280d2802b 0x2c3d487e9002a 0x27143678a068033))))) (q (q (q (q (w 0x84195829e8043 0x960c08903082a 0x286445c81e107d5 0x1ac3ff81810ad2) (w 0x3c387402b80b6 0x16c3ff89a303da 0xac3fd802703be 0x2c00c84df002a)) (q (w 0x2600480010c3e 0x1f4c3ec87910089 0x2e00080b10012 0x2c09d808f0ef9) (w 0x12ac00480b10fb2 0xc2451040098012 0x39c0718057017a 0x1f14092899511d6))) (q (q (w 0x43e5878d0f9e 0x47c3e4400b8012 0xe2c1398cdd053a 0x1b0c3d886bb0cc2) (w 0x26544e289bd11ae 0x1f2c0928b1b12ee 0x2c2c084830f1a 0x243e780010f8a)) (q (w 0x315401d400b8906 0x2d5406285a30622 0x1f3c00582bb195e 0x3282007c0090002) (w 0x1ac40d80e5063a 0x9ac140878d0f96 0x151420b87c6802b 0x1ec400887c9007a)))) (q (q (q (w 0x2c3c687cb002a 0x2400787d10002 0xc4423687c8801f 0x32bc5aa80350b46) (w 0x2c00080090fa2 0x23e43e34015801e 0x2e408d871d0036 0x1ec403580e501ce)) (q (w 0x50c036808712ca 0x23c370877b0e02 0x2c26f861f0f96 0x43e78015001e) (w 0x24082800b8012 0xccc08e871c801f 0x8ec3cb8319069e 0x243e7800f0576))) (q (q (w 0x5600487d10002 0x11cc33386eb0295 0x1f241d183e910a6 0x374188869316ee) (w 0xa044e1881b0066 0x2c3e1801504d6 0x43e5878d0f9e 0x22ca00cc00f0012)) (q (w 0xc4447283450332 0x256c0a182271036 0x1f3c00c823b0ef6 0x6600780090002) (w 0x6e02f86eb01c9 0xae5c68c6b0349 0x11cc30e84c7004d 0x1dec0c088010f92)))))) (q (w 0x1e3400587c3011e 0xac00480010f96 0xc7434987010702 0x1dec00c831f0dc2) (w 0x6c3e5878d011e 0x2400587c3001e 0x13c3110002 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,40),(1,5704687635),(2,117655261069376),(3,1085494519158989007),(4,1966165),(5,1966295),(6,3911146632926884012073),(7,1966304),(8,1013428127148073001),(9,138551351017578),(10,1966204),(11,1085495069049102551),(12,1966133),(13,3221561349),(14,65965089436714193438302656806399295492),(15,37936372719621),(16,14942245545809667235872),(17,1139543212379906248),(18,32040334631912962227970089),(19,131945623584812),(20,1139543211977138364),(22,139104395911375),(23,13423386765),(24,68727664943181),(40,132506655170695),(42,14361993281),(44,15435874369),(48,74357830236856702626824317),(49,1008923974744916054),(50,8265109680521260826688),(51,1139544862318403799),(52,41875570517268007685025292943742017574),(55,9335137992516649533513),(56,9298194951023393898537),(58,1035913683048079454),(66,1135030261869674581),(67,123709488177312),(71,868417),(73,250089580524227990205176815653),(76,9335160519312491077684),(78,1085491219684466845),(86,688193),(88,712789),(90,68725181521949),(97,8892199942722308776081),(120,262474421304676022566395363332),(121,41875570499925965880005442489245147177),(123,72846562326921515114274992),(124,6308945982),(125,1139543211977187543),(130,15034138708),(152,122609976590540),(154,477415648314859524),(166,1139543211977138369),(173,72846562322415717403254985),(177,15033172033),(184,125905692565556),(201,328071750930453037380963034806304646733876),(203,12415574057),(205,9335137994716412035158),(221,12886417449),(226,37480611406062145702821916),(227,1135039613288546406),(229,9076797989497932324916),(237,29140413980717),(247,125357748215893),(265,74357830106241311336579113),(266,46732801286149),(269,9335137987017413492788),(290,1085494518890438832),(291,1085494518890438849),(296,9298244503819542601824),(327,9002857885867223318580),(349,139103321096256),(351,8892371100950370779329),(371,1085494518823264352),(374,1139545961829867572),(375,8892402627247341117606),(377,139100905914420),(378,1139543212245573696),(379,106115557072948),(385,16980549684),(386,1139543209829457972),(400,12953575596),(402,72846488364282292471103628),(413,56631157776425),(414,1035875748688502822),(438,454917444138770437),(467,6510256157),(472,9003096601389707141321),(474,8892339555405973422121),(480,33853944789819433645621292),(494,8389091381),(497,68726590816321),(499,105014568730665),(505,1085491219952541841),(512,14942245541958289244164),(519,454910295165706269),(522,14905446628855235551270),(523,4612163455517655998505),(544,101553901355192311743774736),(552,623994626103827589193820283004),(563,6509895697),(568,1135033558256566313),(579,8892344075503711821981),(599,126457260146790),(604,4888650043762520512663071759909037),(607,9298059801251923370069),(621,968380034300379220),(638,15973703895),(666,8412616123094441304105),(684,1049465172316979241),(687,2398355985748044619813),(699,8275532637153536987395295413813292),(704,1026874047126208553),(715,8449626711987856973876),(716,14647012054642926526482),(720,1648379043718479918),(725,110620881945344067928195118),(744,68913383840948738905874473),(749,55528894308372),(793,8892375604550803234868),(810,15973728446),(814,16845750444),(815,1769950938648330244),(818,1751958533056086060),(829,1085489570416959660),(837,33854018603818424954355750),(839,1783483730447679532),(841,1819512527466643500),(842,1842030525603495980),(853,5839044670),(857,477428293906563113),(867,3318097),(871,1824004582758588422),(879,14631420108),(885,26391030702085),(894,137454927274174),(916,55531042054180),(924,869298640253255708),(927,1071983717659230279),(949,106115556941876),(950,74357830308921993313255549),(971,532533),(977,8892344075504718160017),(1024,262463237744544753136515039236),(1037,507957),(1038,139104396026076),(1065,14942340133497879494722),(1066,1139543212245098548),(1082,56631627472937),(1090,454892702644117542),(1093,8412616123095850721344),(1108,40136872591401),(1114,5704687652),(1116,6912614447),(1121,72846562344937014544752692),(1124,68725181546556),(1132,1035951623782432809),(1138,434214),(1174,9076870067985173766183),(1196,1085494517548261569),(1197,1080943081043664937),(1199,1108018014384013484),(1225,60480052568105),(1226,6510305312),(1228,696387),(1233,598033),(1234,507923),(1235,1318932),(1237,139103120842942),(1249,3355779079),(1250,2751725575),(1262,7181475876),(1271,55531444805705),(1272,1787975785739788320),(1276,8389009453),(1278,68726255427661),(1279,8389140539),(1280,1085494518957662409),(1310,67),(1327,53332622778385),(1330,132506654875825),(1342,56629010014249),(1357,6510092308),(1358,132506050871471),(1360,237588),(1361,8892344075504718635209),(1364,55529364168745),(1366,137455128600798),(1370,132506252337342),(1375,14610330271413866733609),(1386,53330676531248),(1387,6510092336),(1391,1007678),(1413,68723839246372),(1419,436884902144081949),(1428,132506655170726),(1430,6308945958),(1432,2064491),(1447,4362584112),(1448,1085494519158989001),(1450,139103322169534),(1453,139104396042430),(1462,14966071361),(1463,1139543210634780829),(1465,137454457438398),(1467,6912647209),(1468,8389492787),(1479,563017029335531597),(1499,7382818857),(1510,6912720937),(1520,20771337592412197214256570535516839982),(1526,109406306467881),(1533,8389492774),(1562,132506655138011),(1568,1035913683047981077),(1569,15436791910),(1592,4058770141607484596265),(1599,237576),(1600,15302574180),(1609,7181492262),(1613,13429734148748914237484),(1621,118780872928278789386240038),(1622,463926289976598566),(1623,139104194666711),(1625,139104396026044),(1629,16913186940),(1631,6510157865),(1639,46734143561769),(1642,563003285440143392),(1658,119687567288493311418531906),(1659,9298244506562213519399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080911 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x122c3e481790e7d 0x1954263833b165a 0x9c2bd85cf0b46 0x2c3e180150622) (w 0x9e00480010f9e 0x15ec0c086e30b55 0x103401f865f0386 0x3e44d28135053e)) (q (w 0x1f2c00d80270d56 0x43e780150f1a 0x6e004800b0f86 0x2a8455f80bb0b31) (w 0x1dac38e831d0236 0x89c00c8311068a 0x1dec00d895b0286 0x1f2c3c687cf011e))) (q (q (w 0x3e00780090002 0x9c4349803110a5 0x3c07c829b15be 0x1f2c00d822b0466) (w 0x2c3e180150f1a 0x2600080090f9e 0x2e3f58b5b0fc5 0x13b466a899519e9)) (q (w 0x3e4cc812513e2 0x4c200ac0c11001 0x187c4d5802d05da 0x232464d86408033) (w 0x21d4656868a8037 0x1a3a013c1811326 0xc7c18e89c3003a 0x1fba00ec26b147a)))) (q (q (q (w 0xae004880305ea 0xac00082150039 0x242e180b1000a 0x1a4c0688400803b) (w 0x28f418f89c3038a 0x74155826b042a 0x2c400280010056 0x5200ec0090b86)) (q (w 0x176c44282ab13ba 0x28f400e8aa902b2 0x5600082150632 0x400a81531169) (w 0x30c2338710802b 0x1e2c1d380850e72 0x2c400280150032 0x418880090b86))) (q (q (w 0x200447240158632 0x7c37584808057 0x18d4598800e803f 0x5600a800f8002) (w 0x2c3e98b770031 0x400480b10fd6 0xb618c877e8017 0x18d405887d304a2)) (q (w 0xc4400480150016 0xbe0178324802b 0x43fe801100e1 0x2ddc0b8828e8063) (w 0xce3c187810376 0x15642cb8171005d 0xec43f6402f8b22 0xd040cb802f0022))))) (q (q (q (q (w 0xb0c019825b0bce 0x18242fc80010c7a 0x19542d786230c1a 0x18bc36f859108ae) (w 0x187c4af8ab50ca6 0x2c42e1800509be 0x269c1a240338012 0x121c12d82c31882)) (q (w 0x44c987830c7a 0x16bc2d1862312be 0x194c31786df0caa 0x170c00284df0c3e) (w 0xcc0048ab50162 0x19542d780310067 0xc640028b5509be 0x2400a80b10b86))) (q (q (w 0xc65a780158622 0x26ac5e681c70ca9 0x1e0c5b78074806b 0x3cc3c540378ffa) (w 0x453e803716b6 0x1b7c26380090b86 0x12fa01bc4e309ca 0x1e2c401847108a2)) (q (w 0xd427280370032 0xde00080090016 0x1b7c1d8802f0c65 0x17e4304862f0b02) (w 0x72c32a86530b6a 0x2400087830cf6 0x7c09a402f8c3e 0x400a801f9662)))) (q (q (q (w 0x5401880370c6a 0x2ca402883e68073 0xf656b81628077 0x42c082f508e1) (w 0xec2c0403f8012 0x24000881b007e 0x18d400f403f8162 0x401c8015007e)) (q (w 0x29f4182401f807a 0x1dfc03282510083 0x401c803d003e 0x7e00a80090b86) (w 0x7c0028ad50fa5 0x2c400a80090b86 0xb5c09583b4803f 0x41938333065e))) (q (q (w 0xe600f80150012 0x170c002803f006d 0x18e201bc0b10012 0xba01ec63d03d6) (w 0x242e1800516e6 0xdc56f803c805f 0xf601c801f002a 0x9441908a7d0031)) (q (w 0x1401e877f00ca 0x400f81df0072 0x2c400a80090b86 0x2a8c29a821a8033) (w 0x53407d8029103a 0xcc01a401f89be 0x2c42e1800509be 0x1aca014c0090002)))))) (q (q (q (q (q (w 0x1fdc3c1832103be 0x24b40d240358002 0x1de4445806b1152 0x16bc0ad803b0c3e) (w 0xa401a8aad0c12 0x137c00a8001179a 0x2c42e18031000a 0x12e201cc0090032)) (q (w 0xe41908a650646 0xa401a85af186a 0x640188005179a 0x242e180010162) (w 0x8c3e04015802a 0x2e3c1e0401996a2 0x109c2bb402396f2 0xcb466a84f10882))) (q (q (w 0x1a5436386d70036 0x26644ff86930cca 0x2642db82f28037 0x2a6a014c61f1966) (w 0x1052018ca3d0d9e 0x27140188cf71006 0x243cb80290272 0x1fda014c001002a)) (q (w 0x15842b187ef18e2 0xd63cb85808063 0xa605880010052 0x2c5c26383111539) (w 0x2154179871f00c6 0x465982c316ee 0x32aa01cc0090162 0x16841b686e301e2)))) (q (q (q (w 0x1f5443a89930a0e 0x1f6465d81810072 0x8c41da80290fae 0x242e183270452) (w 0x2c40008a3d002a 0x540ed801c8053 0x1a42d18bb6803b 0xbd43fe8cf70f16)) (q (w 0x170c05880050002 0xa401b83110012 0x103c0f181c48073 0x54135801d1552) (w 0xe401885810002 0xa40008015006e 0xc44020401d8162 0x1f8c1da800b0fd6))) (q (q (w 0x2e0008009003a 0x8541ee80030055 0x27e431a8b31147a 0x6c28685d08007) (w 0x2cc405882390452 0x8a00dc9f90c6a 0xa642f685f304e2 0x8c445c8181005a)) (q (w 0x94445c80270efe 0x3c3f287e30fa6 0x170c058800b0c6a 0x2e00080150012) (w 0x645ad88030019 0x2400580010076 0x40588035147a 0x18a45b68aac801b))))) (q (q (q (q (w 0x2c004800d1976 0x182450084be801b 0xc445ad86fd1006 0x170c0068037000a) (w 0x2c4004800b0b5e 0x3417383b4801b 0x3600580090002 0x13a436f842501ed)) (q (w 0x18e2007c4c709c6 0x3c2b8802f0c46 0x150c003803b1186 0x2c2d7852b044e) (w 0x34001801b000a 0x242e18001002a 0x400185810162 0xe00680b1002a))) (q (q (w 0x1ca44f7809317c1 0x3e4fe822906c6 0x2c2c169802d0abd 0x194006863504a2) (w 0x2c29580090b86 0xc00080b10fa6 0x18bc2718b728033 0xec46185890dbe)) (q (w 0x2fea003c5af000e 0x11840bc85e10ae2 0x3c3da854905de 0x1c1400c80070fc2) (w 0x1f943e980650472 0x2c400680030f2a 0x5411385c30002 0x2400585af0a56)))) (q (q (q (w 0x19c3cb83028007 0x82003c0030012 0x2f3420a87c10656 0x1ff440181810022) (w 0xc00a8a3d000e 0x7bc00940078002 0x5c1228caf0a86 0xc9c11380070b5e)) (q (w 0x1e0048003002a 0x1ecc12280271885 0x32ec0cd806f1902 0x170c11480070fb2) (w 0x240588015044e 0x84a003c0010006 0x28f4005cb7705ee 0x7c3c5867b0c3e))) (q (q (w 0x170c003800509be 0x400180b10012 0x16bc61a84b8801b 0x343fe400f83a2) (w 0x7c3c5867b001e 0x4003800509be 0x5411380090b86 0x1b7a003c0030162)) (q (w 0x1e8c1f984bb00c2 0x6046498024801b 0x4e0008059147a 0x28f400387bb07c5) (w 0x4439240138026 0x2405a8013013a 0x4e0008003000e 0xe7436f84570ed9))))))) (q (q (q (q (w 0x182432e821d0a82 0x30d4556800f0caa 0x2411380130b5e 0x137c30f8015000e) (w 0x84a009c0550006 0x187c25786f90ed6 0x2c42e18005147a 0x6600080090026)) (q (w 0x333c00c84630019 0x1c00a82271346 0x41d284df0c3e 0x242e18013000a) (w 0xca006c0030162 0x1c00ccbcd0622 0x6e00080030026 0x1ac00d8c4101c9))) (q (q (w 0x1ee2006c001001a 0xc00980070032 0x269a003c00d0002 0x27400880871882) (w 0x4c0028001000e 0xc05880090b86 0x137c007867a800f 0x8745f68540801b)) (q (w 0x1de4445800f0cba 0x19542a18609001a 0x16bc00b8245155a 0x187c0008015044e) (w 0x170c009800509be 0x1c00180b10012 0x136a002c0ad0007 0x1e342e1861f0016)))) (q (q (q (w 0xc002877b0012 0xc3e481050002 0x297c22d8700800f 0x25642c887b10bc6) (w 0x299426384e50dbe 0x1ec2005c5af09fa 0x2ab43048a01197e 0x42e184db0016)) (q (w 0x143bd80070f8a 0xc08280030012 0x400188d8800f 0x2c19e87c28017) (w 0x1c00087c90302 0x31fc38e400b8006 0xc82007c3450ed6 0x39c08c800f0326))) (q (q (w 0x1e343e5806b082e 0x30d42d782bb0fa2 0x299400682bf0f8e 0x2400582470f62) (w 0xc002877b000e 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h15 h27 h28 h44 h46 h52 h58 h60 h64 h81 h91 h106 h127 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4155,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1128,(R u101 Z1941 101),(R u121 Z2935 121)⟩,⟨Z287,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3495⟩,⟨Z704,Z1542,(R Z2486 u128 128),(R Z3907 u106 106)⟩,⟨(R u27 Z945 27),Z1771,Z2776,Z4071⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1168 85),(R u101 Z2000 101),(R u121 Z3039 121)⟩,⟨Z402,Z1431,Z2276,Z3598⟩,⟨(R u15 (R u12 Z782 12) 15),(R u127 Z1583 127),Z2589,Z3952⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1813,Z2804,Z4091⟩⟩,⟨⟨(R u65 Z115 65),Z1203,Z2034,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z469,Z1496,(R Z2376 u106 106),Z3663⟩,⟨Z819,(R Z1654 u128 128),Z2646,Z4019⟩,⟨Z1041,Z1866,Z2855,Z4112⟩⟩,⟨⟨(R u12 Z156 12),Z1227,Z2056,Z3321⟩,⟨(R u12 Z576 12),Z1520,(R u127 Z2416 127),Z3818⟩,⟨Z904,Z1724,(R u37 (R u21 Z2710 21) 37),Z4038⟩,⟨(R u21 Z1077 21),(R u101 Z1896 101),Z2908,Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1133 21),(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨Z300,Z1317,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3505⟩,⟨Z720,Z1546,(R u121 Z2516 121),Z3911⟩,⟨Z959,Z1785,Z2791,Z4075⟩⟩,⟨⟨(R u65 Z64 65),Z1187,Z2017,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z406,Z1447,(R u101 Z2304 101),Z3603⟩,⟨(R u15 Z786 15),Z1609,Z2593,Z3956⟩,⟨Z1016,Z1822,Z2816,Z4095⟩⟩,⟨⟨(R u65 Z125 65),Z1213,Z2044,(R Z3208 u128 128)⟩,⟨(R u12 Z473 12),Z1504,Z2383,Z3689⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1658 u128 128),Z2679,(R Z4023 u106 106)⟩,⟨(R u21 Z1050 21),Z1870,Z2869,(R Z4117 u106 106)⟩⟩,⟨⟨Z160,Z1235,Z2060,Z3327⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1525,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3824⟩,⟨Z922,Z1729,(R u101 (R u85 Z2736 85) 101),Z4042⟩,⟨(R u21 Z1083 21),Z1905,(R u57 Z2923 57),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1143 21),(R u37 Z1971 37),(R u121 Z2943 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1337,Z2219,Z3522⟩,⟨(R u15 Z727 15),Z1553,Z2551,Z3916⟩,⟨Z981,Z1796,Z2795,Z4083⟩⟩,⟨⟨(R u65 Z69 65),Z1193,Z2023,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u65 Z441 65),(R u21 Z1456 21),Z2325,Z3635⟩,⟨(R u12 Z790 12),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3993⟩,⟨Z1028,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2838,(R Z4103 u106 106)⟩⟩,⟨⟨(R u65 Z130 65),Z1217,Z2048,(R (R u127 Z3259 127) u128 128)⟩,⟨Z478,Z1512,(R u15 Z2391 15),Z3696⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),Z2686,Z4027⟩,⟨(R u85 Z1060 85),(R u37 Z1880 37),(R (R Z2882 u52 52) u184 184),(R Z4122 u106 106)⟩⟩,⟨⟨Z174,(R u57 (R u27 Z1248 27) 57),(R u57 Z2074 57),Z3375⟩,⟨(R (R Z665 u69 69) u79 79),Z1532,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3868⟩,⟨Z927,Z1735,Z2753,Z4046⟩,⟨(R u85 Z1104 85),(R u37 Z1912 37),(R u57 Z2927 57),Z4143⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1157 85),(R u101 Z1987 101),(R u121 Z2979 121)⟩,⟨(R Z378 u136 136),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2254,Z3546⟩,⟨Z777,(R u27 (R u15 Z1559 15) 27),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3948⟩,⟨Z990,Z1800,Z2799,Z4087⟩⟩,⟨⟨Z88,Z1199,Z2029,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z459,(R u85 Z1481 85),Z2369,Z3644⟩,⟨(R u12 Z796 12),Z1635,Z2641,Z4003⟩,⟨Z1037,Z1849,Z2842,Z4107⟩⟩,⟨⟨(R u12 Z150 12),Z1222,Z2052,(R u127 Z3263 127)⟩,⟨Z502,Z1516,Z2409,Z3811⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),(R Z2697 u124 124),Z4032⟩,⟨(R u85 Z1068 85),(R u101 Z1891 101),Z2888,Z4127⟩⟩,⟨⟨Z186,(R u121 Z1280 121),(R u121 Z2109 121),Z3488⟩,⟨Z698,Z1538,(R Z2482 u128 128),Z3903⟩,⟨Z936,(R Z1760 u106 106),Z2767,Z4067⟩,⟨(R u85 Z1109 85),(R u101 Z1936 101),(R u121 Z2931 121),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4158,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,Z1957,(R u121 Z2936 121)⟩,⟨Z288,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2170,Z3496⟩,⟨Z708,Z1543,(R Z2487 u128 128),Z3908⟩,⟨Z946,Z1773,Z2777,Z4072⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1170 85),Z2009,Z3105⟩,⟨Z403,(R (R (R Z1443 u76 76) u91 91) u124 124),(R u37 Z2287 37),Z3599⟩,⟨(R u15 (R u12 Z783 12) 15),(R u127 Z1588 127),Z2590,Z3953⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1814,Z2806,Z4092⟩⟩,⟨⟨(R u65 Z116 65),Z1204,Z2035,(R Z3205 u128 128)⟩,⟨(R u12 Z470 12),Z1500,(R Z2377 u106 106),Z3665⟩,⟨Z823,(R Z1655 u128 128),Z2674,Z4020⟩,⟨(R u21 Z1044 21),Z1867,Z2859,(R Z4114 u106 106)⟩⟩,⟨⟨Z157,Z1228,Z2057,Z3322⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140),Z1521,(R u127 Z2420 127),Z3820⟩,⟨Z906,Z1726,(R u37 (R u21 Z2716 21) 37),(R Z4039 u106 106)⟩,⟨(R u21 Z1078 21),(R u101 Z1898 101),(R Z2909 u128 128),Z4134⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1140 21),(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨(R Z323 u5 5),Z1330,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3517⟩,⟨Z721,Z1547,(R Z2537 u81 81),Z3912⟩,⟨Z968,Z1787,Z2792,Z4077⟩⟩,⟨⟨(R u65 Z65 65),Z1189,Z2019,(R u121 Z3137 121)⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),(R u101 Z2310 101),Z3613⟩,⟨(R u15 Z787 15),Z1614,Z2594,Z3957⟩,⟨Z1020,Z1825,(R Z2830 u63 63),Z4096⟩⟩,⟨⟨(R u65 Z126 65),Z1214,Z2045,Z3209⟩,⟨(R u12 Z474 12),Z1507,(R u15 Z2386 15),Z3690⟩,⟨(R u21 (R u1 Z842 1) 21),Z1659,Z2680,Z4024⟩,⟨(R u21 Z1052 21),(R u37 Z1873 37),Z2875,(R Z4118 u106 106)⟩⟩,⟨⟨(R u12 Z161 12),(R u57 (R u27 Z1239 27) 57),Z2064,Z3328⟩,⟨Z618,Z1527,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3825⟩,⟨Z923,Z1730,(R u101 (R u85 Z2742 85) 101),Z4043⟩,⟨(R u21 Z1085 21),(R u37 Z1906 37),(R u57 Z2924 57),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1144 21),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨Z372,Z1338,Z2220,Z3524⟩,⟨(R u15 Z734 15),(R u27 Z1554 27),Z2560,Z3943⟩,⟨(R (R Z983 u81 81) u91 91),Z1797,Z2796,Z4084⟩⟩,⟨⟨(R u65 Z70 65),Z1195,Z2025,(R u121 Z3150 121)⟩,⟨(R u65 Z443 65),(R u21 Z1458 21),Z2358,Z3639⟩,⟨Z793,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2617 u52 52) u179 179),(R Z3995 u106 106)⟩,⟨Z1032,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2839,Z4104⟩⟩,⟨⟨Z141,Z1219,Z2049,(R (R u127 Z3260 127) u128 128)⟩,⟨Z479,Z1513,(R u15 Z2395 15),Z3752⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z2689,Z4028⟩,⟨(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4124⟩⟩,⟨⟨Z177,(R u57 (R u27 Z1251 27) 57),(R u57 Z2080 57),Z3384⟩,⟨(R (R Z670 u69 69) u79 79),Z1533,Z2472,Z3896⟩,⟨Z929,Z1750,Z2764,Z4048⟩,⟨(R u85 Z1106 85),(R u101 Z1932 101),(R u57 Z2928 57),Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1159 85),(R u101 Z1995 101),(R u121 Z2981 121)⟩,⟨(R Z379 u136 136),(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),(R (R (R Z2272 u76 76) u106 106) u124 124),Z3547⟩,⟨(R u15 (R u12 Z778 12) 15),(R u15 Z1561 15),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3949⟩,⟨Z992,Z1801,Z2801,Z4088⟩⟩,⟨⟨(R u1 Z91 1),Z1200,Z2030,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z460 12),(R u85 Z1482 85),Z2370,Z3645⟩,⟨Z797,Z1637,Z2642,Z4009⟩,⟨Z1038,Z1851,(R u127 Z2849 127),Z4108⟩⟩,⟨⟨Z151,Z1223,Z2053,Z3317⟩,⟨(R (R Z507 u76 76) u106 106),Z1517,(R u127 Z2411 127),Z3813⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),(R Z2698 u124 124),Z4035⟩,⟨(R u85 Z1073 85),(R u101 Z1892 101),Z2889,Z4128⟩⟩,⟨⟨Z247,(R (R Z1282 u81 81) u91 91),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3489⟩,⟨Z700,Z1539,Z2483,Z3904⟩,⟨(R u27 Z941 27),(R Z1763 u106 106),Z2768,(R Z4068 u106 106)⟩,⟨(R u85 Z1110 85),(R u101 Z1937 101),(R u121 Z2932 121),Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4159,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1130 21),Z1958,(R u121 Z2937 121)⟩,⟨Z293,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3498⟩,⟨Z710,Z1544,Z2488,Z3909⟩,⟨(R u27 Z954 27),Z1774,Z2778,Z4073⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1171 85),Z2011,(R u57 Z3111 57)⟩,⟨Z404,(R (R (R Z1444 u76 76) u91 91) u124 124),(R u37 Z2290 37),Z3601⟩,⟨(R u15 (R u12 Z784 12) 15),(R (R Z1600 u79 79) u91 91),Z2591,Z3954⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1818,Z2812,Z4093⟩⟩,⟨⟨(R u65 Z117 65),Z1205,Z2042,(R Z3206 u128 128)⟩,⟨(R u12 Z471 12),Z1501,(R Z2380 u106 106),Z3668⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1656 u128 128),Z2676,Z4021⟩,⟨(R u21 Z1048 21),Z1868,Z2862,(R Z4115 u106 106)⟩⟩,⟨⟨(R u12 Z158 12),Z1229,Z2058,Z3323⟩,⟨(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140),Z1523,(R u127 Z2425 127),Z3821⟩,⟨Z908,Z1727,(R u37 (R u21 Z2719 21) 37),Z4040⟩,⟨(R u21 Z1080 21),(R u101 Z1901 101),(R Z2910 u128 128),Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1141 21),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨Z333,Z1335,Z2217,Z3519⟩,⟨Z722,Z1549,Z2541,Z3913⟩,⟨Z969,Z1788,Z2793,(R Z4081 u106 106)⟩⟩,⟨⟨(R u65 Z67 65),Z1190,Z2021,(R u121 Z3138 121)⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),(R u101 Z2311 101),Z3632⟩,⟨(R u12 Z788 12),Z1620,Z2613,Z3959⟩,⟨Z1022,Z1831,(R Z2832 u63 63),Z4099⟩⟩,⟨⟨(R u65 Z128 65),Z1215,Z2046,(R Z3210 u128 128)⟩,⟨(R u12 Z475 12),Z1510,Z2387,Z3691⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),Z2683,Z4025⟩,⟨(R u21 Z1057 21),(R u37 Z1876 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4119 u106 106)⟩⟩,⟨⟨Z164,(R u57 Z1242 57),(R u57 Z2067 57),Z3351⟩,⟨Z651,Z1529,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3854⟩,⟨Z924,Z1732,(R u101 (R u85 Z2745 85) 101),Z4044⟩,⟨(R Z1102 u150 150),(R u37 Z1908 37),(R u57 Z2925 57),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1154 u151 151),(R u101 Z1985 101),(R u121 Z2945 121)⟩,⟨Z373,Z1339,Z2221,Z3525⟩,⟨(R (R u15 (R Z745 u11 11) 15) u143 143),(R u15 Z1556 15),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3944⟩,⟨(R (R Z988 u81 81) u91 91),Z1798,Z2797,Z4085⟩⟩,⟨⟨(R u65 Z71 65),Z1196,Z2026,Z3158⟩,⟨(R u65 Z446 65),(R u21 Z1462 21),Z2359,Z3641⟩,⟨(R u12 Z794 12),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3997⟩,⟨Z1033,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u127 Z2840 127),Z4105⟩⟩,⟨⟨(R u12 Z146 12),Z1220,Z2050,(R (R u127 Z3261 127) u128 128)⟩,⟨Z484,Z1514,(R u15 Z2400 15),Z3756⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),Z2692,Z4029⟩,⟨(R u85 Z1064 85),(R u101 Z1889 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4125⟩⟩,⟨⟨Z180,(R u121 Z1268 121),(R u121 Z2102 121),Z3385⟩,⟨Z671,Z1536,Z2476,Z3900⟩,⟨(R Z930 u81 81),Z1751,Z2765,Z4065⟩,⟨(R u85 Z1107 85),(R u101 Z1933 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1166 85),(R u101 Z1996 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z400,(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),(R (R (R Z2273 u76 76) u106 106) u124 124),Z3550⟩,⟨(R u15 Z780 15),(R u27 (R u15 Z1565 15) 27),Z2579,(R Z3950 u106 106)⟩,⟨Z995,Z1808,Z2802,Z4089⟩⟩,⟨⟨(R u1 Z92 1),Z1201,Z2031,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u12 Z462 12),(R u85 Z1487 85),Z2371,Z3651⟩,⟨Z817,Z1638,Z2644,Z4013⟩,⟨Z1039,Z1859,(R u127 Z2850 127),Z4109⟩⟩,⟨⟨(R u12 Z152 12),Z1225,Z2054,Z3318⟩,⟨(R (R Z509 u76 76) u106 106),Z1518,Z2413,Z3816⟩,⟨Z901,Z1712,(R Z2699 u124 124),Z4036⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1894 101),(R Z2906 u128 128),Z4129⟩⟩,⟨⟨(R Z272 u5 5),Z1288,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3491⟩,⟨Z702,Z1540,(R Z2484 u128 128),Z3905⟩,⟨Z943,Z1765,Z2770,Z4069⟩,⟨(R u85 Z1111 85),(R u101 Z1938 101),(R u121 Z2933 121),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4163,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1131 21),(R u37 Z1959 37),(R u121 Z2938 121)⟩,⟨(R Z296 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3500⟩,⟨Z718,Z1545,(R u57 Z2490 57),Z3910⟩,⟨(R u27 Z956 27),Z1775,Z2790,Z4074⟩⟩,⟨⟨(R u65 Z63 65),Z1182,Z2016,(R u57 Z3112 57)⟩,⟨Z405,(R (R (R Z1445 u76 76) u91 91) u124 124),(R (R Z2299 u46 46) u173 173),Z3602⟩,⟨(R u15 Z785 15),Z1606,Z2592,Z3955⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1819,Z2813,Z4094⟩⟩,⟨⟨(R u65 Z118 65),Z1206,Z2043,(R Z3207 u128 128)⟩,⟨(R u12 Z472 12),Z1503,Z2382,Z3670⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1657 u128 128),Z2677,Z4022⟩,⟨(R u21 Z1049 21),Z1869,Z2863,(R Z4116 u106 106)⟩⟩,⟨⟨(R u12 Z159 12),Z1230,Z2059,Z3325⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140),Z1524,Z2435,Z3823⟩,⟨Z920,Z1728,(R u37 (R u21 Z2720 21) 37),Z4041⟩,⟨(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),(R Z2911 u128 128),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1142 21),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨Z336,Z1336,Z2218,Z3521⟩,⟨Z723,Z1552,Z2548,Z3914⟩,⟨Z972,Z1791,Z2794,(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z68 65),Z1191,Z2022,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u65 Z440 65),(R u21 Z1455 21),(R u101 Z2317 101),Z3633⟩,⟨(R u12 Z789 12),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3989⟩,⟨Z1026,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u127 Z2837 127),Z4100⟩⟩,⟨⟨(R u65 Z129 65),Z1216,Z2047,(R (R u127 Z3258 127) u128 128)⟩,⟨Z477,Z1511,(R u15 Z2389 15),Z3694⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),Z2685,Z4026⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1879 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4120 u106 106)⟩⟩,⟨⟨Z173,(R u57 Z1245 57),(R u57 Z2070 57),Z3352⟩,⟨Z654,Z1530,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩,⟨Z925,Z1734,(R u101 (R u85 Z2746 85) 101),Z4045⟩,⟨(R u85 Z1103 85),(R u37 Z1911 37),(R u57 Z2926 57),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1156 85),(R u101 Z1986 101),(R u121 Z2977 121)⟩,⟨(R Z376 u136 136),Z1340,Z2222,Z3545⟩,⟨(R (R u15 (R Z750 u11 11) 15) u143 143),(R u27 Z1558 27),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3946⟩,⟨Z989,Z1799,Z2798,Z4086⟩⟩,⟨⟨Z87,Z1197,Z2028,Z3167⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),Z2365,Z3642⟩,⟨(R u12 Z795 12),Z1634,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4001⟩,⟨Z1036,Z1845,(R u127 Z2841 127),Z4106⟩⟩,⟨⟨(R u12 Z149 12),Z1221,Z2051,(R (R u127 Z3262 127) u128 128)⟩,⟨Z491,Z1515,(R Z2403 u63 63),Z3810⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),(R Z2695 u124 124),Z4030⟩,⟨(R u85 Z1066 85),(R u101 Z1890 101),Z2886,Z4126⟩⟩,⟨⟨Z183,(R u121 Z1271 121),(R u121 Z2106 121),Z3417⟩,⟨Z683,Z1537,Z2479,Z3901⟩,⟨(R Z932 u81 81),Z1754,Z2766,Z4066⟩,⟨(R u85 Z1108 85),(R u101 Z1934 101),(R u121 Z2930 121),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1167 85),(R u101 Z1998 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z401,(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),(R (R (R Z2275 u76 76) u106 106) u124 124),Z3551⟩,⟨(R u15 Z781 15),(R u27 (R u15 Z1570 15) 27),Z2588,Z3951⟩,⟨Z1001,Z1811,Z2803,Z4090⟩⟩,⟨⟨(R u1 Z104 1),Z1202,Z2033,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R u12 Z463 12),(R u85 Z1493 85),Z2375,Z3661⟩,⟨Z818,Z1653,Z2645,Z4017⟩,⟨Z1040,Z1865,(R u127 Z2852 127),Z4110⟩⟩,⟨⟨(R u12 Z155 12),Z1226,Z2055,Z3319⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1519,(R u127 Z2414 127),Z3817⟩,⟨Z903,Z1723,Z2700,Z4037⟩,⟨Z1076,(R u101 Z1895 101),(R Z2907 u128 128),Z4131⟩⟩,⟨⟨Z284,Z1305,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3493⟩,⟨Z703,Z1541,(R Z2485 u128 128),Z3906⟩,⟨(R u27 Z944 27),Z1770,Z2771,Z4070⟩,⟨(R u85 Z1112 85),(R u101 Z1939 101),(R u121 Z2934 121),Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
