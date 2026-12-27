import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2051460 : Store4 := (node (node (node (node (node (lf 57349) (lf 11658900736126696767532) (lf 2056403) (lf 57349)) (node (lf 3556941829) (lf 8560262142083443769540) (lf 3277079) (lf 3556941829)) (node (lf 56627600613383) (lf 123709622509769) (lf 3309923) (lf 56627600613383)) (node (lf 35737416572945) (lf 9003056068993060733092) (lf 126458870415456) (lf 35737416572945))) (node (node (lf 13221666949) (lf 292768064666468384) (lf 16980598971) (lf 13221666949)) (node (lf 17593863946260) (lf 7315497029) (lf 3326247) (lf 17593863946260)) (node (lf 468400752277372936) (lf 6510321741) (lf 123154966773776) (lf 468400752277372936)) (node (lf 12550824083) (lf 1044962122311188646) (lf 12550824083) (lf 12550824083))) (node (node (lf 40133852209157) (lf 125907840344261) (lf 9445872513900345000124) (lf 40133852209157)) (node (lf 53328528744465) (lf 16040714439) (lf 3211583) (lf 53328528744465)) (node (lf 4094042157) (lf 14967038159) (lf 1835104) (lf 4094042157)) (node (lf 12349489318) (lf 128108608430249) (lf 12349489318) (lf 12349489318))) (node (node (lf 11745239183) (lf 127008023060679) (lf 3260675) (lf 11745239183)) (node (lf 55528894308389) (lf 14698569875) (lf 3162443) (lf 55528894308389)) (node (lf 7449468967) (lf 6913040483) (lf 109964048269376) (lf 7449468967)) (node (lf 4228358203) (lf 7449731119) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1106053) (lf 139100906021045) (lf 1126034062429536434) (lf 1106053)) (node (lf 83572884127876) (lf 647245) (lf 3211553) (lf 83572884127876)) (node (lf 127005338443943) (lf 123159866687688) (lf 3342701) (lf 127005338443943)) (node (lf 106114751766697) (lf 61029808365639) (lf 138553901154406) (lf 106114751766697))) (node (node (lf 4764803079) (lf 35738154827808) (lf 68727732019293) (lf 4764803079)) (node (lf 119307817394313) (lf 15906611405) (lf 3260715) (lf 119307817394313)) (node (lf 8560118005452542083208) (lf 123160135155916) (lf 98966247473176) (lf 8560118005452542083208)) (node (lf 33538661720085) (lf 7047274597) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 92919001325703) (lf 1630279) (lf 17181917406) (lf 92919001325703)) (node (lf 1297089473536073744) (lf 1712209) (lf 3350935) (lf 1297089473536073744)) (node (lf 7315365933) (lf 53332690051153) (lf 98967321215016) (lf 7315365933)) (node (lf 1458342) (lf 7315693613) (lf 1458342) (lf 1458342))) (node (node (lf 1543675923) (lf 127008023044231) (lf 3350935) (lf 1543675923)) (node (lf 10773348923201055662084) (lf 753684) (lf 3293515) (lf 10773348923201055662084)) (node (lf 11745419407) (lf 59930162520133) (lf 126456722931776) (lf 11745419407)) (node (lf 8254906427) (lf 7449976913) (lf 8254906427) (lf 8254906427)))) (node (node (node (lf 1409359877) (lf 139100905971885) (lf 974951) (lf 1409359877)) (node (lf 47830433718279) (lf 1695949) (lf 3227941) (lf 47830433718279)) (node (lf 15503581351) (lf 6376104027) (lf 3219847) (lf 15503581351)) (node (lf 3959857203) (lf 4353900032388126785574) (lf 3959857203) (lf 3959857203))) (node (node (lf 11208351879) (lf 1153027619828400288) (lf 68727664902204) (lf 11208351879)) (node (lf 972878685320454280) (lf 6376005711) (lf 3309875) (lf 972878685320454280)) (node (lf 483373) (lf 1576312652513886286) (lf 125354526933016) (lf 483373)) (node (lf 32988905898004) (lf 860261) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 92919001325701) (lf 47833655336967) (lf 17249050817) (lf 92919001325701)) (node (lf 12953329809) (lf 6510223437) (lf 3293509) (lf 12953329809)) (node (lf 15906218149) (lf 53332622934096) (lf 125355600674856) (lf 15906218149)) (node (lf 12953526441) (lf 13429788191944442740780) (lf 12953526441) (lf 12953526441))) (node (node (lf 14161240211) (lf 44535120453701) (lf 3293449) (lf 14161240211)) (node (lf 125905692598437) (lf 64877494984774) (lf 3342685) (lf 125905692598437)) (node (lf 35737416622121) (lf 59930162274341) (lf 125357748158536) (lf 35737416622121)) (node (lf 35738222026805) (lf 60480119504944) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 4630683653) (lf 1581121) (lf 8389615707) (lf 4630683653)) (node (lf 18143619768341) (lf 5436448837) (lf 3162407) (lf 18143619768341)) (node (lf 22542605918217) (lf 14698569883) (lf 1179664) (lf 22542605918217)) (node (lf 12550840499) (lf 128108608413863) (lf 12550840499) (lf 12550840499))) (node (node (lf 40133315338247) (lf 4899512325) (lf 139105067180221) (lf 40133315338247)) (node (lf 14899478670) (lf 6375989263) (lf 3277117) (lf 14899478670)) (node (lf 1532077) (lf 15101321431) (lf 1474612) (lf 1532077)) (node (lf 9002857885867424759956) (lf 7047028777) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 110512261243017) (lf 12027664488512367419398) (lf 3187075) (lf 110512261243017)) (node (lf 1351717) (lf 123709085573321) (lf 3227975) (lf 1351717)) (node (lf 4228259887) (lf 141302345441489) (lf 123157382692916) (lf 4228259887)) (node (lf 106115288703129) (lf 138554371571884) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 3556941843) (lf 468418346611163204) (lf 3227925) (lf 3556941843)) (node (lf 125906229436549) (lf 122060287959250) (lf 3318163) (lf 125906229436549)) (node (lf 3288719377) (lf 486445941139210276) (lf 125358687682646) (lf 3288719377)) (node (lf 68723839311925) (lf 811059) (lf 68723839311925) (lf 68723839311925))))) (node (node (node (node (lf 155653) (lf 11658900734477227950124) (lf 2056371) (lf 155653)) (node (lf 10182836929063844724740) (lf 8560226109437932765320) (lf 3293463) (lf 10182836929063844724740)) (node (lf 1324114368224616454) (lf 123709622509721) (lf 3342691) (lf 1324114368224616454)) (node (lf 4362477609) (lf 9003074083391570215076) (lf 138553498501216) (lf 4362477609))) (node (node (lf 13221798021) (lf 35738289143856) (lf 2056411) (lf 13221798021)) (node (lf 13745371906056) (lf 7315628109) (lf 3162411) (lf 13745371906056)) (node (lf 468400752277356552) (lf 8389402717) (lf 138548129792016) (lf 468400752277356552)) (node (lf 1482805) (lf 1071983720075411622) (lf 1482805) (lf 1482805))) (node (node (lf 40134926082057) (lf 125907571875973) (lf 9335178535360133824700) (lf 40134926082057)) (node (lf 53330676293657) (lf 13893165199) (lf 3244351) (lf 53330676293657)) (node (lf 7315267629) (lf 1827031) (lf 1867876) (lf 7315267629)) (node (lf 1507506) (lf 128108474212521) (lf 1507506) (lf 1507506))) (node (node (lf 927837190414786694) (lf 118210990497927) (lf 3293443) (lf 927837190414786694)) (node (lf 55528088969221) (lf 119861130453138) (lf 3195211) (lf 55528088969221)) (node (lf 7449600047) (lf 194620404039779) (lf 117660629778496) (lf 7449600047)) (node (lf 4094124083) (lf 16040911055) (lf 4094124083) (lf 4094124083)))) (node (node (node (lf 1204357) (lf 106115557138605) (lf 16980549861) (lf 1204357)) (node (lf 98966248267922) (lf 745549) (lf 3326241) (lf 98966248267922)) (node (lf 11342766215) (lf 123159866687640) (lf 3285391) (lf 11342766215)) (node (lf 97318390276241) (lf 56631493189671) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 2617434119) (lf 869298094524989600) (lf 68727731888189) (lf 2617434119)) (node (lf 828750302635262088) (lf 15906480269) (lf 3309867) (lf 828750302635262088)) (node (lf 8560118009301034123400) (lf 1826911) (lf 105563317338136) (lf 8560118009301034123400)) (node (lf 32988906012708) (lf 860263) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 110511187370119) (lf 47834058006599) (lf 17181819102) (lf 110511187370119)) (node (lf 10805780625) (lf 53331750412361) (lf 3178821) (lf 10805780625)) (node (lf 11879686309) (lf 53332690051105) (lf 105564391079976) (lf 11879686309)) (node (lf 12953526453) (lf 8389501005) (lf 12953526453) (lf 12953526453))) (node (node (lf 3422724115) (lf 963883583378350214) (lf 3178761) (lf 3422724115)) (node (lf 10773348927599370608644) (lf 557076) (lf 3342667) (lf 10773348927599370608644)) (node (lf 16040452263) (lf 59930162520101) (lf 138551351017536) (lf 16040452263)) (node (lf 4501284810151336230938) (lf 60480388137040) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 4630585349) (lf 174826644299834) (lf 974935) (lf 4630585349)) (node (lf 1252013892092182534) (lf 1794253) (lf 3260709) (lf 1252013892092182534)) (node (lf 15503515783) (lf 8255152219) (lf 3277179) (lf 15503515783)) (node (lf 3557187603) (lf 4353927054535982366758) (lf 3557187603) (lf 3557187603))) (node (node (lf 13355835527) (lf 1613893) (lf 68727664771132) (lf 13355835527)) (node (lf 7969822190145161560200) (lf 6375989319) (lf 3178813) (lf 7969822190145161560200)) (node (lf 483375) (lf 1576312102422495310) (lf 126454038577176) (lf 483375)) (node (lf 103916265447589) (lf 57731139051561) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 110512261111941) (lf 56630687948871) (lf 17248821441) (lf 110512261111941)) (node (lf 15101075617) (lf 6510223433) (lf 3342661) (lf 15101075617)) (node (lf 15906349229) (lf 53332622934048) (lf 126455112319016) (lf 15906349229)) (node (lf 12953526425) (lf 139104127590605) (lf 12953526425) (lf 12953526425))) (node (node (lf 1220629) (lf 40136939708425) (lf 3326217) (lf 1220629)) (node (lf 125906229469349) (lf 64877494984726) (lf 3211615) (lf 125906229469349)) (node (lf 26941189333009) (lf 486445941139456068) (lf 126457259802696) (lf 26941189333009)) (node (lf 68723839311931) (lf 59380607877168) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 4630814725) (lf 35738356260913) (lf 8389615675) (lf 4630814725)) (node (lf 13745439023113) (lf 6241787981) (lf 3211559) (lf 13745439023113)) (node (lf 26940786647049) (lf 1810525) (lf 105562780467216) (lf 26940786647049)) (node (lf 12148170899) (lf 131407143297191) (lf 12148170899) (lf 12148170899))) (node (node (lf 22541666164743) (lf 6778626117) (lf 141304224653501) (lf 22541666164743)) (node (lf 14899429518) (lf 14027448519) (lf 3309885) (lf 14899429518)) (node (lf 1532079) (lf 1843423) (lf 1572928) (lf 1532079)) (node (lf 9002839869819446395028) (lf 7047028777) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 1207006484530044932) (lf 12027736546106405347334) (lf 3195139) (lf 1207006484530044932)) (node (lf 29140078370853) (lf 123709085556937) (lf 3260743) (lf 29140078370853)) (node (lf 7449485359) (lf 141302345441441) (lf 125356405981236) (lf 7449485359)) (node (lf 101716973658265) (lf 1957999) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 29138736029701) (lf 468414498119122952) (lf 3277077) (lf 29138736029701)) (node (lf 1368103) (lf 118761685926086) (lf 3342687) (lf 1368103)) (node (lf 35737416605737) (lf 9003074085041039229124) (lf 126458199326806) (lf 35737416605737)) (node (lf 68723839311917) (lf 67078128943154) (lf 68723839311917) (lf 68723839311917))))) (node (node (node (node (lf 155655) (lf 106115557187765) (lf 1859763) (lf 155655)) (node (lf 99516071190675) (lf 8560262138234951729288) (lf 3326231) (lf 99516071190675)) (node (lf 1324114368627269638) (lf 119311441666201) (lf 3260781) (lf 1324114368627269638)) (node (lf 4362477585) (lf 9003074085041038983332) (lf 126459138850916) (lf 4362477585))) (node (node (lf 7231862348606289805445) (lf 35738289143840) (lf 2056379) (lf 7231862348606289805445)) (node (lf 17593863946248) (lf 14832771277) (lf 3195179) (lf 17593863946248)) (node (lf 6789194545579406164104) (lf 8389369933) (lf 1245208) (lf 6789194545579406164104)) (node (lf 33538661834773) (lf 1908841) (lf 33538661834773) (lf 33538661834773))) (node (node (lf 79791760533807327459983364) (lf 125907840311429) (lf 140754267521246) (lf 79791760533807327459983364)) (node (lf 53330676293649) (lf 16040845519) (lf 3277119) (lf 53330676293649)) (node (lf 4094009381) (lf 1827023) (lf 1884262) (lf 4094009381)) (node (lf 12349489318) (lf 1941613) (lf 12349489318) (lf 12349489318))) (node (node (lf 2951695233922430500872) (lf 127007083520135) (lf 3318163) (lf 2951695233922430500872)) (node (lf 55528894275589) (lf 6241689621) (lf 3244363) (lf 55528894275589)) (node (lf 4058562945784431820814) (lf 15504023779) (lf 123158187999296) (lf 4058562945784431820814)) (node (lf 8254890043) (lf 16040911023) (lf 8254890043) (lf 8254890043)))) (node (node (node (lf 1204359) (lf 139101174472885) (lf 16980549813) (lf 1204359)) (node (lf 98966248267908) (lf 745551) (lf 3178789) (lf 98966248267908)) (node (lf 15503532199) (lf 123159866572952) (lf 3252619) (lf 15503532199)) (node (lf 106114751733905) (lf 4353927054535982596166) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 4764917767) (lf 1153027620096901296) (lf 68726792364093) (lf 4764917767)) (node (lf 972878685320454292) (lf 1695823) (lf 3326251) (lf 972878685320454292)) (node (lf 8560118009301034107016) (lf 53332690034775) (lf 117657945423896) (lf 8560118009301034107016)) (node (lf 32988906012692) (lf 7047274569) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 110512261111943) (lf 56630151028807) (lf 16779165918) (lf 110512261111943)) (node (lf 12953329817) (lf 5436465225) (lf 3227973) (lf 12953329817)) (node (lf 12685025453) (lf 53332689952801) (lf 109962437656616) (lf 12685025453)) (node (lf 12416622761) (lf 8389500973) (lf 12416622761) (lf 12416622761))) (node (node (lf 3422740499) (lf 1035941177416278150) (lf 3211529) (lf 3422740499)) (node (lf 99517413531813) (lf 1761367) (lf 3178845) (lf 99517413531813)) (node (lf 16040452239) (lf 55531981545509) (lf 117661166649416) (lf 16040452239)) (node (lf 1126003273486450842) (lf 60480388137008) (lf 1126003273486450842) (lf 1126003273486450842)))) (node (node (node (lf 4630618117) (lf 174826644299822) (lf 7986798679) (lf 4630618117)) (node (lf 1252047976952643590) (lf 1794255) (lf 3309861) (lf 1252047976952643590)) (node (lf 1035923583082487942) (lf 8255168603) (lf 3309947) (lf 1035923583082487942)) (node (lf 1378133375302656018) (lf 131407277777095) (lf 1378133375302656018) (lf 1378133375302656018))) (node (node (lf 13356032135) (lf 5167980613) (lf 563017030879117372) (lf 13356032135)) (node (lf 155037179535378) (lf 7449731143) (lf 3195197) (lf 155037179535378)) (node (lf 163831125229612) (lf 123710025195735) (lf 138548666662936) (lf 163831125229612)) (node (lf 6936804533563976614036) (lf 860233) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 92919001391241) (lf 56630151012359) (lf 141304157438144) (lf 92919001391241)) (node (lf 106113677861009) (lf 5436416017) (lf 3162439) (lf 106113677861009)) (node (lf 15906218125) (lf 53332622835744) (lf 138549740404776) (lf 15906218125)) (node (lf 12416524441) (lf 139104127590573) (lf 12416524441) (lf 12416524441))) (node (node (lf 29138736029715) (lf 57729259986953) (lf 3178765) (lf 29138736029715)) (node (lf 125905424130181) (lf 64877025083414) (lf 3277151) (lf 125905424130181)) (node (lf 3288719401) (lf 486445941139456036) (lf 138551887888456) (lf 3288719401)) (node (lf 68723570860085) (lf 1007715) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 10000343173) (lf 35738356260897) (lf 1702428837122097210) (lf 10000343173)) (node (lf 18143619768329) (lf 7315529805) (lf 3227943) (lf 18143619768329)) (node (lf 468400752277372964) (lf 6510321755) (lf 109960827043856) (lf 468400752277372964)) (node (lf 1532083) (lf 1071984270166999238) (lf 1532083) (lf 1532083))) (node (node (lf 40134925950983) (lf 6778560517) (lf 139104127525053) (lf 40134925950983)) (node (lf 1318945) (lf 16040730831) (lf 3326269) (lf 1318945)) (node (lf 12483674284) (lf 14967070935) (lf 1638472) (lf 12483674284)) (node (lf 9002857884217955877012) (lf 128108608659657) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 95117487743109) (lf 118211393167559) (lf 3227907) (lf 95117487743109)) (node (lf 55528357437477) (lf 14698602707) (lf 3293511) (lf 55528357437477)) (node (lf 4228243495) (lf 9445746397716005191840) (lf 126455917625396) (lf 4228243495)) (node (lf 106115288604825) (lf 7449927759) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 1677893637) (lf 468418346611163144) (lf 3293461) (lf 1677893637)) (node (lf 25841275035655) (lf 122060287959238) (lf 3162467) (lf 25841275035655)) (node (lf 26941055115281) (lf 9003074085041039229092) (lf 138552827412566) (lf 26941055115281)) (node (lf 68723570810925) (lf 2007267) (lf 68723570810925) (lf 68723570810925))))) (node (node (node (node (lf 141838207991812) (lf 139101174472891) (lf 1728691) (lf 141838207991812)) (node (lf 99516071190661) (lf 8560262142083443769480) (lf 3244315) (lf 99516071190661)) (node (lf 11745435815) (lf 123709622395033) (lf 3309933) (lf 11745435815)) (node (lf 106114751783081) (lf 1892455) (lf 138553766936676) (lf 106114751783081))) (node (node (lf 1543577607) (lf 35738289045536) (lf 2072701) (lf 1543577607)) (node (lf 17593863929864) (lf 15906480325) (lf 3244331) (lf 17593863929864)) (node (lf 8560081976655523119240) (lf 12839492374438441861196) (lf 92369177608216) (lf 8560081976655523119240)) (node (lf 29140480991253) (lf 7047274597) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 79791760605864921497911300) (lf 112163609419908) (lf 17181917422) (lf 79791760605864921497911300)) (node (lf 1297071879269580816) (lf 16040714383) (lf 3326271) (lf 1297071879269580816)) (node (lf 7315234853) (lf 1843297) (lf 2064508) (lf 7315234853)) (node (lf 1507494) (lf 8389501029) (lf 1507494) (lf 1507494))) (node (node (lf 7674638256168252833928) (lf 127008023109831) (lf 3326211) (lf 7674638256168252833928)) (node (lf 10773132750418941878276) (lf 753732) (lf 3260747) (lf 10773132750418941878276)) (node (lf 16040468655) (lf 1876069) (lf 125357211287616) (lf 16040468655)) (node (lf 4228341811) (lf 131407076245678) (lf 4228341811) (lf 4228341811)))) (node (node (node (lf 9798992004) (lf 139101174472877) (lf 16443547829) (lf 9798992004)) (node (lf 47830433718291) (lf 181425459019852) (lf 3195173) (lf 47830433718291)) (node (lf 127004935774343) (lf 1794139) (lf 3187075) (lf 127004935774343)) (node (lf 1466419) (lf 4353927054535982596134) (lf 1466419) (lf 1466419))) (node (node (lf 4765048839) (lf 1153027620096901280) (lf 68727664902236) (lf 4765048839)) (node (lf 972878684850651272) (lf 5436465223) (lf 3277107) (lf 972878684850651272)) (node (lf 385069) (lf 53332690001999) (lf 123155503644696) (lf 385069)) (node (lf 29140413874196) (lf 7047274537) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 92918464454789) (lf 56630687899719) (lf 17249050849) (lf 92918464454789)) (node (lf 15100813465) (lf 6510223439) (lf 3260741) (lf 15100813465)) (node (lf 15906250925) (lf 53332555735073) (lf 123156577386536) (lf 15906250925)) (node (lf 12416622745) (lf 68726792429613) (lf 12416622745) (lf 12416622745))) (node (node (lf 14161191059) (lf 1646665) (lf 3227913) (lf 14161191059)) (node (lf 95119098552453) (lf 52232641372183) (lf 3277149) (lf 95119098552453)) (node (lf 1450033) (lf 57731139018789) (lf 123158724870216) (lf 1450033)) (node (lf 1548349) (lf 495455339618631728) (lf 1548349) (lf 1548349)))) (node (node (node (lf 2483200005) (lf 174826577149998) (lf 2056315) (lf 2483200005)) (node (lf 1253401) (lf 14631420108) (lf 3326245) (lf 1253401)) (node (lf 1384489) (lf 14967087323) (lf 3342715) (lf 1384489)) (node (lf 1482931) (lf 131407277777063) (lf 1482931) (lf 1482931))) (node (node (lf 1122313) (lf 6778593349) (lf 68726725247036) (lf 1122313)) (node (lf 119859250946194) (lf 7449862223) (lf 3244349) (lf 119859250946194)) (node (lf 1433773) (lf 15101321431) (lf 1376296) (lf 1433773)) (node (lf 9002857885867424759972) (lf 860201) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 110512261177481) (lf 56630687883271) (lf 3162371) (lf 110512261177481)) (node (lf 123708011454617) (lf 6510223377) (lf 3211591) (lf 123708011454617)) (node (lf 3288719399) (lf 53332488618016) (lf 105565196386356) (lf 3288719399)) (node (lf 106115288703145) (lf 130307430383788) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 1677893651) (lf 57729259970569) (lf 3178773) (lf 1677893651)) (node (lf 125906229502117) (lf 999917878962176198) (lf 3293535) (lf 125906229502117)) (node (lf 4362477615) (lf 468429893160960036) (lf 123159664394326) (lf 4362477615)) (node (lf 35738221977645) (lf 1007667) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 13221568645) (lf 35738221944865) (lf 2072827) (lf 13221568645)) (node (lf 18143619751945) (lf 6241755205) (lf 3309863) (lf 18143619751945)) (node (lf 468396903785332744) (lf 8389369947) (lf 117657408552976) (lf 468396903785332744)) (node (lf 1466515) (lf 1071984270166999206) (lf 1466515) (lf 1466515))) (node (node (lf 22541666164741) (lf 11953940561512800755716) (lf 9445872513900345131196) (lf 22541666164741)) (node (lf 35736342700049) (lf 14966972615) (lf 3162431) (lf 35736342700049)) (node (lf 3288703013) (lf 14967038159) (lf 1753174) (lf 3288703013)) (node (lf 9002857885867424645268) (lf 128108608659625) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 9731956871) (lf 127007486189767) (lf 3252619) (lf 9731956871)) (node (lf 29139809902597) (lf 14430134419) (lf 3342663) (lf 29139809902597)) (node (lf 3154436111) (lf 9445746397715736690848) (lf 138550545711156) (lf 3154436111)) (node (lf 864792845361676440) (lf 7449927727) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 3556974613) (lf 468418346611146760) (lf 3326229) (lf 3556974613)) (node (lf 56628003282983) (lf 122060220809414) (lf 3228003) (lf 56628003282983)) (node (lf 3288703017) (lf 8707908163813707907236) (lf 125359358771296) (lf 3288703017)) (node (lf 11658630518499585720364) (lf 2007219) (lf 11658630518499585720364) (lf 11658630518499585720364))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc22c5c24f05e1 0x6fa2c6c253065e 0x70a0dac1b507fe 0x1fc0d641bf832e) (w 0x164619f82f68b1f 0xdfe1bf83fd0709 0xe7a1c2c16d00c5 0x10042224593880a)) (q (w 0x160c069856a888b 0x76c0ec854a8b2b 0x107c22884408b2f 0x166e28884e28b33) (w 0x1102282c50b0a09 0x8342cc459d883e 0x83420685988b3f 0xd76229835c8b43))) (q (q (w 0xeac1f845a38676 0x15841e185668b4b 0x7542a545a78a96 0x74429545a983a6) (w 0xe82293c5a90a4e 0xce417c45ab821a 0x10fe20f843e8b5b 0x1672131c26305f9)) (q (w 0x62409e459d889e 0x14f418385408b5f 0xc6c1e284428b63 0x119623284828b67) (w 0xa3c25584f909d1 0x3341184483826a 0x4d423484ac8b6b 0x16de0cf81c2895b)))) (q (q (q (w 0x16e60e781d50a91 0x12122ddc1d50a6d 0xec4298448588d2 0x16fe0cf800e8b7b) (w 0xbf22e0c107038d 0x101c0e243398672 0x12ae25581348b87 0x17161e0810f0255)) (q (w 0x9942dfc5bf0389 0xf1c21b45c7821a 0x172e286845c8b93 0xf622e6c007094e) (w 0x173e1bd838102a2 0x174610482110279 0xa3c00385cb09c9 0x174e28684e48b97))) (q (q (w 0x119a1bdc3d306f5 0x67420443d388d2 0x11a6070811c88cf 0x4f22eac19d0279) (w 0x8dc17345d7884a 0x117c22e80068bb3 0x117e0fc843288bb 0x70a2edc2a1085d)) (q (w 0x65c0db45dd8baa 0x426084813c8bbf 0x178616983b904f9 0x6b22e6c5cd0269) (w 0x7e403f85e387ee 0x7e42f145e588be 0x129c09a45e388be 0x179e1fa8372894f))))) (q (q (q (q (w 0x4f2272c4e5051d 0x1fc0d745e9840a 0x17b603f85388bd7 0x147616982d70a39) (w 0xbaa2f7c3d506f9 0x30c29d45f18466 0x17d619082e68be7 0x115e22c8457000d)) (q (w 0x29a22cc41f088d 0x4342a5407b80f6 0x17e603982e88bef 0x17ee1e681fd0861) (w 0xccc147859b09e5 0x166e0b480628667 0x17a2059c0590165 0xfe41ba45e98416))) (q (q (w 0xee409045fd835e 0x10c09045ff8086 0x180e1f2813c8c03 0xcd616e833505ed) (w 0x1122302c2df05f5 0xcec2244607866e 0x182e06c81b48c13 0x10c2306c365073d)) (q (w 0x74056460f878e 0xe6c226401d8162 0x181e22986068c23 0xebe1dd83af0ae5) (w 0xbca309c24f05e9 0x10140dd46158826 0xf4c003461787fa 0x186608981c487a7)))) (q (q (q (w 0x186e20780f90375 0x111c30ec16b0381 0xd841c7461f883e 0x182e0f7860a8c43) (w 0xe42311c3db0899 0x59c2eb439186c2 0x83c103813c8c4b 0xa3c2e984cc8c4f)) (q (w 0xf1c1e585d3847e 0x15d411b85868c53 0xe1616383848c57 0x6fa2cdc0310b35) (w 0x73c0df462d8396 0x171602685c48c5f 0x162a2f7c40b0bdd 0x10542c6458b882a))) (q (q (w 0x184e20a86128b1b 0x1a231c463000d 0x1184003445b88b6 0x11862518134800f) (w 0x4d2251c4a50269 0x12bc0ca41358952 0x6562588194894b 0xa3a254c4e1051d)) (q (w 0x139c14744af89c6 0x1386274828e8963 0xd8a147c4eb051d 0x140c1b144e389fe) (w 0x13a6280836289cf 0x10721b1c4fd06c5 0x145c20e44eb8a26 0x107628a841c89fb)))))) (q (q (q (q (q (w 0x126225fc50f097d 0x143c26a44998a1e 0x1186287846089ab 0xd8a254c50f0951) (w 0x144424743638a1e 0x12d628884b4891f 0x128a22dc51108b5 0x144425744a38a22)) (q (w 0x11be286846e895f 0x124223cc50d08f1 0x143424e44918a1a 0x133628684cc893b) (w 0x138a26cc50d09b1 0x142c24944e38a1a 0x133e28584ce8927 0x1a26dc50b09b5))) (q (q (w 0x142c09a40078a16 0x12c628584b0826b 0x11f2238c4f908e1 0x13e4268447d89f2) (w 0x137627c84dc89a3 0x118a27bc4f909ed 0x13e4270446389f2 0x131e26484c689c3)) (q (w 0x128224bc4c9092d 0x132423944a18992 0x11fe264847e88e7 0x122a25ec4c90979) (w 0x3842fe448b8992 0x10dc1e283828993 0x64c0c885cc89f3 0x13fe0d881ad01be)))) (q (q (q (w 0x15c2280c3b10ab5 0x161a281c3b1076a 0x7e429c450b8762 0x112c0a686248a1b) (w 0xd0c118822f0892 0xdd41fa842e8a1f 0x144e16883568a23 0x145607f81010b99)) (q (w 0x80a28bc41f0891 0xa3a2b8c4610966 0x2522fec2cf05a2 0xfca04ac0070902) (w 0x7222d9c3570b66 0x60c114462581f6 0x27c1a782e88c63 0x1dc01580948c67))) (q (q (w 0x29c052812100fa 0x138428383d08c6b 0x2d605a81ea8c6f 0x145a0f5c31d05cd) (w 0x4cc10a46398686 0xdb41fd42138426 0x5440e585de842b 0x10fc22082a907ae)) (q (w 0xf5e228840d083e 0xf6c090863307e1 0x65c0e4844d01f6 0x107c06185630686) (w 0x18ee1b483fa8c67 0x41412c84110719 0x47424f84d702ba 0xdc41b4846308b6))))) (q (q (q (q (w 0xc6c17482e700ee 0x9661f683c50886 0x9641ed83430899 0xb4c31a803f0076) (w 0x103420f85b3059e 0x14ea31ec6330a86 0x18f6319863d044e 0xcac257831d06a5)) (q (w 0x58c10b844d0982 0x8a412c81e107b6 0x18f42bc8563044e 0xb4431a803f0076) (w 0x18cc2d982d3059e 0xedc1eb840d083e 0xf5e210844084b3 0x18e2210c3210a25))) (q (q (w 0xaa4220463388a2 0x7bc114853a8883 0x96612c820d0be6 0x9fe021823704fd) (w 0x14ea31ac4510a2d 0xfaa31cc62d0306 0x18e412c463d856e 0x18e61e3837284b3)) (q (w 0x118431fc4b303fd 0x190621b842f03ca 0x17f2321c3c70646 0xd5c20c81e5095a) (w 0x1442322c437085e 0x159a323c3c70646 0x5fc316856b0c86 0x9640d1818302ea)))) (q (q (q (w 0x794254863e8c87 0x10bc16782d10832 0xf1c06e83f3086e 0x159c168c3230c8e) (w 0x58c322463f8186 0xb4406e83ed044e 0x150c1918647078e 0x18b40d185470c7e)) (q (w 0x9661db82590c86 0x10fa168c41b0865 0x641bc463f88a2 0x65c0e581b88c87) (w 0x191620f844c8397 0xb9a324c141086d 0x7cc168464b8476 0x56c0ab862085a3))) (q (q (w 0xfc03e80a68c9b 0x194615b838c8c9f 0x72a329c20d0a8d 0x190a32ac40d041a) (w 0x3ec08f464381c6 0xa7c15183788caf 0x139403b845c8cb3 0x19760cb81c88cb7)) (q (w 0x9f21c8c4110721 0x179c218465f8086 0x8e011800e8bcf 0x1122324c1430c91) (w 0x101c17c466188aa 0x199614c82e68cc7 0x1732333c0fb0cb9 0x106421945cd83f6))))))) (q (q (q (q (q (q (w 0x5c40bd84aa8cd3 0x131626282168cd7 0x1132336c0fd0241 0xc8c173466f8582) (w 0x19ce12e82968ce3 0xa0233ac26105f9 0xd5200fc287003e 0x9e616582790566)) (q (w 0x141a140c64d044d 0x702143c23f09a2 0xf6c1c74677820e 0x10cc20b83f5089a) (w 0x7e421846798822 0xe54160826c8cf7 0x1c2408092872b 0x19fe1f384468cfb))) (q (q (w 0x1162340c3b10aa1 0xb4c1aa468388a2 0x1a1e16b83568d0b 0x9361ee824d0719) (w 0x1a2622b84cb047d 0xe1620183850899 0x71a345c41505e5 0x1fc174468d81f6)) (q (w 0x23c04883d28d1f 0x1a4e14782f30d23 0x2ea34ac49109c9 0x6141f840b7816e) (w 0xd841d383748177 0x7ec3248228874f 0x1a6618882e88d2f 0xe7234dc07f05d5)))) (q (q (q (w 0x9ea12fc3e304be 0x75c0da427b8776 0xafc17d439d81e6 0x15405542fb85f2) (w 0x60411340558196 0xd9408783a08777 0x100417c469d84ca 0x5560aa83d88d3f)) (q (w 0xfc2350c3650701 0xcf417c46a38306 0x7540e346a585ba 0x12c05846a7821a) (w 0x19161ed86448097 0x145a354c4070385 0x1ab619b86ab889e 0x16b20e2c10d0389))) (q (q (w 0x63c0d645ad85be 0x65c20781ba8d5f 0x3cc04281ba8d63 0x7a41114085881e) (w 0x73407986b083d3 0x1ace20381c88d63 0x1ad60798199036d 0xa3a2d7c1870b5d)) (q (w 0x16aa35bc2a30622 0x2741aa46b986ca 0x9361d6824c813b 0xeb622980d30a1d) (w 0x143e03c808107a5 0x1aee07081f907a1 0x19f235ec1d3038d 0x6b40d881930036))))) (q (q (q (q (w 0xc0c17e46bf85ca 0x1ae61df86b88d83 0xf9a361c147086d 0x6aa0b6c16d058e) (w 0x96a361c1fd0d86 0x138420e46c5855e 0x1b2619b86c08d8f 0x1832365c1cd037d)) (q (w 0x175c204460d8222 0x1b3e07b85ee8d9b 0xc6c1e281ef0885 0x1b461ab83f30452) (w 0x1b4e0c282d7018a 0x91a36ac1670b25 0x100417f46d7854e 0xc8c17446d9889a))) (q (q (w 0x103c10286b48db7 0x9c41a846b583ae 0xe7c160826a8dbb 0x1b8602480aa8dbf) (w 0x16aa371c3db07d5 0x6740e046df8dbe 0xc1c05946e5821a 0x1b9e02c80aa8167)) (q (w 0x2b405580590611 0x1bae06182288dd3 0x55220bc4170891 0xea41c841558556) (w 0x2160ed80848557 0x192a1c8c1d50dc1 0xecc13f43a9864a 0xece1d8863884ff)))) (q (q (q (w 0x1aea31cc41305e9 0x2c046464b828a 0x66c042400b8116 0x22e14d8664810b) (w 0xa3a046c3250cc9 0x143c332c31d0642 0x102235dc5d905d6 0x18bc29a46e1883e)) (q (w 0xfe40d746ed8abe 0x23c12985ca8ddf 0xcc2345c68b05e2 0xb9a378c4af09e6) (w 0x1bd614786f3863e 0xb9a37bc3d30d12 0x17322edc3250bb6 0xba417384330032))) (q (q (w 0x115c23b80828b9b 0x1bee0ed86e88df3 0x113237ec13f01d5 0x180c1d146ff87ca) (w 0x1c0619b82fe8747 0x1c0e0ab816107e1 0x18da382c07f0991 0x50e1f583f10286)) (q (w 0xbf2383c1fb0865 0xf242414709806a 0x1c2e1bb83750542 0x96a19ac2610669) (w 0x6442c7470d89be 0xd5414d83528b1f 0x1c4622b846a8e1f 0x1b1a389c2d307e1)))))) (q (q (q (q (q (w 0x1b1e1fd82e90626 0xa5a275c4eb07f5 0x1a0c28b8317058a 0x18fc2d082a908a2) (w 0x174a38ac20d081a 0xb7c17c471785a6 0xf1c1c185308e33 0xe0e20283ff078a)) (q (w 0x101c38dc1d30385 0x94428784e68e3b 0x4d4262471f849e 0x1c860e685de898b) (w 0x1392391c0690df1 0x1752392c32f065a 0x17560e381c3020e 0x21e04381cf0c35))) (q (q (w 0x186e27284d904b5 0xdd2386c3d30e19 0x1121bac1450292 0xd413647118e22) (w 0x1ca606c81aa8e4f 0x70a395c3df0905 0xc8c2f2472d87fe 0xce019826c8e5f)) (q (w 0xbaa398c3230d1d 0x8dc3794733846e 0x1cd60c980948de7 0x37606e817b0245) (w 0xaae08082570555 0x1cde20c8311085d 0x1ce630a809905d1 0xece1b082370765)))) (q (q (q (w 0x12c625884ef064d 0xfaa39dc29b07e5 0x3ec1c9473d878e 0x16d622985b48e7f) (w 0x58c1c7474183b2 0xc8c219438f82ba 0xeee06283ba8e87 0x11723a2c31b06ad)) (q (w 0xad41f847478102 0x135c362825b0e93 0xbc4047809108b6 0x244051474b85e6) (w 0xbc090474d8076 0x1d4612d80290e9f 0xa3c26b869105ea 0xabc3a44753895e))) (q (q (w 0xadc15883f08e93 0x1d4e34c87530eab 0x1854178802d0e45 0x1a431c47578826) (w 0x11fc26c80830ea2 0x48a23fc28f09ca 0x1d2a071c01101c6 0xba4175829f0ea6)) (q (w 0x1d2e19d86aa89b3 0x12bc18f87538a6a 0xbc43a4875109ae 0x8f426c82e9053e) (w 0x1bc23a4c41305d6 0x14bc3a486990eaa 0xa7c209818309b2 0x1d26175823d05d2))))) (q (q (q (q (w 0xbcc3acc2b305e9 0x7840a284aa8eb7 0x484091846302ba 0x26c04882270452) (w 0x95c17a475d8132 0xfca3afc69107a6 0xb9a046c08d0796 0x134c147823f0622)) (q (w 0x48401386388797 0x452080c10104ae 0x72405c803102d2 0x79c0f1822282d3) (w 0x1adc1b94761832a 0xc54272823b05ce 0x1d7417982f50566 0xfec03b807d0826))) (q (q (w 0x1d7c231845d0ec2 0x40403b807d0826 0x2643ad476386c2 0xc7c0f384e5044a) (w 0x106c16881f307f6 0x1f4231845d0956 0x8fc37a41e780ee 0xc4c1fd46f589a6)) (q (w 0x118c2788761064e 0xacc258475b8ebe 0x23c17982f50d32 0xa7c0d184130eb6) (w 0xd84175823d05d2 0x94c328475b8556 0x19463af828f0d16 0x1d9617a82b30de1)))) (q (q (q (w 0xc7c328808f05e6 0x1d6c15583610826 0xbac11e82e9053e 0xc9a155c1830a8a) (w 0xbc4348869909e2 0xba4175829f05ea 0x1d6e14683268ca3 0x8f411b841309b1)) (q (w 0xaac0c1838705d6 0x13642c686648557 0x30c05086910306 0x8f411b82e90826) (w 0xaae29b82ab05d6 0xaac0d181830ec5 0xbd401d874e870f 0x88226cc69107a6))) (q (q (w 0x414099815d0406 0x26404d80dd0242 0xbd4159875081bb 0x136426f875d05e6) (w 0x1d3e03b807d0826 0xfd41b581f30861 0x4140f384a7023e 0x24422e845b0936)) (q (w 0x5ec03b807d0136 0xc7c334417b82e2 0x19a60c1875c83cf 0x1d8e03b807d0c2a) (w 0x12dc24d818301b9 0x376048845d08b6 0x94404583110cb5 0xacc03e827f0bb2)))))))) (q (q (q (q (q (q (q (w 0x22c0c1874e8117 0x1f420980dd05ea 0xaac1c3876300ee 0x5ec3ae408b8346) (w 0xea403b807d0826 0x1364379828e81bb 0x1dc03e84130e9e 0xbd415981830752)) (q (w 0x1d8c209808b01ba 0x1392045c2ab070e 0x1c3c1a982af063a 0x376209835505e2) (w 0x14da0bdc6650a25 0x18b429d408b8116 0xaae32b81c884ff 0x167c1c3c74b0ac9))) (q (q (w 0x55c0824513881a 0x9fa2cfc11f0246 0xacc254408b8116 0x1a64193865109da) (w 0x194617482eb053e 0xcbc05086910cc9 0x28a32bc2e90696 0x1bce34883d30076)) (q (w 0xbd4017c02f023d 0x7fa3a7c0910076 0x1d7621b842f0836 0xfec07581310329) (w 0x126c24a83130b3e 0x139c021824b0d26 0x1a44344845b08c6 0xa7c1788091011e)))) (q (q (q (w 0xef407d83a08ec7 0x4c00d8561023e 0x15a41b287630472 0x1d9e2b382f10492) (w 0x1a24009801b0555 0x68c0cb8767049e 0xbc430a8091011e 0xba4175829f0826)) (q (w 0x199e333811e8557 0x1a243b3c0130036 0x48a3b4c29f049e 0x4c00d876b8306) (w 0xaac3b487630edb 0xbc40d182e905d6 0x1854048808f0826 0x48409781048557))) (q (q (w 0x1da62cf86fd01d6 0x4bc0a282170441 0x4c637e80eb0262 0x130424a853b0cce) (w 0x26404d845b08c6 0x22c0d182ab00fa 0x88630a8091011e 0x23c3b1824f0d11)) (q (w 0xaae14f82f10122 0xa3a110c62d0441 0x1a44344865f0562 0x1d9c32fc2ef011e) (w 0xbac34c874d053e 0x199e11082e90116 0xacc021803f0ba5 0xa7c33382f50146))))) (q (q (q (q (w 0x104c17482eb0d32 0x1daa333c2210116 0x1254260853b0262 0x68c048845b08c6) (w 0x26403b807d0116 0xcc2098c6670136 0x4c2260c28b0512 0x1bf43a741318c5a)) (q (w 0x1d8e24b84d907a6 0x1dc3b184fb0661 0xacc0d1808b00fa 0xc44209813105ea) (w 0xacc33286670442 0x4c43b1822105ea 0x22c333807d00ee 0xfea3b3c4130346))) (q (q (w 0x12543b4476b883a 0x1dbe22d84630936 0x1dc6021824f04a2 0xacc198828b0796) (w 0x1dc3b184fb05ea 0x4c4110841300fa 0x1dce0d1808b0cce 0x1b8e20f86e30899)) (q (w 0x7fc0a281410245 0x176c21b87758836 0xcac0d186e30ad6 0x176e17382a10532) (w 0x1d42371c09f06ad 0x124c12b874f0dfa 0x137c25984b908ae 0x1b8c2ed82578ec6)))) (q (q (q (w 0xacc14782350532 0x1dc098876305ea 0x68c045866700fa 0xcb43b382e70826) (w 0x8fa2edc7730442 0x2941ab80430532 0x134c3b985db0186 0x1f403b81310ec6)) (q (w 0x104c0d1808b0cce 0xcc22edc76705ce 0x13ec17a82b30622 0x68c03e80770ec6) (w 0xa2c19846e38826 0x134c17a82b3047e 0x104c0d1876309f6 0xbd4371877105ce))) (q (q (w 0x104c0d1807d00ee 0x47c37e81208dc7 0x5d432486408ecf 0x19542c3477187e6) (w 0x1dcc20781ca8ee7 0x27c3ba41cb8ca6 0x72c1ab842f086e 0x8fc12b82990542)) (q (w 0x1d8c26982f500e6 0x72e10c84130346 0xb9c0e58235051d 0x176c371832d0cca) (w 0x4c417a82b30ec6 0x884333807d00ee 0x14dc04581a30826 0x4c13986888117)))))) (q (q (q (q (q (w 0x4c13985d28263 0x72e17a80a30566 0xd2c110c013014d 0x95e17582e90cae) (w 0xa7c17986990395 0xa3a2edc2e905d6 0x63c0e1417b82f6 0x1c341b0865787f6)) (q (w 0x104c193828d0626 0x38421681b08ccf 0x1a2c3a446e38e0a 0x199c18f86e30aae) (w 0xa7c0488097046e 0x1bcc27882e905d6 0x1854047841305e2 0xc9c18986568ccf))) (q (q (w 0x118c27486f309e2 0x2440478689049e 0xbac174829f05e2 0x1a4a32bc4130c2a) (w 0x1a241258657063e 0x1854048808f0cce 0xbac14f841305e2 0x1d2c2ac465785d2)) (q (w 0x4d425c46678abe 0x1a3408f41358402 0xbac32b80130036 0x1f433485568caf) (w 0x23c0ef865700fe 0x195e04b808b0c2a 0x6c40a481910401 0x199c38280e10bd6)))) (q (q (q (w 0x23c23184bb0432 0x192334c6150122 0x12ac0b9812102be 0x32418983fb0322) (w 0x167c06d832700b6 0x29c127827109d2 0x19a415581310d12 0x1a4427884630432)) (q (w 0x11d422d849b0912 0x104c178808f08ae 0xbac14f86150122 0x1b8c29c405b85d2) (w 0x1a24125869282bf 0xa7c02d831f02be 0x24404782e905d6 0x16e20982f10c2a))) (q (q (w 0x16a155c4030391 0x63c0e4405b8bda 0x14e4244c5eb08eb 0xbac00d811f01f6) (w 0x195c02d807d007e 0x104c328405b8116 0x1d3432f81ca8caf 0x195c0af82e88397)) (q (w 0x72a0afc08b00b6 0xba4175829f0d32 0x16e02d841302be 0x16a0afc4630329) (w 0x14e202dc08b0bda 0xe342cf41958116 0x120c25182b70936 0x72e08f812302ae))))) (q (q (q (q (w 0x47c07d84890329 0x1f401f82eb0036 0x8ec2fa403f80b6 0xabc04e859e80b7) (w 0x116c332849b0d16 0x23c11e80e10d22 0x104c17886150122 0xba4190831d05d6)) (q (w 0x92c147409d80fe 0x24404786910d12 0x5040ab8134832b 0x6c408f81230322) (w 0x30c0ca801b0bd6 0xc8c04e8131014e 0xba4175831d0642 0x23c048853900fe))) (q (q (w 0x276209861505e2 0xdc431a875d0abd 0xd2c06182e70aae 0xec3a7813f014a) (w 0x1174259869109b2 0x104c39284a9051e 0x1f4196832f0656 0x16c04e825700ee)) (q (w 0x16e06183568077 0x155c31a87710abd 0xb9c14c82a100b6 0xec3b1828f0cca) (w 0x104c12b807d00ee 0x274196832f0656 0x95a01dc03f0116 0xfc04e803b00fe)))) (q (q (q (w 0xfe29b803b8116 0x1b423181830ec1 0x88a045c36107f6 0x4cc097815d0406) (w 0x1140c0811d020a 0x1284239836d0b3e 0x135c26f83fb096a 0x22c386825b00da)) (q (w 0x104c178808b805a 0xa34189831f0a76 0x8dc11e8615007e 0x41601f8524813b) (w 0xad435141338c5e 0x4cc3334135855e 0x3fc0b186208267 0x10ac3358223042e))) (q (q (w 0x1b41fd853b0836 0xa3c27084c707a6 0x606016836104a6 0x65605c816d0899) (w 0x1cf2239c62f0a71 0x60430d82af056a 0xba414f809d0266 0x185420982f1005a)) (q (w 0x2761758237047a 0x60629487150a69 0x150406b85b10b45 0xc6c01f809d0a4a) (w 0x276175823705d2 0x1394246849d0ed1 0x12843b444898952 0x12861b184e7091a))))))) (q (q (q (q (q (q (w 0x122225ac62f0ccd 0x1b425083fb0626 0x9cc12784898ede 0x119404944d78496) (w 0xfec26e84e888cb 0x1366146831304b6 0x47226ec62f0aad 0x85c097815d01d6)) (q (w 0x106c215866b0446 0x12fc1b1849707f6 0x1b426584d309a2 0x174c344823f04a6) (w 0x1db426b802d053e 0xb414f841309ba 0x92c2e5412f863e 0x4bc25a42178472))) (q (q (w 0x104c17882e905d6 0xfc04e85250c2a 0x1bb42898666813b 0x12d63168538825f) (w 0x3fc241409d813a 0x7940f444bf84a6 0x138404581e9883a 0x10760f283fa8117)) (q (w 0x60c20981350115 0x8dc082862f0aae 0xbc414f803f047a 0xc8c18e86150826) (w 0x121400180928117 0x1222242c6650ba6 0x162c11c824b04e6 0x121211cc02d053e)))) (q (q (q (w 0x4d4242c31d053e 0x22c11c852509ba 0x104c178802d007e 0x16842a3408b8c2a) (w 0x22c191831b0a72 0x22e17482eb013a 0x48a04ec1130741 0x15d209ac011002e)) (q (w 0x5cc2534239860e 0x36c0fb81b082e7 0x36c0a081b08913 0x6411b876e89af) (w 0x9cc127859e8a27 0x9cc11c80b08b47 0x5bc07d8121006e 0x16540e9822b038e))) (q (q (w 0x167a11cc2190a6a 0x47c25384bf093a 0x16342c585d2893b 0x4840b083ee8b17) (w 0x1d2c2bf416182ea 0xb406f867c87df 0x167e016867c8b2b 0x4c09184650cd5)) (q (w 0x16540d781910b3e 0x5842534465805a 0xc7c1fd83d10322 0x85c13884e90626) (w 0x4c43448509049e 0x36c1e9845d08c6 0x58614f80df01c2 0x13241ba842d0401))))) (q (q (q (q (w 0x12dc24d85a30d12 0xbac14f845d08b6 0x104c178802d05d2 0x6441fc81b10c2a) (w 0xc7c1004595835e 0x55c230849d0966 0x4c08f812309ae 0x6bc0d881910b2a)) (q (w 0xbac14f846502c2 0x104c178802d05d2 0x1c0c09041618c2a 0xfb2259c27304e2) (w 0xe2426885070c96 0xfec25984d9047e 0x5c4070829f0626 0x133c125823e8713))) (q (q (w 0xc9c27684ef0952 0x93c11f44b3853e 0xfec25384e3099a 0x7e425983130712) (w 0x36c070829f03e2 0x93c27084e88627 0x94c1b143898496 0xe2411f85d30996)) (q (w 0xa7c259842b07f6 0xfbc205859884a7 0x8e42b54387870e 0x94c18f83870b06) (w 0x1daa11cc1ef0636 0xe1e125838909c2 0x6b407083130471 0x5840018193035e)))) (q (q (q (w 0xbc401682e905d6 0xfc04586150826 0x5fc0ba84a682c3 0xc9418f84e482ff) (w 0x5ce0be81728473 0x5cc0ab8711023d 0x14a20b9c45d094e 0x5f631681c703a6)) (q (w 0xc4e12782730a25 0x12ce29d86bd0a49 0x47226bc2890eb5 0x47226cc51502e6) (w 0x13f40a083fb0716 0x12dc26c81fd0402 0x20433e44b788ba 0x584034803f09df))) (q (q (w 0x185420982f1005a 0x141e0c1813489fb 0x1a433e45138eae 0x104c178802d0a2b) (w 0xfc28945958c2a 0x13f627e81610a27 0x12ca1b5c36b07d5 0x4400b811f01f6)) (q (w 0x13f40b0803f0b2a 0xbac14f868882c3 0xa8421b44b385d2 0x8e437b82e709fb) (w 0x1b74173459588ba 0xe1c20e81ac8b3f 0xbac1c482170326 0xc7419086650a1e)))))) (q (q (q (q (q (w 0xb42cf83878496 0xe2630a841305e2 0xbc41c483230b3d 0xd8c27543898826) (w 0x6b426584cf03e2 0xc0c9858d047e 0xbc40168465090a 0xc8418e86150826)) (q (w 0x13a220ec38905ca 0x8040f283fb0b16 0x134c26880db097a 0x64c11f81ad035e) (w 0x63c31241e58006 0x4c406f81af023e 0xb9420e81e50d12 0x185420982f1005a))) (q (q (w 0x796190831d0712 0xb420ec06909dd 0x1854232c41305e2 0x7960f282eb099f) (w 0x204344829906a1 0x79417482e700d2 0x185420982f1005a 0x79601f81610712)) (q (w 0x143c15782990de9 0xba417383510102 0xb41c481e50646 0x584209861505e2) (w 0x584289808a82c3 0x3ec0be853a83cb 0x1d5c0088017023e 0x7940b0808b007e)))) (q (q (q (w 0xb9c00c87568023 0x58613f8538802f 0x137c23486c50e05 0x118c26c84ab02e6) (w 0x5240c9819107a6 0x6bc0d8823d046e 0x133c07082eb0992 0x104c1788615005a)) (q (w 0x5820b9c011007e 0xfc3ab80e30306 0x460b9808b0022 0x8fa018c0310229) (w 0x94410b408b84fa 0xa401740e3846a 0xac013811e805f 0xcc2017c02f05ea))) (q (q (w 0x12bc1f984f30692 0x1a64244829f0c6e 0x60c3aa82e905d6 0x5f615083f282e7) (w 0x1cea0f2c5d30532 0x1502151c4b10546 0xe261958517089e 0xa8e3aa83110545)) (q (w 0xa3a1c4c3890a8d 0x18da0bec5fd02fa 0x8a41a683f30542 0x143c01780db0352) (w 0x5cc0c1875502fa 0xba234c32d0826 0xd2c28782290352 0x1d5423482e70cca))))) (q (q (q (q (w 0xe2420981730306 0x113c2b241738022 0x14ea1c4c51708a2 0x151c195851708a2) (w 0xf4a0b9c1730022 0x6bc11e86b70326 0x38417482eb0992 0x11a633e82f4889f)) (q (w 0x8f40c984af8566 0x38417581af089e 0x13260c884d8889f 0xe9c18a83fb0792) (w 0xacc386828f06c2 0x8dc11d867d05ea 0x113c28780790102 0xf2620980e1005e))) (q (q (w 0x19641888725064d 0x117427883c905ce 0x113c04080790a1e 0x104c0b980e1005e) (w 0xa3a0b9c011007e 0xf4c0b883c98eaa 0x6c406f848909fe 0x19b2267c1ad0326)) (q (w 0x1384241803d0cd6 0xadc35144d98ba6 0x133c26c84eb8562 0x6c40d680df0322) (w 0x11a2244c1f90912 0x104c0c98689042e 0xe4c08c827c88d3 0x133e26984e7047e)))) (q (q (q (w 0x46608d811902c9 0x132c1b180ff0725 0x84c08c827d047e 0xadc26784c7095a) (w 0xfec37882b10572 0x36c0fa842b04a6 0x104c23481af035a 0xba419284890646)) (q (w 0x48208cc2eb0d32 0x120c01e80fd02ea 0x13340bf411b8ba6 0xac13e8121047e) (w 0xacc15882f5004e 0xbc06d81910236 0x134427444698826 0xac13e8393047e))) (q (q (w 0xbd415882b7004e 0x10ac129811b07f6 0x36c23481ad03ea 0xc8c2098119005e) (w 0xbac34c82e9064a 0x55c24e81ca8233 0x48c1fc819103fa 0x4c0d781b1023e)) (q (w 0xc9408c800101be 0x104c17482eb0d32 0x19f42d182f481bf 0xb9421a82a10d12) (w 0x116c24d81a507ee 0x1e404081a7005e 0x117425782388233 0x46e03c8081005e))))))))) (q (q (q (q (q (q (q (q (w 0x104c0d3811905ce 0xa841e4411981be 0xb4433581e7086e 0xc541fd411f83f2) (w 0x19f417a80e30e3e 0x10da0d2c0790102 0x12dc38641a78352 0x165417a81a903ea)) (q (w 0x8fc144828b0cfa 0x118c269811f034a 0x46403c80810a1e 0x47e06f82e50826) (w 0xd8c1fd841b02fd 0xe4c11f84cb099a 0x9c015827d0242 0xacc15882b705ea))) (q (q (w 0x79c27e80810de2 0xb9408f802f0352 0x5cc06f84130232 0x17820bfc03f0022) (w 0xa842e98251007a 0x5fc197832d086e 0xb9408f802f0352 0x440b980df0102)) (q (w 0xbd208fc413007e 0xa3c24082b30126 0x1e4040850f000e 0xc4419186f0800f) (w 0x5fe2758093864a 0x121c25382130169 0x10a41fd84e30986 0x4841c983eb02ea)))) (q (q (q (w 0xadc17a80270056 0x5fc04982b30562 0x46c06d81a9000e 0x47c1738311064a) (w 0x104c06f80790232 0x24e0b98011007e 0xe9c1fd83cf0991 0xc5417a870d06c2)) (q (w 0x1c33e85d9051a 0x113c04080790236 0x24c07083a9005e 0x5cc008803f0826) (w 0x184c13987688127 0xe242c140b585ea 0x1bc206fc32b065e 0x4434c84eb053e))) (q (q (w 0x1252070c2e905d6 0x1d9c11f811989a2 0xbd4013802b04fa 0x46e00082b30562) (w 0xf43b3802b05e9 0x13842e9849504a2 0x4ba01ec0010236 0xfc174831b01c2)) (q (w 0x188c0a140e18126 0x60c368411f883e 0xd24190811e825f 0xcb4197832b05d2) (w 0x4401f80e10dda 0x127c05a40e18126 0xbd205ac069092a 0x47e00c867d0626))))) (q (q (q (q (w 0x47a0b9c62f0a5d 0x8d401e84e1016a 0x4d40f2803d8032 0x6401e85d2816b) (w 0x4ce0498132826b 0x60c1a480b505cd 0x11342ab83db0d46 0xcbc195841f0c6a)) (q (w 0x60c05a4175865a 0x4ba05ac32d065e 0xb9c1a4834b083e 0x104c0ba840d016a) (w 0x4be317852a816b 0x104c0ba80b50caa 0x38409986ed00e6 0xfe0498011007e))) (q (q (w 0x2d60ec80d7045d 0x3aa070c0190df1 0x78c2524133828e 0x1234249836307f6) (w 0xc5439b81e70266 0x6401f803b026a 0x24c08d802f000a 0x5d620981170022)) (q (w 0xbd41fd82730941 0x104c08f806900d6 0x6408b80930076 0x132c1b183fa823f) (w 0x47c37b823f00d6 0x442098135062a 0x45c01f803b0126 0x1d6208fc1750032)))) (q (q (q (w 0x440ba811f0a2a 0x104c08b803b0032 0xac0138766823f 0x1bf43a8817585ea) (w 0x96c17a417f805e 0x123c26d817f0a2a 0x8d419884f309ea 0x104c08f82890516)) (q (w 0x45c04980110076 0xacc0ba411f8032 0x11dc23d84a90926 0x5d600280010106) (w 0x17a20bfc4dd0a55 0x35c05a823102ce 0x1bf205ac45303b2 0x11ec01781010926))) (q (q (w 0x24c20980830df2 0x14ba080c1170076 0xbd20d2c0cd01a6 0xa24159811b0a2a) (w 0x72e06b85408237 0x2d622980b50895 0x45c049803b02fd 0x5ce0b9855882ff)) (q (w 0x5fc08b80930969 0x76607f875082ff 0x11b423584a309aa 0x48c28a804505ea) (w 0x482091c02f023a 0x1a402282f503b2 0x11c423e8083000a 0x123424a84d508c2)))))) (q (q (q (q (q (w 0x7ec10f812301d6 0xa841ab8437018a 0xec09a803d0532 0x44196832f0126) (w 0x5fc08b832305a2 0xf620986710032 0x128c07580ff0239 0x123c335843703f6)) (q (w 0x1bc427984f70542 0x24c008811f0662 0xb9c00c82d1007a 0x472062c11702fe) (w 0x125c256813302e2 0x184c1fd83cb0716 0x1a4035870705ea 0x40414583150e6e))) (q (q (w 0x44209811f018a 0x64168803d0126 0x46c08b817f05ce 0xec20982e70032) (w 0x31608b80930022 0x24c20987230ec9 0x44188803d0076 0x5d42838325022e)) (q (w 0x104c0628311064a 0x45c01d80930022 0x13ac378403d82fe 0xc9436d80110d32) (w 0x45c0bf803d05d2 0xbd201ec117007e 0x10da01fc121004e 0xf1c28880c58c16)))) (q (q (q (w 0x4061ba81fe81d7 0x12fc241864d0239 0x10dc1b883cf0237 0xd841fd841b0202) (w 0x1a403582f50c36 0x11e425e8083000a 0x8dc11d8725051e 0xcbc1968671047a)) (q (w 0x4401d80930826 0x186a08ec03d022e 0x1c8c17a82b30236 0x106c1b883cf005e) (w 0x440f38433086e 0xea408b803b0126 0x104c173823d0bb2 0x106c080411b807a))) (q (q (w 0xfec03586f88203 0x1cdc1b88369005e 0x404217411f862a 0x11f41b683710976) (w 0x1a428a8083005e 0x47c37882b305ea 0x44049803b0236 0x8f41d4811d022e)) (q (w 0xba401e841305ce 0x40618886f0805f 0xb9401e83c70bcd 0x1a43b2411d805e) (w 0x4418884130247 0x45c0178323064a 0xac415b836a8267 0x4cc04184770952))))) (q (q (q (q (w 0x10b4321837306f2 0xc940088311023a 0x45c01d8093007a 0x18ea08ec02f05ca) (w 0x18b409741338852 0x1b409983ea825f 0xacc15882b705ea 0xc9400884130202)) (q (w 0xbc191811d05d6 0x42036c03d022e 0x16d2099c1170de2 0x5bc294855703a6) (w 0xac0138121025e 0x4cc15982f50cfa 0x44188841300da 0x474175823d064a))) (q (q (w 0x24c01783230a82 0xae01e81170076 0x4840b183bb0089 0x12b400280ff0c42) (w 0x19ac0fd808308fe 0x8f408d846f08f2 0xa3c27085d905a2 0xc8c33886db0e4a)) (q (w 0x44209832f065a 0xf41d4803b0126 0x3f401f402f822e 0x12a4230866b0566) (w 0x20c37c847708fa 0x8f40fd811f0246 0xba417382d10236 0x24c008803b0826)))) (q (q (q (w 0xbc08b803d0752 0xac415b873c807f 0xea40088101008b 0xac01f802f022e) (w 0x7a41fd402b807a 0x1ac0c1861b06c2 0x104c28a80e105ea 0x14041402f89c2)) (q (w 0x8ec3928479005e 0xba42ec82e7047a 0xac01e803b0126 0x45c008832d065e) (w 0xf6c351400582fe 0x141a4841f089a 0xcac049803b0dda 0x45c008817f0056))) (q (q (w 0xec04986ec800b 0x5ca008c1170056 0x18742e8402b8e96 0xbe20f81b9089a) (w 0x1401d80930055 0x1462002c011022e 0x39a008c53b01a2 0xf1c3238437028a)) (q (w 0x8bc0c385e88057 0xf622982310077 0xfe32383c7034d 0x14d4294806b8db6) (w 0x1c94248802a80db 0x157c33880838476 0x1b412b807f00fa 0x16ba036c27f000a))))))) (q (q (q (q (q (q (w 0x114c2248231084a 0x24e2978527034a 0x1404985ed05d1 0x9fc049c32b020a) (w 0x1a3c295406d80da 0x9fc03680d18aae 0x19c411e808280db 0x20e0d180050aaa)) (q (w 0xd1c17680cd0df5 0xba4036808300e6 0x38605a854e8107 0x160c3a084530075) (w 0x25c0d280e101d6 0x142cb80830bf2 0x152201dc06d0656 0xfe0028555007e))) (q (q (w 0xf1c32381a70055 0x15d406686e68057 0x8ec39284910056 0xfc2ec82e7047a) (w 0x1cc01d806d000a 0x1b404b80050a4e 0xac431e402b85d2 0xee1e387370de2)) (q (w 0xec2c180b30ae9 0x14dc2ec82e70476 0x25c01581a5000a 0xea01fc07300da) (w 0x140ee85550752 0x20c01f82e88107 0xae29d806d0056 0xfe1ab84210e2d)))) (q (q (q (w 0xfac324815b0c81 0x642e98629011a 0x27c071827c80db 0xe0c21b408380ee) (w 0x3cc20781ef0376 0x1b40418531073a 0x75c0d1803f069a 0x1cc196832f020a)) (q (w 0x27e33880190466 0x27c2c386530739 0xac174810500e6 0x3860698540813f) (w 0x75c070803d0a81 0x1b201ec09f020a 0x19c401f834d0106 0x149403e807f0abe))) (q (q (w 0xf4049832f065a 0x2b201ec2e90056 0x1b6036826f0612 0x38c063803904f9) (w 0x5f42e9848b0a1e 0xe603c8019011a 0x1bea041c0050a6d 0xb9c00c803f017a)) (q (w 0xbb41a3832f065a 0x8cc27c408d80e6 0xe7430b81ef05ce 0x15fc2c180f3081e) (w 0x77403980b5011a 0x1b42af408d8656 0xe2036c0bd00e6 0x25c115854702de))))) (q (q (q (q (w 0x6401f80bd03ba 0x5e4063409385ce 0xa8414784830916 0x10cc21b86490836) (w 0xb9c00c803f0072 0x25c04981ef0a8e 0x6401f834d00da 0xd1c197832d05ce)) (q (w 0x20c04681dd05da 0x1502015c02b007a 0xe60ee822f08a6 0x2ac01b827d0b61) (w 0x1bc415982b1015a 0x10cc21b83150542 0xe40f781dd05ce 0x1cc01581cb0a8e))) (q (q (w 0xae174803d0106 0x112201cc0730d61 0x2e201ec1c30806 0xe440e18055070a) (w 0x18d4015853a807f 0x16bc118402b8656 0x156228822f040e 0x1d7a015c02b0a75)) (q (w 0x104c294855d00ee 0x2360e6810480db 0xf141fb872906fd 0xd1c22a40938866) (w 0x3a204fc02b0432 0x6ac361849106e2 0x10cc15083f70e4a 0x15542a481f9086e)))) (q (q (q (w 0x43433c855c8157 0x157c0e3850d01f6 0x2d60fc8436815b 0x2941e9802905e9) (w 0x104c06180770d22 0x3861fb81aa818f 0x39e04f832b0079 0x14a2046c1cf0119)) (q (w 0xa3a075c53508be 0x6402d80c70532 0x39a02dc2e905ce 0x27c20b40fd811a) (w 0xcb402d832b01d6 0x16e07e802b065e 0x2ac02d81d501cd 0xba4173801901fa))) (q (q (w 0x1a8202dc02b000a 0x7dc255409f877e 0x2340df40ab83e2 0x14bc03f855881cf) (w 0x8ec02286f081fb 0x14ca022c2e700b6 0x3641c6837f077e 0xf140d582b3056e)) (q (w 0xfd405a81f90de2 0x3ac294853107ee 0xac173823300b6 0x11408280e70826) (w 0x24413e868881ff 0xacc15882f50136 0x16c07f80770de2 0xba420982e70032)))))) (q (q (q (q (q (w 0x13ec26040ff808a 0x92435c806d0203 0xbd434881008237 0x2d4294855b0236) (w 0x16c02280ff0542 0xba420982e70032 0x11608280e70056 0x114145805b0075)) (q (w 0x157430986f48077 0x92417786b900da 0x5741c9406d8ab6 0x5dc1f484e9044e) (w 0x57c2e6827d07f6 0x26c04886f508c6 0x1b417a86910132 0x3ac03b807f0076))) (q (q (w 0xa3414583150e6e 0x641688105008a 0xac174841305ce 0x384219403b81ce) (w 0x1722036c371008b 0x9f42a640998a1a 0xdfc0138553077a 0xadc06c82f5071a)) (q (w 0x1bc40d582b30562 0x79c00383f707ea 0x7e41e282a10866 0x8cc2a48551016a) (w 0x39c01d8099012e 0x16c174841305ce 0x2b204dc0050056 0x75401580e70656)))) (q (q (q (w 0x22a04dc03b0136 0xbd424a802709a2 0x6ac15982b101d2 0x1c1fb86f10d86) (w 0x7e4150843303ce 0x25c04c809b016a 0xb9c00c80e70076 0xac002841305d2)) (q (w 0x1462003c54700b6 0xd841bb402b817e 0xba4039802e8077 0x2340cb840d0656) (w 0x17b4292402f800e 0x22e067854080b7 0x146204cc05b05d1 0xd5c16b809b8196))) (q (q (w 0xfc29b40ad817a 0x2b4039832b0b76 0x26600282e90132 0x2b617486ab01f9) (w 0x153c0ea808b007d 0x1d2c039832b000a 0xcac04c80ad05d2 0x31a003c02f000e)) (q (w 0x39c29c402f80fa 0x1c19185408133 0x6bc0c8870a815b 0xfc41b8836902ee) (w 0xf6c295814307d6 0x107c28b844d08a2 0xcac17582570a6a 0xd24190805b065e))))) (q (q (q (q (w 0x2640d180070622 0x6c410f82a2817f 0x4c00d80df014e 0xa7c18886510962) (w 0x14bc07e841305d6 0x2640d18007017e 0x7c436340bf815a 0xd8422e8193035a)) (q (w 0x50a063c2eb047a 0x4341ed85450c42 0x107c0e3844d01f6 0xc8429b85470b76) (w 0x14209832f0692 0x2b400383110656 0xa5405b40df817e 0x4340cf816d07ce))) (q (q (w 0x70c22681370272 0x75420f85d5038e 0x142a780bf0656 0x2b605680df0b06) (w 0xa7c27d850f05d5 0x2de18886f10662 0x74405fc4530079 0x414195853b01bf)) (q (w 0x123407440e1815a 0x10c422b8371028e 0x6b40d883f70036 0x1fc048808f0d36) (w 0x18e429280e7800a 0x1bc415980e103f2 0x2b41a380990622 0x802070c007064a)))) (q (q (q (w 0x3240c880650282 0x6bc0d884bd0916 0x6c00a84f1014e 0xac415c84d70026) (w 0x194400080b705d6 0x264003841300fe 0x59200ac0ad068e 0x7dc24c84610206)) (q (w 0x6441c6821f043a 0xacc15c82b709da 0x29c0d786ef0362 0x6c00084b1064e) (w 0x54328829f0026 0x3843a9807f05d6 0x1c18880050826 0x605683470132))) (q (q (w 0xd1c1c480df0ad5 0x16a405f853a800f 0x19606b853a802b 0x4002832b0029) (w 0xd1c0454015815a 0x70c03986ae816f 0x2dc19581f9007e 0xfe00285bb0a6e)) (q (w 0xfc05bc74b0a8d 0x40568099002a 0x103c07987208003 0xfe0c0852a802b) (w 0x6401687390cf9 0x1a417382f106a6 0x66209861505d2 0x155a034c1bf0a71)))))))) (q (q (q (q (q (q (q (w 0x414034808d03a2 0x1a4411082ea811b 0xabc332402f805e 0x30c017c02f06aa) (w 0x23430a82f10a4a 0x6600084130032 0x2360d1805b0db5 0x2b611681890ba9)) (q (w 0x1144056820f0ba9 0x1a3c29380bf8a6a 0x41400280d1011a 0x2fc29540c98346) (w 0x137c3628354817f 0x29c00986910d16 0xbc40488217017a 0x151a068c08f0826))) (q (q (w 0x6c34540df80aa 0x63c08685eb0ad2 0x34406f81c3038e 0x1fc30a809105d6) (w 0xc740828413017e 0x6406483210646 0x1a2c2b440bf8002 0x15842d383c1047a)) (q (w 0x29c060851a81a3 0x344142803700ae 0x38c12481d10ac2 0x23c17582f10466) (w 0x149c30a807f0122 0x32418e8321017e 0x41400080050826 0x641a382ed0616)))) (q (q (q (w 0xb420e82e8817f 0x32630a841305e2 0x3462098237070d 0x1494061802f0d1d) (w 0x6405f861505e2 0xba200cc0010826 0x2f43744017802e 0xbb4174807306a6)) (q (w 0x142938083068e 0xb5c28c402f812e 0x15405e80d506aa 0x14dc04b85270a8e) (w 0xbc191853b000a 0x1aea017c0010032 0x104c1c3824b01a2 0x32400b40558646))) (q (q (w 0x1a62dc8068802f 0x19fa05fc019000a 0x31c24240c9868a 0xfc415a861b09ca) (w 0xb41a786bf043e 0xbac1908323063a 0xf0c063854281a3 0xb2415782830c36)) (q (w 0x8cc068835501ba 0xc74124846505d6 0x14f402c83210646 0xbc430a802d00aa) (w 0xbc00b80bf0826 0x20c00c80970002 0x6612482f0802f 0x12ca017c1f901cd))))) (q (q (q (q (w 0x25c20e40558036 0x10c41b884b2817f 0xfdc0c9801b01c6 0x79c0d681b105d6) (w 0xb40fc80bf018f 0x34600b8540817f 0x149205dc2d50175 0x10ac10a40d580fe)) (q (w 0x94a06ec1ad035e 0x6b40d780dd0036 0x74429d40dd8826 0xc7c06e818f0386) (w 0x35417582e9002e 0x1a06ec099020a 0x34408280dd0676 0x1e000841305e2))) (q (q (w 0x7e4017841d018d 0x1fc20e402f805a 0x185420982f1005a 0x1672063c0990002) (w 0x1ae42c440dd8816 0xbc05b40df8c56 0x1c30a841305e2 0x1e000809901a2)) (q (w 0x14ec22981890461 0x16a403285370baa 0x1600380d1000a 0x16418381d50161) (w 0x7bc06e402f8a7a 0x37c18d86bf07de 0xbc137824f046e 0xba40168249012e)))) (q (q (q (w 0x2fc045808305d6 0x430a841305e2 0x31c00b80d1000e 0x712000c099000a) (w 0x10142d54005832e 0x4b2003c3c1038a 0x3cc35a83c30b5e 0x43c1df8128802f)) (q (w 0x20e20281c8805f 0x92003c5c7000d 0x22e1bf802582aa 0x1b5a04cc0f10bdd) (w 0x2fe1c0837d0042 0x6d40cc80ed0279 0x6414240c78372 0x3d4121837e8033))) (q (q (w 0x3d412180250786 0x6e00d82ea804b 0x346192831f0905 0x1a1a06ec36d05d5) (w 0xb5c1f840df8182 0x6bc00d84b281c3 0x674301859281c7 0xf0c34e40e78382)) (q (w 0x6bc0fb80e881d7 0x1540d840fd835a 0x744056405585d6 0x3fe1fc838c815b) (w 0x107c22382c50a2d 0x40e0b581c68203 0x41612180f90701 0x153208dc3b70d01)))))) (q (q (q (q (q (w 0xedc29b411d876e 0x4862d7812a823f 0x145c0808317052d 0x102c2cc843f0552) (w 0xf94341411b8236 0x15fa08dc11b0c4e 0xf941cf41238762 0x4ce1db8552825f)) (q (w 0x4d612180f5013d 0x20a0c16707cd 0x46c0994143876e 0xbac11086888237) (w 0xeac056811a8267 0x7442e040ad8002 0x5141d5811a828b 0x2b605680010c4e))) (q (q (w 0x2b208dc3ab0b09 0x42409740ad88a2 0x9041bd4109827a 0x10241708297025f) (w 0x26412f81090342 0x3ac1b28135001e 0xeac2b385690816 0xed42b0841f0762)) (q (w 0x41d283b70a96 0xf9c22c40ad815a 0x5560c8848281d7 0x722075c10101d5) (w 0x5dc055415f8222 0x5961f2860c8157 0xb8a0b3c3dd0e55 0x119c0f680710632)))) (q (q (q (w 0xc0419a4071833a 0x21e0cb808682db 0x412002c1cd0009 0x75c00b4105881e) (w 0x960298024802f 0x4c20b8c4150ebd 0x110421f41318052 0x5d6061852482e7)) (q (w 0xd94038815f0279 0x103420f81650ba2 0x5e61b286cf032e 0x472099c08f0265) (w 0x47c000411d876a 0x5fe20281c282fb 0x10342e883d70279 0x6661d885428303))) (q (q (w 0xec408d41a18002 0x6960ce81088237 0x6940d3c10d0391 0x41d283650132) (w 0x4ca0d2c1a102fa 0x14cc2ed80c30122 0xbac20982e9053e 0x40d283b50756)) (q (w 0x2b605681a106ce 0x1604071810d08e9 0xed42ed8091011e 0x2b42ac852f0756) (w 0x6841b3817d0002 0x26202dc05b0826 0x6840ea85d502fe 0x16c0be8001074a))))) (q (q (q (q (w 0x19dc0c0405b8e96 0x3cc1bf843b087a 0x5410881cd032e 0x6840be83a50be2) (w 0x16c01c800100b6 0x15ca00ac17d0342 0x2ac11340398756 0x43436f405b844a)) (q (w 0x2ae1ff81c88133 0x722056c01306ed 0x6440d64133833a 0x6c409f82288303) (w 0xa4386413f83ee 0xa617982f5065e 0x6460eb80ed036d 0x2b201cc3b50071))) (q (q (w 0x14ca03dc07b01ca 0xeac2a240ad8756 0x6961d5856881cb 0xf9a0dac3b10acd) (w 0x5ac1cd81b78582 0x112c20082ab05fe 0xc0417b41bb8892 0x7163038401066e)) (q (w 0x19ea0e5c30d05f9 0xee438941d3878a 0x9c020873483ab 0x10605080a7035a) (w 0x72202ac19300a9 0x42b14035806a 0x12b428483d083b3 0xfdc0e9837e83c7)))) (q (q (q (w 0x7e40d881ad01b2 0x7960fc822283a7 0x1b620f4c30306bd 0x7b605c82c3058e) (w 0x7b203cc0790e8d 0xcdc0f441ed8682 0xed400041e988a6 0x7fe11a82e683ef)) (q (w 0x8061e382370bcd 0xd720ffc32503fd 0xe3c140420781ae 0x1b54063420f86c2) (w 0x60c0f240c78372 0x84e1fb860e8373 0x74408686e50241 0x111c0a0822c842b))) (q (q (w 0x85e18282f88283 0xaf415d84450b21 0x4062288100843b 0x17d210fc40705fd) (w 0x108c2244221846a 0x92439f81c88447 0x8ae17c82fd080e 0x8b613582bf0cdd)) (q (w 0xf62117c2650139 0x6cc1c0837d054e 0xd9403881bf0412 0xb7c2008139081e) (w 0x103c1b281970d9a 0xa5a038c1390276 0x2fc204825f0846 0xa9c0a981bd00de))))))) (q (q (q (q (w 0x4f407b838106fa 0x103c0cb83650222 0x6f2037c65d00e2 0x103c07b837d02a6) (w 0x8c117824680e3 0xf642e7837d01f2 0x175c20482e30526 0x1bc207819706ca)) (q (w 0x8bc007413982f2 0x1c41c08021017e 0x103c0cb836501ee 0x57c09c807180de) (w 0x10c13d40f7832e 0x276134809c8087 0x6f41be820907b1 0x3c0108023048a))) (q (q (w 0x3a010c40f06ca 0x4f4010838101f2 0x65c1d0811100e2 0x3dc04e806f081e) (w 0x10e41ec402186ca 0x6f414b82dd0812 0xe041be80bf048a 0x65c038800f01f2)) (q (w 0xd9404e806f081e 0x3dc010826704c2 0x8e16f86e08043 0x1be01083990cb9) (w 0xb7c30287010619 0x14b431285fe80e3 0x60c000819700e2 0x841de83a50c5e)))) (q (q (q (w 0x1864007406f80de 0x1c60cb8087039e 0x72407d85ff0a49 0x1bc0388183032e) (w 0x841de853c80df 0xefc29b406f80de 0x9fc037802100e3 0x1be00a852c8043)) (q (w 0x59407881330279 0x14fa043c3bf013e 0x99408e809d8002 0x42204fc00f04d2) (w 0xa9c0ce837d01e2 0xefc1b280870392 0xa5c089809f0156 0xa742414087801e))) (q (q (w 0x8a4112843702b2 0x4ba04fc69705a2 0x82c0c840bf8816 0x3e606b81e881ef) (w 0x802084c33f0439 0x77405841118762 0x35e06b830700b2 0x47a089c3b70aa9)) (q (w 0x22406bc00101ae 0x31c1fe83a08113 0x171409082050112 0x5c08d8265021e) (w 0x41d2800f009a 0x4d83ae 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,852055),(2,15503630505),(3,1040442027190591620),(5,12080840853),(8,10805051408),(10,2072663),(11,8449514115399096279176),(12,574469467639149535461542445143),(13,2483191813),(14,972878685320454277),(15,8560262142083443769477),(16,15504023733),(17,9335151503865355321491),(18,9298190447976543060101),(20,2393576902318572510996707028312068),(21,79169199546393),(23,69823915520285844989608071),(24,1035923583082487951),(25,1035941177416278159),(26,13356122247),(28,15436677225),(29,468430992873914404),(30,17181687992),(31,684615317376630808),(32,25994598616594405698773012),(33,328801260268757017),(34,563000534983155748),(37,7969898764533436194951),(38,557133773322115215723607392343),(42,30225802091757461666168838),(45,1819489987746766880),(50,123705863905344),(52,10268082216),(53,4612154448320481951797),(54,37782953708079374922121269),(55,139102583455768),(56,128108608659496),(60,218256615055366),(61,31435797993665150559920133),(65,1859750),(66,1031423831812808851),(67,69823915673428575634210948),(69,623991905946860888497117528197),(70,83571273113653),(73,574473396463276071850569334837),(74,387322213545590788),(76,70126220951341722898866310),(77,10805780496),(78,1753192),(79,309512818435974972918651650080),(85,2007206),(86,126454038601752),(89,68009493773195773224362132),(90,563009333223759925),(91,1843324),(93,495453138514878481),(95,9335097462319832735945),(98,55617266090229096470249509),(100,1153058958997184686),(104,4612104896077579534380),(106,10200981525),(107,1013420430030217303),(110,55531981283348),(111,53332488167441),(112,495453140125351953),(113,30225802060230612926742534),(114,1884265),(115,1044962119492403366),(117,140754468782254),(123,9002880402216092803241),(124,1013428127618572441),(126,722987208486467894123423760388),(127,4353927054535982366771),(128,16980238529),(129,16040525999),(130,8560320698774204096645),(132,1153040266292764879),(136,68726255329340),(137,138549740404841),(140,2662693),(141,15436906601),(142,13423149161),(143,1376361),(145,125359358812256),(152,3689691127350883926025),(154,9003051565391755419781),(159,292763115857379348),(160,77380476863314298903429304),(161,712745),(162,12953444521),(170,27203708975707367282163756),(176,524340),(178,127558852845743),(179,4095641104608263618604),(180,1035949972032651424),(182,1040455223679312073),(184,15089900570886466060292),(185,9445872513900344877244),(186,83569393803297),(189,1837521980321546272),(190,1376343),(191,1859768),(192,32989308690452),(202,137454390329504),(204,1867881),(208,1867863),(210,126456722956352),(211,15503605929),(218,125357211328576),(219,131407076188334),(220,562985691710398505),(221,17181688023),(226,1013428127148851393),(229,8265141262350078754968),(233,70126147029208501911461908),(234,495449290224042025),(236,117660629925952),(241,37480722248663321169739820),(242,562985691710398512),(243,8389353532),(245,6510305348),(246,14430101664),(251,712777),(255,8389238857),(259,8302034753247350628505),(263,35667149065325183559393312),(265,68726255222835),(266,1044962120096358536),(267,999917328870744217),(271,122060220711091),(272,6510190665),(273,17181688027),(277,67103352950390560176013415),(278,1126017568010199174),(279,1044962122311213191),(294,531481387455864905),(300,8412530502476195242009),(305,999917878962102407),(316,3837359659931050475552),(323,13466573575556983988228),(341,2056358),(381,118761685926095),(409,427891448395448396),(412,123709555400902),(447,1062977070777794724),(455,4353900032388126728239),(458,1076488417469587590),(465,8523413684433733386406),(470,123709488111800),(471,126457259827241),(473,68726389776457),(528,6510190624),(558,218254266122244),(560,213858904293420),(563,1126034062429536443),(568,3318025),(569,1253428),(570,1359923),(577,3320765255823988736044),(584,3252517),(595,217707194990636),(596,213861052039244),(602,1581108),(606,3350845),(610,34638508965932),(640,125356406022196),(641,15302459497),(642,3285357),(645,138553766936681),(654,109960827248721),(696,4575067281746565644332),(711,32989308690457),(713,1071984270166614182),(717,113260906021007),(720,139102986444981),(722,60480052396080),(726,123709555400851),(729,5132068673494926748087891515539488),(731,1507475),(733,12416393256),(734,125354526973976),(735,101166210924676),(737,14161477798),(743,76171329691790631067287748),(745,30226466255621554296102916),(747,16845750444),(750,12349456556),(751,1098981675520925860),(753,563000535318700052),(754,563000535318700057),(755,4612172464368527114300),(757,29140413874201),(760,1613844),(761,105559626096665),(763,1040437078246555688),(765,68727664451629),(767,328789163828887577),(768,3837251556495415623705),(770,118761685827731),(771,137454054727873),(772,17181917409),(776,1126026915335430311),(778,6308945942),(782,131403989008559),(783,1153060605177249967),(786,1458215),(789,1135032463845720133),(792,35738154770464),(793,16980304065),(794,16980361409),(795,37480722248671019093557292),(796,5839044630),(799,1139544861982597308),(802,16980361327),(803,563007134804746276),(807,22542136057861),(813,27203708975691972105781252),(814,1482918),(816,1135044560085041344),(817,122060287959219),(824,8389402692),(825,981902929958609095),(826,1040453574210543817),(829,563017030878896181),(833,16980492481),(834,53332622778400),(835,53332488224785),(839,6174449689),(840,1842020078028251140),(842,161084493905996),(844,6376087572),(847,138003609223383),(850,14698610903),(851,15503532185),(852,1728696),(854,16980386007),(857,1728678),(858,1031430430090764457),(860,127008962560169),(862,12953370777),(864,1013431976379072665),(865,563000534513369133),(868,123709488152729),(869,1482921),(873,76473782561597640269111313),(877,8389402644),(885,436884902009765913),(895,137454457438383),(900,999917878961823879),(903,53332622811168),(905,495453140125556784),(908,122060287959187),(909,12953469081),(910,14161551513),(914,1783478785128718412),(915,1035941177416278183),(918,2007224),(919,563003284097769497),(920,68725986730009),(921,6778593300),(929,68727664812092),(930,121502545084448),(933,2072801),(938,57180980633648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2051460,get4 s2051460 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2051460 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4f2044c3ab0b11 0x103c35a80f7028a 0x136026819b0342 0x13402980170341) (w 0x28c0988638802f 0x13617582e9053e 0x2e00b80d70015 0x185400182b30ba5)) (q (w 0x157a001c639009a 0x200bc53500fe 0x744003404d81ca 0x85408d4007809a) (w 0x540038053004a 0x47c0058001074a 0x17c40e940078002 0xe94051c07f0017))) (q (q (w 0xe9400540c78002 0x24c05a400b8002 0x24e0fc823305ca 0x214082802f001d) (w 0xe9429c81db01e6 0x5f4000836500b2 0x16ec059402f809a 0x151c29d800b00e6)) (q (w 0x45c00a8007005e 0x33c000819902fa 0x142c0108088805f 0x38a026c001002a) (w 0x244047808588ea 0x1ae4086824905ea 0xd9c026855f002e 0x429a850b0112)))) (q (q (q (w 0x5e209801504de 0x24404785f70109 0xa7c18f852b0006 0x45c17582e90016) (w 0x67c0e4400b86ce 0xd94086822f001e 0xe940058073004a 0xbc00b826f0002)) (q (w 0x2e00a800702fa 0x2c0d280c70159 0x5f401780170002 0x244001400b800e) (w 0xbac14f836f00aa 0x17940f381b1035a 0x6d42de81f900fe 0x5c13780010016))) (q (q (w 0xe003817d005e 0xc28080050235 0x3a001c00102fa 0x69c1ff819f026a) (w 0xe940728365045e 0xe001817d0002 0x2640068009010d 0xa4c14883650d72)) (q (w 0x2e1da8574800f 0x47428180070071 0xbb400083a50006 0x91c05585ce800f) (w 0xd9408680990012 0x4742818039000e 0x41d2801505da 0xc4421940038006))))) (q (q (q (q (w 0xc2b140078832 0x360f183ea8013 0xe4a00bc0150af5 0x19d2012c15d02c6) (w 0x1c9400c402f860a 0x4c190845d0aea 0x23c048803704ee 0x8cc05080a705d2)) (q (w 0x25c18583a505d6 0x160c209800105da 0xc7432d40198006 0xbcc1a9802d055e) (w 0x160c178870f06aa 0xa2016c07d0006 0x5c4052863904ea 0x5ec20980010d22))) (q (q (w 0x1dc016832f065a 0xc2c1801900fa 0x15c10a40198826 0xe94044800b0226) (w 0x15ac06085230002 0xc2c180190186 0x435380888017 0x4089800b0a6a)) (q (w 0x12a00cc57d0017 0xc0c2d64029860a 0x4f42eb8466805b 0xcdc22981ba8097) (w 0x15630882fe809b 0xd5a03bc41f08a9 0x56c1c94085813e 0x94113808782ae)))) (q (q (q (w 0x1c7410b40258822 0xce1618032811f 0x14e2048c3b10af1 0xcf41114099841a) (w 0x63c0f781ac813f 0x742db800e814b 0x15ea00ec3050052 0x14fa014c4130822)) (q (w 0x42bb40038006 0x2ce00a85768157 0x19ea060c1f10b1d 0x14fa063c1ad07ee) (w 0x96429c40cf802a 0xf1c062864681af 0x542b140c58646 0x3de16d829681c7))) (q (q (w 0x179c0d682e5086d 0xfcc14d8166820b 0x84c082410f87da 0x3742f54105878e) (w 0x6b206ec07f07f2 0x8a40ac813f02aa 0x114c0844113844a 0x17cc050410981f2)) (q (w 0x3b60768538823b 0x14e208fc40d0a71 0x73429c412183ae 0x4c60cb8538825f) (w 0x77a079c0f30a71 0x84429c41338346 0x4e62ef8538826b 0x14e20a2c5a10a71)))))) (q (q (q (q (q (w 0x197429c41538d96 0x16002853882ab 0x14e2010c0210a71 0x4c17540c5818a) (w 0x20400d81b08027 0x55e00185768037 0x1de22680770895 0xf9a07bc2d901ed)) (q (w 0xe5c00f41598c3a 0x1004384800f089a 0x7e13082f705be 0x35a005c0150015) (w 0xc0419c415b8042 0xa94103415d84c2 0x142207cc33701f2 0xc8c0ab415f897a))) (q (q (w 0x178c049867082af 0x1a5407440938646 0xc0407b801e82c7 0xfaa00fc16d066e) (w 0xc0c17c40f7859a 0xd440bb875482db 0x123423084a90596 0x11411083a501d2)) (q (w 0x1d0c20c841b0126 0x178c04081f906ce 0x5c41fb86c282e3 0x19c20b8c1f90e86) (w 0xc8c0fc80b500da 0x2d60ee853680db 0x6aa082c1f90209 0x1e4074825501fe)))) (q (q (q (w 0x151a03cc4910102 0x1cc0e940818646 0x4b6096853681ff 0x2640a282a90c7d) (w 0x3cc29b4179823e 0x5ee1d5800081e7 0x14da024c0490a6d 0xc0c08441298252)) (q (w 0x5f623981748213 0x4c419d815302d1 0x11cc0be852f017a 0x54c030803082d3) (w 0xac0e4833b0172 0x15040b480bd0262 0x1502015c1690186 0x54e001803182ea))) (q (q (w 0x54c00f86010a79 0xc429283b70306 0x14dc09881c901f6 0x16239802b000a) (w 0x3200fc41f02e5 0x9e415b8177046e 0x10419981f10eaa 0xb4c0618355027e)) (q (w 0x361da807f0002 0x3e2015c7310015 0x7e406340418606 0x4e03e8012818f) (w 0x14da03ec1890a6d 0x3bc29b40f98316 0x3b6076853681df 0x14da0a9c1870a6d))))) (q (q (q (q (w 0xf0c29b4169831a 0x5d61e0853682e7 0x14da0bec1d10a6d 0x15c29b41218242) (w 0x16602c853680af 0x14da028c0510a6d 0x4bc29b404f809e 0x41e0838536825f)) (q (w 0x14da086c10d0a6d 0x3d429b40f181e2 0x14e029853681eb 0x14da085c10b0a6d) (w 0x4ac29b4125824a 0x49e09385368257 0x4ca08ac1170229 0x4341d04117822e))) (q (q (w 0x4c409781c28267 0xac40038084830f 0x16fa003c35306ae 0x4a2042c5bb00a2) (w 0x702094c5bb00b2 0x54c2ee418982fa 0x13c033418b80fa 0x3a027c05d01f2)) (q (w 0x100c02a405d8216 0x19e38e86bd0e36 0x3c05c804f00c5 0xb0408b835904d2) (w 0x5b417c82ff06b6 0x1984304844d0096 0x1014203819f0dfe 0x7240aa82ab07fe)))) (q (q (q (w 0x84315404f838e 0x15d40e18043022e 0x15412482610806 0x14d4027810d05fe) (w 0xc042ff85748043 0x11341cd818305fa 0x14d401084010cc2 0x15ac027810d01f6)) (q (w 0x11341cd86c08043 0xe6c03b40438cc2 0x10c200816d05fe 0xbfa010c04f0042) (w 0x65405c84010066 0x3d4121808a8067 0x18e0868188809f 0x3da02fc05f0229))) (q (q (w 0x3bc092408b87ba 0x3ee08581c681ef 0x1d603a8193035d 0x1c9a085c10b0d79) (w 0x41c09e4115857e 0x4960e1819d038e 0x3da09ec19f0e35 0x12c007807d00a2)) (q (w 0xffc2028407033e 0x2d4031810b021a 0x2d60fa818080fb 0xe8c1cf81750459) (w 0x4ec1f28403080a 0x18c085810d026e 0x18e176814300fa 0x403183ab0b01))))))) (q (q (q (q (q (q (w 0x434064844880c7 0x70c0e381370806 0x11540a185bb024a 0x18e03182ed0166) (w 0x72a03ec6330165 0x45438c40c984da 0x2a4042800f0c0a 0xa5a042c04900a2)) (q (w 0x17a020c09f0082 0x100c0ac405f80c2 0x5f4303844b04c2 0x652030c337038a) (w 0x16ec0bf40a98686 0xf54078837c81ef 0x67c01141158816 0x124028800e8047))) (q (q (w 0x53c0a8812c8093 0x115420f80a880a3 0x3ec1ca821e8277 0x107c1a181c3089a) (w 0x1720a7c5bb08aa 0x1d1202ec1c701de 0x53407c84430a3a 0x107c011805d025a)) (q (w 0x3dc396812500a2 0x1cca011c5bb08aa 0x4b40b782290352 0x15fc11b803b01b2) (w 0x454011856f0aca 0x115401c80f7029e 0x21405e85bb024a 0x1154067813b0a8a)))) (q (q (q (w 0xee07681388047 0x32011c02300d1 0xd4064400d8d32 0x113417e84070582) (w 0x107c01ac34305f2 0x1760118455061a 0x1a14210807f0019 0x109c00a80c30ada)) (q (w 0x2cc0ec800d80de 0x8c22a803900ba 0x4bc09a803a8047 0x8c0978125023e) (w 0x4dc075402388aa 0xee01185bb024a 0x8c2dd83430079 0x12441fc80fc807b))) (q (q (w 0x120c253824d00f2 0x5c42bc405d82ce 0x4191806d0ada 0x76400c803900d3) (w 0x18c2bb406d8072 0xec01e806d00df 0xd0c0dd403b88e6 0x62011c023007b)) (q (w 0xe40ec800d00d2 0xec01c80230156 0x2ec290400d830e 0x65422680cb07b6) (w 0x8e03185770686 0x1e0fc8323000d 0xee1a1869f0069 0xcdc0b685bb0d51))))) (q (q (q (q (w 0x18c3a5801880c7 0x16ec0584069801a 0x2f4156811280db 0x2bc058872700e6) (w 0x7fc364816d0b86 0xcdc0fc81e70b76 0xc01680490606 0x1b2034c069001a)) (q (w 0xb4024830300ca 0xb600680690012 0x172024c0b70019 0x6b41e683f9071e) (w 0x7e40f380b5018e 0x5dc1f083f080cb 0x12342548461059a 0x31c0d8814701d2))) (q (q (w 0x4440ff807f0182 0x1a60fc81e70a66 0x19402e817703c9 0x1ccc0d881ff028e) (w 0x79c06a80b5018e 0x7e400d841103f2 0x1240fc801b00d2 0x58a024c039005a)) (q (w 0xfdc1fc85fb049a 0x6c0f381ad0362 0x10b4174405d83fe 0x9c417540658116) (w 0x59c08783eb010e 0x1a3c18f842d01a2 0x2d402e81fd00ca 0x1ab42b583b303fe)))) (q (q (q (w 0x15a4295841100fe 0x3401680490012 0x260c3853d0072 0x241a180cd0065) (w 0x70c2018034801b 0x34186800902fa 0x62004c009009a 0xe404e400d819e)) (q (w 0x1b4c04d40098012 0x151c20f85bb0e5a 0x16403680bd000e 0x14ec2a08009060a) (w 0x19cc302800e800f 0x3c41bf82410486 0x1a94028811b060a 0xe942dd80fb024a))) (q (q (w 0x241828059000e 0xfc415785d2800f 0x131410d820f004a 0x61407040258822) (w 0xce22a803c805b 0xc74238802500b5 0xba402381ad05d6 0xf6c04a802d0326)) (q (w 0x11342108013004e 0x1514053813f0182 0x354292811d0062 0x9bc1a18033083e) (w 0x1c004853b05da 0x18c003c0e50a82 0x13c12180fe8027 0x14c4007817300a6)))))) (q (q (q (q (q (w 0x14d408282630e32 0x8fc08c80e8804b 0xbac192814706e2 0x1794063801b0362) (w 0x151c00dc07f03f2 0xc0419b826f004a 0x74c04440258d5a 0x1c6400786ad0486)) (q (w 0xe94180833704c6 0x24056807f0236 0x240038013004a 0x24c2c440078a76) (w 0x46c1d58581002e 0x14ba009c09d074a 0x2cc03785830036 0xc0038012802f))) (q (q (w 0x1e0c3853b000e 0x314009c0730db5 0xb60408352804b 0x111c0a9816b0255) (w 0xc6228841f01d6 0x102c04f801f052d 0xba200fc4510202 0x5ec2bb40358102)) (q (w 0xb42a040398b02 0x2f419583e70d06 0x7404782fb020e 0x24182871d0d7a) (w 0x187a00ec00702fa 0x4040758141014a 0xd4016c451083e 0x5f400e854101aa)))) (q (q (q (w 0x974030401d800e 0x2400e8453038a 0x4c027401d800e 0x42c018800f0032) (w 0xe40be8059027a 0x240b9801d000e 0x1b6c01680188027 0x5f4009852d00fe)) (q (w 0x7400080070072 0x40ab806a8027 0x40098579001a 0x4b2009c01d0072) (w 0x42c00780f50316 0x3e0be8059027a 0x15ec007802b0159 0x4c1d283ab0236))) (q (q (w 0x7400480070072 0x7a007c01d0006 0x15c09640138132 0x37c28c401d82d2) (w 0x742a080810a4a 0x240b980f30026 0x1c007812108e6 0x51404f83288013)) (q (w 0x150a00ec45102f2 0x3c0908547004a 0x2400e8541000e 0xeb40728007001e) (w 0x1e003800f0242 0x1e00380e50139 0x262b083b503b1 0x149408685bb038d))))) (q (q (q (q (w 0x12a00ec007001f 0xd9420581150d66 0x7e086807102ca 0xc341a186630391) (w 0x1c086801d012e 0x96397800c803b 0x942b781f70aed 0x1c00e8009001e)) (q (w 0x150c08285468013 0x1c40518020803b 0xcdc003801f001e 0x1ab429a400f8012) (w 0x109c00e401f80c6 0x6b200ec503003e 0x1d2c01081f908ea 0xcdc007801d00fe))) (q (q (w 0x14ec0048007021a 0x4ca004c0090006 0x9840ba810d0106 0x32007c0070012) (w 0x5c00381750126 0x36007800904de 0x4a4095814b01cd 0x4340ba80590b76)) (q (w 0x400685bc802f 0x2400b800f0a5a 0x3e4025401d800e 0x1b4c1f281270a3e) (w 0x1014203859301b2 0x2540e4807507fe 0x28420f8037004e 0x37400c807b014e)))) (q (q (q (w 0x15dc2bc801b0186 0x1fc003810d0002 0x1cbc00580908003 0x7400680010246) (w 0x1c004817504de 0x5c2954001801e 0x1594071856b0e62 0x1c004800f0002)) (q (w 0x240ae80028003 0x71a000c001000e 0x4003817d021a 0x109c0194001830e) (w 0x26081844c800f 0x70c22681b7043d 0x60c32281d48017 0x3e29e8343001b))) (q (q (w 0x107c00780230add 0xea007c001075e 0x8aa007c00f061a 0x10441a1844d07b6) (w 0x41db8305083e 0x2a007c545001e 0x3c08b83430012 0x14fc20f82190002)) (q (w 0x8640194009802a 0x15ec1c784c48017 0xa41db81430372 0x10cc06d83f50836) (w 0x6419181f9008a 0x2e00480010016 0x1154005803d0071 0x14ea004c2190012)))))))) (q (q (q (q (q (w 0x5429f80090c66 0xaac02f859a8017 0x3e05481ed0172 0x3c05e86870021) (w 0xd0c00085470646 0x50c29f800b0012 0x1f42b240098002 0x2600485408017)) (q (w 0x4608484530081 0x2400ac6ad0a8d 0x18c405e800e802f 0x5c29d833703f2) (w 0x2200bc0090002 0x2200bc017009a 0x2001c0170006 0x14ec29e8541001a))) (q (q (w 0xd0c001802f0c6a 0x3610c80208013 0xd0c00680670ad5 0xca004c0030012) (w 0x241a1842700ce 0x101c02a40098006 0x45c0e1800d838e 0x151c1a1841f0c66)) (q (w 0x23400480010006 0x722004c5410012 0x5b420084070086 0xc3568011066e) (w 0x100c00640118012 0xcdc10c81170386 0x13429d400d8002 0x440048003001a)))) (q (q (q (w 0xd941de80be8007 0x40a1853e8013 0x11cc001c003001b 0xf440af82028023) (w 0x11341ed83ed0292 0x18c4210822703c2 0x35c29240178306 0x1400b83670033)) (q (w 0x41db801105da 0xf4200bc41f0006 0x80c10784b90a0a 0xfb414e81490ae2) (w 0x78422683db0b4a 0x60c1db8631044e 0x107c00080050822 0xd0c00b85810006))) (q (q (w 0xf4414381ea802f 0xfb416781490c6e 0x112a00dc5a50e26 0x108400d83db0686) (w 0x30c375864f06ce 0x14d42c4845501ae 0x8640c180170b06 0x41db82ed0006)) (q (w 0x4c29d40178022 0x4401f82ed01ae 0x2c00b80030002 0x12d42b5400b802e) (w 0x2e00180170016 0xa5c29e80090031 0xc6c1a98333061e 0xf8c1f683c50886))))) (q (q (q (w 0x1dc16982cf07b6 0x18c421081ef0b66 0x864005801105da 0x47c00083b70306) (w 0xc002841f0006 0x140ad803e800b 0x4417680030002 0x162a083430016)) (q (w 0x142c1815b0a69 0xbb400180110016 0x12d400340058002 0x3a002c003000a) (w 0x1e0008005066e 0x60c29e86250c01 0x14940b080098262 0xc0088001076e))) (q (q (w 0x1e002800702ba 0x14941db80090a75 0x34c00080110006 0x12001c007000a) (w 0xf7c1154009802a 0x7ec2a284c50822 0x60c318822703e6 0xcdc004853b076e)) (q (w 0xc1808007017a 0xcdc33a8001000a 0x34c00280030602 0x68005000e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h14 h15 h28 h41 h44 h58 h60 h64 h75 h78 h79 h81 h91 h106 h120 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u42 := (R (R (R Z3950 u14 14) u78 78) u106 106)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u56 := (R (R (R Z3957 u14 14) u78 78) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2051460 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1524 u14 14),(R u121 Z2940 121),(R u1 Z3 1)⟩,⟨(R u42 Z479 42),Z1865,Z3427,(R u42 Z479 42)⟩,⟨Z946,Z2254,Z3773,Z946⟩,⟨Z1199,Z2591,Z4134,Z1199⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1627 u28 28) u160 160),(R u121 Z3138 121),(R u65 Z70 65)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1911 37),Z3506,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u42 Z2340 42),Z3909,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u121 Z1280 121),(R Z2644 u123 123),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z156,Z1750,Z3207,Z156⟩,⟨Z795,(R u101 Z1996 101),Z3608,Z795⟩,⟨(R u21 Z1078 21),(R u79 Z2426 79),(R (R Z3952 u14 14) u78 78),(R u21 Z1078 21)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2683,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z334 79),Z1799,Z3323,(R u79 Z334 79)⟩,⟨Z898,(R u121 Z2109 121),Z3661,Z898⟩,⟨(R u21 Z1142 21),(R u57 Z2490 57),Z4067,(R u21 Z1142 21)⟩,⟨(R u21 Z1449 21),(R u56 Z2816 56),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1533,(R (R u121 Z2945 121) u123 123),(R u65 Z19 65)⟩,⟨(R (R Z507 u78 78) u106 106),(R u37 Z1873 37),Z3470,(R (R Z507 u78 78) u106 106)⟩,⟨Z969,(R (R Z2270 u106 106) u124 124),Z3817,Z969⟩,⟨Z1219,Z2606,Z4152,Z1219⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3166,(R u1 Z92 1)⟩,⟨Z609,(R u101 Z1939 101),Z3522,Z609⟩,⟨Z1039,(R (R Z2377 u78 78) u106 106),Z3923,Z1039⟩,⟨Z1305,(R u60 Z2649 60),Z1305,Z1305⟩⟩,⟨⟨Z175,Z1765,(R u127 (R (R Z3260 u95 95) u123 123) 127),Z175⟩,⟨(R (R Z801 u14 14) u15 15),Z2011,Z3613,(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1085 21),Z2437,Z4017,(R u21 Z1085 21)⟩,⟨(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R u56 Z2766 56),(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z408 1),Z1811,Z3328,(R u1 Z408 1)⟩,⟨(R Z906 u17 17),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3668,(R Z906 u17 17)⟩,⟨(R u85 Z1167 85),Z2547,Z4072,(R u85 Z1167 85)⟩,⟨(R u21 Z1462 21),(R u56 Z2862 56),(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1544,(R u60 (R u57 Z3001 57) 60),(R u1 Z37 1)⟩,⟨Z521,(R u101 Z1889 101),Z3491,Z521⟩,⟨(R u91 Z980 91),(R u37 Z2278 37),Z3868,(R u91 Z980 91)⟩,⟨(R u57 Z1242 57),(R Z2618 u179 179),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1657 u95 95),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z126 65)⟩,⟨(R Z616 u75 75),(R u37 Z1960 37),Z3560,(R Z616 u75 75)⟩,⟨(R u21 Z1046 21),(R (R Z2406 u15 15) u63 63),Z3932,(R u21 Z1046 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u60 (R u56 Z2658 56) 60),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z181,Z1774,(R u127 Z3294 127),Z181⟩,⟨(R u79 Z811 79),(R u56 Z2025 56),Z3639,(R u79 Z811 79)⟩,⟨(R u85 Z1109 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4026,(R u85 Z1109 85)⟩,⟨(R u91 Z1425 91),(R Z2778 u53 53),(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨(R u65 Z450 65),Z1819,Z3357,(R u65 Z450 65)⟩,⟨Z922,(R (R (R Z2191 u41 41) u44 44) u171 171),Z3749,Z922⟩,⟨Z1187,Z2560,Z4106,Z1187⟩,⟨Z1501,(R (R (R u56 Z2884 56) u64 64) u184 184),Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1606,(R u57 Z3111 57),(R u1 Z44 1)⟩,⟨Z566,(R u37 Z1906 37),Z3498,Z566⟩,⟨Z992,(R u101 Z2320 101),(R (R Z3896 u14 14) u78 78),Z992⟩,⟨(R u121 Z1268 121),Z2630,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z148,(R u42 Z1727 42),Z3193,Z148⟩,⟨(R (R u79 (R Z775 u75 75) 79) u95 95),(R u37 Z1973 37),Z3602,(R (R u79 (R Z775 u75 75) 79) u95 95)⟩,⟨(R u85 Z1062 85),(R u79 Z2415 79),(R (R Z3944 u14 14) u78 78),(R u85 Z1062 85)⟩,⟨Z1337,(R u56 Z2666 56),Z1337,Z1337⟩⟩,⟨⟨Z187,(R Z1787 u33 33),Z3318,Z187⟩,⟨Z883,Z2042,Z3645,Z883⟩,⟨(R u21 Z1131 21),Z2478,Z4041,(R u21 Z1131 21)⟩,⟨Z1432,(R (R Z2803 u117 117) u120 120),Z1432,Z1432⟩⟩,⟨⟨(R u42 Z469 42),(R (R Z1839 u44 44) u164 164),Z3415,(R u42 Z469 42)⟩,⟨Z929,(R (R Z2219 u75 75) u123 123),Z3756,Z929⟩,⟨(R u56 Z1192 56),(R (R Z2567 u58 58) u178 178),Z4125,(R u56 Z1192 56)⟩,⟨Z1513,(R u57 Z2927 57),Z1513,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1525 u14 14),(R u121 Z2941 121),(R u1 Z5 1)⟩,⟨(R Z480 u14 14),Z1867,Z3428,(R Z480 u14 14)⟩,⟨(R (R Z960 u17 17) u27 27),Z2256,Z3774,(R (R Z960 u17 17) u27 27)⟩,⟨(R u56 Z1200 56),Z2592,Z4139,(R u56 Z1200 56)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u127 (R u121 Z3143 121) 127),(R u65 Z71 65)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1913 37),Z3517,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u42 Z2341 42),Z3916,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1288,(R Z2646 u123 123),Z1288,Z1288⟩⟩,⟨⟨Z161,Z1754,Z3209,Z161⟩,⟨Z796,(R u101 Z1997 101),Z3609,Z796⟩,⟨(R u21 Z1080 21),(R u127 (R u79 Z2427 79) 127),(R (R Z3953 u14 14) u78 78),(R u21 Z1080 21)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z2689,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨(R Z349 u69 69),Z1800,Z3325,(R Z349 u69 69)⟩,⟨Z899,(R (R Z2112 u97 97) u106 106),Z3663,Z899⟩,⟨(R u21 Z1144 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4069,(R u21 Z1144 21)⟩,⟨(R u21 Z1452 21),(R u127 Z2849 127),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1537,(R u121 Z2977 121),(R u65 Z21 65)⟩,⟨(R (R Z508 u78 78) u106 106),(R u37 Z1875 37),Z3475,(R (R Z508 u78 78) u106 106)⟩,⟨(R u91 Z970 91),(R (R Z2272 u106 106) u124 124),Z3823,(R u91 Z970 91)⟩,⟨Z1220,Z2610,Z1220,Z1220⟩⟩,⟨⟨(R u1 Z102 1),(R Z1653 u95 95),Z3168,(R u1 Z102 1)⟩,⟨(R Z612 u75 75),(R u101 Z1941 101),Z3524,(R Z612 u75 75)⟩,⟨Z1040,Z2382,Z3925,Z1040⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u60 (R u56 Z2652 56) 60),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z176,Z1770,(R u127 (R (R Z3262 u95 95) u123 123) 127),Z176⟩,⟨(R u79 Z808 79),Z2016,Z3632,(R u79 Z808 79)⟩,⟨(R u85 Z1103 85),Z2439,Z4019,(R u85 Z1103 85)⟩,⟨(R u91 Z1421 91),(R u56 Z2767 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨(R u1 Z414 1),(R Z1813 u97 97),Z3351,(R u1 Z414 1)⟩,⟨(R Z908 u17 17),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3670,(R Z908 u17 17)⟩,⟨(R u85 Z1168 85),Z2548,Z4077,(R u85 Z1168 85)⟩,⟨(R Z1470 u157 157),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1576 u15 15) u27 27) u63 63),(R u60 (R u57 Z3002 57) 60),(R u1 Z39 1)⟩,⟨(R (R Z533 u15 15) u27 27),(R u101 Z1891 101),Z3493,(R (R Z533 u15 15) u27 27)⟩,⟨(R u91 Z982 91),(R u37 Z2284 37),Z3870,(R u91 Z982 91)⟩,⟨(R u57 Z1245 57),(R Z2619 u179 179),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z127 65),Z1712,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z127 65)⟩,⟨Z617,(R u37 Z1969 37),Z3598,Z617⟩,⟨(R u21 Z1050 21),(R (R Z2408 u15 15) u63 63),Z3933,(R u21 Z1050 21)⟩,⟨Z1325,Z2663,Z1325,Z1325⟩⟩,⟨⟨Z183,Z1782,(R u127 Z3300 127),Z183⟩,⟨(R u79 Z813 79),(R u56 Z2028 56),Z3641,(R u79 Z813 79)⟩,⟨(R u85 Z1111 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4027,(R u85 Z1111 85)⟩,⟨(R u91 Z1426 91),Z2796,(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩,⟨⟨Z459,Z1822,Z3359,Z459⟩,⟨Z924,(R (R (R Z2193 u41 41) u44 44) u171 171),Z3752,Z924⟩,⟨Z1188,(R (R Z2562 u58 58) u178 178),Z4107,Z1188⟩,⟨Z1504,(R (R (R u56 Z2885 56) u64 64) u184 184),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1608,(R u57 Z3112 57),(R u1 Z45 1)⟩,⟨Z567,(R u37 Z1907 37),Z3500,Z567⟩,⟨Z1001,Z2329,Z3903,Z1001⟩,⟨(R u121 Z1271 121),Z2639,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z149,(R u42 Z1729 42),Z3199,Z149⟩,⟨(R (R u79 (R Z776 u75 75) 79) u95 95),(R u101 Z1985 101),Z3603,(R (R u79 (R Z776 u75 75) 79) u95 95)⟩,⟨(R u85 Z1066 85),(R u127 (R u79 Z2418 79) 127),(R (R Z3946 u14 14) u78 78),(R u85 Z1066 85)⟩,⟨Z1338,(R u60 Z2667 60),Z1338,Z1338⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z1788 u33 33),Z3319,(R (R Z272 u5 5) u14 14)⟩,⟨Z894,Z2048,Z3647,Z894⟩,⟨(R u21 Z1133 21),Z2480,Z4042,(R u21 Z1133 21)⟩,⟨Z1434,Z2806,Z1434,Z1434⟩⟩,⟨⟨Z473,(R (R Z1842 u44 44) u164 164),Z3417,Z473⟩,⟨Z936,(R (R Z2220 u75 75) u123 123),Z3757,Z936⟩,⟨Z1193,Z2588,Z4126,Z1193⟩,⟨Z1515,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u185 185),Z1515,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1527,(R u121 Z2943 121),(R u1 Z9 1)⟩,⟨Z488,Z1868,Z3430,Z488⟩,⟨(R (R Z962 u17 17) u27 27),Z2258,Z3814,(R (R Z962 u17 17) u27 27)⟩,⟨(R u56 Z1202 56),Z2593,Z4141,(R u56 Z1202 56)⟩⟩,⟨⟨Z87,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u127 (R u121 Z3144 121) 127),Z87⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1933 101),Z3519,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z1036,(R u42 Z2346 42),(R (R Z3918 u14 14) u78 78),Z1036⟩,⟨Z1294,Z2647,Z1294,Z1294⟩⟩,⟨⟨Z163,Z1757,(R u127 (R Z3258 u123 123) 127),Z163⟩,⟨Z797,(R u101 Z1998 101),Z3610,Z797⟩,⟨(R u21 Z1081 21),(R u127 (R u79 Z2428 79) 127),(R (R Z3954 u14 14) u78 78),(R u21 Z1081 21)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2753,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩⟩,⟨⟨(R Z376 u136 136),Z1801,Z3326,(R Z376 u136 136)⟩,⟨Z903,(R u42 Z2135 42),Z3665,Z903⟩,⟨(R Z1154 u151 151),(R u121 Z2516 121),Z4070,(R Z1154 u151 151)⟩,⟨(R u21 Z1456 21),(R u127 Z2850 127),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1539,(R u121 Z2979 121),(R u65 Z25 65)⟩,⟨(R (R Z511 u78 78) u106 106),(R u37 Z1879 37),Z3488,(R (R Z511 u78 78) u106 106)⟩,⟨(R u91 Z971 91),(R (R Z2275 u106 106) u124 124),Z3854,(R u91 Z971 91)⟩,⟨Z1225,(R Z2615 u179 179),Z1225,Z1225⟩⟩,⟨⟨(R u1 Z103 1),(R Z1654 u95 95),Z3178,(R u1 Z103 1)⟩,⟨(R Z614 u75 75),Z1958,Z3525,(R Z614 u75 75)⟩,⟨Z1041,Z2383,Z3930,Z1041⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u56 Z2653 56),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z177,Z1771,(R u127 (R (R Z3263 u95 95) u123 123) 127),Z177⟩,⟨(R u79 Z809 79),(R u56 Z2017 56),Z3635,(R u79 Z809 79)⟩,⟨(R u85 Z1104 85),Z2444,Z4022,(R u85 Z1104 85)⟩,⟨(R u91 Z1422 91),(R u56 Z2768 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1814 u97 97),Z3352,(R u1 Z420 1)⟩,⟨Z920,Z2170,Z3742,Z920⟩,⟨(R u85 Z1171 85),Z2551,Z4104,(R u85 Z1171 85)⟩,⟨(R Z1496 u95 95),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z1578 u15 15) u27 27) u63 63),(R u57 Z3013 57),(R u1 Z42 1)⟩,⟨(R (R Z538 u15 15) u27 27),(R u101 Z1895 101),Z3495,(R (R Z538 u15 15) u27 27)⟩,⟨(R Z985 u81 81),(R u37 Z2290 37),Z3871,(R Z985 u81 81)⟩,⟨(R (R Z1256 u17 17) u27 27),Z2626,(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z130 65),(R u42 Z1723 42),(R (R Z3183 u58 58) u190 190),(R u65 Z130 65)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1970 37),Z3599,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2409,Z3938,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1335,(R u60 (R u56 Z2664 56) 60),Z1335,Z1335⟩⟩,⟨⟨Z184,Z1784,(R (R Z3316 u120 120) u124 124),Z184⟩,⟨Z820,(R u56 Z2030 56),Z3642,Z820⟩,⟨(R u85 Z1112 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4032,(R u85 Z1112 85)⟩,⟨(R u91 Z1428 91),Z2797,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨Z462,Z1828,Z3372,Z462⟩,⟨Z925,(R (R (R Z2194 u41 41) u44 44) u171 171),Z3754,Z925⟩,⟨(R u56 Z1189 56),(R (R Z2563 u58 58) u178 178),Z4112,(R u56 Z1189 56)⟩,⟨Z1507,(R u57 Z2923 57),Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1609,(R (R Z3129 u53 53) u63 63),(R u65 Z63 65)⟩,⟨Z570,(R u37 Z1908 37),Z3501,Z570⟩,⟨(R (R Z1011 u28 28) u148 148),(R u42 Z2330 42),Z3906,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2641 u123 123),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z151,(R u42 Z1732 42),Z3204,Z151⟩,⟨Z777,(R u101 Z1987 101),Z3604,Z777⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u127 Z2420 127),(R (R Z3949 u14 14) u78 78),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1339,Z2676,Z1339,Z1339⟩⟩,⟨⟨Z285,Z1796,Z3321,Z285⟩,⟨Z896,(R u121 Z2102 121),Z3649,Z896⟩,⟨(R u21 Z1140 21),Z2484,Z4043,(R u21 Z1140 21)⟩,⟨Z1437,(R u56 Z2812 56),Z1437,Z1437⟩⟩,⟨⟨(R u42 Z474 42),(R (R Z1843 u44 44) u164 164),Z3418,(R u42 Z474 42)⟩,⟨Z942,(R (R Z2221 u75 75) u123 123),Z3765,Z942⟩,⟨Z1194,Z2589,Z4131,Z1194⟩,⟨Z1518,(R u121 Z2932 121),Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1530,(R u121 Z2944 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z499,Z1869,Z3445,Z499⟩,⟨(R u91 Z967 91),Z2267,Z3816,(R u91 Z967 91)⟩,⟨Z1213,Z2594,Z4146,Z1213⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3158,(R u1 Z90 1)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1937 101),Z3521,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1038,(R Z2353 u14 14),Z3922,Z1038⟩,⟨Z1296,(R u56 Z2648 56),Z1296,Z1296⟩⟩,⟨⟨Z164,(R (R Z1760 u97 97) u106 106),(R u127 (R (R Z3259 u95 95) u123 123) 127),Z164⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 Z2000 101),Z3612,(R (R Z798 u14 14) u15 15)⟩,⟨(R u21 Z1083 21),Z2435,(R (R Z3959 u14 14) u78 78),(R u21 Z1083 21)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R u56 Z2764 56),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123)⟩⟩,⟨⟨Z405,Z1808,Z3327,Z405⟩,⟨(R Z904 u17 17),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3666,(R Z904 u17 17)⟩,⟨(R u85 Z1159 85),Z2541,Z4071,(R u85 Z1159 85)⟩,⟨(R u21 Z1458 21),(R (R Z2855 u117 117) u120 120),(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1541,(R u121 Z2981 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z516,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3489,Z516⟩,⟨Z972,Z2276,Z3866,Z972⟩,⟨Z1235,(R Z2616 u179 179),Z1235,Z1235⟩⟩,⟨⟨(R u1 Z104 1),(R Z1655 u95 95),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z104 1)⟩,⟨(R Z615 u75 75),(R u37 Z1959 37),Z3559,(R Z615 u75 75)⟩,⟨(R u21 Z1044 21),Z2387,Z3931,(R u21 Z1044 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u60 Z2656 60),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z179,Z1773,(R u127 Z3293 127),Z179⟩,⟨(R u79 Z810 79),(R u56 Z2019 56),Z3637,(R u79 Z810 79)⟩,⟨(R u85 Z1106 85),Z2450,Z4025,(R u85 Z1106 85)⟩,⟨(R u91 Z1423 91),Z2771,(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩,⟨⟨(R u65 Z441 65),Z1818,Z3353,(R u65 Z441 65)⟩,⟨Z921,Z2188,Z3746,Z921⟩,⟨Z1182,Z2557,Z4105,Z1182⟩,⟨Z1500,(R (R u56 Z2882 56) u184 184),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1579 u15 15) u27 27) u63 63),Z3105,(R u1 Z43 1)⟩,⟨Z565,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3496,Z565⟩,⟨Z989,(R u101 Z2304 101),Z3872,Z989⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2627,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z141,(R u42 Z1726 42),(R (R (R Z3184 u58 58) u64 64) u190 190),Z141⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1972 37),Z3601,(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1060 85),(R u127 Z2414 127),(R (R Z3943 u14 14) u78 78),(R u85 Z1060 85)⟩,⟨Z1336,(R u60 (R u56 Z2665 56) 60),Z1336,Z1336⟩⟩,⟨⟨Z186,Z1785,Z3317,Z186⟩,⟨Z822,(R u56 Z2031 56),Z3644,Z822⟩,⟨(R u21 Z1130 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4035,(R u21 Z1130 21)⟩,⟨Z1431,(R (R Z2802 u117 117) u120 120),Z1431,Z1431⟩⟩,⟨⟨(R u42 Z463 42),Z1834,Z3412,(R u42 Z463 42)⟩,⟨Z927,(R Z2217 u123 123),Z3755,Z927⟩,⟨(R u56 Z1191 56),(R (R Z2565 u58 58) u178 178),Z4124,(R u56 Z1191 56)⟩,⟨Z1511,(R u57 Z2925 57),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1620,(R u127 (R u121 Z3132 121) 127),(R u65 Z65 65)⟩,⟨Z576,(R u37 Z1910 37),Z3505,Z576⟩,⟨(R (R Z1013 u28 28) u148 148),(R u42 Z2335 42),Z3908,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2642 u123 123),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z155,(R Z1735 u33 33),Z3206,Z155⟩,⟨Z794,(R u101 Z1995 101),Z3606,Z794⟩,⟨(R u21 Z1077 21),(R u127 Z2425 127),(R (R Z3951 u14 14) u78 78),(R u21 Z1077 21)⟩,⟨Z1340,Z2677,Z1340,Z1340⟩⟩,⟨⟨(R u79 Z331 79),Z1797,Z3322,(R u79 Z331 79)⟩,⟨Z897,(R u121 Z2106 121),Z3651,Z897⟩,⟨(R u21 Z1141 21),Z2486,Z4048,(R u21 Z1141 21)⟩,⟨(R Z1446 u124 124),(R u56 Z2813 56),(R Z1446 u124 124),(R Z1446 u124 124)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z1844 u44 44) u164 164),Z3420,(R u42 Z475 42)⟩,⟨Z943,(R (R Z2222 u75 75) u123 123),Z3769,Z943⟩,⟨(R u56 Z1195 56),Z2590,Z4133,(R u56 Z1195 56)⟩,⟨(R Z1521 u14 14),(R u121 Z2934 121),(R Z1521 u14 14),(R Z1521 u14 14)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
