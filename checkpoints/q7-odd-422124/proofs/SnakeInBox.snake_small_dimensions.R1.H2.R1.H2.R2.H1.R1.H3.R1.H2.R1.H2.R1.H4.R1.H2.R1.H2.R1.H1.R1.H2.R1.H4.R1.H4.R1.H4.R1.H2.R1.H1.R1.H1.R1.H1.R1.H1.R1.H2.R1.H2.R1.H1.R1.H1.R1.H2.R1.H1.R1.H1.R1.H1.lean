import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2075596 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751783081) (lf 9003074083391570215076) (lf 57349)) (node (lf 6493974569610265067656) (lf 4362575901) (lf 9445818464107210014928) (lf 6493974569610265067656)) (node (lf 33537051025429) (lf 6241755205) (lf 3211529) (lf 33537051025429)) (node (lf 468400752277372936) (lf 15034163352) (lf 3219847) (lf 468400752277372936))) (node (node (lf 13221568645) (lf 1378133375302656018) (lf 1071984270166769830) (lf 13221568645)) (node (lf 3556941843) (lf 1432179870104240174) (lf 2007219) (lf 3556941843)) (node (lf 88521223381137) (lf 5302181903) (lf 3326245) (lf 88521223381137)) (node (lf 3288703013) (lf 761885) (lf 98966515908636) (lf 3288703013))) (node (node (lf 13355786375) (lf 1098981675319574692) (lf 1941613) (lf 13355786375)) (node (lf 810733704834072708) (lf 869299194305052832) (lf 8255283293) (lf 810733704834072708)) (node (lf 55528894341157) (lf 132506252353741) (lf 3244351) (lf 55528894341157)) (node (lf 1433647) (lf 15101321431) (lf 1474612) (lf 1433647))) (node (node (lf 9887797121271134789636) (lf 8254873627) (lf 1648378493358686254) (lf 9887797121271134789636)) (node (lf 963853893275631750) (lf 1468229558850871302) (lf 140753462083774) (lf 963853893275631750)) (node (lf 56628003282983) (lf 5503483924) (lf 3293521) (lf 56628003282983)) (node (lf 8781505959783715618958) (lf 9445746397715736690848) (lf 131955757547606) (lf 8781505959783715618958)))) (node (node (node (lf 1204357) (lf 106114751766697) (lf 56631493189671) (lf 1204357)) (node (lf 7674638256168252833928) (lf 106115557187765) (lf 9445818463007429755056) (lf 7674638256168252833928)) (node (lf 414364153013239820) (lf 7315496973) (lf 3244303) (lf 414364153013239820)) (node (lf 8560081976655523119240) (lf 14832853147) (lf 123154966773776) (lf 8560081976655523119240))) (node (node (lf 13221666949) (lf 1532083) (lf 7584161895) (lf 13221666949)) (node (lf 1946329093) (lf 1581247) (lf 1859763) (lf 1946329093)) (node (lf 123705863938193) (lf 14027448463) (lf 3326247) (lf 123705863938193)) (node (lf 4094009381) (lf 123160135155868) (lf 123155772080156) (lf 4094009381))) (node (node (lf 13356032135) (lf 1098981675319459988) (lf 7315693645) (lf 13356032135)) (node (lf 1677910023) (lf 1153027620231053472) (lf 8188166236) (lf 1677910023)) (node (lf 10773348927599370608644) (lf 1728595) (lf 3227973) (lf 10773348927599370608644)) (node (lf 7449485359) (lf 1008928926708973774) (lf 1572928) (lf 7449485359))) (node (node (lf 112710479126669) (lf 16845873339) (lf 16175194319) (lf 112710479126669)) (node (lf 1677901832) (lf 126457663250566) (lf 17248821441) (lf 1677901832)) (node (lf 127005338443943) (lf 531476438915366982) (lf 3228003) (lf 127005338443943)) (node (lf 62125695688745) (lf 1876069) (lf 131956697071716) (lf 62125695688745)))) (node (node (node (lf 1409359877) (lf 132504104607913) (lf 4353927054535982366758) (lf 1409359877)) (node (lf 10134659219) (lf 106115557138589) (lf 1007667) (lf 10134659219)) (node (lf 8117414157133615939724) (lf 15906480325) (lf 3293461) (lf 8117414157133615939724)) (node (lf 385069) (lf 761947) (lf 105563317338136) (lf 385069))) (node (node (lf 2617319431) (lf 29140480991253) (lf 7584161833) (lf 2617319431)) (node (lf 86321931657363) (lf 1581121) (lf 974951) (lf 86321931657363)) (node (lf 123708011454617) (lf 62128917192783) (lf 3260715) (lf 123708011454617)) (node (lf 11879686309) (lf 6510338139) (lf 98967321215016) (lf 11879686309))) (node (node (lf 22541666230281) (lf 12752044182) (lf 132507057823917) (lf 22541666230281)) (node (lf 5838659591) (lf 6778560517) (lf 7248511036) (lf 5838659591)) (node (lf 125906229469349) (lf 14698602707) (lf 3227975) (lf 125906229469349)) (node (lf 7449468943) (lf 141302345490653) (lf 126456722931776) (lf 7449468943))) (node (node (lf 3154255887) (lf 35738222026781) (lf 131407143362735) (lf 3154255887)) (node (lf 7969714099905612644488) (lf 181425459019852) (lf 3187075) (lf 7969714099905612644488)) (node (lf 15503515783) (lf 999917878962176198) (lf 3195245) (lf 15503515783)) (node (lf 26941055115281) (lf 486445941139456068) (lf 26941055115281) (lf 26941055115281)))) (node (node (node (lf 4630814725) (lf 1466419) (lf 131407143297191) (lf 4630814725)) (node (lf 7748434236364146507923) (lf 851282596235411612) (lf 549504032302579762) (lf 7748434236364146507923)) (node (lf 4228046863) (lf 6376005711) (lf 3178789) (lf 4228046863)) (node (lf 1532077) (lf 6510321693) (lf 125354526933016) (lf 1532077))) (node (node (lf 4764917767) (lf 29140413874196) (lf 132506789388457) (lf 4764917767)) (node (lf 99516339658901) (lf 35738289143856) (lf 1007675) (lf 99516339658901)) (node (lf 55528357437477) (lf 12396644407632502292496) (lf 3309875) (lf 55528357437477)) (node (lf 11611185293) (lf 6376054863) (lf 123156577386536) (lf 11611185293))) (node (node (lf 92919001325703) (lf 4094124059) (lf 1957999) (lf 92919001325703)) (node (lf 118207768879239) (lf 1630279) (lf 16040845503) (lf 118207768879239)) (node (lf 810742502202318980) (lf 5570600981) (lf 3293515) (lf 810742502202318980)) (node (lf 12819226791) (lf 141302345490593) (lf 1867876) (lf 12819226791))) (node (node (lf 26939175854089) (lf 35738221977645) (lf 508967238281003056) (lf 26939175854089)) (node (lf 119857237680274) (lf 14631420108) (lf 3293443) (lf 119857237680274)) (node (lf 22542605918217) (lf 999917328870719638) (lf 3309935) (lf 22542605918217)) (node (lf 35737416572945) (lf 9003074085041039229124) (lf 35737416572945) (lf 35737416572945))))) (node (node (node (node (lf 155655) (lf 132503030849705) (lf 9003074085041038983332) (lf 155655)) (node (lf 7674566190327676371080) (lf 4094074925) (lf 9445818464107210014896) (lf 7674566190327676371080)) (node (lf 51129237069845) (lf 7315497029) (lf 3227913) (lf 51129237069845)) (node (lf 468400752277356552) (lf 6376104027) (lf 83572547584016) (lf 468400752277356552))) (node (node (lf 11074117765) (lf 1482931) (lf 1071983720075411622) (lf 11074117765)) (node (lf 1946361877) (lf 12953575611) (lf 2056419) (lf 1946361877)) (node (lf 106113677893785) (lf 7449862223) (lf 3211559) (lf 106113677893785)) (node (lf 4094042157) (lf 123709890977949) (lf 105563585773596) (lf 4094042157))) (node (node (lf 13355835527) (lf 1098981675319574676) (lf 7584194661) (lf 13355835527)) (node (lf 1237015) (lf 1153027620231151792) (lf 8255283261) (lf 1237015)) (node (lf 55528894275589) (lf 123709085556881) (lf 3277119) (lf 55528894275589)) (node (lf 3288719399) (lf 15101321423) (lf 117659824472116) (lf 3288719399))) (node (node (lf 86321394720901) (lf 4501284810151336230938) (lf 16175194343) (lf 86321394720901)) (node (lf 1253401) (lf 127008023109831) (lf 137454927200446) (lf 1253401)) (node (lf 56627600613383) (lf 6174572564) (lf 3318163) (lf 56627600613383)) (node (lf 1450033) (lf 6913040483) (lf 125359358771296) (lf 1450033)))) (node (node (node (lf 1204359) (lf 132503030833321) (lf 4353927054535982596166) (lf 1204359)) (node (lf 1204243) (lf 106115557187741) (lf 1007735) (lf 1204243)) (node (lf 6936696433977169445004) (lf 14027432133) (lf 3178773) (lf 6936696433977169445004)) (node (lf 1044928033423917192) (lf 14967070875) (lf 126453501706256) (lf 1044928033423917192))) (node (node (lf 13221798021) (lf 1466515) (lf 7047274537) (lf 13221798021)) (node (lf 3557007381) (lf 12953575599) (lf 1728691) (lf 3557007381)) (node (lf 123708011454621) (lf 14966972615) (lf 3162411) (lf 123708011454621)) (node (lf 7315234853) (lf 121510666272924) (lf 125354795368476) (lf 7315234853))) (node (node (lf 22541129293831) (lf 12752142502) (lf 7315693613) (lf 22541129293831)) (node (lf 5838675991) (lf 1153027620096835744) (lf 8188166204) (lf 5838675991)) (node (lf 99517413531813) (lf 712787) (lf 3293509) (lf 99517413531813)) (node (lf 4228243495) (lf 1843297) (lf 117660629778496) (lf 4228243495))) (node (node (lf 112710479093893) (lf 9224227824150620029082) (lf 16175194287) (lf 112710479093893)) (node (lf 1677885448) (lf 126458200121478) (lf 141303419248833) (lf 1677885448)) (node (lf 11342766215) (lf 531476438915366934) (lf 3309923) (lf 11342766215)) (node (lf 35737416622097) (lf 59930162520133) (lf 131956831289446) (lf 35737416622097)))) (node (node (node (lf 4630585349) (lf 8855234388183685070992) (lf 131407277777095) (lf 4630585349)) (node (lf 14161191059) (lf 106115557073053) (lf 811091) (lf 14161191059)) (node (lf 8117414155484147122316) (lf 13758931085) (lf 3326229) (lf 8117414155484147122316)) (node (lf 483375) (lf 6241869853) (lf 1245208) (lf 483375))) (node (node (lf 4764803079) (lf 33538661720085) (lf 132506789404901) (lf 4764803079)) (node (lf 99516071190675) (lf 35738289143856) (lf 974935) (lf 99516071190675)) (node (lf 123708011454609) (lf 62128917192781) (lf 3309867) (lf 123708011454609)) (node (lf 12685025453) (lf 6510338135) (lf 105564391079976) (lf 12685025453))) (node (node (lf 9739988966106397196292) (lf 104465551376534) (lf 132507057627309) (lf 9739988966106397196292)) (node (lf 10268893331) (lf 1459221259950268420) (lf 17248936127) (lf 10268893331)) (node (lf 99517413499013) (lf 14430134419) (lf 3342663) (lf 99517413499013)) (node (lf 11879702695) (lf 141302345490649) (lf 131954281152576) (lf 11879702695))) (node (node (lf 3154239495) (lf 4362575931) (lf 1080995317645164718) (lf 3154239495)) (node (lf 972865490711134356) (lf 1695949) (lf 3195139) (lf 972865490711134356)) (node (lf 1035923583082487942) (lf 999917878962176150) (lf 3309933) (lf 1035923583082487942)) (node (lf 62125695672361) (lf 486445941139456036) (lf 62125695672361) (lf 62125695672361)))) (node (node (node (lf 9463472261) (lf 3959857203) (lf 1071984270166999238) (lf 9463472261)) (node (lf 1220629) (lf 1564735) (lf 2056437) (lf 1220629)) (node (lf 6375530511) (lf 7449747535) (lf 3227941) (lf 6375530511)) (node (lf 1532079) (lf 6510321693) (lf 126454038577176) (lf 1532079))) (node (node (lf 4765048839) (lf 270245118056103956) (lf 131957033582820) (lf 4765048839)) (node (lf 99516071190661) (lf 4362584112) (lf 2056411) (lf 99516071190661)) (node (lf 29139809902597) (lf 12396716465226540220432) (lf 3178813) (lf 29139809902597)) (node (lf 15906218149) (lf 123710025195735) (lf 126455112319016) (lf 15906218149))) (node (node (lf 84122371432581) (lf 8254890043) (lf 62129856897103) (lf 84122371432581)) (node (lf 14429659287) (lf 56630687948871) (lf 140754267521246) (lf 14429659287)) (node (lf 1026915284316102788) (lf 6241689621) (lf 3342667) (lf 1026915284316102788)) (node (lf 16040452263) (lf 9445746397716005191888) (lf 1884262) (lf 16040452263))) (node (node (lf 360297316978098184) (lf 4362575925) (lf 508967238012370992) (lf 360297316978098184)) (node (lf 119859250954395) (lf 1679437) (lf 3326211) (lf 119859250954395)) (node (lf 26940786647049) (lf 123709622509721) (lf 3342703) (lf 26940786647049)) (node (lf 62126769446953) (lf 9003074085041039229092) (lf 62126769446953) (lf 62126769446953))))) (node (node (node (node (lf 141838207991812) (lf 106114751783057) (lf 1892455) (lf 141838207991812)) (node (lf 7674638256168252850316) (lf 4094074909) (lf 9445818464107209818288) (lf 7674638256168252850316)) (node (lf 51129237020685) (lf 5167947789) (lf 3244301) (lf 51129237020685)) (node (lf 792726454291169416) (lf 6376087635) (lf 85771570872336) (lf 792726454291169416))) (node (node (lf 13221601413) (lf 12550840499) (lf 1908841) (lf 13221601413)) (node (lf 1677893637) (lf 12953575611) (lf 2056403) (lf 1677893637)) (node (lf 123705863938201) (lf 14027448519) (lf 3227943) (lf 123705863938201)) (node (lf 3288702989) (lf 123709890863261) (lf 1277980) (lf 3288702989))) (node (node (lf 11208417415) (lf 1098977826827436180) (lf 7584194637) (lf 11208417415)) (node (lf 1677910035) (lf 1153027620231151776) (lf 8255152189) (lf 1677910035)) (node (lf 10773132750418941878276) (lf 132506252353681) (lf 3350935) (lf 10773132750418941878276)) (node (lf 4228259887) (lf 14967070935) (lf 123157382692916) (lf 4228259887))) (node (node (lf 95117487743109) (lf 12819341499) (lf 132507192058063) (lf 95117487743109)) (node (lf 1677901844) (lf 127008023044231) (lf 17248952545) (lf 1677901844)) (node (lf 1324114368627269638) (lf 1761367) (lf 3162467) (lf 1324114368627269638)) (node (lf 35737416622121) (lf 194620404039779) (lf 126458870415456) (lf 35737416622121)))) (node (node (node (lf 9798992004) (lf 106114751766673) (lf 4353927054535982596134) (lf 9798992004)) (node (lf 1543675923) (lf 103916399665309) (lf 1007715) (lf 1543675923)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 3227925) (lf 8117288054694580748428)) (node (lf 1044931881915957384) (lf 1810525) (lf 85772107743256) (lf 1044931881915957384))) (node (node (lf 1105927) (lf 1482805) (lf 7584161893) (lf 1105927)) (node (lf 3556941829) (lf 1564859) (lf 1126034062429536434) (lf 3556941829)) (node (lf 106113677861009) (lf 16040714439) (lf 3195179) (lf 106113677861009)) (node (lf 7315365933) (lf 123160135041180) (lf 126454307012636) (lf 7315365933))) (node (node (lf 22541666164743) (lf 12752142486) (lf 13429734148748914294828) (lf 22541666164743)) (node (lf 47830433718279) (lf 1613893) (lf 8188035132) (lf 47830433718279)) (node (lf 125905692598437) (lf 745555) (lf 3342661) (lf 125905692598437)) (node (lf 3154436111) (lf 6510329948) (lf 123158187999296) (lf 3154436111))) (node (node (lf 112711552966797) (lf 1548349) (lf 16040911055) (lf 112711552966797)) (node (lf 88520954929301) (lf 647245) (lf 141303352131776) (lf 88520954929301)) (node (lf 15503532199) (lf 531472590289027094) (lf 3342691) (lf 15503532199)) (node (lf 62126769446959) (lf 59930162520101) (lf 62126769446959) (lf 62126769446959)))) (node (node (node (lf 2483200005) (lf 8855301943827497287824) (lf 131407277777063) (lf 2483200005)) (node (lf 10403111059) (lf 103915996946589) (lf 811059) (lf 10403111059)) (node (lf 8117414157133615890572) (lf 8707854109071898083468) (lf 3244315) (lf 8117414157133615890572)) (node (lf 163831125229612) (lf 6510321741) (lf 117657945423896) (lf 163831125229612))) (node (node (lf 4764852231) (lf 32988906012708) (lf 128108608659625) (lf 4764852231)) (node (lf 99516339626131) (lf 35738289143856) (lf 2056315) (lf 99516339626131)) (node (lf 1351717) (lf 62128917192721) (lf 3178801) (lf 1351717)) (node (lf 15906250925) (lf 6510338127) (lf 1376296) (lf 15906250925))) (node (node (lf 9740061023700435124228) (lf 4228358203) (lf 130307497500845) (lf 9740061023700435124228)) (node (lf 118207768879251) (lf 125907840311429) (lf 17248805055) (lf 118207768879251)) (node (lf 125906229502117) (lf 119861130453138) (lf 3162443) (lf 125906229502117)) (node (lf 12819243183) (lf 123710025179297) (lf 1753174) (lf 12819243183))) (node (node (lf 9961593105863934074886) (lf 4094124085) (lf 1974385) (lf 9961593105863934074886)) (node (lf 972865490711134344) (lf 1794253) (lf 3227907) (lf 972865490711134344)) (node (lf 1384489) (lf 972895731106496662) (lf 3342701) (lf 1384489)) (node (lf 35737416605713) (lf 468429893160960036) (lf 35737416605713) (lf 35737416605713)))) (node (node (node (lf 10000343173) (lf 3557187603) (lf 1071984270166999206) (lf 10000343173)) (node (lf 1677893651) (lf 4362592315) (lf 2007267) (lf 1677893651)) (node (lf 34086605471758) (lf 6375989319) (lf 3260709) (lf 34086605471758)) (node (lf 12483674284) (lf 761933) (lf 131951596797976) (lf 12483674284))) (node (node (lf 10134560903) (lf 32988905898004) (lf 128108541542568) (lf 10134560903)) (node (lf 99516339626117) (lf 4362567728) (lf 2056379) (lf 99516339626117)) (node (lf 55528894308389) (lf 132506252353743) (lf 3195197) (lf 55528894308389)) (node (lf 15906349229) (lf 15101321435) (lf 131952670539816) (lf 15906349229))) (node (node (lf 92919001325701) (lf 4228341787) (lf 62129856897071) (lf 92919001325701)) (node (lf 14429642899) (lf 56630151012359) (lf 140754267521214) (lf 14429642899)) (node (lf 1368103) (lf 6174687300) (lf 3178833) (lf 1368103)) (node (lf 16040583343) (lf 9445746397716005191840) (lf 1966192) (lf 16040583343))) (node (node (lf 360314359609671692) (lf 35738221912093) (lf 508966138500743216) (lf 360314359609671692)) (node (lf 119859250946194) (lf 5436448837) (lf 3350935) (lf 119859250946194)) (node (lf 468400752277372964) (lf 15034163414) (lf 3252619) (lf 468400752277372964)) (node (lf 62125695639569) (lf 8707908163813707907236) (lf 62125695639569) (lf 62125695639569))))) (node (node (node (node (lf 1106053) (lf 132504104607919) (lf 61029808365639) (lf 1106053)) (node (lf 7674638256168252850312) (lf 95507501207548606221221916) (lf 9445818464106941382832) (lf 7674638256168252850312)) (node (lf 414364153013288980) (lf 7315628109) (lf 3326221) (lf 414364153013288980)) (node (lf 1044931881915957412) (lf 8255168603) (lf 1179664) (lf 1044931881915957412))) (node (node (lf 11074183301) (lf 12148170899) (lf 7047274597) (lf 11074183301)) (node (lf 3556974613) (lf 12953575599) (lf 2056371) (lf 3556974613)) (node (lf 106113677893777) (lf 16040730831) (lf 3309863) (lf 106113677893777)) (node (lf 7315267629) (lf 123160135155916) (lf 117658213859356) (lf 7315267629))) (node (node (lf 13355901063) (lf 9002857884217955877012) (lf 7584194605) (lf 13355901063)) (node (lf 47830433718291) (lf 9445602264933595480224) (lf 7315628093) (lf 47830433718291)) (node (lf 10773348923201055662084) (lf 1080978823360118928) (lf 3178821) (lf 10773348923201055662084)) (node (lf 3288719375) (lf 14967038159) (lf 131953475846196) (lf 3288719375))) (node (node (lf 95118293082253) (lf 12685107355) (lf 132507192058031) (lf 95118293082253)) (node (lf 13745371906056) (lf 117661570228358) (lf 17248952513) (lf 13745371906056)) (node (lf 11745435815) (lf 52232641372183) (lf 3195235) (lf 11745435815)) (node (lf 26941189333009) (lf 15504023779) (lf 131956428636256) (lf 26941189333009)))) (node (node (node (lf 1089541) (lf 132504104607917) (lf 4353900032388126785574) (lf 1089541)) (node (lf 3422724115) (lf 106115557138605) (lf 1007699) (lf 3422724115)) (node (lf 8117414157133615939732) (lf 14832738501) (lf 3277077) (lf 8117414157133615939732)) (node (lf 1044931881915941000) (lf 6510321755) (lf 98966247473176) (lf 1044931881915941000))) (node (node (lf 1543577607) (lf 33538661834773) (lf 7047258153) (lf 1543577607)) (node (lf 83417800140907063963435012) (lf 1564847) (lf 16443547829) (lf 83417800140907063963435012)) (node (lf 123705863905425) (lf 16040714383) (lf 3244331) (lf 123705863905425)) (node (lf 3984766962290204639244) (lf 1826911) (lf 131951865233436) (lf 3984766962290204639244))) (node (node (lf 22541666164741) (lf 11946737814) (lf 132507057823949) (lf 22541666164741)) (node (lf 5838659603) (lf 6778626117) (lf 67077457805372) (lf 5838659603)) (node (lf 99517145063557) (lf 679955) (lf 3211591) (lf 99517145063557)) (node (lf 7449600047) (lf 6510313552) (lf 125357211287616) (lf 7449600047))) (node (node (lf 918828891648401540) (lf 35738222026805) (lf 16040911023) (lf 918828891648401540)) (node (lf 720660063086346376) (lf 745549) (lf 3162371) (lf 720660063086346376)) (node (lf 15503581351) (lf 122609976533143) (lf 3178861) (lf 15503581351)) (node (lf 35737416605737) (lf 59930162274341) (lf 35737416605737) (lf 35737416605737)))) (node (node (node (lf 4630683653) (lf 8855301943827363070096) (lf 128108608413863) (lf 4630683653)) (node (lf 14161207443) (lf 864795044787617948) (lf 679987) (lf 14161207443)) (node (lf 1812127759) (lf 5436465223) (lf 3326235) (lf 1812127759)) (node (lf 1433773) (lf 794717) (lf 123155503644696) (lf 1433773))) (node (node (lf 2617434119) (lf 32988906012692) (lf 132506789404841) (lf 2617434119)) (node (lf 86321931657349) (lf 4362584124) (lf 1007707) (lf 86321931657349)) (node (lf 29140078370853) (lf 12396716473473078771788) (lf 3244337) (lf 29140078370853)) (node (lf 12684992677) (lf 6376087639) (lf 117659019165736) (lf 12684992677))) (node (node (lf 84122371432583) (lf 4094124083) (lf 131957301805228) (lf 84122371432583)) (node (lf 10268893319) (lf 13691822212) (lf 16846282943) (lf 10268893319)) (node (lf 125906229436549) (lf 6241804357) (lf 3244363) (lf 125906229436549)) (node (lf 16040468655) (lf 141302345490641) (lf 1835104) (lf 16040468655))) (node (node (lf 113261375774854) (lf 4094124061) (lf 508967238281003088) (lf 113261375774854)) (node (lf 10404369013426366930962) (lf 1794255) (lf 3252619) (lf 10404369013426366930962)) (node (lf 26940786663461) (lf 999917878962077846) (lf 3285391) (lf 26940786663461)) (node (lf 62126769446957) (lf 486445941139210276) (lf 62126769446957) (lf 62126769446957)))) (node (node (node (lf 11074084997) (lf 3959840787) (lf 1044962122311188646) (lf 11074084997)) (node (lf 1946329107) (lf 4362592303) (lf 2007251) (lf 1946329107)) (node (lf 51681207468046) (lf 7449731143) (lf 3309861) (lf 51681207468046)) (node (lf 1417261) (lf 6241755165) (lf 92369446043676) (lf 1417261))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 131957033582760) (lf 11208302727)) (node (lf 810731505810817156) (lf 106115557105825) (lf 16846119099) (lf 810731505810817156)) (node (lf 55528088969221) (lf 123709085573265) (lf 3326269) (lf 55528088969221)) (node (lf 8707709976289488437388) (lf 123710025162959) (lf 105565196386356) (lf 8707709976289488437388))) (node (node (lf 92919001391241) (lf 8254906427) (lf 1648379043718479918) (lf 92919001391241)) (node (lf 14429642887) (lf 56630687883271) (lf 140754267390142) (lf 14429642887)) (node (lf 25841275035655) (lf 6174687252) (lf 3244369) (lf 25841275035655)) (node (lf 16040452239) (lf 9445746397716005126304) (lf 123159664394326) (lf 16040452239))) (node (node (lf 360314359609655304) (lf 4362575917) (lf 132507192074417) (lf 360314359609655304)) (node (lf 1286173) (lf 7315529805) (lf 3178761) (lf 1286173)) (node (lf 468396903785332744) (lf 14564376728) (lf 3187075) (lf 468396903785332744)) (node (lf 91882494649641645491191824) (lf 9003056068993060733092) (lf 91882494649641645491191824) (lf 91882494649641645491191824))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fe11f84a10491 0x54e05e8153052a 0x8fa124c2230499 0xdaa2f6c0bd029e) (w 0x6e408545ef8696 0x123c1ae45f1836e 0xaac0ce45f38992 0x29c11b42a5854a)) (q (w 0x17de14882428beb 0x3922fcc3c706e1 0xc3c08945fb814e 0x127420141138626) (w 0x12a420e43fd87fa 0x17f625284da8807 0x43408a826701f9 0x99e1a5835e821b))) (q (q (w 0x17522ffc4e907b9 0x107a300c5d706f6 0x8240ce460382da 0x181e10882ca8c0b) (w 0xbc429985630ab1 0x5ac1274609832a 0x183610882c28c17 0x942307c14b047d)) (q (w 0xaa4162461182d6 0x185624a83f48c27 0x67230bc29b0575 0xab40ce46198362) (w 0x171409885be8c37 0x187e255824e8c3b 0x652310c49706c1 0xe6c08445338a66)))) (q (q (q (w 0x12fe25f84ac8213 0x14bc311c57d09e9 0x6ec22b4625800a 0x155a313c3f907fe) (w 0x188e17880050c46 0x13ea314c57d0aad 0x12ec25644fb89fa 0xd7424983f089fb)) (q (w 0x18b609e817c8c57 0xb12317c2290339 0x114c17c46318546 0x18ce2438483064a) (w 0x6d624381b50901 0xaf2240c4bd0339 0x28c2d0463584f6 0x13dc27a80048c6f))) (q (q (w 0x7640e982c289eb 0x8e424b835e89ef 0x176422185dc8c73 0x18f602880e88c77) (w 0x133225fc351097d 0x30c072463f84f6 0x190e18184c88c83 0x19160b7862f0499)) (q (w 0x902323c09b06c5 0x5a40ce46498446 0x192e16885d882d3 0x1922312c6250329) (w 0x124411b464d82aa 0x18fc13d80a70c9f 0x18fc13d864e8ca3 0x14be29781948c7f))))) (q (q (q (q (w 0x193e1af848f0991 0xbc2329c48d07e1 0xa240ce45578aae 0xa54146819c8cab) (w 0x133232cc5a30caf 0x19761ae865b891e 0x90a32fc0a30b49 0x29c31b4661836e)) (q (w 0x19e03381be8c6f 0x12331c2cd06c1 0xf32277c4f109de 0xb341ae44f1875e) (w 0x199e24884cc8ccb 0x2ac11b4669846e 0x26c1af466b850a 0x12f415684e28cdb))) (q (q (w 0x19c614285a28cdf 0xa5a32ac28f0ca9 0xa0415e4673836e 0x8e424a83f28ceb) (w 0xb2c10682a48cef 0xe841af4679858a 0x19f61f3841e8cf7 0xb140eb81b30425)) (q (w 0xa2c0ce467f8592 0x1a0616482c50366 0x1a0e06e835306e9 0x1a1616581b1047d) (w 0x1a1e24284150911 0x1a2615483c109bd 0x672345c0510b0d 0xb2a145c28b0526)))) (q (q (q (w 0x124127468d8256 0x4d411f468f808e 0x1a4e1f3841c8d23 0xb2416582a70515) (w 0x67414586308d2b 0x18c634a820f040e 0x1a5e19e83bf07c1 0x9340e980d702e5)) (q (w 0x110c26546998496 0x3d400e80f28d37 0x90c13286728d3b 0x74c1644673848a) (w 0xa9c107819c8d3f 0xa8e16282cb0546 0x92a350c16f0495 0x7c11f46a38552))) (q (q (w 0x1064271401d803a 0x1a262748688803f 0x176a352c4e90589 0xe8413346a78856) (w 0x7560ea86188d53 0x17ba30cc041083d 0x12a412246ab8966 0x75c26e46ad893a)) (q (w 0x1ac615282c90d5f 0x195227dc4fb0009 0x1a7c12546b3840e 0x10bc2f4469f854e) (w 0x5c412746b58862 0xb2415386548d6f 0xabc30d46b98596 0x12bc0ab82448c37)))))) (q (q (q (q (q (w 0x1af60ed824a8d77 0x88c12481d9049d 0x1afe1f1840c83b3 0xdca330c6610489) (w 0x9b434846c18782 0x9a613484ac8d23 0x922361c1d304a1 0xf8c20746c58c36)) (q (w 0x1b2615482488d8f 0x19ea365c48109b9 0x66c14c46cd8156 0xf9c20d4299832e) (w 0xa9c36182c88d9f 0x137c23584808d87 0xa042d246d189c2 0xbc431485488da7))) (q (q (w 0x110c222862985a6 0x1b5e21885dc8dab 0x1ace35c86b30545 0x56e01181b902b5) (w 0x122fbc0b90bed 0x13cc00244f989f2 0x13ce2958194800b 0x652295c52d0329)) (q (w 0x14e411041958a62 0x14b62aa82f08443 0xbc2298c55905e1 0x15a41f242f18ab6) (w 0x15562b683e48a73 0xf922acc56707c9 0x15941f2455b8ad6 0x13ce2bf84f287cb)))) (q (q (q (w 0xf92296c57f0a59 0x160429e43e58afe 0x15962c085708a7b 0x14aa002c5810009) (w 0x16042ac452b8b02 0x140e2be85028ab3 0x146a286c57d0a19 0x15f4292451b8afa)) (q (w 0x15262be85488a4b 0x14e22a8c57d0aa1 0x15dc28e45398afa 0x6562bb81948a3b) (w 0x152a288c5630a21 0x158c2b0454b8ac6 0x13e62b184f88ac3 0x1482298c5630a61))) (q (q (w 0x151428b45218a8a 0x14a62a285288a2f 0x14fa289c5450a25 0x1514283453f8a8a) (w 0x151632282508a0f 0x322b1c13d0ced 0x10022b3c0d701a6 0xfda2b4c4d10882)) (q (w 0x185411a456b827a 0x10bc2ec456d827a 0x198414b82428ae3 0x93214bc4a7097a) (w 0xedc29845778c36 0x10b42ec457d8772 0xa5e24d82968aff 0x160613d82810b41))))) (q (q (q (q (w 0x18560fe80510305 0xb22322c13d0469 0x9c12046778556 0x8fc0ad8114804f) (w 0xfcc24684c882b7 0xd3c1a686228483 0x1b6619983ce869b 0x189236dc621046d)) (q (w 0x67236ec16102c6 0xbc236fc20d040a 0xf32370c3310666 0x7ec15e46e38762) (w 0x27406484fa8dcb 0x1b9e07580e9014a 0x392374c16502f9 0x13ec375c09d018a))) (q (q (w 0x1b9e373804f009a 0x1b821c7c38f0dc5 0x1b62370c38f0dce 0x9f415e4395872a) (w 0x13406480e884fb 0x1b8e06186c88db3 0x96c279853b050d 0x1b9e15482c08a77)) (q (w 0x1bb622183970481 0x1b861cb86e1079d 0x1bbe268853b0991 0x9dc378c4b90999) (w 0x7fc27985348de7 0xfde00b83f68a6b 0x1b4237ac2230485 0x139c15482c3051e)))) (q (q (q (w 0x1be61f184988def 0x18aa37dc1a309a1 0x1bc2224c449059e 0xe4207462b84e6) (w 0x7240e186be8dfb 0x13c05280ea8dff 0x1c061f183f2809f 0x1bf2381c2a90585)) (q (w 0x118c24346fd806e 0x1c1e07b811e8e0b 0x5fa1fbc13f07ed 0xc1c1f8470982ba) (w 0x1c3623184e08e17 0x1bf625883e30df9 0x1262363c4b10d8d 0x132a1f6c4c107da))) (q (q (w 0xac00646538ca6 0x9cc14e82b68057 0x1c1e0e387068e1f 0x13b237dc1a70df5) (w 0x1c4626f84e308c6 0xaea389c4b10d7d 0x139c1634715853e 0xbf417f85f28e2f)) (q (w 0x1b6437586228be7 0xc642f9804f071e 0x1c661cb83cf079a 0x133238dc3970799) (w 0x7bc299471d896e 0x5bc20e471f83ca 0x83c368472188ce 0x1bde27382a90dee))))))) (q (q (q (q (q (q (w 0x1c8e27382a50da1 0x83c10382a50d95 0x13c27a46cb89ce 0x67236cc6d90dd6) (w 0x90a103c20f040e 0x7742394027804e 0x1c9e1a9800c8e4b 0xaea38ac1eb0e29)) (q (w 0x152c2b947298dfe 0x212395c44d05a6 0x92a00dc0870036 0x1104268408582ce) (w 0x1cb61e28370810f 0x1cbe16880a506c5 0xba2398c27b0995 0xdbc1734733865a))) (q (q (w 0xea21b7c0470656 0x1a121d4c3ad05ea 0xeb627482a5051e 0x1a02342c4430ca5) (w 0x1a0627482a90d86 0xba2361c4630d95 0xdcc1ba83bf0082 0x186601f86188e6b)) (q (w 0xdca342c27b0d09 0x187c1ba473781b6 0x1ac4145437581b6 0xecc1e646b18526) (w 0xcd619a83ce8e73 0x1cee11186610d89 0x1cf6277854705a5 0x93239fc0c30d55)))) (q (q (q (w 0x16c07747418552 0x77435e4743816e 0x1d1605a800c8d7b 0xd7a3a3c04502e5) (w 0x1af42404749814e 0x1d2e30d84e109be 0x1aea3a6c2950c99 0x2f43a2474f817a)) (q (w 0x9fc37d82bc8e8b 0xe0c1c2835e8ea3 0x1d4e05180e4870b 0x136a3aac34507bd) (w 0x1ac086475788c6 0x11a41e184e080d7 0x1d660a8823e821b 0x1d6e1b8804706e5))) (q (q (w 0x1c9626d872509bd 0x1d623aec4a50eb5 0xd4c04c475f8522 0x26606a80b3044e) (w 0x1d6a3b0c3e707fd 0x7ec23d476386a2 0x1d9e09a83fc8ecb 0xdca3b4c1750879)) (q (w 0xdca3b5c351078a 0x7ec31a476d86a2 0x1dc615482508edf 0x1b023b9c16d049d) (w 0x1041ba46c186a6 0x12bc122403f807e 0x6e40ac43758446 0x1dde0a883748eeb))))) (q (q (q (q (w 0xddc1b982e50e4d 0x181610086048e4f 0xc1e183838305e1 0x13ea3bcc3e70c05) (w 0x19723bdc0a1015a 0xd44396465d872e 0x12cc065836a8e5b 0xdf4079477d8696)) (q (w 0x36c1bd837681e7 0x1dfe22a840086ef 0x13423bcc4350ef1 0xcbc23947818356) (w 0x1e0411a478383be 0x129c34f47818506 0xb1414586b10f0b 0x1aea358c2a909d2))) (q (q (w 0xa9c04247878176 0x1e2e14082b68f13 0x1b9a3c6c3c106ed 0x185c126478f84da) (w 0x1e4e05186a88f23 0x9ac0b5809501c1 0x5bc34947958496 0x1e5e24084ac8d27)) (q (w 0xb5a01fc03f01e9 0xe5c13347998622 0x1e7622684ca8f37 0x1e7e20e832d05cd) (w 0x1e8606b805901dd 0xb0a301c79f0c05 0xe5c33447a384da 0x17e02f80ee8f4b)))) (q (q (q (w 0x1c4a363c4270d8d 0x109c37e4713884e 0x1d36257874c8dfb 0x1ac2380c4270e01) (w 0x4ac34046b18246 0x8540cb82168d03 0x85e1ce8448842b 0x442224c39d0be5)) (q (w 0xfd22f9c30f0626 0x16d23d3c3e3027a 0x1a2c2c947a98d4e 0x1e9e21387a68d17) (w 0x1d520a1c1430471 0xdfc1ee475589ca 0x1640b5818a8f57 0x1ebe1a883788f5b))) (q (q (w 0x1ec61ce864306b9 0x1ece277850b015d 0x17723dac1a10291 0xf041bc457f8afe) (w 0xd041d283de8f6f 0x1eee0b686a28f73 0xdae06583b706d5 0x17d23dec55305c1)) (q (w 0xcfc17c45f58436 0x32c074433f8686 0x1efe0fa86088687 0x93a3e0c075023d) (w 0x10d420e47c38806 0x13fa3e2c3e702da 0x15602a87c789de 0x13d429985150e0d)))))) (q (q (q (q (q (w 0xa2c346470789f2 0x1f2609e82388d1b 0x110422184010b31 0x9323e5c4a90942) (w 0x2023e6c4ab01b6 0x20602d86df00ca 0x13d23e7c0cb01c9 0x2343d947d18192)) (q (w 0x15dc0b3862e8fa7 0x2ac33447d584a2 0x186c27146698742 0x1f661cb835e8faf) (w 0xb823edc4330839 0x93a3eec5570aa2 0x29c07347df81b6 0x111e223860881cf))) (q (q (w 0x1d1e12587470499 0x3ba3dec4fb0f79 0x36c07a47e1816e 0xdce30f83728fc7) (w 0x92a3f2c1e30575 0x6b41f947e78446 0x1f1c02947e98352 0x1fae0d482bc8f8f)) (q (w 0x1fb625b83910991 0x18223f7c0db04a1 0xe5c32847f188ba 0x1fd605386da8fe7) (w 0x5123fbc21b0469 0x13cc2b747f98a3e 0x4fc16883f48ff7 0x58c16f86c6827f)))) (q (q (q (w 0x12dc1c184c882c7 0x31c06684fa87eb 0x1ffe1a587b08ffb 0x1032400c48d0819) (w 0x1bd20e7c1cb039e 0x6b423e4803895e 0x201e05684f4900b 0xcc404c03b0301)) (q (w 0xc6423d480b85c2 0xe43e9447b8646 0x12cc3558369101b 0xcc1a1480f8696) (w 0x204e00c81829023 0x1fae0be87eb0291 0x1ff427d82df06d9 0x1124222847c902b))) (q (q (w 0xb3c385835c902f 0x206627287aa8e17 0x13ec1b6804d1011 0x1341a148098ffa) (w 0x1c761c8871c9037 0xdb416d836b05e1 0xf8c40a870b0196 0x1ef240ec34b0966)) (q (w 0x17bc1b6831d1022 0xd2c259881d0196 0x17be3e7809d014a 0x274052831d0f79) (w 0x207636485a29023 0x5fc0c181c302c9 0xe8c1d282f8903f 0x11602286a29043))))) (q (q (q (q (w 0xdb4411c03b02fd 0x1e72412c0cd009a 0x18242b7879d8972 0x132a413c3910a5a) (w 0x6440b248298972 0x207c3da81490302 0x20b6294881e9057 0x20923cec2730f39)) (q (w 0x148440484fb0f6a 0x95e12b84988a43 0xa7415b82590239 0x20260f2871f00ea) (w 0x2096290839d05e1 0xd2c11680a5013a 0xdb418e83830966 0x17bc3e780cb0efa))) (q (q (w 0x20aa417c4b30696 0x1427c85230a3e 0x9543a886dc9057 0x202415e82bb0fd6) (w 0x147c36c850900a2 0xdb402687bd09f2 0x274052834b0966 0x20bc2e48343045a)) (q (w 0xdb418e87cf0bde 0x1df41a584b30196 0xdac1168824905f 0x274052834b0966) (w 0x4ac15486a4904b 0x1a962d585e30522 0x20c60bf87b50301 0x11f40f486fb0ddd)))) (q (q (q (w 0x20ce37b85ae8ddf 0x20cc41ac2910de9 0x8b435284af0dde 0xb4c17e83030562) (w 0x12cc11685210a9a 0xebc412834b06ba 0xdb418e80a30136 0x12cc1a580a5013a)) (q (w 0x1f3c065882f0766 0x1cf22f7c5ef0efa 0x17bc2da46ef8026 0x2096263823c8bdf) (w 0xdac178881b09f5 0x134074481b8966 0x206c38583e31022 0x12cc065836d063a))) (q (q (w 0x882385c09d0696 0x1b743f5422189f2 0xb8440487510a3e 0x1441ce850909f2) (w 0xdb417886d9009a 0xee41b583430e1e 0x29c29085530196 0x16fc259834b013a)) (q (w 0x17bc053877d0e16 0x1ec4178404d8f9e 0x137c25a83b906d6 0x14841d784e90552) (w 0x12cc1a5809d0e16 0x29c2e2804d0efa 0x207a026c5ef0f9e 0x14ac19185230816)))))))) (q (q (q (q (q (q (q (w 0x5fc0c181c30c12 0x136027804c80a3 0x13602683b30ef9 0x13e13c81410479) (w 0x1342d880a70f9d 0xd0e2c981418bde 0x2e40adc29502b5 0x30c2d286c5024a)) (q (w 0x170435583e9071a 0xd7c1a186a90bae 0x1ac42d0436b8696 0x17be067873c8a43) (w 0x5fc204882d0aa9 0x12bc05c873a8aab 0x1c2e2df85cf103a 0x17be01c83010bdd))) (q (q (w 0xe443048273104d 0x202613988288fd7 0x148c2b2879d0a55 0x7ec3f582db103e) (w 0x60c0bf81c303de 0x17bc18080130032 0x1aa401c80c30e16 0x12cc1b4835f06c2)) (q (w 0xdac2c986ab0696 0x7f419c452b8282 0x146406784ee8acb 0x6040bf80190f6a) (w 0x33c37745ef8072 0x30c3b8815d0bde 0x12cc1b480390602 0x200a2f7c6ab0696)))) (q (q (q (w 0x207435280b90522 0x1a042d046a58562 0x14aa340c6a50b8a 0xd2c1af83610bde) (w 0x584304436b86d6 0xe5c1b5452b85b6 0x1aaa1b5c34b06be 0x5c420f45ef8dc6)) (q (w 0x1b8e06b800c8d4b 0x188a3cec2a50499 0xe4e0548393073e 0xe7e00880150305) (w 0x93c00880150e11 0x93a311c223101e 0x30c31147098446 0x1f402946238d56))) (q (q (w 0xa740b2871f0302 0xc8416d811f053e 0x14042918393062e 0x414081800509f2) (w 0xe404686230152 0x1aac1a584b306d2 0x4160f3852e8207 0xc8609b81a30479)) (q (w 0x207a1c9c07d0f8d 0x5fc297852b0a4a 0x10cc23186ce8a03 0x1c7c14f82b48c47) (w 0x1f1c0c146cf8a5e 0x13e4297871f0e2a 0x204601c87b589ea 0xc0409d813d0e79))))) (q (q (q (q (w 0x1cf426385629037 0xe41af83610602 0x1aac1a584b306d2 0xe44280482d847a) (w 0x5fc0c183210386 0x8e410d882d0026 0xd7c1b083011036 0xd2c25983690072)) (q (w 0xcdc03e43218d56 0x1aac0678320866f 0x13d4367432186d6 0x7a4297436b89f2) (w 0xe442ab41f383e6 0x186c12946cf873a 0x4160f881049037 0x8bc38f81af06d5))) (q (q (w 0x173a0f8c4f90436 0x178c2cc85ab0d62 0x8d410c824e86d7 0x5f40ae86ab0186) (w 0x70c3e3817e905b 0x20be27a852f020a 0x5923fbc2750fed 0x1be60c9825b0df2)) (q (w 0x20ce14e829f0a5d 0x1c40e687c70301 0x9c4080852f023e 0xace27a88330566) (w 0x9de25c8277099d 0x172441bc6c90b81 0xad414f81649073 0x86c117871f02fa)))) (q (q (q (w 0x20f641982b69077 0x20fe27a81370466 0x102424c822f0579 0x20a438f484182fa) (w 0x210e419844d056a 0x210c09b883b0469 0xc5c18f82db0eca 0x9ec38e839d05e2)) (q (w 0x1dec2ba84f909ea 0xe405680050a46 0x9ec2b6431f811a 0x20fa18fc35b063e) (w 0x9bc4084575811a 0x7c411a827984f2 0x1cf418183050aea 0x7c601c808d015a))) (q (q (w 0x86c41d871f1081 0x4f413c82350922 0xd2c18f835d03e2 0x1429184f90966) (w 0x7c60468039015a 0x9e60e581cd023d 0x71e0e381c5023d 0x1f0218fc27902fa)) (q (w 0x1f218fc31f0542 0x1c60c087c700e2 0x1b7429780f7038e 0x71e01c84f50a2a) (w 0x102408b83930301 0xe4e01c849904c6 0x5e408f807f00e9 0xe4c2468261081a)))))) (q (q (q (q (q (w 0xe43de84f50a12 0x10240c040758326 0x97c03e84990f8e 0x11f422f80750232) (w 0x1d60c980390f7a 0x97c22f81fd0f81 0x64c24c840d04c2 0x46408b826280ff)) (q (w 0x101c23b81ff00f6 0x5dc0bd807f091a 0x1d60e3819300ea 0x1ee36e882f02f9) (w 0x1ec0d78105063d 0x150410d822f01ee 0x1fe27a85150a12 0x5f403cc079023d))) (q (q (w 0x12642aa84090f8e 0x45e12d825504b2 0x1c1a038c27900e1 0x3dc2978071038a) (w 0x8c403084990972 0x13d428a8505026e 0x9e40b24071811a 0x145407b810502fa)) (q (w 0x148c40f87c709ea 0x12cc1b48039000a 0x1c43fb86ab0696 0x1b3c18b82db0ab6) (w 0x13e427a839d0722 0xda401c808d015a 0x2ac355834b0966 0x8c4119807480e3)))) (q (q (q (w 0x14dc284857b026e 0x23401c87bd09ea 0x45c141807a80eb 0x1ef403a807f046a) (w 0xbbc17e8303060a 0x1c41ae873d05da 0x23401c80ad0ef6 0xd2c259836903e2)) (q (w 0x15b2038c0ab0d56 0x1d61ad856b098e 0x1ec0d681a71059 0x1c4056813d0e02) (w 0x1aac04683690072 0xd2c25981410642 0x8bc261849880ff 0x90408283eb105a))) (q (q (w 0x4f403f881f0f8e 0x14291807506ba 0xe403880ad09ea 0xc84355808d06d2) (w 0x1d61a584b30282 0x18b40bf80790f8d 0x8d437c825504b2 0x1c409e80750436)) (q (w 0x50405680050a46 0xda401c8321011a 0x1c6355834b0966 0x20cc38f8271056d) (w 0x1d627c84f50566 0x203c03a81ef04f9 0x12cc1b48039011a 0x170203ac6ab0696))))) (q (q (q (q (w 0x1d400b835d0206 0x1c41a583210282 0x1aac061883880eb 0x1cf2038c07500e2) (w 0x1d61af83610602 0x168203cc30309a1 0x5c406407f903a 0x12cc355835d06d2)) (q (w 0xcc41141038696 0x1dec08bc0d106da 0xd2c1dc83b705e2 0x174c35885ae8233) (w 0x11f208fc59d0bce 0x11ec31482fd0606 0x1dd20b2c3b7015a 0x5e620081778046))) (q (q (w 0xb44183821d09f5 0xd7c1b085630472 0x5ee1a583b9027a 0x18a20c9c3b905e1) (w 0xd7c1ce81a78772 0x6be1a58361070a 0xa0c0e1850100a1 0x5fc0c184950436)) (q (w 0x4ec0098239047a 0xe141ce81af0002 0xd2c259835f06c2 0x133c181811880a3) (w 0x8c4117849106b6 0x71e1ce8118835f 0x12cc11881af06ba 0x1f6a0d7c0510696)))) (q (q (q (w 0x137a0f8c3e708c6 0x8cc26841fd8552 0x14c0e6807c83ff 0x1ec417881f02fa) (w 0x8d413a82830a66 0x13bc27f84f903fe 0xc0c18280050a46 0x1dec2a682d305fa)) (q (w 0xd6c0d780a1015a 0x2b4314400580a2 0x7cc22684d080f7 0xf942b984990972) (w 0xb4c2a3854b0a92 0xbc01b81810822 0x1ec18e832306da 0x8cc09b835b015a))) (q (q (w 0x1c7403c834b022e 0xd6c00281170466 0x144259834b035e 0x64a002c14100e2) (w 0x7ec41340798ef6 0x1ee15e839d03ca 0x182407b81c50239 0x60429c84990972)) (q (w 0xcc01d82df006a 0xbc428b80d106da 0xe0c259834b0d9e 0x4dc03c83b9073a) (w 0xd741c1839d038e 0x14405081af000a 0xd2c36680710966 0x45c08c817a800b))))))) (q (q (q (q (q (q (w 0x12cc002813d042e 0x1b3a002c0710696 0x1eac2cb40518772 0x466000862881ef) (w 0x506169854b0a3d 0x5ee1dc80170c51 0x5c3de4193876e 0x4c41d682c4835f)) (q (w 0x1bec0d486e8838f 0x14f429482870322 0xdb4170854f0aa6 0xecc03841918fa6) (w 0xbc41841cd82ea 0x47201bc36d006e 0x71426881018202 0x1444057827709e6))) (q (q (w 0x60428c851f0342 0xcc01a803b1062 0xc08b80d106da 0x1f1c082807c806b) (w 0x1f4c41584f504ee 0x134201dc08d0236 0x156424c84b90322 0xb8404f808f0a9e)) (q (w 0xd401d836d035e 0x64c17e8303060a 0xd2c1ad80170772 0x13400280710966) (w 0xc7401b403582ea 0x142c287852d0a3a 0xde0018001015e 0x88c385874f0acd)))) (q (q (q (w 0x11f201dc5910b46 0x1f623b846103d2 0x4163e987dd06d9 0x4140088015103d) (w 0xdc1dc86cf0a4a 0xd741d08383073a 0x14259834b006a 0xd60ba8071009a)) (q (w 0x71c16481d70ca9 0x173a082c4e90262 0x1bdc2ce403b8076 0x19cc2b3824c8237) (w 0x173c11184af0f0e 0x1bdc2f3411d8b22 0xaa434f87468323 0x4c427481a18446))) (q (q (w 0x52408b41918322 0x1bec0f9851b09ea 0x14259834b102e 0x64408d41af82ea) (w 0x9dc0d785c1023a 0x13400281930606 0x26c0ba8071075e 0x3fc0e68035080a)) (q (w 0xe841ae80a9013e 0x4c42d4411b8696 0x20d42d4411d8246 0x41608284e08323) (w 0x13a408e81af875a 0x75c41a858c83af 0xdac01d84af0322 0xb24253869883af))))) (q (q (q (q (w 0x187427482a903fa 0x75c2e2858f0b7e 0x7ce27586b283d3 0x14026811b03d1) (w 0x26c0ba8071075e 0xd60e68035080a 0x1341a5867b0075 0x5d400285bf006a)) (q (w 0x1aa42fb85a88077 0x178c2e284af0446 0x5d4002804d0b2e 0x46e01a879b0076) (w 0x1a0405d80b30dc5 0x88c3a6874a839b 0x75c0e6858d09d2 0x14842c741cd86d6))) (q (q (w 0x13408d86a9039a 0x5d403883af000a 0xd601a879b0076 0xd7426883030325) (w 0x1c41a583a10502 0x1f4a01dc03502ea 0x200c2ec411b81a2 0x134413685c10136)) (q (w 0x1403881930606 0x64e1a5817506ba 0x1ee03d81ef0579 0x12640be84090ab5) (w 0x9fc262871f0292 0x14c428d807b04e6 0x23c1b6831d0d9e 0x12cc1a587b30fa6)))) (q (q (q (w 0xe0c01a804d000a 0x1ee1ce817500e2 0x7bc0fd83b90fd5 0x1ec1cf814983ca) (w 0x64c1c1839d006e 0x1403884b30696 0xec01a8175009a 0xe140d38360806f)) (q (w 0xdc1af839d00e2 0x60a01dc1750696 0xd8400c80130292 0xd401b835f073a) (w 0xec1a5817500e2 0x604017836c806b 0x90434884d0806f 0x714405403b8886))) (q (q (w 0x58c068810106da 0x18242a884f500e6 0x1262039c4b30aae 0xfbc1f581170442) (w 0x134203dc38707ea 0x45c09c83ef00e6 0x12cc379855709ea 0x1c4002807b0772)) (q (w 0x85c054809f02ea 0x1bcc1a5835d006a 0x1fa414340738966 0x40637f817c80f7) (w 0x4020a4c52b0c12 0x5243ee41018a56 0x45c3e9836d063a 0x134425c83ef0896)))))) (q (q (q (q (q (w 0x14038871d099a 0xb4410b8175009a 0xd41a584b306ba 0x126425c807a8293) (w 0xc04787dd07c6 0x143429f836d015e 0x1ee2ab82f10236 0x45c24c808f0f65)) (q (w 0xe1c1fa83ef07d6 0x60c1dc807a8307 0x1c4002804d0292 0xb4410b807302ea) (w 0xd41a584b306ba 0x1f72039c34b06be 0xc047849907c6 0x46c286836d015e))) (q (q (w 0xee426083830aae 0x207c2be852680f7 0x4400a813f07c6 0xd2c329807b0002) (w 0xe841ce80710966 0x5d40268005006a 0x1f7203dc07306b6 0x2341b6811b863a)) (q (w 0xe0c259834b0006 0xfc41f1839d00e2 0x5d4039835b098e 0xee42964193806a) (w 0xfdc0c980af0a16 0x1c41c1807b098e 0x1401a83a1073a 0x1ee0398175009a)))) (q (q (q (w 0x5409f83e3103d 0x605780010022 0x126410f81010a65 0xf8c1f984c10896) (w 0x11740e883368023 0x5840c086bf00a6 0x20a200ac0030dfe 0x5430484b904ae)) (q (w 0x4409c83ef00c2 0x15741b687dd07c6 0x14b406785030a0e 0xe0c2ab82f10a62) (w 0x1c425983b90006 0x1ec1b082d1073a 0x1cc1cb83a10696 0x5601a8175009a))) (q (q (w 0x1724030c6f70b81 0x1f208fc11f0203 0xdb4405811f0aca 0x58c08b80d107de) (w 0x154427a85790aba 0xd2c2ab85310a5a 0x1403883af0966 0xd41688175009a)) (q (w 0x1c41c180150772 0xd2c03d8361073a 0x5d403983970742 0x1c540298180802b) (w 0x14c430485030e3e 0x14e3ee852b0aae 0xc046836d063a 0xc740af803680e7))))) (q (q (q (q (w 0x144429684f30e3e 0x1cc05787b30a16 0x524168827f0306 0xd2c133835d0c56) (w 0x14038804d0966 0xde0ba8035042e 0x195c039c6bd0fad 0x91411f849b052a)) (q (w 0x17142d482230172 0x2024029407b8b2e 0x1f74008813907de 0xe0c29880cf06da) (w 0x139407b40538006 0xee4029407d8b3a 0x1c402684b30696 0x5401b8175042e))) (q (q (w 0x1c7a029c03505a2 0xdb41f7880b1012 0x13d40688163022e 0x12cc2ab85310aa2) (w 0xd2c16880530772 0xdc1c18035042e 0x14e0ba8071002a 0xf8c00883ed07e1)) (q (w 0x441c1811a8023 0x23c1b6831d0a62 0xe0c2598003011a 0x143429280008007) (w 0x14c1b0800300a2 0x85c02680050696 0x1c400a8037006a 0x45c3da400182ea)))) (q (q (q (w 0x27c05483ef0896 0x1bcc354835d09a2 0xd2c00083a10502 0x5401a804d0966) (w 0x2054178400182ea 0xd7c1ae809d059e 0xe259834b0e5e 0x179a002c2230f75)) (q (w 0x1922008c4e909ce 0x7f40a5828f0936 0x13d200ac2230e96 0xdb4054809f05be) (w 0xd2c10b835f0aae 0x13a400a40358966 0x16442cb8343006f 0xa440958606809b))) (q (q (w 0x1400185e480a3 0xe1a1804d006e 0x26c0518659047d 0x1d2c0cb814b06be) (w 0x88c1a585d309ca 0x15f40d487f8800b 0x29410b824109a2 0x1734002844304ce)) (q (w 0xebc000804d0006 0xee41d9822d0686 0xe8c17c4003876e 0x167403e87b908d2) (w 0x1d242c840058b2e 0x57435f404d8b7e 0x11643dd86a30b36 0xaa40fe84e1094e))))))))) (q (q (q (q (q (q (q (q (w 0x1341a1859709d2 0xa2a029c34b0966 0x13a416482c50402 0x27e09580718552) (w 0x33e05386370b8a 0x1341d9805306be 0xebc1a583430006 0xeb427481048007)) (q (w 0x16e4098866d0b72 0x54026c0010696 0x5604d803b0022 0x14e2748131035d) (w 0x82432a82a50589 0x99a07bc6b90402 0x1ac42cf4015802a 0xd2c2dc85b10d9a))) (q (q (w 0x1b3408e41058002 0x45e1d9834b0c3a 0x442f382110d29 0x110c0ff82408023) (w 0xd7c05585a90022 0x1692008c34b0b8a 0x1a3408dc5c10156 0xb24155821109d2)) (q (w 0x4427485dd0422 0x134411985c08023 0xd7c00884430482 0x4141d9834b022e) (w 0xc1d983af002a 0xa442d740038b92 0x17a42ce87590146 0x1f2c26840118136)))) (q (q (q (w 0x544257826d048a 0x16a200ac5990eb2 0x165c05185e30ebe 0x72429d41058136) (w 0x1ffc26884770df6 0x18a436a82fd102e 0xb3400b80150146 0x8b41a1834b06ba)) (q (w 0xa3c39140158136 0x47e2cc81178eb2 0x47c05181170b55 0x13a400a801100a2) (w 0x26c1d783b9076e 0xecc0018343020a 0x111a008c34b06be 0x13440e084b90606))) (q (q (w 0x56136828b099a 0x138424184510549 0x167400282110872 0x162cb812b09d2) (w 0x540f182a9058d 0xd741dc83b702ca 0x2ac2c6812b000a 0x16642cb858f09d2)) (q (w 0xecc1a183af06ca 0x1600180110696 0xb1416582090549 0xecc0678004802b) (w 0xd2c1af80110686 0xebc1d9804c800b 0xecc35885b88023 0x442d880ab0b3e))))) (q (q (q (q (w 0x14000834b06be 0xd7416685688023 0x12bc3ac86ad04da 0xd2c1d985e302a2) (w 0x1361d7809b00a6 0x14630e80ab0239 0xecc02882a90591 0x1342ee84e70422)) (q (w 0x14e00180050022 0x9b426684b503f9 0xebc2e284e9002a 0x78c3c784d0819f) (w 0xd2c1ae81650daa 0x33c1db83b9015a 0x13402983b300a2 0xe00280110006))) (q (q (w 0x10e40a6845107f9 0xe0018266800b 0x1722008c61b0da1 0x8a43ca40038006) (w 0x14ca026c7d5033a 0xada028c62b0ea2 0x14602882bd038a 0xdb2029c27b09a1)) (q (w 0x1ff407484fb0066 0x276259834b013a 0x1d82067c4910469 0x2741784105886a) (w 0xd7400b83b9013b 0x17a208bc2670696 0x1f5c272845908ee 0x9b411f814b0e96)))) (q (q (q (w 0x1ffc2f184d1096a 0x45c16782fd0606 0xebc1a187770b26 0xd74133809b0766) (w 0x16d208bc2230696 0x54c3a5411f8002 0x22c09287a1001a 0x8b404d80af0b4a)) (q (w 0x176a045c0e30446 0x3fc01a82970eae 0x175c2ee84e50116 0xc741b382f10a26) (w 0x5c1d982b1075e 0xd2c08b811f06ba 0xc133809b0076 0x57436385da806b))) (q (q (w 0xdb40618773049e 0xd2c08f8223006a 0xd2c1ae817b0966 0x12bc2ec403584ce) (w 0xc0c268826d0486 0x99c04d8035059e 0xedc111834b06ba 0x22e06784cc806b)) (q (w 0x14c13d80af87de 0xd42e040cf8b82 0x8d40a0814681ff 0xc0c26684910f02) (w 0x33c07f805304f6 0x99c1ae8017006a 0xe00180010696 0xd63e780a50139)))))) (q (q (q (q (q (w 0x27625781510209 0xe0c1ce83b90069 0xecc2cb80a58006 0x53c2b386c4819f) (w 0xe8403d40ff8296 0x16e406780e301fe 0xecc00183af0002 0x33e3a6815a80f7)) (q (w 0x52c30d80730099 0x88c37a823f0936 0x1ce30d8084809b 0x21611182950cb2) (w 0x13414a80730cad 0x4ac2e4404d8446 0x1f940c2407380f6 0x92c14d861b0296))) (q (q (w 0x88c070816b007a 0x3fe006816b049e 0x13405a80bd00e6 0xd9411183af023e) (w 0xd601a858c809b 0x254125816b0019 0x8fc0dc86c50c36 0x17b41118115021e)) (q (w 0x1f7420383f280e7 0x110c1688479028a 0x1d340c285cf03c6 0xf430d819f0296) (w 0xb40b5824f0496 0x26c05a8361001a 0x17b428f836d00e6 0x32c04285d30afa)))) (q (q (q (w 0x4259834b0b22 0xd402688190446 0xe741dc811f006e 0xe3403d83830742) (w 0xde1b283af0006 0xabc30d86570c1d 0x195c04a810e807b 0x92c0b5816701c2)) (q (w 0x1ce111803d0492 0x1cc05a80bd01fd 0xee401a804d006e 0xe74111838306ca) (w 0xc1c683a1023e 0x195c2f6800c806b 0x92412580d302ce 0x1e8405c8223007a))) (q (q (w 0xde2d280b9024a 0xc1d0811f006a 0x182201ac5c100f6 0xadc0f581f5053a) (w 0x1842026c27b057a 0x2dc006407381ae 0xe5c2eb407b8162 0x51a04ac003010b)) (q (w 0x13bc1f781ab0a32 0x8f424880190996 0x33406387f5046e 0x1642058c001014e) (w 0x1efa063c58d013e 0xadc15e8583053e 0x166a066c1290e1e 0xdb416c82df0ef2))))) (q (q (q (q (w 0x1e434280d10b32 0xe0c259834b06b6 0x13d2070c39d0686 0x87400c869b0232) (w 0xd8411b823d0922 0x9ec066807d01c2 0xd2c1b2839d0d9e 0xc1c1838d075e)) (q (w 0x31c2c683b90796 0xd404a8343014a 0x16ca03ec0030742 0x168a052c59f0d62) (w 0x1722066c131024a 0x4038c0a500e2 0x82424040e1819a 0x540fe82c90532))) (q (q (w 0x3842d184e90552 0x2941d78035045a 0x25403e80cd0002 0x1361ce804c802b) (w 0x49409785850772 0x1de42ec40e18706 0xb7c2ee85db0d0a 0x161c1b6875505b2)) (q (w 0xd2c1ad807901a2 0xee4026839d0b6a 0xebc1c684b30706 0xfbc314404d8002) (w 0x8f424880190996 0xee40268361046e 0xe0c1a5839d04f6 0x25403e801501c2)))) (q (q (q (w 0xc1d08003006a 0x12bc0a886488007 0xd6001871a802b 0x42d885ef0b65) (w 0x1e619684da809b 0x92203ec61b0fa9 0x165a04ac0b9007a 0x1642063c0cb018e)) (q (w 0x34606186c90196 0x1aac06880cb0b1d 0x1b242e440d18006 0x1f2070c6ab0186) (w 0xaa416482090e7e 0x18742df85c509d2 0xd406880e1009a 0x32c2cb404d8006))) (q (q (w 0x1aac065810281a3 0x1bfc15c40e184ce 0x28c14085990b36 0x67c070829b0a5e) (w 0x1f43bb82490ee6 0xd0c026862b0446 0xda401c84f50136 0xd2c1ae8017011a)) (q (w 0x1aac06184b304ce 0x34435540e18006 0x3fe3a2858c81a3 0x5ac065858d007a) (w 0xe841118249049e 0x38435580c30686 0x1df42c7403d8006 0x14201ec003007a))))))) (q (q (q (q (q (q (w 0xa0404680a909f2 0xd7c081834b06be 0x12cc1b4803901c6 0x16a2028c6ab0696) (w 0x33a04ac5b9012a 0x167c36280a9824a 0x2e40544037806e 0xda054c59f0d8a)) (q (w 0x88c30540378002 0xdc05980bb001a 0xe3406180010152 0x30c00080950742) (w 0x170402883a10d56 0x14616c8368806f 0xd402680370079 0x9ec05840378006))) (q (q (w 0x13600c8074807b 0x25601a800301a1 0x4742d4807b01e5 0x2a41a586cc8153) (w 0x17341b282a900e6 0x1ce39f80010b72 0x23405684f51079 0xfbc03a408d84f6)) (q (w 0x124410e80190996 0xd2c11b823d06c2 0x1f40cf808c80eb 0x16e413d80750186) (w 0x12cc1b480390002 0xc03986ab0696 0x1ce01a8037012a 0x1aac01a86cd018d)))) (q (q (q (w 0xdc1a1834b0006 0x1aac01e8592806b 0xd601b80350006 0xb2201ec0cd00e1) (w 0x1c627482a90412 0x1f4038803d0b45 0x406680a50e7e 0xdc001834b0d9a)) (q (w 0x20ca01ec03500e6 0x1c615e82b703ea 0x236092812f0b09 0x16d4046805f0b0d) (w 0x13d404d80c300e2 0x9ec03a80a1015a 0xe4000834b0d9a 0x1aac1a584b306d2))) (q (q (w 0x1cc01a803d0006 0x13ac3184001806e 0xd63cf841e8007 0x165a01bc1b30c35) (w 0x195201cc5a90146 0x107201ec2230f12 0x195c11f405f88ce 0xa43cc40718172)) (q (w 0x111a014c3ff07f6 0xc6c23c4073888a 0x6436d407588fa 0x236347800c8033) (w 0xb2a04ac7fb0899 0x8f2052c1230516 0x1b2a026c6db009a 0x13dc3a340a988fe))))) (q (q (q (q (w 0x6dc0ac40b18496 0x16e421785e2818f 0x33636b85b48197 0x33e2f3842d0bc5) (w 0x17aa068c46f0839 0x342070c5bb0862 0x6a068c19d02d2 0x11bc349401b867e)) (q (w 0x3ce22d87f081c7 0x1eba081c38b01f9 0x88c3c3410f878a 0xe0958002822f) (w 0x1bba08cc4e9038d 0x4b4040411f8066 0x4be14286688103 0x94a01dc42d0075))) (q (q (w 0x197c2c94139894e 0x5062b885b4827f 0x516214842b0b79 0x9320a3c30b05ad) (w 0x109c2ed41498952 0x176a0afc5d902b7 0x6720b0c5dd0852 0x5b4301416382de)) (q (w 0x186c114825282cb 0xbcc17a83c882d3 0x606152854482f7 0x1c020c1c32b05cd) (w 0xef43ab4185826a 0x69e0b8824a8327 0x11ca0cac1950a85 0xde40ed8419065a)))) (q (q (q (w 0x137c27084a50272 0x6de1c483a6835f 0x1c8420d86330339 0x137425184bb097a) (w 0xaa427384630d86 0x71e09483de8383 0x1cc20e6c49f06e1 0x36c12941d18882)) (q (w 0x7a6181844c83af 0x1320f5c75b05d1 0x94a026c497043a 0xef40fe41f58092) (w 0xf9c0b1842283ff 0x11b4171841a82c7 0x37c06e800c8403 0x188c0c184e08437))) (q (q (w 0x1240f8418389ca 0x4c1a640498c46 0x3ac1b1835f005e 0xcc207402f81ca) (w 0xc637e80e90062 0xff2019c229040d 0x8dc09a849103a2 0xad20e8c27b047a)) (q (w 0xdec1f041f184f6 0x8760508806840f 0xde210fc34f06bd 0x1384252846905d2) (w 0x196c1af422189be 0x13a41e082068463 0x8e61cb864e840f 0x1382122c0a30461)))))) (q (q (q (q (q (w 0xf04174832d0552 0x754165425589d2 0x10c40004257858a 0x96e09885fe84b3) (w 0x11611180450d91 0x97e05980bb0019 0x73e1f181cf0e51 0x191211dc6670475)) (q (w 0x81414542618cce 0x7c60fd81f0840b 0x1e72131c4910d35 0xe2407e42678c5e) (w 0xf3418c833a84e3 0xeec3b64277879e 0x9f624b86cc84f3 0xaea143c4e50e09))) (q (q (w 0x11241e7428b9066 0x10e42444297872e 0xe9403542ab889e 0x77c03b406b85ea) (w 0xace33f84dc83bf 0x292019c0330585 0x19e2052c1230cee 0xba2102c695040a)) (q (w 0x77a15ac72d0ec6 0x42e141df865e 0x163a163c37b0573 0x17e2165c5a10f26) (w 0xb3e19383250bfa 0x1d02169c61704a5 0xe6c39c42d981b6 0x8ac06e824e85b7)))) (q (q (q (w 0xb8625d872485bf 0x1aa176c4e70e19 0x260928009016e 0x1b14059815506e9) (w 0x1bfc018862480d7 0xb5a018c4b107c6 0x94a012c0250626 0x5b4201842106de)) (q (w 0x5e418a40b7886e 0x31606287d082f3 0x1a4c0eec1dd04a5 0x99412142ef82de) (w 0x25c12442658446 0x1e5c257809304ca 0x66c25783e70446 0xa412340978332))) (q (q (w 0x9960aa83fb037a 0x88c1f3816f033a 0x12b2178c097095e 0x24c17ec25309ae) (w 0x107425782230122 0x91a049c3e705e2 0x12bc0aa83fb037a 0xbc4071819c85e3)) (q (w 0x88c1f380970126 0x6741aa82688127 0xa422882f7048e 0x1c0ab83fb05ce) (w 0xbc422b4097895e 0xffc1fd802905aa 0x5c40068157012e 0xf9c20e841b0d26))))) (q (q (q (q (w 0xa604984af0446 0x189c1fd815705ad 0x12b41aa82f508ae 0x12bc11183e70902) (w 0x25e01484630126 0x12bc11183e704c9 0xb9a04bc09704cb 0x11c4177841f008e)) (q (w 0x88c1f3809702de 0xb9435240298052 0xbe42328456812f 0x3401582d507f6) (w 0x32015c4af07ce 0x12fc01583ff02ae 0x106c0b78265033a 0x24c2578223083e))) (q (q (w 0xae1f38029012e 0x6740b7805f08ad 0xfec16a82f9097e 0x994006815707fe) (w 0x25c04984af0446 0xa401582e307ce 0xae22a861a8053 0x17e01484330bb9)) (q (w 0xac01484170fcd 0x55c16a84008057 0xb7c0064093895e 0xf9c015809304cb) (w 0xae1728029082e 0xac17c835109f9 0xb8c257822307ce 0x24e00085d48057)))) (q (q (q (w 0xac0148269884a 0x58c0b781dc8057 0x5be0158223033a 0x19540b1c6bd02c5) (w 0x88c37a86610512 0x1dfa0eec02b095e 0x193216ac4af02aa 0xb9e25782a50caa)) (q (w 0xb9a177c0d70d6d 0x108c11181a70d7a 0x69e01583e702e2 0xb9e12481d905cd) (w 0xa2432a828f02c5 0xb9c048800d004e 0x12bc11181dd034e 0xf041c040278056))) (q (q (w 0xd4c341837900d6 0xbbc006406b81ba 0x58e11181170123 0x55c123826d0dc9) (w 0x57440d41a7801a 0x88c09a815502fa 0x5ba0eec029084a 0x774123828d052a)) (q (w 0x69a0eec4af0446 0x19d42d281dd01be 0x17540fd84af0446 0x1ac01484250002) (w 0x402f802b0baa 0x13b2035c029084a 0x105433784dd0782 0x5bc30d84bd04a6)))))))) (q (q (q (q (q (q (q (w 0x9c01484330446 0x10d403585b482df 0xa04118406b8052 0x5c416941a78742) (w 0x169405a80bd001a 0x2f60fd82230cea 0x198a0b1c0b302c5 0xbe425682d50692)) (q (w 0x43c0b7846d09ae 0x1d140b8842304a6 0x42db81a70b3e 0x12bc11183e7017a) (w 0x10d402f802b084a 0xae035809b0052 0x165406f81a701fd 0xac04d80010c82))) (q (q (w 0xa4212806b02c6 0x9e01385c88053 0x9a015c3a10489 0x37c1bf40278052) (w 0x9ec338402981ae 0x1604372405f846a 0x17c2df85c70b62 0x94410c82a900bf)) (q (w 0x1eda035c1710d6e 0x2f61bf83810c3e 0x17842db81f10b95 0x5c050873c821f) (w 0x18041cb865d0462 0xbec016827b0002 0x10941f485c90b82 0xf9c20f8771017a)))) (q (q (q (w 0xa4013800d02e2 0x67200bc00d05f2 0x38c0a6802982d2 0xdfa05ec435020a) (w 0x19ac2d3410585ca 0x19ac2d241638b86 0x34082801682d3 0xf7c092806a820b)) (q (w 0xfec0a3830f026a 0x1364269845507f2 0x1a3c12884a10c36 0xb941be8047004e) (w 0x1ae1f38171083a 0xb1c087c001021d 0x41403582f8828f 0x1372035c00d002e))) (q (q (w 0x5be09c84e307a6 0x9c1be80cd028d 0x104c0b7829b0552 0xb940b8837d00d6) (w 0x3400b8105008e 0x1f40a687ac80d7 0x414035807d886a 0x5e0068017008e)) (q (w 0x1b9a035c0cd021d 0x49402f41058262 0x3c408880c080bf 0x12841fc830f00be) (w 0x1ac14d82530432 0xb940b883e70572 0x3406680470082 0x9c0bb80c7026a))))) (q (q (q (q (w 0x1f4063810501fa 0x17e013800d008e 0x137c035c29b021d 0x31e06682b9094e) (w 0x31c035c06b04a5 0xae4006804702f6 0xb940b884ed019a 0x17c023807d004e)) (q (w 0x5c0cc84550362 0x11c3b8800d05f2 0x1aa02fc00d02e2 0xae402f83fb0942) (w 0xb9417c802708aa 0x11c3b8807d019a 0xa41f3800d02e2 0x34023817101c6))) (q (q (w 0x20c03480c08053 0xf241ec83d701e2 0x8a40ce81e1042a 0x4e412984e309ba) (w 0x5c17c80270c36 0x1f4021804105ca 0x340b880470ee2 0x8da021c0290826)) (q (w 0xae406085f304da 0x3f4078809b02f2 0x13b41ec83d707a2 0x138c26e82190942) (w 0x9c1f3813904a6 0x33402082e5002e 0x5c4023877100fa 0x11540cc80290826)))) (q (q (q (w 0x5e00682f90086 0x9c014c10f0571 0x1dc403e80cd05ca 0xa6c0068171008e) (w 0xa606680288087 0xa200bc043002d 0x5c401382510536 0x1dc4006804705ca)) (q (w 0xa6006804702e2 0x8a41fd814d01a1 0xf9c05e82fd0622 0xb2a021c7c5086a) (w 0x170202fc16302d2 0x1724369813f009a 0xff40d9811300be 0x3f422a814d0312))) (q (q (w 0x1284129861b055a 0x1dc41aa80bf0086 0x11c00b8029086a 0x9c1f482e50082) (w 0x3417c8171005a 0xa611481d4802f 0x13440e282ff0c11 0x1d4431582bd056e)) (q (w 0x1061a281c6805b 0x382021c6d90515 0x664040405f828a 0x1ae098820680d3) (w 0xb3a040c4bb03fd 0x35c01f4083878e 0x1260248182807f 0xc205ec25505d5)))))) (q (q (q (q (q (w 0x11043b34031884e 0xb341ad80530116 0x12ec0c940bf84f6 0x74c20e40c189ca) (w 0xbe2063c4a30902 0x6d419e80d18682 0x139421284630182 0xb5c010818e81c3)) (q (w 0x140a684890682 0x1ea40af820b08a2 0x16272842501c2 0x9ec00ac0150b81) (w 0x502010c2bd04da 0x12623180b70092 0x78c10880210b91 0x57c17c83410556))) (q (q (w 0xf0c1de80490f52 0x13941b280110c36 0x5a002c001000a 0x1de40b2800b000e) (w 0x2e17a82f307ce 0xf7c1ed812506fd 0x1704332809c802f 0x5842bf80cd025e)) (q (w 0xd9400540218742 0x5842bf80cd084a 0x1de2005c001000a 0x15fc0b084b300a2) (w 0x4002834b019a 0x5c09483468093 0x128412984d307ba 0xb5c1bf83a30c4e)))) (q (q (q (w 0xcb4003807d05f2 0x5b43e28165008e 0x842d283e70ef2 0x5840058049075e) (w 0xd9400280cd0afe 0x1600084250696 0x2e2f187a70bc9 0x5e25b83830999)) (q (w 0xf82010c2a50495 0x732024c3dd061a 0x11bc240405183d6 0x27614c84f680fb) (w 0x6cc15987850425 0x2de15482c9058a 0x88c05d80b30119 0x3361da8530811b))) (q (q (w 0x3861bd80d50d81 0x142071c49b09b5 0xefc1bb4051893e 0x13a404040f185c6) (w 0x7e00f837881fb 0x70c0e488010991 0xa7c0e782bb089a 0x12c438787510c12)) (q (w 0x1ce2082c5310ae6 0x23c24c410f872e 0xb601683ce811f 0x4460e181c90821) (w 0x13a404f8205016d 0x133430287a2813f 0xaa40fe84b5097a 0x4e0098812816f))))) (q (q (q (q (w 0x120a089c2f705c1 0x9b432a846b010e 0x159c124408789ce 0x19542e04117822e) (w 0x4e618086428253 0x5061de83c305f1 0x1cea0a2c4bb09bd 0xf140894147893e)) (q (w 0x53605387a48227 0x2c20b1c1e906c5 0x1caa0b2c2a90382 0x120413541698606) (w 0xb620b7c19d054a 0x17020bbc5c10446 0xed40174045808a 0x29c1cb871b052e))) (q (q (w 0x17e02f800082f3 0x1f2409d81390e55 0x1e04264863906c6 0x1f641cb8497091e) (w 0x461e080108273 0x924128809d04cd 0xcc058409d854a 0x2c605386388067)) (q (w 0x13ac040810d05f1 0x1d7405e83708103 0xf0434482ed094a 0x2f600285d50552) (w 0xaa41e087b90101 0x17542ee812b09d6 0x9f411b4081800a 0xf5437b4183850a)))) (q (q (q (w 0x2f40c185c103e6 0x177404085a5027e 0xd0434387348103 0x83c0de835305be) (w 0x9e404e800d05f2 0x1a5c151869d01ea 0xc06d837b007e 0x142ea80810262)) (q (w 0x8c2001c5dd09d6 0x9b4147803f8236 0x16941cc820f0e06 0x16941cc803e8103) (w 0x3b435d843c807f 0x1d04043803d0ace 0xfc11186b3057e 0xfe13685a50732))) (q (q (w 0xa9401f860d0065 0x1ce42ea40338102 0x21e1cc80db007f 0x2060c084e70101) (w 0x21c04084e70065 0x139c31840338b4a 0x175c01980818246 0x212019c5dd0006)) (q (w 0x29c09c40858006 0xcc2c980030bae 0x13c405b40338b6a 0x1774042803309ce) (w 0x1832019c0030bae 0xb0a042c29109ce 0x21427381650152 0x21611182a90522))))))) (q (q (q (q (q (q (w 0x16941cd84f10ded 0x175c01985c1010a 0x17d2019c0030bba 0x1244398408584de) (w 0x2ec0598090810f 0x21c11b40918446 0x276095809e810f 0x42a04fc2a70d41)) (q (w 0x112430440a984e2 0x2f60db810a816f 0x3b639380d90019 0x35607680d50e4d) (w 0x142076c41906f1 0x14624d81cd00f2 0x194c11b835b09a1 0x3d616681d080f3))) (q (q (w 0xf6c1f081250755 0x1e208dc2f705e6 0x170203cc44304c6 0x8ac3a041318522) (w 0xaa432081ae8273 0x2e42e0413f89d2 0xbdc1e282b48173 0x60e11385c082cb)) (q (w 0x20e03584e90105 0x17020c4c2950b81 0x54c2e0414b8296 0x64e12485c082a7) (w 0x17020d3c2430b81 0x91c2e041b1851e 0x6f611f85c0836f 0x170205ac0b50b81)))) (q (q (q (w 0x2ec2e040b38166 0x71e25785c08177 0x17020a7c14f0b81 0x8942e041cd8446) (w 0x5460a885c0839f 0x17020aac1550b81 0x8b40ac415782ae 0x74632485c082b3)) (q (w 0x17020e9c6570b81 0x1b142e0401d803a 0x7763ac85c083ab 0x170204cc0990b81) (w 0x7642e041e186ea 0x46608c85c083b3 0x17020f5c7090b81 0x6842e0403b8076))) (q (q (w 0xf601e85c08343 0x170207fc0ff0b81 0x6442e040f781ee 0x1c603885c08323) (w 0x17020f9c73b0b81 0x9c2e041fd8e8a 0x23604685c0804f 0x170208bc1170b81)) (q (w 0x97c2e040918122 0x51e0a385c083ff 0x50e16886210285 0x8f2102c37b02c9) (w 0x6f200cc0ad0032 0x122c4004207826a 0x1cdc06d8146841f 0xa4c05481148427))))) (q (q (q (q (w 0xc3412d40a98332 0x1ba10ac3c100d6 0x2fc32e40238046 0x1be1cb863f04f6) (w 0x2fe27382a50c19 0x13720fac04703e9 0x86c0c942198c36 0x436272810c8447)) (q (w 0x9ec05380f50fe9 0x8961bd873681eb 0x89e05388250161 0x15e02b80d901dd) (w 0xea4012830f0179 0xec41da8104817b 0x3be32381b681b3 0x9ec02980af0cb9))) (q (q (w 0x2b40a140af872e 0x50e2638362820b 0x16d20dbc27b00f1 0x2f408a4015802a) (w 0x4560c785b4817b 0x16d207cc0f902dd 0x5dc2ea415182a2 0x5de06d81d882df)) (q (w 0x63e24d84a7034d 0x33e000810f019d 0x5ba05fc14b017d 0x2fc065410f821e) (w 0x5bc08785e70002 0x2fc23a80ce817f 0x71c0de811902de 0x1abc16140cb834e)))) (q (q (q (w 0x2fa087c2a5033a 0x11d4273810f02aa 0x73c0de8119031e 0xb6c2d740bf8196) (w 0x554067410f8bce 0x2fc0ee80ce834f 0x5ba067c16f0232 0x43c06785b504b2)) (q (w 0x43e05f811902de 0x42c2f886df0045 0x13540bd81030582 0x6e4054402384ae) (w 0x48c01184e3054a 0x4640c7816f06ca 0x32c0c181cf037a 0x33c02f4023821e))) (q (q (w 0x73c0b7819d08de 0x69c01180bf0196 0x2fc0de811902de 0x9640194023807a) (w 0x8e0b780230b6a 0xf627480f70341 0x2ec05980450019 0x10a400040238046)) (q (w 0x16602c85b480bf 0x1a4044832900ed 0x16c0968197041a 0x1a6228848480b7) (w 0x14ba03bc18b0b69 0x36c0ea40898db2 0x20e1bd80828153 0x17e2ea805f0bb5)))))) (q (q (q (q (w 0x2fe1e283c705f1 0xccc14e838f0c11 0x7b41e782b70662 0x9b407740cb83ee) (w 0x1d0a067c3970cba 0xdec10a40ef8242 0x860e6802081ef 0x16a008c4e50021)) (q (w 0x9ec0434007800e 0x21e152814480b7 0x16d2087c2090b69 0x52c2da41198416) (w 0x51610885b4825b 0x16d20a5c4350b69 0x80c2da416f886e 0x17602e85b482f7))) (q (q (w 0x16d20a7c14f0b69 0x5b42da416782ce 0x5ae0b585b482db 0x16d20c1c1870b69) (w 0x5d40b94187831a 0x5660ba815882e7 0x5620bac175087d 0x5661ff83f90376)) (q (w 0x1fd20c5c16d083d 0x29c11383ef0286 0xc6400b802c8287 0xb61e68017879e) (w 0x320c6c05d04c9 0x129c00f418f82d6 0x7e3e687710e82 0x1c44271841906ed)))) (q (q (w 0xd5c1ac8638832f 0x6720d0c13d0f4e 0x14a0bdc11902f6 0x5b43514053872e) (w 0x138403e84de834f 0x5ac06f825080fb 0x93415781728373 0x5b43ef41bb85be)) (q (w 0x7561548222839f 0x76605d814f0379 0x6ea0c6c16d0319 0x61a0ddc22b01ba) (w 0xa6128824f0052 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,852055),(1,15101075568),(2,1843287),(3,7121222419309793476741),(4,1013422626637553797),(5,69521647351997886754103337),(8,132506252402860),(9,468412297619251205),(10,125906698272808),(11,436901396831805500),(12,4026966021),(13,68010120926460533521105029),(14,103363288014900),(15,69823657405493597388873878),(16,106114416164916),(17,12953264180),(18,1613965),(19,15504023604),(20,8560036938459152187432),(21,4026769433),(22,53332488495164),(23,414374051772047380),(24,255046175609776619138863742980),(25,1581168),(26,8560329705974331129990),(27,12819341489),(28,1008892088639291413),(29,666594874036551732),(30,1035951622306660404),(31,14362091612),(32,77380144799411771899355281),(33,292760367011274777),(34,12953116724),(36,9445746397715736666272),(38,3689619059860033404934),(39,454899300049461268),(40,9445836474106733330647),(41,59380137992245),(42,1475820599486753849348),(43,7932820611758059298951),(44,84121834545192),(45,59377990410260),(46,84121834528808),(47,15436791921),(48,132506050895924),(51,71333560125763489279221905),(52,77380144857962414540718253),(53,1013428127618572441),(55,1044961014141427765),(56,783716505653289012),(57,4169455102501000265774),(58,508966138500735024),(59,1044926384022028328),(60,508963939275997237),(61,86321931657350),(62,1153048513099579564),(63,702644009537273884),(64,132504104444057),(65,1013428127551463577),(66,35738087759897),(67,1153043565095952556),(68,261234070108053529),(69,50581561843748),(70,109411675840564),(71,4501537032622733172755),(72,127003861884980),(73,1753192),(74,33853944789819433645621292),(75,1044962122311327879),(76,968358592548855860),(78,131956496408733),(79,127006546477231),(82,1153027619291373721),(84,118209043963956),(87,55531847295029),(88,50581091942425),(89,84122639949876),(90,86321663205428),(91,3320778767722382475308),(92,86321931657268),(93,84122639835188),(94,67707114762348976760062092),(95,14967038156),(96,132506655138011),(98,218254736023556),(99,9261337509272361509036),(101,4169401060404111048753),(102,1824011181775077452),(103,9002812838870396731444),(104,1085491219885859022),(106,8523395679932774555780),(108,277330004671701342516945715265),(112,123709487784083),(113,140753931976926),(115,29138736037896),(118,72241841117653475872006294),(119,707149264204210309),(120,1040455223410811033),(121,34156250045217882449068076),(122,1044961011993845785),(123,1013428127417245849),(124,539800194735999713831216709778),(126,15101288641),(127,5608481308422950846488),(128,132506049839156),(129,122608030015634),(130,6778429445),(132,436882151150092300),(134,132506252337342),(135,106114751766568),(136,4353900032386247565359),(137,1153053461439013079),(138,1044931881580167208),(139,125906833317940),(140,132503030833192),(141,77379554490087314971811993),(142,869283249036984348),(143,3689691127350883926025),(148,106115557081140),(150,95118829191208),(151,434205),(152,106115556941876),(156,12953239699),(159,72543851211628247509049364),(160,15101321420),(161,59930162143257),(162,132504104607784),(163,116008544272436),(164,15235268758),(165,128108608659496),(166,53330340913177),(167,90718635196456),(168,125905154768936),(169,95118292983860),(170,125905692565556),(171,125905155432500),(172,604184865318429929678664278057),(173,15435898981),(175,15436906601),(176,16108011625),(177,110016382146551106976972820),(178,126458535805143),(179,11745419304),(180,4132561619850535206916),(181,11208286248),(182,15503515688),(183,132506789404712),(185,1035923583015108649),(186,131957033582633),(187,118209245290548),(188,6509994009),(189,132503634845736),(192,127006546428054),(193,1044931881714614312),(194,90716957892709),(195,1044931881714384936),(196,103915459944500),(197,1044962122311188520),(198,8523364120095532040232),(199,91819019894824),(200,73752740007113499922038812),(201,12751913012),(202,175375997321260),(203,619039843300095630497195286681),(208,463926292526833705),(211,127006546477096),(215,9445813951710079991958),(216,106115557072948),(218,9445818464106941382829),(219,508963939276038197),(220,118210251776040),(221,1035946121661300777),(222,103365100077108),(224,132506722296001),(227,16443547700),(230,1466420),(231,1040449723369201704),(232,134153036398644),(233,103915527053364),(234,118210453078068),(235,968378385436033177),(236,846760851511083048),(239,16040190086),(240,125905088446516),(244,13429734148748914237484),(245,11141300276),(248,508942496181952553),(249,134150486130740),(250,109414159106183),(254,86321663098932),(255,84122639843380),(256,1044962122311327951),(258,1035951624051941529),(259,103364025548837),(263,554003234286264358),(265,8191327264454321799220),(267,6980149325),(268,140754267521196),(269,14429642884),(270,218256615055366),(271,6174179347),(272,633898146381248673390049542278),(274,1013431976379170969),(284,7248551956),(285,414364154623983636),(288,486445941139406884),(300,7584014377),(304,454914143926263849),(308,1908950),(315,12396716474023572766736),(323,8892375605650248040624),(331,794701),(338,12953575596),(367,14429765779),(374,1085494518689046718),(410,62128917282833),(441,999917878961815702),(443,1013431976379072665),(455,794715),(458,7584096333),(463,468400752277233669),(513,1071984270166614182),(632,14966071388),(633,213858904293420),(663,217707194990636),(665,222105241501740),(666,33852284393686771224117264),(683,217709342736460),(688,3318097),(694,3837377668281373466665),(699,11946786966),(703,16107995241),(765,3556974614),(766,140753462083795),(768,119307280056406),(777,140750441906336),(778,4169432557562009690129),(780,1044962122310688903),(781,1564844),(788,3689754181594427990020),(789,6174548027),(790,3837377660034230853670),(794,4362510384),(796,50581091942420),(797,16107995245),(798,22541666271249),(805,15301386245),(808,50581897388057),(809,486445941139210300),(814,6510116924),(830,1044962122512515238),(836,137454054727873),(837,83572547723273),(839,13356122247),(849,12953469094),(851,15435898921),(858,131956697014313),(872,1153054010657718444),(873,10469515325),(874,4169455102501000355844),(876,26642554905),(878,31131979875570177766735876),(879,106115355779217),(880,62128916865049),(882,62126769537065),(883,106115489988768),(885,204819),(886,508963939276300324),(888,6174507067),(893,6174416941),(903,532539),(905,60480052568102),(906,4362461201),(907,8892199942722308931744),(908,6509895705),(909,794718),(910,745532),(921,131407076188294),(928,12953469078),(933,140752387981484),(937,1946361878),(939,1153058959735447774),(942,1130525566757953671),(948,128108541542441),(949,120411020517526),(951,62126769479721),(952,12953370774),(961,131957436235919),(965,4362584093),(966,123709488152729),(968,97866601734192),(973,6510272532),(984,8187953229),(993,1071984270166507670),(1004,6510231572),(1008,5903665252851260653701),(1009,972895727750684808),(1014,884827),(1015,118210252030105),(1017,53330676457497),(1018,37387422310425),(1019,3959857188),(1026,4169432579004164341805),(1040,123709890871453),(1049,217707664891948),(1051,12953239604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2075596,get4 s2075596 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2075596 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x8a412881670339 0x7820cec5770c36 0x5bc0c341dd82a2 0x194003418782da) (w 0x1960698138800f 0x10ac2f180270bc9 0xa403b4139885e 0x92c01b81828053)) (q (w 0x1de23a8032806f 0x6c409481670041 0x60e15481b88043 0x46a046c08d0425) (w 0x6d4063411b867a 0xbe2063c463050e 0x21a0dac11301ee 0x35417c8347000e))) (q (q (w 0x20c1bd806b01ee 0x20c0da406b8782 0x121c0348768810f 0x1212034c33d08d2) (w 0xa9207bc34108a6 0x8416181d1025a 0x17400641b9828a 0x4b40e8405980b2)) (q (w 0x34c05981f283c3 0x7ac05d818e8167 0x7aa059c0b303e6 0xaf205dc16b01be) (w 0x32e13d83970196 0x175c2e4816b8bba 0x7b60b08092831f 0x1740ec81b30229)))) (q (q (q (w 0x10ec07d8099001a 0x66409681c700e2 0x2a40bb80bb0166 0x13b4089805d81b6) (w 0x1c60b08093031e 0x1d2c028826d03c1 0xe5c1e683af002e 0xe042eb85c9039a)) (q (w 0x7b42768071031e 0x1c60d1880480a3 0x12943ae873306e1 0xb2049c4df09c2) (w 0x176a016c27b072e 0x1094037409981b2 0xa5c23a809880df 0x2f204cc397079a))) (q (q (w 0x19741b1826d0136 0x961cb82cd004a 0x57a04cc09900a1 0x97404a406f80de) (w 0x41c0d28309038a 0x169408482b7057a 0x59c04d81d30472 0x5401b81dd04da)) (q (w 0x5440ad8425039a 0x264037839702be 0x175c2e4805108ea 0x1be0ca82a080a3) (w 0x49404cc0590fc5 0x17541e5860101c2 0x2a609785a5000a 0x13407982dd0815))))) (q (q (q (q (w 0xe740d586d5092a 0x1fd402d8237047a 0x164c05380850ca2 0x17740db80190152) (w 0x12c40b0827b0e3a 0x13602885c90bb6 0x77202ec20500b9 0x1752054c0bb03fa)) (q (w 0x192c018405d80ba 0x7dc14e86eb0ca6 0xadc15e863b0bb2 0xac2d285dd0152) (w 0x1340b0805d0b26 0x14400285d50b92 0x6140de40318bb6 0x1b4c0fe863b0bb2))) (q (q (w 0x142ea80bb002a 0x172401885db04da 0xbe2018c051009a 0x81408d81250092) (w 0x1261e084e506f6 0x46c255868f05d1 0x1361bd822506ee 0x6402d814302d1)) (q (w 0x67c2c980a70fea 0x11d41e08011009a 0x9ec028803109ca 0x13602880050baa) (w 0x24c14d86d3056d 0xc4272837b0092 0x6fa024c0510782 0x12ec17c845300da)))) (q (q (q (w 0x43436884df025a 0xa6c0c483c109ca 0x54c05a800c80b7 0x16c2d2405d837a) (w 0x16e08c802b056e 0x16c136805d0da5 0x164c00880bb025a 0x124026803100a2)) (q (w 0x172402880050baa 0x3402c87e08063 0x48c0c1806501b6 0x16141cb83348093) (w 0x67400385a90b5e 0x19406d8049001a 0xc4011812f0306 0x1260bc8592800f))) (q (q (w 0x43c07c404d8bae 0x10ec0de811503fa 0x3740a7801d02ce 0x20dc0ea86a3002a) (w 0x560c181cd0042 0xe040b28031009a 0xebc1104007800e 0xaa40c180db0e36)) (q (w 0x175c018800709ce 0xebc1548092803b 0x741c084e70e36 0x1e2eb8031000e) (w 0x4fa00ec09d0b19 0x4bc00e80a70782 0x5200ec4e9010e 0x1c00e84e90226)))))) (q (q (q (q (q (w 0x11d400140158062 0x1e0188007002a 0x16408a401583da 0xa1411d8065026a) (w 0x2941cb85a50156 0x109427381450bae 0x1e6c2eb401d8002 0x175400e8593014e)) (q (w 0x760038031002a 0x74010c0050ba9 0x71c0dc401d800e 0x139c2ea800102be) (w 0xc400e8007002a 0x15438a852e800f 0x5637580c9018a 0x3fa00ec0cb0bc1))) (q (q (w 0x4b40de809b005e 0xc643a5826d0502 0xf341e783af002e 0x5e0e68397072a) (w 0x16a4015c2810055 0xc604d8238805f 0x1361e0808d0f19 0x1fb403a80b708f9)) (q (w 0x1bb4119823880a3 0x36c0c6802880ab 0x52c1f3809702da 0x16c065859c80b7) (w 0x32c05785e880bb 0x178a02ec00700ba 0x1742eb4087836e 0x52c07a405d8b92)))) (q (q (q (w 0x179a049c007011b 0x24c2bf816b010e 0xa202ec05d0b92 0x19f401a8619008e) (w 0xa60b683e70296 0xa42bf80010039 0x1c02e85c90bae 0xa60db85aa803b)) (q (w 0x1c046805b0b25 0x3841bd809880b7 0x1e40148599024a 0xdca014c12f04f6) (w 0x167202ec37b01b6 0x5b41e0805d0052 0x5407240298afe 0x1764082804f01d6))) (q (q (w 0x16c01480a7010a 0x17542e4801d000e 0x61a00ac01d000a 0x34c156805902f6) (w 0x5b420187c30496 0x1fcc2c9846302de 0x172400a85d7000e 0x31c10080d0803b)) (q (w 0x13941e087570946 0x46407b40298182 0x128c26d82190282 0x5bc231816d083a) (w 0x1c00a801d09ca 0x30c2fd8592802b 0xaa40b687ef04a2 0x1e200ec015000e))))) (q (q (q (q (w 0x17742ec863b00aa 0x69c254818a809f 0x154023803480ab 0x12a40b682a904a2) (w 0x540038269034e 0x7340e74015803a 0x2ec00b85c8803b 0xbe01785cc802f)) (q (w 0x5c2e9802b0b5d 0x186c2c98153005e 0xb7c05d824b001a 0x1c00e81cd02da) (w 0x74200bc4ed002a 0x3424e814f006e 0x5b416f80bb083a 0x5c231816f039a))) (q (q (w 0xea00bc015000e 0xbe1cb84430062 0x5c018c397007d 0x7340d340178bae) (w 0x1c00a8017006b 0x172401585a4802f 0x3430d859302a6 0xb7c05d801d0496)) (q (w 0x1c00a81cd02da 0x340108016801b 0x1e0038015006a 0x52407784a102b1) (w 0x49c01280db0e82 0xcd42d285930b0e 0xaa41cb812f02f2 0x1c2188175009e)))) (q (q (q (w 0x87a006c05f031e 0x5e42ce40158142 0x175c00685dc802f 0x94c0ed8172801b) (w 0x172200ec1f509c6 0x12ac00e829b03e2 0x1e3411280db094a 0x76003800d0782)) (q (w 0x7404184e90369 0x1dbc2e4401d801a 0x39c2c94025800e 0x1b7c00d40358d16) (w 0x1e0c00dc0350266 0x6bc27080c30436 0xf0434482a9097a 0x9400684e90226))) (q (q (w 0x762ee8007003a 0x3600e80210019 0x6ba00ec2a9003d 0xac40f884ed0536) (w 0x7606d801c803f 0x7e06d801f0b92 0x1b403d81030215 0x5c41148293004b)) (q (w 0x1943b887410302 0x1c6c2e685a9023a 0xf1c1e282f90ede 0x36c097801f075e) (w 0x175c0248007001a 0x7c01685e6803f 0x5c401282f8805b 0xf1c1e282290526))))))) (q (q (q (q (q (q (w 0x1d0409181810ee2 0xb42e9801d00ca 0x4bc2d7800d01b6 0x7c2f38017003e) (w 0x76274806a802f 0x1294255819703ad 0xf040f8829b044a 0x242d1401f800e)) (q (w 0x36c3b582f9025e 0x741bd801f01e2 0xf04006837b01aa 0x1dbc0034009802e) (w 0x37c0ef801a801b 0x6bc27080c30436 0x1a2407e82a9097a 0x5c1e085c909d2))) (q (q (w 0x17740068009000e 0x3612c85d48013 0x262ee8009000e 0x5e0e680db0f21) (w 0x2440f9401b83f6 0x1d419c401d81b6 0x6a40d6855f0c2a 0x165c02186d900e2)) (q (w 0xbec21886e503f6 0xa7c039401f817e 0x137c25a84c9071e 0xf3c14d83af0632) (w 0x18ac0fd82bb079a 0x1c15884ed072e 0x2401185c8804b 0x1b842c8402d804a)))) (q (q (q (w 0x55c31480ce806b 0x3c2cc838f038e 0x1b840e681d5005e 0xe5c1e783330662) (w 0x24012802d006a 0x6c2e6400f800e 0x9fc021401b8046 0xb60fd86e5004b)) (q (w 0x126c0c8402f8b2e 0x3940ed809b09c6 0x1a8c06181730ea6 0x173402288370552) (w 0x73400d8597005e 0xd600780070012 0x13b412780ed01c5 0x24400e80db028e))) (q (q (w 0x1b9a00ec1cd0046 0x155c093807503c6 0x18f436c80390b12 0x27c061812901ca) (w 0x73401785cd106e 0x10c42cb87ed042e 0x9c2f18443000e 0x74011c00f0012)) (q (w 0x42a00ec0350012 0x49c031813103fa 0x66c2c485a90206 0x30c0b9863d0ea6) (w 0x20dc0ea86a30376 0x7c2e681cd008a 0x6c011801b0b2e 0x1c0078009003a))))) (q (q (q (q (w 0x6e1bd804c801f 0x164a00ec009001e 0x1c00e85c9005a 0x24007803d003f) (w 0x9fc14f80508047 0x1b9415d870f0886 0x7ec01680270b32 0xbe152807c805b)) (q (w 0x13a401781b10c25 0x1c218802d0b92 0x3c011801d0782 0x28c03f40238012) (w 0x164c07480eb0186 0xac409581330d16 0x1c0078009003e 0x3e2ee8023003a))) (q (q (w 0x5f2006c007001a 0x35c0ae81ff040e 0x760e681930496 0x10ac35a80270bd5) (w 0x3c00685e10002 0x332004c0070012 0x14cc14b871b071e 0xa7414f82bd04fe)) (q (w 0xaf40128596801b 0x4e400085df002e 0x360038635001a 0x17442cd80810b59) (w 0x22c09b8168801f 0xe5c00c865d09a2 0x8e40b48362802f 0x72c0be813b0466)))) (q (q (q (w 0x5c141827500de 0xa0c0374019872e 0x18b413087f70396 0x661cb8019027a) (w 0x3a00fc1c10b91 0x1094215801f02f2 0x11d4003812f0032 0x13c403040198012)) (q (w 0x36c0c940238012 0x1c640118591004b 0x64011c397000e 0x66018800d0536) (w 0x64013c0770b99 0x252006c009001a 0x7a426840198606 0x8e2016c3970cba))) (q (q (w 0xd8a017c39702c6 0x164a009c013073e 0xe341ed837b0db2 0x20cc04a84c90063) (w 0xbec23a829d053e 0xbe425a80070682 0x13941e084df0976 0x24006829b021a)) (q (w 0xd3c047821e806b 0x12c41f187130dba 0xe6112859a806f 0x1b6401c8013006d) (w 0xaf413988330062 0x118c17c80350682 0x129425a84bb08b2 0x13941e084df09c2)))))) (q (q (q (q (q (w 0x24006810d000e 0x1b642ca40138536 0xaf4136827b003a 0x34002829b1066) (w 0x1722009c013000e 0x2423a80038006 0x1a9a009c00d0026 0x24003801d8052)) (q (w 0x1b42018c5d5084a 0x67c2ea84e50782 0x3400280310026 0x172415d80090536) (w 0x1722002c00900ee 0xcc2e8400d8552 0x2423a801f0027 0xc6003842b084a))) (q (q (w 0x11d4003842b0025 0x18ac00c40138012 0x9ec1cb80530cba 0x7941f484750bae) (w 0x1c002800903de 0x158414b82768033 0xce1cb862b0a66 0x165c01ac70f0111)) (q (w 0x7bc0198117006f 0x7e4004847503ca 0x19a01cc005000e 0x11440aa85a904da) (w 0xa6c30d878b056e 0x6401985890072 0x1c0fc81e503de 0x140f1800908ea)))) (q (q (q (w 0xe613a86f08033 0x3c36e804b02fd 0x29c0568233043a 0x14d42b7802f005a) (w 0x2423a852f09e6 0x1437d8015025e 0xb61cb80070072 0x534266820f001d)) (q (w 0x47c0bf402f872e 0x1f643d8835d0466 0x103410781110926 0x70c1cb80150962) (w 0x49c38b40158392 0x542c585ad0ba2 0x7240f3802f04da 0x78c004802d0386))) (q (q (w 0xbe003812f000a 0xb42e88015002d 0x11d4003802f0552 0x40200ac0050012) (w 0x241cb801509e2 0x64013801907d2 0x7e401940178012 0x8f200cc1ef03ca)) (q (w 0x4f4130802d86b6 0x2e2f1827b0016 0x7bc0f28025006d 0x5ca012c005000e) (w 0x2e409081eb00ae 0x16a401a859701b6 0x9414d82af0f16 0x7bc00c85890016))))) (q (q (q (q (w 0x11d400381f903ca 0x2e00b80050012 0x12c41f181a10931 0x2c4261822f001e) (w 0x4f4120808b0c72 0x24003812f002a 0x34011400f872e 0x2c013800f001b)) (q (w 0x2e00085d50012 0x10ac00980190bc9 0x2423a80070016 0x6400f400b800a) (w 0x10cc23a8007000a 0xbb2007c0090016 0xe5c2e782a909e2 0x164c09186e68027))) (q (q (w 0x9b405885c90b4a 0x4bc0098261027a 0x641cb800b03c6 0x2423a8007000a) (w 0x642ea800d001e 0x140048475000e 0xb42b640018002 0x2e13d813d04c2)) (q (w 0x62000c0010bad 0x1c002800908ea 0x62eb80010062 0x1a42d288210081) (w 0x140f180070b0e 0x41e0800909ca 0x1c00281f9001b 0x40048011025e)))) (q (q (w 0x340158592801f 0x44002800703f2 0x3c00480010036 0x89401a8598801b) (w 0xf0427284630bfa 0x6c01a8592801f 0x7bc0f2800f0016 0xa42198005000e)) (q (w 0x1600680090002 0x1c00284250039 0x401080090002 0x400484750006) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h15 h16 h28 h36 h44 h60 h62 h64 h81 h91 h92 h100 h106 h126 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u42 := (R (R (R Z4103 u36 36) u100 100) u106 106)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2075596 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1213,Z2592,(R u1 Z3 1)⟩,⟨Z400,(R u62 Z1516 62),Z2906,Z400⟩,⟨Z677,(R u37 Z1910 37),Z3352,Z677⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2275 u100 100) u106 106) u124 124),Z3868,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1256 u17 17) u27 27),(R Z2645 u123 123),(R u65 Z65 65)⟩,⟨(R u42 Z469 42),(R (R Z1575 u27 27) u63 63),(R u121 Z2934 121),(R u42 Z469 42)⟩,⟨Z814,(R u37 Z1971 37),Z3496,Z814⟩,⟨(R u21 Z1077 21),(R u62 (R u42 Z2348 42) 62),Z3944,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u92 92),Z2753,(R u65 Z118 65)⟩,⟨(R Z510 u106 106),(R Z1653 u92 92),(R u62 Z3166 62),(R Z510 u106 106)⟩,⟨Z901,Z2051,Z3609,Z901⟩,⟨Z1129,(R u127 Z2414 127),(R (R Z4038 u36 36) u100 100),Z1129⟩⟩,⟨⟨(R Z272 u5 5),(R u21 Z1467 21),(R (R Z2832 u53 53) u63 63),(R Z272 u5 5)⟩,⟨(R Z560 u79 79),(R (R Z1788 u33 33) u36 36),(R u127 (R Z3262 u123 123) 127),(R Z560 u79 79)⟩,⟨Z943,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3694,Z943⟩,⟨Z1180,Z2486,Z4129,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1219,Z2610,(R u65 Z21 65)⟩,⟨Z405,Z1527,Z2911,Z405⟩,⟨(R (R Z697 u16 16) u142 142),(R u37 Z1915 37),Z3385,(R (R Z697 u16 16) u142 142)⟩,⟨Z1038,(R u101 Z2311 101),Z3909,Z1038⟩⟩,⟨⟨(R u65 Z70 65),(R u121 (R u91 Z1274 91) 121),(R u60 Z2652 60),(R u65 Z70 65)⟩,⟨(R u42 Z477 42),(R u127 (R u91 Z1586 91) 127),(R u121 Z2943 121),(R u42 Z477 42)⟩,⟨Z818,(R u101 Z1988 101),Z3506,Z818⟩,⟨(R u21 Z1081 21),(R (R Z2378 u106 106) u126 126),Z3952,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1340 u92 92),(R u62 Z2770 62),(R u65 Z130 65)⟩,⟨(R u15 Z517 15),(R Z1657 u92 92),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u15 Z517 15)⟩,⟨(R Z908 u17 17),Z2064,Z3635,(R Z908 u17 17)⟩,⟨(R u21 Z1133 21),(R Z2430 u79 79),(R (R Z4067 u36 36) u100 100),(R u21 Z1133 21)⟩⟩,⟨⟨Z288,(R u85 Z1482 85),(R u127 Z2840 127),Z288⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R (R Z1814 u97 97) u100 100),(R u127 Z3300 127),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z969,(R (R Z2191 u44 44) u171 171),Z3769,Z969⟩,⟨Z1189,Z2541,Z4144,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1226,(R Z2619 u179 179),(R u1 Z37 1)⟩,⟨(R u65 Z434 65),Z1538,(R u57 Z2925 57),(R u65 Z434 65)⟩,⟨Z721,(R u101 Z1937 101),Z3418,Z721⟩,⟨(R u21 Z1044 21),(R u62 (R u42 Z2335 42) 62),Z3925,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1296,(R u60 Z2665 60),(R u1 Z91 1)⟩,⟨Z486,Z1606,(R u60 (R u57 Z3001 57) 60),Z486⟩,⟨Z822,Z2019,Z3522,Z822⟩,⟨(R u85 Z1103 85),(R u15 Z2386 15),Z4017,(R u85 Z1103 85)⟩⟩,⟨⟨Z158,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2792,Z158⟩,⟨(R u15 Z530 15),(R u42 Z1732 42),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u15 Z530 15)⟩,⟨Z924,(R u121 Z2102 121),Z3645,Z924⟩,⟨(R u21 Z1145 21),Z2464,Z4072,(R u21 Z1145 21)⟩⟩,⟨⟨(R u15 Z308 15),Z1503,Z2851,(R u15 Z308 15)⟩,⟨Z613,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3318,Z613⟩,⟨(R u91 Z982 91),(R Z2217 u123 123),Z3811,(R u91 Z982 91)⟩,⟨Z1194,(R (R Z2562 u58 58) u178 178),Z1194,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1235,Z2639,(R u1 Z45 1)⟩,⟨Z455,(R Z1551 u126 126),(R (R (R u57 Z2929 57) u58 58) u185 185),Z455⟩,⟨(R u15 Z741 15),(R u37 Z1960 37),Z3488,(R u15 Z741 15)⟩,⟨(R u85 Z1062 85),(R u42 Z2342 42),Z3932,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2686,(R u1 Z103 1)⟩,⟨Z497,(R (R (R Z1630 u16 16) u64 64) u160 160),(R u62 (R u57 Z3112 57) 62),Z497⟩,⟨Z896,(R Z2033 u36 36),Z3560,Z896⟩,⟨(R u85 Z1108 85),(R u15 Z2400 15),Z4025,(R u85 Z1108 85)⟩⟩,⟨⟨Z175,(R u21 Z1455 21),Z2806,Z175⟩,⟨Z547,Z1765,(R u127 Z3257 127),Z547⟩,⟨(R Z930 u81 81),(R u42 Z2126 42),Z3668,(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),Z2471,(R (R Z4106 u36 36) u100 100),(R u85 Z1166 85)⟩⟩,⟨⟨Z359,Z1511,(R (R Z2881 u64 64) u184 184),Z359⟩,⟨(R (R Z666 u69 69) u79 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3325,(R (R Z666 u69 69) u79 79)⟩,⟨Z992,(R Z2222 u123 123),Z3824,Z992⟩,⟨Z1199,Z2588,Z1199,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1215,Z2593,(R u1 Z9 1)⟩,⟨Z401,(R u62 Z1518 62),Z2907,Z401⟩,⟨Z678,(R u37 Z1911 37),Z3353,Z678⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z2278 37),Z3895,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),(R u121 (R u91 Z1265 91) 121),(R Z2646 u123 123),(R u65 Z67 65)⟩,⟨(R u42 Z472 42),(R u91 Z1580 91),(R u121 Z2939 121),(R u42 Z472 42)⟩,⟨Z815,(R u37 Z1972 37),Z3500,Z815⟩,⟨(R u21 Z1078 21),Z2359,Z3946,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1337 u92 92),(R u62 Z2764 62),(R u65 Z127 65)⟩,⟨Z512,(R Z1654 u92 92),(R u62 Z3167 62),Z512⟩,⟨Z903,Z2052,Z3610,Z903⟩,⟨(R u21 Z1130 21),(R u127 Z2416 127),Z4040,(R u21 Z1130 21)⟩⟩,⟨⟨Z284,(R Z1470 u157 157),(R u127 Z2837 127),Z284⟩,⟨Z565,Z1808,(R u127 (R Z3263 u123 123) 127),Z565⟩,⟨Z946,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3756,Z946⟩,⟨Z1182,(R u57 Z2490 57),Z4133,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1221,(R Z2615 u179 179),(R u65 Z25 65)⟩,⟨Z406,Z1529,(R u57 Z2919 57),Z406⟩,⟨Z718,(R u101 Z1932 101),Z3412,Z718⟩,⟨(R Z1039 u92 92),(R u101 Z2317 101),Z3911,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u91 Z1277 91) 121),(R u60 Z2656 60),(R u65 Z71 65)⟩,⟨(R u42 Z478 42),(R u127 Z1588 127),(R u121 Z2944 121),(R u42 Z478 42)⟩,⟨Z819,(R u101 Z1995 101),Z3517,Z819⟩,⟨(R u21 Z1083 21),(R (R Z2380 u106 106) u126 126),Z3953,(R u21 Z1083 21)⟩⟩,⟨⟨Z147,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u62 Z2771 62),Z147⟩,⟨(R u15 Z519 15),(R Z1658 u92 92),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u15 Z519 15)⟩,⟨Z920,(R u57 (R u42 Z2067 42) 57),Z3639,Z920⟩,⟨(R u21 Z1140 21),Z2435,Z4069,(R u21 Z1140 21)⟩⟩,⟨⟨Z291,Z1496,(R u127 Z2841 127),Z291⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R Z1815 u97 97) u100 100),Z3310,(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z970 91),(R (R Z2193 u44 44) u171 171),Z3773,(R u91 Z970 91)⟩,⟨Z1190,Z2547,Z4150,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1231,Z2626,(R u1 Z39 1)⟩,⟨(R u65 Z441 65),Z1540,(R u57 Z2926 57),(R u65 Z441 65)⟩,⟨Z722,(R u101 Z1938 101),Z3420,Z722⟩,⟨(R u21 Z1050 21),(R u42 Z2336 42),(R (R Z3928 u36 36) u100 100),(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1305,Z2674,(R u1 Z92 1)⟩,⟨Z488,(R (R (R Z1627 u16 16) u28 28) u160 160),(R u60 (R u57 Z3002 57) 60),Z488⟩,⟨Z823,Z2025,Z3524,Z823⟩,⟨(R u85 Z1104 85),(R u15 Z2389 15),Z4019,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z163 u36 36),(R (R u91 Z1393 91) u123 123),Z2795,(R Z163 u36 36)⟩,⟨(R u91 Z541 91),(R (R Z1735 u33 33) u36 36),(R u127 Z3246 127),(R u91 Z541 91)⟩,⟨Z926,(R u121 Z2106 121),Z3651,Z926⟩,⟨(R u85 Z1156 85),Z2467,Z4075,(R u85 Z1156 85)⟩⟩,⟨⟨(R u15 Z317 15),(R u62 Z1504 62),(R Z2855 u117 117),(R u15 Z317 15)⟩,⟨(R Z614 u92 92),(R u101 Z1889 101),Z3319,(R Z614 u92 92)⟩,⟨(R Z985 u81 81),(R Z2219 u123 123),Z3816,(R Z985 u81 81)⟩,⟨Z1195,(R (R Z2563 u58 58) u178 178),Z1195,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z1242 57),(R Z2641 u123 123),(R u65 Z62 65)⟩,⟨Z459,Z1553,(R u121 Z2931 121),Z459⟩,⟨(R u15 Z742 15),(R u37 Z1961 37),Z3491,(R u15 Z742 15)⟩,⟨(R u85 Z1066 85),(R u62 Z2345 62),Z3933,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1313 u58 58) u154 154),(R (R Z2694 u100 100) u124 124),(R u1 Z104 1)⟩,⟨Z499,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u127 (R u121 Z3143 121) 127),Z499⟩,⟨Z897,(R Z2034 u36 36),Z3598,Z897⟩,⟨(R u85 Z1109 85),Z2409,Z4027,(R u85 Z1109 85)⟩⟩,⟨⟨Z178,(R u21 Z1456 21),Z2812,Z178⟩,⟨(R u91 Z548 91),Z1782,(R u127 (R Z3258 u123 123) 127),(R u91 Z548 91)⟩,⟨(R Z932 u81 81),(R u42 Z2135 42),Z3670,(R Z932 u81 81)⟩,⟨(R u85 Z1168 85),Z2482,(R (R Z4107 u36 36) u100 100),(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),(R u62 Z1513 62),(R (R Z2884 u64 64) u184 184),(R (R Z375 u16 16) u136 136)⟩,⟨(R (R Z668 u69 69) u79 79),Z1905,Z3327,(R (R Z668 u69 69) u79 79)⟩,⟨Z1001,Z2256,Z3825,Z1001⟩,⟨Z1200,Z2589,Z1200,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1216,Z2594,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z403,(R u62 Z1519 62),Z2909,Z403⟩,⟨Z689,(R u37 Z1912 37),Z3375,Z689⟩,⟨(R Z1036 u92 92),(R u37 Z2287 37),Z3896,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1268 121),Z2647,(R u65 Z68 65)⟩,⟨(R u42 Z474 42),(R u127 Z1583 127),(R u121 Z2940 121),(R u42 Z474 42)⟩,⟨Z816,(R u101 Z1985 101),Z3501,Z816⟩,⟨(R u21 Z1079 21),Z2370,(R (R Z3949 u36 36) u100 100),(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1338 u92 92),(R u62 Z2767 62),(R u65 Z128 65)⟩,⟨(R u15 Z513 15),(R Z1655 u92 92),(R u62 Z3168 62),(R u15 Z513 15)⟩,⟨(R Z904 u17 17),Z2057,Z3613,(R Z904 u17 17)⟩,⟨(R u21 Z1131 21),(R u127 Z2420 127),Z4041,(R u21 Z1131 21)⟩⟩,⟨⟨Z285,(R u85 Z1475 85),Z2838,Z285⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1811,(R u127 Z3298 127),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R Z962 u17 17) u27 27),Z2170,Z3765,(R (R Z962 u17 17) u27 27)⟩,⟨Z1187,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4134,Z1187⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1222,(R Z2616 u179 179),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u1 Z408 1),Z1532,(R u57 Z2923 57),(R u1 Z408 1)⟩,⟨Z719,(R u101 Z1933 101),Z3415,Z719⟩,⟨(R Z1040 u92 92),Z2329,Z3918,(R Z1040 u92 92)⟩⟩,⟨⟨Z88,Z1288,(R u60 Z2658 60),Z88⟩,⟨(R u42 Z479 42),(R u127 (R u91 Z1592 91) 127),(R (R u121 Z2945 121) u123 123),(R u42 Z479 42)⟩,⟨Z820,(R u101 Z1996 101),Z3519,Z820⟩,⟨(R u21 Z1085 21),(R (R Z2381 u106 106) u126 126),Z3954,(R u21 Z1085 21)⟩⟩,⟨⟨Z149,(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z2776 u53 53),Z149⟩,⟨Z521,Z1712,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z521⟩,⟨Z922,(R u57 (R u42 Z2070 42) 57),Z3641,Z922⟩,⟨(R u21 Z1141 21),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4070,(R u21 Z1141 21)⟩⟩,⟨⟨Z293,Z1500,(R u127 Z2849 127),Z293⟩,⟨Z592,(R u37 Z1873 37),(R (R Z3316 u124 124) u126 126),Z592⟩,⟨(R u91 Z971 91),(R (R Z2194 u44 44) u171 171),Z3774,(R u91 Z971 91)⟩,⟨Z1191,Z2548,Z1191,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1233,Z2627,(R u1 Z43 1)⟩,⟨(R u65 Z443 65),Z1543,(R u57 Z2927 57),(R u65 Z443 65)⟩,⟨Z723,Z1957,Z3445,Z723⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u42 Z2340 42),Z3930,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2677,(R u1 Z101 1)⟩,⟨Z491,(R (R (R Z1628 u28 28) u64 64) u160 160),Z3105,Z491⟩,⟨Z883,Z2031,Z3545,Z883⟩,⟨(R u85 Z1106 85),(R u15 Z2391 15),(R (R Z4022 u36 36) u100 100),(R u85 Z1106 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1449 21),Z2798,(R Z164 u36 36)⟩,⟨Z542,Z1757,(R u127 Z3247 127),Z542⟩,⟨Z927,(R (R Z2112 u97 97) u106 106),Z3661,Z927⟩,⟨(R u85 Z1157 85),Z2468,(R (R Z4104 u36 36) u100 100),(R u85 Z1157 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u62 Z1507 62),Z2859,(R Z323 u5 5)⟩,⟨(R Z616 u92 92),(R u101 Z1891 101),Z3321,(R Z616 u92 92)⟩,⟨Z989,(R Z2220 u123 123),Z3817,Z989⟩,⟨Z1196,(R (R Z2565 u58 58) u178 178),Z1196,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1245 57),(R Z2642 u123 123),(R u65 Z63 65)⟩,⟨(R u42 Z463 42),(R u15 Z1556 15),(R u121 Z2932 121),(R u42 Z463 42)⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u37 Z1969 37),Z3493,(R (R (R u15 Z745 15) u16 16) u143 143)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u62 (R u42 Z2346 42) 62),Z3936,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2697 u100 100) u124 124),(R u65 Z116 65)⟩,⟨Z502,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u127 (R u121 Z3144 121) 127),Z502⟩,⟨Z898,Z2045,Z3599,Z898⟩,⟨(R u85 Z1111 85),(R u127 Z2411 127),Z4030,(R u85 Z1111 85)⟩⟩,⟨⟨Z181,(R u21 Z1461 21),Z2813,Z181⟩,⟨(R u91 Z554 91),Z1784,(R u127 (R Z3259 u123 123) 127),(R u91 Z554 91)⟩,⟨Z936,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3689,Z936⟩,⟨(R u85 Z1170 85),Z2484,(R (R Z4110 u36 36) u100 100),(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z1514,(R (R Z2885 u64 64) u184 184),(R (R Z377 u16 16) u136 136)⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1906 37),Z3328,(R (R Z670 u69 69) u79 79)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R Z2270 u100 100) u106 106) u124 124),Z3854,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1201,Z2590,Z1201,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1217,Z2606,(R u65 Z19 65)⟩,⟨Z404,Z1521,Z2910,Z404⟩,⟨(R (R Z694 u16 16) u142 142),(R u37 Z1913 37),Z3380,(R (R Z694 u16 16) u142 142)⟩,⟨(R Z1037 u92 92),(R u37 Z2290 37),(R (R Z3906 u36 36) u100 100),(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1271 121),(R u60 Z2649 60),(R u65 Z69 65)⟩,⟨(R u42 Z475 42),(R u91 Z1584 91),(R u121 Z2941 121),(R u42 Z475 42)⟩,⟨Z817,(R u101 Z1987 101),Z3505,Z817⟩,⟨(R u21 Z1080 21),(R (R Z2376 u106 106) u126 126),Z3951,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1339,(R u62 Z2768 62),(R u65 Z129 65)⟩,⟨Z516,Z1656,(R u62 Z3178 62),Z516⟩,⟨(R Z906 u17 17),(R Z2060 u100 100),Z3632,(R Z906 u17 17)⟩,⟨(R u21 Z1132 21),(R u127 Z2425 127),Z4046,(R u21 Z1132 21)⟩⟩,⟨⟨Z287,(R u85 Z1481 85),Z2839,Z287⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1813 u97 97) u100 100),(R u127 Z3299 127),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z967 91),Z2188,Z3767,(R u91 Z967 91)⟩,⟨Z1188,(R u121 Z2516 121),Z4137,Z1188⟩⟩⟩,⟨⟨⟨Z35,Z1223,(R Z2618 u179 179),Z35⟩,⟨(R u1 Z414 1),Z1537,(R u57 Z2924 57),(R u1 Z414 1)⟩,⟨Z720,(R u101 Z1936 101),Z3417,Z720⟩,⟨(R Z1041 u92 92),(R u42 Z2330 42),Z3923,(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z90 1),Z1294,(R u60 Z2662 60),(R u1 Z90 1)⟩,⟨Z480,(R u127 (R u91 Z1597 91) 127),(R u121 Z2981 121),Z480⟩,⟨Z821,(R u101 Z2000 101),Z3521,Z821⟩,⟨(R Z1102 u150 150),Z2382,Z3957,(R Z1102 u150 150)⟩⟩,⟨⟨Z155,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2791,Z155⟩,⟨(R u15 Z525 15),(R u42 Z1729 42),(R (R u62 (R Z3183 u58 58) 62) u190 190),(R u15 Z525 15)⟩,⟨Z923,(R u57 (R u42 Z2074 42) 57),Z3644,Z923⟩,⟨(R u21 Z1144 21),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4071,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1501,(R u127 Z2850 127),(R Z296 u69 69)⟩,⟨(R Z612 u92 92),(R u37 Z1875 37),Z3317,(R Z612 u92 92)⟩,⟨(R u91 Z980 91),Z2214,Z3810,(R u91 Z980 91)⟩,⟨Z1193,Z2560,Z1193,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1234,Z2630,(R u1 Z44 1)⟩,⟨(R u65 Z447 65),(R Z1550 u126 126),(R u57 Z2928 57),(R u65 Z447 65)⟩,⟨(R u15 Z735 15),(R u37 Z1959 37),Z3449,(R u15 Z735 15)⟩,⟨(R u85 Z1060 85),(R u62 (R u42 Z2341 42) 62),Z3931,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2680,(R u1 Z102 1)⟩,⟨Z496,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u62 (R u57 Z3111 57) 62),Z496⟩,⟨Z894,(R Z2032 u36 36),Z3547,Z894⟩,⟨(R u85 Z1107 85),(R u15 Z2395 15),Z4024,(R u85 Z1107 85)⟩⟩,⟨⟨Z172,(R u21 Z1452 21),(R (R Z2803 u117 117) u126 126),Z172⟩,⟨(R u91 Z546 91),(R (R (R Z1760 u97 97) u100 100) u106 106),(R u127 Z3252 127),(R u91 Z546 91)⟩,⟨Z929,(R u42 Z2122 42),Z3665,Z929⟩,⟨(R u85 Z1159 85),Z2469,(R (R Z4105 u36 36) u100 100),(R u85 Z1159 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u62 Z1510 62),(R (R Z2880 u64 64) u184 184),(R (R Z352 u69 69) u79 79)⟩,⟨(R Z643 u5 5),(R u101 Z1895 101),Z3322,(R Z643 u5 5)⟩,⟨Z990,(R Z2221 u123 123),Z3823,Z990⟩,⟨Z1197,(R (R Z2567 u58 58) u178 178),Z1197,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u57 Z1254 57),(R Z2644 u123 123),(R u65 Z64 65)⟩,⟨(R u42 Z466 42),(R u15 Z1561 15),(R u121 Z2933 121),(R u42 Z466 42)⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R u37 Z1970 37),Z3495,(R (R (R u15 Z748 15) u16 16) u143 143)⟩,⟨Z1076,(R u42 Z2347 42),Z3943,Z1076⟩⟩,⟨⟨(R u65 Z117 65),(R Z1335 u92 92),(R (R Z2698 u100 100) u124 124),(R u65 Z117 65)⟩,⟨(R Z509 u106 106),Z1646,(R u121 Z3150 121),(R Z509 u106 106)⟩,⟨Z899,Z2046,Z3604,Z899⟩,⟨Z1128,Z2413,Z4035,Z1128⟩⟩,⟨⟨Z184,(R u21 Z1462 21),(R (R Z2830 u53 53) u63 63),Z184⟩,⟨(R u91 Z558 91),Z1785,(R u127 (R Z3260 u123 123) 127),(R u91 Z558 91)⟩,⟨Z942,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3691,Z942⟩,⟨(R u85 Z1171 85),Z2485,Z4124,(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),(R u62 Z1515 62),Z2892,(R (R Z379 u16 16) u136 136)⟩,⟨Z671,(R u37 Z1908 37),Z3351,Z671⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3866,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1206,Z2591,Z1206,Z1206⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
