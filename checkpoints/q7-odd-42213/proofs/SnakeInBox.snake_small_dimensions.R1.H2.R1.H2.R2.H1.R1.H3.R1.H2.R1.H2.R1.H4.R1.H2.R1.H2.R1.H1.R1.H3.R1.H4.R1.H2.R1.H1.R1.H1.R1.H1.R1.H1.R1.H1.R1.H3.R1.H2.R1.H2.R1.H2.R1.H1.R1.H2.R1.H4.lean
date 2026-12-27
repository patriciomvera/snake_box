import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2696086 : Store4 := (node (node (node (node (node (node (lf 17314365446) (lf 126458870415456) (lf 17314365446) (lf 17314365446)) (lf 90673421238059478307602444) (lf 9076798002144061571222) (lf 3547567)) (node (lf 113810124972175) (lf 1499191) (lf 123709622460577) (lf 3375433)) (node (lf 990895282853200012) (lf 827461) (lf 876643) (lf 3408241)) (node (lf 56628540203047) (lf 6376005711) (lf 2023603) (lf 12215148598))) (node (node (node (lf 13221798021) (lf 16643981419) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 16846151899) (lf 3326235)) (node (lf 97316510998665) (lf 9076653869361651925142) (lf 59930162274341) (lf 3342673)) (node (lf 8191075032088930599054) (lf 127007486173319) (lf 1067481769849749676) (lf 3187075)) (node (lf 8486285992611741450374) (lf 1712209) (lf 3080313) (lf 16643981347))) (node (node (lf 13355901063) (lf 3288670225) (lf 53332690034775) (lf 3195179)) (node (lf 3691175943) (lf 16845873339) (lf 1612349146651181094) (lf 3318163)) (node (lf 417827) (lf 876623) (lf 1974385) (lf 10604380176)) (node (lf 101716168335497) (lf 123709085573265) (lf 1153058409375531192) (lf 15033860192))) (node (node (lf 92368641532036) (lf 3959873587) (lf 1843297) (lf 3522871)) (node (lf 270345) (lf 105015844192414) (lf 136904835916005) (lf 3506533)) (node (lf 99517413499013) (lf 6241755205) (lf 141303419314353) (lf 1474718)) (node (lf 1417379) (lf 981902380672499858) (lf 17249009888) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 136354475212896) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 136904298930391) (lf 3244301)) (node (lf 927837191354310790) (lf 1396146124410372118) (lf 8302034753247350751392) (lf 3490121)) (node (lf 122606352326811) (lf 125357547602052) (lf 2056427) (lf 3539313)) (node (lf 100617059377319) (lf 7449862223) (lf 1859795) (lf 14362632278))) (node (node (lf 4764803079) (lf 11745419407) (lf 1810525) (lf 3326245)) (node (lf 7674566190327676371080) (lf 101717107974313) (lf 13134568224772871192612) (lf 3473749)) (node (lf 8191210140077751713934) (lf 1035945575395639430) (lf 7584211023) (lf 3416479)) (node (lf 22542605918217) (lf 62128917192783) (lf 3080313) (lf 13087604776))) (node (node (lf 2751537159) (lf 91882494582086001678942224) (lf 6510338127) (lf 3522861)) (node (lf 1252047979033059334) (lf 12550824091) (lf 128108608413863) (lf 3440993)) (node (lf 1466531) (lf 1794253) (lf 1657386792662171728) (lf 100065222246416)) (node (lf 8560118009301034123428) (lf 132505178579089) (lf 25502253148) (lf 1925300))) (node (node (lf 9731940485) (lf 12148170899) (lf 1585320401457348640) (lf 3522875)) (node (lf 12550660251) (lf 21475328048) (lf 136904835915945) (lf 3424615)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 9445818464107210014896) (lf 15033679968)) (node (lf 1532079) (lf 52232641470535) (lf 3195139) (lf 1597547)))) (node (node (node (node (lf 1335443) (lf 131956697071716) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 1794139) (lf 3375385)) (node (lf 44533509529617) (lf 105015777091735) (lf 9445746396616225063072) (lf 3244363)) (node (lf 87421577519247) (lf 6912925767) (lf 7584194605) (lf 3252619)) (node (lf 127005875314855) (lf 14027448519) (lf 16712130791) (lf 15302156388))) (node (node (lf 79187223900077411688054791) (lf 16040452239) (lf 6510321741) (lf 3326247)) (node (lf 7674638256168252833928) (lf 101717040857256) (lf 1062977070778040484) (lf 3408215)) (node (lf 6509830161) (lf 180325276237892) (lf 7449731119) (lf 3539325)) (node (lf 1333088032240467976) (lf 5436448785) (lf 141303956185305) (lf 126455112319016))) (node (node (lf 139273) (lf 97318390276241) (lf 123710025195735) (lf 3326257)) (node (lf 100615985488007) (lf 499771) (lf 131407143297191) (lf 3539297)) (node (lf 1315075283132653602) (lf 1925327) (lf 141303419363565) (lf 125353990062096)) (node (lf 8560118009301034107016) (lf 1080978823360118928) (lf 208914457788476) (lf 117659958689846))) (node (node (lf 13758505101) (lf 6863008549520194945170) (lf 141302345490649) (lf 3440961)) (node (lf 981886983952621714) (lf 175925887369248) (lf 136905372803241) (lf 3178861)) (node (lf 1368103) (lf 14832738501) (lf 9445818463007429755056) (lf 1925278)) (node (lf 1417261) (lf 1540278906820018198) (lf 3293443) (lf 123159664394326)))) (node (node (node (node (lf 11074084997) (lf 131956831289446) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 14832853203) (lf 3490073)) (node (lf 97316511015053) (lf 105015642841255) (lf 15504023779) (lf 3440973)) (node (lf 122608365592731) (lf 56630687883271) (lf 132507057823949) (lf 3449251)) (node (lf 127005338427527) (lf 13893165199) (lf 16577781943) (lf 1335403))) (node (node (lf 13355786375) (lf 7583703087) (lf 15101305051) (lf 3457321)) (node (lf 12013756563) (lf 4094124083) (lf 1892455) (lf 3539287)) (node (lf 15100813457) (lf 180325276221448) (lf 131407143362735) (lf 3441023)) (node (lf 101716168335525) (lf 6510223377) (lf 1153058410315186392) (lf 136350717116456))) (node (node (lf 92918464454789) (lf 797232803100295312) (lf 123710025097375) (lf 3408183)) (node (lf 963857191810515078) (lf 103916332548268) (lf 9076843046387410583718) (lf 3375461)) (node (lf 125905692598437) (lf 1679437) (lf 141303419347177) (lf 136349106503696)) (node (lf 876591) (lf 6107619411) (lf 3129438) (lf 12214689846))) (node (node (lf 1171471) (lf 103366442524850) (lf 123709890961569) (lf 3547567)) (node (lf 14832607373) (lf 1859779) (lf 1117024664621449384) (lf 3285391)) (node (lf 30239321546759) (lf 15906480269) (lf 203416228479026) (lf 11275624488)) (node (lf 4094009381) (lf 119311441649815) (lf 3416479) (lf 15772336214))))) (node (node (node (node (node (lf 1106053) (lf 15033262176) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 9076770979996205891734) (lf 3358983)) (node (lf 113810124955783) (lf 30239992635415) (lf 141302345441441) (lf 3408201)) (node (lf 120958896783500) (lf 6778626117) (lf 1941739) (lf 3441009)) (node (lf 56628540137479) (lf 7449747535) (lf 2056419) (lf 1597475))) (node (node (node (lf 882795696314450053) (lf 16644923512) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879702671) (lf 14698569883) (lf 3178789)) (node (lf 114908697043081) (lf 9076626847213796245654) (lf 1603340847750594628) (lf 3375445)) (node (lf 8191210140627843104918) (lf 127008023044231) (lf 1957999) (lf 3219847)) (node (lf 8486322024707295297670) (lf 6510223439) (lf 3080313) (lf 16644333688))) (node (node (lf 13356032135) (lf 7583703081) (lf 6510338139) (lf 3244331)) (node (lf 5838659591) (lf 12819325107) (lf 1612345298024710182) (lf 3342687)) (node (lf 811043) (lf 1486246157188972620) (lf 62129856946257) (lf 10939924496)) (node (lf 128104984289445) (lf 132505178595473) (lf 16846119099) (lf 15302295652))) (node (node (lf 1155085) (lf 1378133375436873762) (lf 53332690051153) (lf 3359035)) (node (lf 153933775552520) (lf 105015844126878) (lf 128108608659625) (lf 3539301)) (node (lf 125906229502117) (lf 7315497029) (lf 132506789224625) (lf 12215107638)) (node (lf 1532077) (lf 761925) (lf 17248944352) (lf 15033983072)))) (node (node (node (node (lf 1204359) (lf 126459138850916) (lf 1204359) (lf 1204359)) (lf 11611185293) (lf 15034163414) (lf 3244303)) (node (lf 1187857) (lf 170427993604118) (lf 9445746397716005191840) (lf 3539273)) (node (lf 88521357582479) (lf 1630279) (lf 1941613) (lf 3359091)) (node (lf 96218610196615) (lf 6375989263) (lf 1859763) (lf 15033172003))) (node (node (lf 2617434119) (lf 16040452263) (lf 6510321755) (lf 3211559)) (node (lf 7674638247921714299016) (lf 136901614297269) (lf 1603340847750348836) (lf 3490133)) (node (lf 1318945) (lf 5436399685) (lf 7584210991) (lf 3441021)) (node (lf 26940786663433) (lf 53331750412305) (lf 141303956299961) (lf 117659019165736))) (node (node (lf 73735) (lf 97318524493969) (lf 6376087639) (lf 3178801)) (node (lf 100615985488019) (lf 16845856923) (lf 131407143526599) (lf 3473761)) (node (lf 1859747) (lf 1925325) (lf 1657386792662171696) (lf 13087408144)) (node (lf 8560081976655523119240) (lf 132506252353681) (lf 25502253116) (lf 16107602032))) (node (node (lf 95117487743109) (lf 12550856883) (lf 12986944728738600452128) (lf 3350935)) (node (lf 14698143899) (lf 21475328032) (lf 136905372803301) (lf 3457383)) (node (lf 8412526040113757855906) (lf 14832771277) (lf 8892402629997261095088) (lf 15302115428)) (node (lf 1925295) (lf 52232641372183) (lf 3227907) (lf 1925315)))) (node (node (node (node (lf 1597587) (lf 136354743648356) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 6376104027) (lf 3408153)) (node (lf 82208726765350394861289480) (lf 135802505339063) (lf 1859683) (lf 3260747)) (node (lf 105014032031895) (lf 5839052807) (lf 7315693645) (lf 3375481)) (node (lf 127004935774343) (lf 14966989007) (lf 16712130775) (lf 15435874339))) (node (node (lf 9597689991) (lf 8781505959783715618958) (lf 794717) (lf 3375401)) (node (lf 10403111059) (lf 136351858475176) (lf 1044961022799544484) (lf 3424599)) (node (lf 10805829777) (lf 1477224662940811272) (lf 110620845065368920025317422) (lf 3359103)) (node (lf 1333091880732508168) (lf 62128917192781) (lf 141303956185273) (lf 11275165736))) (node (node (lf 2751602697) (lf 132503030833321) (lf 123710025195679) (lf 3277107)) (node (lf 118208171532423) (lf 499757) (lf 9076870068535266394310) (lf 3162467)) (node (lf 1315106069726666786) (lf 1794243) (lf 132507192107217) (lf 126453501706256)) (node (lf 385069) (lf 1728595) (lf 208914457788476) (lf 123157516910646))) (node (node (lf 11610988677) (lf 101716973740197) (lf 141302345490641) (lf 3473729)) (node (lf 12684845197) (lf 1614019) (lf 1080992019110461608) (lf 3309933)) (node (lf 30239724216359) (lf 15906480325) (lf 811091) (lf 16107421808)) (node (lf 3288703013) (lf 1540282755446259734) (lf 3318163) (lf 125358687682646)))) (node (node (node (node (lf 13221568645) (lf 136354877866086) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 16846135515) (lf 3522841)) (node (lf 114908697059469) (lf 105015642742935) (lf 8634112179769926238370) (lf 3359055)) (node (lf 105014031999119) (lf 12027736550504854511622) (lf 132507057823917) (lf 3473785)) (node (lf 127005875298439) (lf 16040845519) (lf 16577650871) (lf 1925283))) (node (node (lf 11208351879) (lf 3288703017) (lf 15101305037) (lf 3506473)) (node (lf 14161240211) (lf 1414163272303001626) (lf 61029808365607) (lf 3211615)) (node (lf 1335331) (lf 647245) (lf 1080995317913796782) (lf 3473791)) (node (lf 101716705222823) (lf 7583965201) (lf 1153058410315186360) (lf 12215287862))) (node (node (lf 79174032212100) (lf 1080961229026328744) (lf 122610245099679) (lf 3424567)) (node (lf 963870385950048390) (lf 105015911309471) (lf 9076870068535266164902) (lf 3391845)) (node (lf 99517145063557) (lf 5436448837) (lf 141303419347153) (lf 1294371)) (node (lf 876603) (lf 14698602707) (lf 25636487262) (lf 15772074038))) (node (node (lf 1216014783430647814) (lf 101167217918116) (lf 141302345474257) (lf 3227975)) (node (lf 103364831690892) (lf 1613893) (lf 1925227) (lf 3309935)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 2056439) (lf 1474595)) (node (lf 3020201997) (lf 118211661586583) (lf 3449251) (lf 131955757547606))))) (node (node (node (node (node (lf 1204357) (lf 15772418144) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 9076798002144061472918) (lf 3383707)) (node (lf 113811198828687) (lf 170427993702438) (lf 141302345375905) (lf 3424585)) (node (lf 120958896832652) (lf 125907840311429) (lf 1958123) (lf 3457393)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 2056403) (lf 1597603))) (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 16846119067) (lf 3227941)) (node (lf 97317584773257) (lf 9076653869361651826838) (lf 1603340847750594596) (lf 3391829)) (node (lf 8191210140627843104910) (lf 963883583311200390) (lf 7584211047) (lf 3375485)) (node (lf 1384489) (lf 7583965263) (lf 3080313) (lf 12080971816))) (node (node (lf 7305658333200028598407) (lf 62125695639569) (lf 53332690001999) (lf 3309867)) (node (lf 5838921751) (lf 12819325083) (lf 1612349146650951718) (lf 3375457)) (node (lf 1351843) (lf 1695949) (lf 62129856946225) (lf 92368640737296)) (node (lf 101716168319113) (lf 132506252353741) (lf 138004414546106) (lf 15436513382))) (node (node (lf 147339658526733) (lf 12282405043) (lf 53332689952801) (lf 3391803)) (node (lf 18925436955) (lf 105015575691422) (lf 136905372803303) (lf 3359079)) (node (lf 125905692565637) (lf 7315628109) (lf 141303419117745) (lf 1597598)) (node (lf 1925293) (lf 186923151409220) (lf 3162371) (lf 15302418532)))) (node (node (node (node (lf 1335431) (lf 15301697636) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 16644776150) (lf 3522833)) (node (lf 44532435656713) (lf 101717107957927) (lf 9445746397716005126304) (lf 3162443)) (node (lf 105014166282391) (lf 5839118407) (lf 7584194661) (lf 3391859)) (node (lf 127005338443943) (lf 7449731087) (lf 1728691) (lf 15033720928))) (node (node (lf 4764917767) (lf 12819226767) (lf 6510321755) (lf 3227943)) (node (lf 7674638256168252850316) (lf 136901614297257) (lf 130307766132901) (lf 3539285)) (node (lf 270353) (lf 5436399625) (lf 7449927759) (lf 3473789)) (node (lf 10920688686960707141640) (lf 6510223437) (lf 136905775456473) (lf 123156577386536))) (node (node (lf 2751537159) (lf 132503030849705) (lf 6376054863) (lf 3211569)) (node (lf 118208171532435) (lf 9224227824150620029082) (lf 131407143526567) (lf 3490145)) (node (lf 1351717) (lf 1695939) (lf 1657386792661942320) (lf 117657408552976)) (node (lf 8560118005452542083208) (lf 1080987069898670284) (lf 25502122044) (lf 16644472952))) (node (node (lf 112709673787525) (lf 12282388627) (lf 1585320401457250336) (lf 3375425)) (node (lf 12550627475) (lf 175925887369248) (lf 132506789388457) (lf 3506535)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 9445818464107209818288) (lf 15436333158)) (node (lf 1925307) (lf 1540282755446358086) (lf 3252619) (lf 16107724912)))) (node (node (node (node (lf 873787397950718084) (lf 15435915366) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 6376087579) (lf 3424537)) (node (lf 82209907429036952849072136) (lf 101717107859607) (lf 6913040483) (lf 3293515)) (node (lf 122606218076311) (lf 6912794631) (lf 7315693613) (lf 3408249)) (node (lf 100617059360903) (lf 14966972615) (lf 16712130743) (lf 15436374118))) (node (node (lf 10134560903) (lf 1450033) (lf 6510321741) (lf 3408169)) (node (lf 12013723795) (lf 136351858458792) (lf 1062975421309026468) (lf 3473751)) (node (lf 15100813471) (lf 180324605132808) (lf 132507192058063) (lf 3383707)) (node (lf 1333091880732491784) (lf 53331750395921) (lf 141303956054201) (lf 15771959336))) (node (node (lf 335881) (lf 132503030833297) (lf 123710025162959) (lf 3309875)) (node (lf 118209782210711) (lf 12685107381) (lf 9076870068535266394278) (lf 3309923)) (node (lf 99517413531813) (lf 1925339) (lf 132507192107185) (lf 15771762704)) (node (lf 483373) (lf 712787) (lf 25636487262) (lf 125356540198966))) (node (node (lf 13758472325) (lf 103916265447589) (lf 123709890961617) (lf 3506497)) (node (lf 14832328845) (lf 1630403) (lf 1117020816129425576) (lf 3342701)) (node (lf 25841275035655) (lf 13758931085) (lf 811059) (lf 16644292728)) (node (lf 4094042157) (lf 119311441748167) (lf 3326211) (lf 126458199326806)))) (node (node (node (node (lf 11074117765) (lf 16107044971) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 14832853147) (lf 3162395)) (node (lf 88520417992841) (lf 7010591510958326464662) (lf 1876069) (lf 3178833)) (node (lf 122608365592727) (lf 127008023109831) (lf 132507057627309) (lf 3506553)) (node (lf 6715398561535624495238) (lf 16040714383) (lf 2039929) (lf 16107044899))) (node (node (lf 13355835527) (lf 3288702993) (lf 123160135155916) (lf 3522857)) (node (lf 945853788618670227) (lf 12819341499) (lf 61029808136231) (lf 3277151)) (node (lf 303139) (lf 745549) (lf 1080995317913600174) (lf 3506559)) (node (lf 97318121824393) (lf 101553901350691461298487312) (lf 1153058410315055288) (lf 1597620))) (node (node (lf 92368171745412) (lf 1080961229026328720) (lf 122609976598687) (lf 3473719)) (node (lf 270359) (lf 105015642808479) (lf 9076870067985174806694) (lf 3424613)) (node (lf 125906229469349) (lf 6241787981) (lf 141303419347121) (lf 1335454)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 141303956250849) (lf 131953610063926))) (node (node (lf 87420906365063) (lf 103366241173668) (lf 123709890896033) (lf 3293511)) (node (lf 120957017735308) (lf 630853) (lf 893035) (lf 3342703)) (node (lf 56627600613383) (lf 1695823) (lf 2023651) (lf 1474723)) (node (lf 7315234853) (lf 9076798002144061571270) (lf 3482023) (lf 136353804124246))))) (node (node (node (node (node (lf 1335429) (lf 131956428636256) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 9076798001593970114710) (lf 3178765)) (node (lf 927837190414786694) (lf 170427993702422) (lf 9445746397716005191888) (lf 3457353)) (node (lf 88521357615255) (lf 112163408068740) (lf 1925347) (lf 3482023)) (node (lf 88859811120685952352403462) (lf 7449731143) (lf 2056371) (lf 14362001443))) (node (node (lf 2617319431) (lf 12819226791) (lf 9224371956933029675162) (lf 3309861)) (node (lf 6493974569610265067656) (lf 9076653868811560468630) (lf 1603336999258325028) (lf 3424597)) (node (lf 8191210140627843072142) (lf 1035941177349128326) (lf 62129856897103) (lf 3391869)) (node (lf 26940786663461) (lf 5436465169) (lf 3080313) (lf 100066832859176))) (node (node (lf 1122313) (lf 7583703057) (lf 6510338135) (lf 3326251)) (node (lf 47832446984199) (lf 16845889723) (lf 131407277777095) (lf 3408225)) (node (lf 1368227) (lf 1679555) (lf 62129856716849) (lf 12080775184)) (node (lf 128105521225897) (lf 123709085556881) (lf 7315628093) (lf 1474667))) (node (node (lf 147339658756109) (lf 12550840499) (lf 1585320401457348688) (lf 3440955)) (node (lf 10671579283) (lf 4094042145) (lf 132506789404841) (lf 3408231)) (node (lf 125906229436549) (lf 100344827939109294114897932) (lf 9445818464107210014928) (lf 14362591318)) (node (lf 1433763) (lf 1761367) (lf 3187075) (lf 15436636262)))) (node (node (node (node (lf 1597575) (lf 15772450916) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 16644833497) (lf 3277079)) (node (lf 44533509398537) (lf 105015777091751) (lf 9445746397715736690848) (lf 3195211)) (node (lf 122606352326807) (lf 6912860231) (lf 7584194637) (lf 3539315)) (node (lf 100616656707719) (lf 100949364644900102929432590) (lf 1126035161941164210) (lf 15301640227))) (node (node (lf 4765048839) (lf 16040583343) (lf 761947) (lf 3309863)) (node (lf 7674638256168252850312) (lf 136901614280873) (lf 1062977070778040516) (lf 3359063)) (node (lf 794657) (lf 5436383241) (lf 7449927727) (lf 3506557)) (node (lf 1333091880732508196) (lf 7583965261) (lf 136905775456441) (lf 125355600674856))) (node (node (lf 2751602697) (lf 132503030849681) (lf 12913153249393756520526) (lf 3309873)) (node (lf 118209782145171) (lf 1548349) (lf 127008828350631) (lf 3514795)) (node (lf 55528357437477) (lf 1794255) (lf 1657386792527724592) (lf 123154966773776)) (node (lf 8560118009301034123400) (lf 1008921229322190992) (lf 208914457788476) (lf 13087719478))) (node (node (lf 11611021453) (lf 12550824083) (lf 1585320401323032608) (lf 3408193)) (node (lf 14698111123) (lf 21475229728) (lf 136904835899561) (lf 3539303)) (node (lf 8412526040113556504708) (lf 14027432077) (lf 9445818464106941382832) (lf 1294443)) (node (lf 1053944579064430754) (lf 1540282755446358038) (lf 3260675) (lf 16644595832)))) (node (node (node (node (lf 9463472261) (lf 15772467302) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 14967087323) (lf 3473689)) (node (lf 82209907429036952849055752) (lf 135802102669463) (lf 13060772241828668530722) (lf 3342667)) (node (lf 105014032031887) (lf 56630687948871) (lf 110016382146554406048989228) (lf 3424633)) (node (lf 127005875364007) (lf 16040714439) (lf 16577781975) (lf 1925155))) (node (node (lf 11208302727) (lf 3288719401) (lf 761933) (lf 3424553)) (node (lf 14161207443) (lf 1531963) (lf 1062977070777794724) (lf 3490135)) (node (lf 123705863954577) (lf 180325276237832) (lf 132507192058031) (lf 3408255)) (node (lf 97318121824421) (lf 7584096337) (lf 136904835801273) (lf 131952670539816))) (node (node (lf 92918464454791) (lf 132503030800529) (lf 123710025162911) (lf 3359031)) (node (lf 118209782145159) (lf 12685058221) (lf 8781695141208057757862) (lf 3342691)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 141303419363537) (lf 131951059927056)) (node (lf 483375) (lf 745555) (lf 3129454) (lf 126456051843126))) (node (node (lf 13758734477) (lf 846777897163571364) (lf 141302345474265) (lf 3522881)) (node (lf 14832607387) (lf 1728707) (lf 1117024664621465768) (lf 3211631)) (node (lf 56628003282983) (lf 15906611405) (lf 679987) (lf 11274616867)) (node (lf 7315267629) (lf 122610110881991) (lf 3350935) (lf 14362173526)))) (node (node (node (node (lf 13221601413) (lf 16108052592) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 14967070931) (lf 3244315)) (node (lf 114908697059465) (lf 9076653869361651925158) (lf 55531981545509) (lf 3211601)) (node (lf 7010483411371519295630) (lf 118211393151111) (lf 1080994218401956012) (lf 3539321)) (node (lf 8486322024707362447522) (lf 8781650092566125265038) (lf 3080313) (lf 16107462768))) (node (node (lf 11208417415) (lf 7583703085) (lf 1826911) (lf 3162411)) (node (lf 1237015) (lf 12685107355) (lf 1612349146651181126) (lf 3293535)) (node (lf 319523) (lf 745551) (lf 1076488969238724782) (lf 3539327)) (node (lf 128104984289447) (lf 132506252353743) (lf 1121531562716496056) (lf 14362771542))) (node (node (lf 92368641532038) (lf 1466419) (lf 1008928926708973774) (lf 3506487)) (node (lf 188425) (lf 105015844192430) (lf 132506789404901) (lf 3457381)) (node (lf 125905424130181) (lf 7315529805) (lf 141303419314385) (lf 11275583528)) (node (lf 1433773) (lf 14698569875) (lf 17249009904) (lf 136351656640566))) (node (node (lf 96217938927759) (lf 103366442524836) (lf 141302345441489) (lf 3342663)) (node (lf 120958896832666) (lf 6778626117) (lf 909419) (lf 3375473)) (node (lf 30239724199943) (lf 5436465223) (lf 2023635) (lf 12214255651)) (node (lf 7315365933) (lf 8191327264458147414166) (lf 3514795) (lf 125359358771296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa92413c31107d9 0x1b2214ec29d0b02 0x20a630a82a58e32 0x20ae0b082d704fd) (w 0x9fa416c2650541 0xf541f7482f82b6 0x82410580fa9063 0x17ec39585c89067)) (q (w 0x143418084ab0dba 0x49c020839e906b 0x88411280f108b2 0x1ca436d483783d2) (w 0xfca41dc7011073 0x38c30886050d5e 0x20fe39a86ae907b 0x1cd432b48418d02))) (q (q (w 0x1c9a422c6111087 0x212636388478e52 0x10d4425c4690b92 0xdc4081484d8a26) (w 0x124000484f86ea 0x16042c584d490a3 0x215629285d690a7 0x3f408282bf01e1)) (q (w 0x216641f861090af 0x17ec42dc7390bb1 0xd5a42fc6b310bb 0xfba430c45908a6) (w 0x9b416f48638aee 0x165c193486584de 0x1cca433c3ff0802 0x21ae39288698e6a)))) (q (q (q (w 0x71613e81c504f1 0x1012436c0e701f5 0x1c021ffc3ff0afe 0x15242e48405908e) (w 0x181439985da90df 0x21ce24a84be90e3 0x168c39987350e25 0x17ec38b85a490eb)) (q (w 0x1a8a43cc6c910ef 0x19ba43dc6af0e6a 0x1c8c347487d8e52 0x220639a86c490ff) (w 0x221623688838e66 0x1c2e302870b0af1 0x221e30287330bb1 0x1c1c35a48898cda))) (q (q (w 0x15cc253488b8dd6 0x223e39486a4911b 0x220435748918d8e 0x1b12449c3ed1103) (w 0x1b3c366487190e2 0x225e2368675112b 0x100244cc7190d4d 0x17fc39e489b88ae)) (q (w 0x227e363846e913b 0x7ba450c7150b49 0x5140aa815d101e 0x22960c980449147) (w 0x19c2453c7350cd9 0x22a6177887790ee 0x1ccc302866d05dd 0x1c92456c5d71157))))) (q (q (q (q (w 0x210c33648af8e6a 0x22ce17782851163 0x9e245ac15503dd 0x195c14248b78b02) (w 0x22ee39a86fe9173 0x1a5245ec87908d9 0x7741a186450d82 0x23062c985bc917f)) (q (w 0x9e2461c5950b79 0xe342ea48c584d2 0x7742fb8646871b 0x225e44b82ee8c8f) (w 0xbba463c5250bb5 0x80c0f748c98ce2 0x1e8c3f780149197 0x1b7c38386a88fdf))) (q (q (w 0x6442cc84da919b 0x23460c4829c919f 0x1aaa453c8a70e65 0xabc2dd46ab8d9e) (w 0x235638c871691a7 0x115c1ff48d78ce2 0x236e39a86e491b3 0x163415148dd8db2)) (q (w 0x19140ee48df8afe 0x22ee45d873291c3 0x22ec2eb48e38a9a 0x239e0c981ce91cb) (w 0x1c142d085fd0e35 0x23a607581208bfb 0x109a475c3970a7d 0x176a077c3df01de)))) (q (q (q (w 0x22ac42a48ed8a46 0x1d743b280149157 0x23be2cd82a28ecb 0x23c60a381490f02) (w 0x1caa458c8b105d5 0x19bc17548f38e32 0x7a421085c491eb 0x210c39248f783d6)) (q (w 0x176247cc5cd050a 0x181445c48fb887e 0x22c645882849173 0x19c243ec87d0e4d) (w 0x147a47ec6370e32 0x170c2c748ff86e6 0x240e22383ec9203 0x24161a1887f0ded))) (q (q (w 0x217432d49078a66 0x2426223885d850a 0x1ce4359c7190d65 0x1764486c3ed1217) (w 0x111c4848577121f 0x244609981269213 0x1b24489c7190d09 0x11b448bc337122b)) (q (w 0x246e38c865a9233 0x1c442f5491d8e72 0x24860008643123f 0x12bc259820d0a3d) (w 0x81c10681d09247 0x1c6431b420d8a3e 0x448f8690924b 0xb1c2e2491f8686)))))) (q (q (q (q (q (w 0x249e136858f0542 0x11bc494c8490b99 0x22d645a827a9257 0x9ea496c2cf0b95) (w 0x1ca4341492f84ca 0x22441f249318d4a 0x24ce02c81d09123 0x9e249ac8b90d01)) (q (w 0x15d41424937859e 0x48416282de9273 0x17dc2fa493b824e 0x17de13480bc8beb) (w 0x12cc103855d11fd 0xabc0ae84b103a2 0x163c160827691ff 0x74412981ef04ce))) (q (q (w 0xf942bb8284927b 0xf942b984a2927f 0x25062fc86a50db6 0x9e416d820903dd) (w 0x250e132882d04f6 0x163a4a2c26504f1 0x14cc2eb494784d6 0x112432d85fb0e72)) (q (w 0x1ada32dc85d050a 0x252e32f89498d9e 0x20bc4a6c8c50029 0x254613581ee929f) (w 0x11b2487c3d5121d 0x21242374953876e 0x224c23448498b92 0x1f5428687dc9127)))) (q (q (q (w 0x255e1db846e92ab 0x17e43638959825e 0x12c43e1495b8e4e 0x256c2e4850b0a1a) (w 0x314145495b8866 0x24a6494846892bb 0x81e2b782070acd 0x6724afc5670a42)) (q (w 0x172a4b0c21f0376 0x90c0d9496390fa 0x1a242ff863b12cb 0x1544b3c3b7066e) (w 0x252e4a5828892d3 0x1b124b5c5110b95 0x211c309496d910e 0x25c6367868892df))) (q (q (w 0xcda30dc6010c35 0x2fc071497380aa 0x25de1db854e92eb 0x1f2a4bcc5910b75) (w 0x25ee285850d0ad2 0x11ba4bec30107c9 0x15bc363897f8742 0x256c39387cb0bf2)) (q (w 0x25ec097895b8b92 0x16ec15781b90376 0x133c26884c90b22 0x142c4ad49818866) (w 0x6e40dd84b1025e 0x13242c887c30b76 0x260421984cf09a2 0x260644c872a92b7))))) (q (q (q (q (w 0x164426488d312b5 0x17b42f5800092b7 0x143425787f29307 0xe842b349858a16) (w 0x171421280bc930f 0x9cc0b3858f002a 0xac44c4c1eb03d2 0x262e2dd8147033a)) (q (w 0x15a42b7836d0a41 0x1ebc4b48810931b 0x263e180833492d3 0x25a40ef821f1319) (w 0x1f0c40782ab033a 0x21224b4c171028e 0x1edc424c3b70a1a 0x77c10f812f131a))) (q (q (w 0x1ed43d282ab033a 0xa143ee4991828e 0x25ec28685690556 0x15dc11a84a30a16) (w 0x18ec1f281b30ae6 0x17fc32b86a50db6 0x1a0c34486050bf2 0x264402a83350d02)) (q (w 0x10cc0b889690602 0xd240f185c48db7 0xc1c2c787c902d2 0x262c010828d0556) (w 0x172428584b1095e 0x25a62198727028e 0xccc28f83a10add 0x12c425982fb06e6)))) (q (q (q (w 0x262c0ef81eb043e 0x51c18582f5033a 0x3a4091497b8086 0x1d840f781331317) (w 0xe841dc82070e8e 0x4bc4b3846f0f96 0x65c155828f0f92 0x5c40a3805512f6)) (q (w 0x17e436386830866 0xfd41fb83f912d2 0x1b6c23085b90816 0x1344267895b0616) (w 0xbd42c880430992 0x25ec06f828a9323 0x26443d282ab0f4e 0x25a42fc86590d06))) (q (q (w 0x16e420583f507f2 0x5c4230859105ea 0x13444ad86db099e 0x16ec18580430992) (w 0x1fea36dc4c90b22 0x1184205495b930a 0x195c353893e92d3 0x1c9439586050bf6)) (q (w 0x25ee1b48306927f 0x142c258856b02ce 0xbec49f89858b92 0x195c05f828a9323) (w 0x1c941ed86051312 0x142c28c85c906ae 0x7ac4c884af0966 0x262430989749323))))))) (q (q (q (q (q (q (w 0xd5c39383db0bf2 0x12cc28585190b92 0x219a4bac1eb095e 0xf9405f843f07a6) (w 0x1b1c35380e308d2 0x1cac2fc85fb0c26 0xbec4c289898e4e 0x26443d3805512ea)) (q (w 0x5c40a3819d0562 0x25ea4bac12f0866 0x25ee258856b0042 0xd5c4c2c3db1201) (w 0x140c28d851903de 0x264e4bd84ae9323 0x25d40cb828d1322 0x840b4428d828e))) (q (q (w 0x12c425782ab0406 0xa3410f855d033a 0x11842f181470b22 0x15419a428d8b6a) (w 0x17e434187a512eb 0x1f0a4cac3e50d4a 0x1b2423449978602 0x1a1443385fb087e)) (q (w 0x1544ca833507a6 0xac43d28997052a 0x4bc021830b05ea 0x1b244bf48678866) (w 0x1a1428585fb0ad6 0x1544c483350b92 0x25fe219830b05ea 0xb4c16886470df9)))) (q (q (q (w 0x1ecc3d388b10cb6 0x4bc4bf865b8eee 0x142c2b548b18a82 0x11bc2e483a11313) (w 0x17ec363872b1333 0x10cc35286a70bf2 0xf942bb88b08d4f 0x22c609786a70866)) (q (w 0x10cc36287251331 0x1bdc39185e89337 0x112427f85330002 0x17642eb81410182) (w 0x1f522f4c2850516 0x1ccc2f4899d8602 0x22c44cd86050cae 0xaac0ce8215043e))) (q (q (w 0x12e417a828d10ce 0x13240218171028e 0x4bc18e84cf09a2 0x16d423085e30a82) (w 0x12cc4cb428d8db6 0xa142bb83e505f6 0x1a9c4cd86050cae 0xabc0dc81bb0f76)) (q (w 0x13240b8828d0322 0x4bc21984cf09a2 0xa3623086db0bc6 0x1c9c433c3630b91) (w 0x19bc34885f90686 0x17ac22182ef0bda 0x17640ec82190a62 0x1ccc2f480010bae))))) (q (q (q (q (w 0x4bc219899b0c0a 0x50414580c10a82 0x24dc2e641d9850a 0x17e425b8727132e) (w 0xbbc0ce866f036e 0x76411a821f0aba 0x5c40a3828504be 0xbec23085e3025e)) (q (w 0xbba0ecc2810866 0x14c6336899b046a 0x179c37883010a2d 0x110c22483430d1a) (w 0x11a416984fd06c6 0x1c9c36685cd0b92 0x19bc33a85f90bfe 0x26622f4c43305de))) (q (q (w 0x17e42ff87270d9a 0x22c6219866f0cea 0x24de4cb89451339 0x25324ccc2fb095e) (w 0x6c43d2494d82ce 0x25343dd8191065e 0x11bc49b84b3029a 0x1c9c2fc86350d8e)) (q (w 0xb3c4cc850b0b92 0x17a411a88b105d6 0x14c4302865703b2 0x4bc0b881470972) (w 0xbec23085e30a82 0x254415041d98866 0x7622f4c147032e 0x1344264804305ea)))) (q (q (q (w 0xa644c841d9899e 0x146c0a381970bd2 0x99c3dd42998a06 0x1f6c28d899103de) (w 0x12c40db897a9163 0x16440c688b1095e 0x24443b148b1828e 0x1a0c19983b90e92)) (q (w 0x142c2e487270bf2 0x89c10f80551326 0x22c40ce87a70452 0x10c0a3830b05ea) (w 0xc7426784d10992 0x6dc0ce48b18866 0x142c2588993043e 0xbd4458893f0b92))) (q (q (w 0x13240218171028e 0x178c21984cf09a2 0xd2c49348b188c2 0x8400a83070692) (w 0x22c414c84af0962 0x16fc1fb83f907ea 0x10c0a3859105ea 0x178c18e84cf0992)) (q (w 0xcc214cc1d908c2 0x11bc36485fb0d0a 0x10cc2b583a11163 0x142416381ee9223) (w 0x5ac132858f105a 0x99413b416b8406 0xa961528636924f 0x1541dc81b308de)))))) (q (q (q (q (q (w 0x81449387a50e8e 0x8d4097843304aa 0x9ac163858e8c6f 0x65c0a381ef0bd2) (w 0x24de13287c88bd3 0x18dc2f485090b1e 0xfe41fa891102d6 0x5c40a385910616)) (q (w 0x4bc26784d10992 0x18f20b5c1970322 0x1a2c0d985e98c02 0x1544bf8335046a) (w 0x18de097830b0f4a 0xa14300c6010cc1 0x1eec49a83348c7b 0x1e942bb816b00aa))) (q (q (w 0x5c418589950c6e 0xc7426884c90086 0xa640ec84610bc6 0x19bc17746378866) (w 0x1a9435385f9046a 0x195c142857707ca 0x6443dd85310c0a 0x134426481710c6e)) (q (w 0x76423085e3025e 0x6f449e46378866 0x253a0dec147036e 0x17e439385cd059e) (w 0x15ac1d0846f0d8e 0x10cc0a387db037a 0xf940db86a6837b 0xa1412f857704ee)))) (q (q (q (w 0x18142e68657059e 0x6340de8531127e 0x6f6097843302e2 0x17ec34280550665) (w 0x15dc237865b0d92 0x1a9c2b583e50742 0x6f40ce8215043e 0x18dc2df83f502d6)) (q (w 0x164425c830b05ea 0x13240218171028e 0x4bc21984cf09a2 0x76423085e30a82) (w 0x6340f7416b8532 0x14c625187d4837b 0x250c2c782c705c5 0x14c40cb8265105a))) (q (q (w 0x51c2c885bf07f2 0x1f0a298c4cf0992 0x1b7414285310946 0xf4c2b985770cae) (w 0x1cac1f286050bf6 0x15742e486a71336 0xa640b585030a16 0x4bc2f1828d03b2)) (q (w 0x1344264817108c2 0xcda0b5c4330db6 0x7720ecc055076e 0x142c2e4428d9242) (w 0x14c60b189268533 0x11ba31bc2ab125d 0xbec259465b922a 0x1a9e1db83308cc3))))) (q (q (q (q (w 0xd0a36dc64303b9 0xb540f746918d22 0xabc4a7891185ae 0x24d643e85d29243) (w 0x14242c382c11169 0x22d639385cc8b0f 0x1c1c382493d8bf2 0xcc2365c6cb0e0b)) (q (w 0x20e4341493f8602 0x253e4b88330929b 0x1724bdc8390c69 0x82413c497f8032) (w 0x97c16782769323 0x1a1e38386869327 0x2e413849958c2e 0x9c603782128173))) (q (q (w 0x11b24ccc2351165 0x4124cdc12f12da 0x1443a2499f80d2 0xaac41649a180aa) (w 0xa2c42280e29347 0x26964478612908b 0x17962f385e50001 0xa2a2f3c0550361)) (q (w 0xfc435b85ff0cbe 0x244413c45ff818a 0x269e0cb82650556 0x18e24d4c0b70b1d) (w 0x26ae30b86398e0e 0x227635b889d0ba9 0x243a4a5c94b07e1 0x26be18589ad888e)))) (q (q (q (w 0x269a4d8c24305dd 0x24840ce49a7828e 0x24f43374921828e 0xbec1f249b385d6) (w 0x15ac1a1895b07ae 0xe843fb850b06be 0x11a4237838b0b92 0x17ec30186c90062)) (q (w 0x38c30886150c0a 0x1a5442880010182 0x19142f685f30bd6 0xb4c16881dd0c86) (w 0x10cc3528727116a 0xc609787f70f0e 0x41c5c0c101c5 0x17ae2f685eb10a2))) (q (q (w 0xb4c16881dd0c86 0x17e4309866f05d6 0x6343d5812f0062 0x1f444908215043e) (w 0x1fdc3fc87bf134e 0xc2c17a89af0f0e 0x1344264804302e2 0xd5a018c16b099e)) (q (w 0x1c6430a416b81d6 0x224a2f6c67109a3 0x51c4b045f3888e 0xc9617a83248bf7) (w 0x11b2301c85901c5 0x17b407146058a8e 0x185602a80e28bdb 0x17e62fc87270b91)))))))) (q (q (q (q (q (q (q (w 0x1bc05646438a1a 0x1876390861c8c8b 0x1a961f9888108d9 0x2b2393c99501c5) (w 0xf642f9485184aa 0x39c05e45f3885a 0x220639a863290b3 0x14342e446578cae)) (q (w 0x22d621485c89127 0xb2e16582c90b1d 0x1b3c1dc86cd08dd 0xd0c43f86ba8d9b) (w 0xafe15f82d88d77 0x224a16cc24105e1 0x2dc1f0487f8e5e 0x175445d854a9243))) (q (q (w 0x256e22385d89177 0x5aa4b0c2ab0b75 0x218409381230732 0xdcc258416b85ea) (w 0xf924cac4b30733 0x269e18085d31302 0x102a4d7c7350db1 0x1540d949b5863a)) (q (w 0x26e6472854a936f 0x163a4ddc3fd0f7d 0xd5428387eb1242 0x15cc25f49218a12) (w 0x102446049bd87e2 0x1cce4d787329183 0x1ce2471c8e30ba9 0x17742dd49bf8e32)))) (q (q (q (w 0x270e2c884e51383 0x78e0ef81e305c5 0x1644270849909b1 0x1400180d8938b) (w 0x24c64988338938f 0x172c4e4c8f30db9 0x11541fe49cb8956 0xf6c22883fc939b)) (q (w 0x274644086ae939f 0x1b924e9c2fb0969 0x143426085cb115e 0x222c1f848af892a) (w 0xa8a262c4c513ab 0x9fa4ebc0410086 0xe5c29e49d9829a 0x27764a6833493b7))) (q (q (w 0x277e296852f117d 0x13524f0c8410669 0x1c6438149e38932 0x279e374854b13cb) (w 0x237c15082270341 0x1ce42eb49e98b1a 0x27b6374871913d7 0x130237fc6ff0a99)) (q (w 0x279c26049ef82e2 0x149445749e78a1a 0x125429289e6915f 0x1b3c37684c293cf) (w 0x12fa35bc6b70aea 0x14942a549f18a4a 0xfc435b894a93e7 0x1b7638c86dc8d6f))))) (q (q (q (q (w 0x1ba2466c8cd0945 0x21843b0494b937e 0x1baa430c7bd0f92 0x115c24746eb8e0e) (w 0xefc22a848e937f 0x27de21d849093eb 0x27e622884390915 0x172a372c8810dc9)) (q (w 0xc2c26e48818a1a 0xc0428689ca93f7 0x12ac4e485d09397 0x5c405f82a28ba3) (w 0x1b7e38386de93fb 0x1c1e2c884e10b7d 0xa7a342c9e50d09 0x23cc38b49e5832e))) (q (q (w 0x1c4a38bc59f0b9a 0x3a416648f3907e 0x280643a85d893ff 0x3fa501c01904fd) (w 0xfc0ce4a0581d2 0x1fd214dc2270536 0xc443fd4a0787aa 0x129c4d786ae9413)) (q (w 0x1254188830107e2 0x232e11088ca8d5f 0x1a24367871d0b3d 0x23cc2cf4689866e) (w 0x1724202854e91e7 0xf944c085c8935f 0x28362c5827a9417 0x13622fac5f50001)))) (q (q (q (w 0x283e24c84df0b2e 0xa8a508c0530671 0xc4435b4a138336 0x285e03f8126942b) (w 0x9ea50cc2bd05c5 0x89c1514a1b82ce 0xcda50ec265105a 0xeec292854d0d0a)) (q (w 0x288624a84c0943f 0x20b2511c59913c9 0x287450c4a258b32 0x264413d4a19905a) (w 0x90c12087569323 0x28a6160858e944f 0x19da515c50d12c5 0x1cfc17686778cf2))) (q (q (w 0xa74114812685db 0xeec2a74a2d85ba 0x28c61e580b0945f 0x130a519c01d0209) (w 0x286251ac311092a 0x99413c8a1d1286 0x28de040839e9433 0x28e629283110989)) (q (w 0x28ee01b803b014d 0xc4451ec3d50d6d 0x290601f829e947f 0x1ba24a5c94b0bb5) (w 0x126426946e98e32 0x74105816c8e33 0xa6e0a3829a9487 0x67a521c1451485)))))) (q (q (q (q (q (w 0x14242e2419f828e 0x14fe282853e8b8b 0xc9a29dc5050a75 0xbe424d432785ea) (w 0xf8617b83e08937 0xc22183c2f3060d 0x51c0ce430985e6 0x68e0a381a2833b)) (q (w 0xca20d0c1470341 0x141429e432985ea 0x147e281851e8a7b 0x5b2290c5030a41) (w 0x5140b4416d828a 0x5be0a2816e82d3 0x268a475c50511d5 0xb2405c49a38b2a))) (q (q (w 0xb262ca89608173 0x276a465c1451195 0x13f428b49618a0a 0x61e09f81868a2f) (w 0x98a0c2c13f0309 0x4f40a842638282 0x14ce27f853282a3 0x54a24bc501092d)) (q (w 0xaac4a24153827a 0x836281820c928b 0x27a20b5c13502d5 0x11341c649db8afe) (w 0x277e27f89de871b 0x250a41bc223106d 0x17c40004943943a 0x62f780008be3)))) (q (q (q (w 0x7722f7c63f03b9 0x192410041dd8c82 0x18fe32982628403 0xaea131c65504c5) (w 0x199415d46418cc6 0x194e33382ba8c93 0xd0a15dc6690575 0x1a3c1a146558d1a)) (q (w 0x199634983428cc7 0xd0a333c6950685 0x1a641b343438d2e 0xe3e34d838e86cf) (w 0x125a334c6d7092d 0x1b4c24b468d8daa 0x1a3e3868578892f 0x19022bcc70f0af1))) (q (q (w 0x1cd41c746418e6a 0x19263948648871f 0x1862347c7290d1d 0x19e430646198d9e) (w 0x80633c82008c1b 0x17ba15dc6790575 0x1c8432a45ef8e42 0x125e39084968cab)) (q (w 0x198a0eec72303b9 0x1c4431246638e46 0x18b6388862c8c4b 0x233cc7110cf5) (w 0x1be433240018df2 0x19ee360867c8ccb 0x17c233ec6c10d7d 0x1b0433345f18d82))))) (q (q (q (q (w 0x18a633586288ccf 0x18c2310c66b0c41 0x19ac32846318cd6 0x19ae3f580148ca3) (w 0x521a6c34d0029 0xbcc00a42f785ee 0x1a4e3c1801485e7 0x5234ac7e90029)) (q (w 0xbe400a42f585ea 0xd1e1a3801485f3 0x521a9c3530029 0x1f9400a46978f52) (w 0x1a6e3f680148d33 0x5235fc7e10029 0x1f9c00a46c18f9e 0x1b4e3f180148d9f))) (q (q (w 0x5236ac7bd0029 0x4c1ab40158e96 0x1b5e3c283568027 0xd5a004c00906ad) (w 0x1e6c36b400f801e 0x19ae3cd866a86af 0x2e224dc14b0935 0x4ec34940b98292)) (q (w 0x1a563cc86948d27 0x19a217cc14b05f1 0x50c34646698286 0x125e0a184968d1b) (w 0x1a6234bc7790d2d 0x1e7c34d46998f22 0x1afe3c486be8d37 0x1b3a360c7810d81)))) (q (q (q (w 0x1e3436946cf8f2a 0x1b563be86d48da7 0x20da00ac7430029 0x13bc47f46d78016) (w 0x1c3628584b48df3 0x21dc178470f8ba6 0x264400c816c8e23 0x4c3f7472184f6)) (q (w 0x1c8e4118009001e 0x644394c59909b1 0x1d0e30082868e6b 0xf142b3474b8e7e) (w 0x88412e47838a32 0x1e6e46b82ea8f0b 0x143451747a98b46 0xc443e247bd848e))) (q (q (w 0xfcc18989828f9f 0x1f2c29287c48fc3 0x1f9612388a88fc7 0xbda3f3c15b04f5) (w 0x20c23f4c8df031e 0x64426a47eb90be 0x35c51d82a28fdb 0x148c2eb48378b36)) (q (w 0x235e12f828690ef 0x29a47fc3a10161 0x25da4f4c221045a 0xbc433989778e0a) (w 0x412517c2430a1a 0x247a51dc27f1486 0x196c19c4a4587ae 0x9fc0a684a68cb7))))))) (q (q (q (q (q (q (w 0x20e4523c3e50ae6 0x10fc2034a49911e 0x5dc0be828c9497 0x19dc09789b0949b) (w 0x9e24d8c5a90e3e 0x110c2ec4a4f84ce 0xea41d9834294a3 0xece0bd8a208753)) (q (w 0xbba529c2610519 0x90c1784a55825e 0x13f427f854a94af 0x4fc09e81ae94b3) (w 0xf7406680bc94b7 0x297e073826914bb 0x32606480010c1d 0x186c07181b30056))) (q (q (w 0xa1a307c5e914b6 0x235c13e4a5b81ba 0x3042fa4a6181ba 0x1242fa4a6381c6) (w 0xd0a533ca6314cb 0x11bc23684310892 0x2944441846894d3 0x17d2441c42b0886)) (q (w 0x299653281b302f2 0x16a4535c6390e35 0x29b621583e48b53 0x29be215844308d1) (w 0x9f2538c577050d 0x29ce49281b5029a 0x130a53ac20302d9 0x1540da4a7782f6)))) (q (q (q (w 0xce253dc14d14f3 0x12544f84a7d8d0a 0x29fe03480b093e3 0x154540c3010671) (w 0x1f403780a69507 0x1b603680b0950b 0x4f40a184a50f1d 0x2a260608982950f)) (q (w 0x128a545c8690c21 0x10cc2374a8d8a1a 0x2a4627e85ca951f 0x169c38f867714a9) (w 0x2a5644988129527 0x143454a89770e59 0x10cc4d888130486 0x26c610c85d692ef))) (q (q (w 0xaca54ac4ff0bad 0x9fc54bc27d04ca 0x38c01581b09533 0x2a6e2f4861b0092) (w 0xbaa54ec6550d39 0x14cc2eb4a9f859e 0x2a8e2ba84c29543 0x1722552c2170515)) (q (w 0x1e7445f4aa789fa 0x17842eb85230ada 0x7d44d8823505a2 0x4fc09e81b09553) (w 0x142c2898aa89557 0x118438b84430b92 0x2a9c389886912ee 0xe041d08715108e))))) (q (q (q (q (w 0x169c38e889508de 0x174e0fa85d292ef 0x2aa628983031281 0x1722556c2d10b99) (w 0x4bc4bb4aaf8a26 0x2ac6097846892ef 0x169c38e889512ee 0x2ace01684c292ef)) (q (w 0x2ad610c82171441 0x12fa55bc6df0e35 0xac5594ab98712 0x38c30d871e9567) (w 0x12542514abb8b4a 0xd841b284aa957b 0x198c37b8aa0957f 0x2a8627f85d48def))) (q (q (w 0x128a560c0551555 0x12545594ac386ca 0x11b41c185d49567 0x7d42e54ac58892) (w 0x841794ac78a2a 0x2b2e2e384aa9593 0x25da566c3b90671 0x1241c549778866)) (q (w 0x2b3e05f86148717 0x17c431281531535 0x203455688e10db6 0x8ec11b812f0f1e) (w 0x169c38f8715108e 0x4c00786989537 0x145c2e44ad18012 0x174e0fb85d295a7)))) (q (q (q (w 0x22a44bb84331535 0x2a6e2d481b292ef 0x29ae2d38a6b0369 0xce456ac9710e39) (w 0x4bc4bb4ad78b4e 0x2b260a28ac892ef 0xffa56cc0d5054d 0xb3c38b4adb887e)) (q (w 0x2b6e1858ada95bb 0x176203dc07b0125 0x14042514adf8892 0xf0c0564ae189fa) (w 0xd7c2e44ae38102 0x199c379851695cb 0x2ba637e853295cf 0xbaa146c2d30519))) (q (q (w 0x8ec4704aeb85a2 0x65c26a4aed846e 0x3c35f4aef8a6e 0x2bc63fc80130012) (w 0x245623689150671 0x22fa579c67715d5 0x1b4417f867715d6 0x110c224846f0cb6)) (q (w 0x2ab443e8aea95eb 0x1541d68af495ef 0x1e8411b823b117e 0x110c2248af71042) (w 0xbbc47e81b295eb 0x2bee16785cc95f3 0x19bc338884714e6 0x99457a805505de)))))) (q (q (q (q (q (w 0x25b42344a738fbe 0x204c2198a7315eb 0x5cc57c4a7392ee 0x1cc430d85ea95fb) (w 0x1b6c45f85130b92 0xd0a2f5c2370476 0x24942e48a650a26 0xbbc3378671108e)) (q (w 0x2bdc22484430bd6 0x29962198af50bd7 0x204c41087a114e6 0x245c237497792ee) (w 0x29ce44482ea922f 0x299a57fc3d707c9 0x17641a1873f0c36 0x2c062f88aec94cf))) (q (q (w 0x38a444c88905dd 0x1b940d94b038c36 0x2c1e4bd81b0960b 0x2c2624a817b094e) (w 0x2aa585c9c90945 0xffa085c0b10216 0x2b2586c0bf0616 0x4bc4bb4b0f80d2)) (q (w 0x293e1608a4e92ef 0x19dc5758b0105dd 0x26ca580c5d90e7e 0x2c4e13c8b11859e) (w 0x14dc26d4b158866 0x9941558b14962f 0x2c6617d8334962b 0x53c16985150ba1)))) (q (q (q (w 0xf5c4488a6e8ba3 0xe8c1d685d1117e 0xf92448c4330cb6 0x5d40d9488d911a) (w 0x19c41f28925148a 0x8dc30782ef0d5a 0x196c44883a3075a 0x26740bac43315ee)) (q (w 0x2c543ea877f0fb2 0x1bba448c97700aa 0x258c17546ef8c02 0x1124221866692c7) (w 0x2bf611b8afc962b 0x2c6e22484430d21 0x1a0458ec8690bad 0x19e4299831b12ea))) (q (q (w 0x112458a8b1b0df6 0x2c0421985ea963f 0x17c42e888e08bd7 0x29b2580c3010866) (w 0x2bdc5804a6d87ae 0x18ca580cafd0866 0x3042f548b99172 0x288418d45eb908a)) (q (w 0x25c453183350cfe 0x1b64370861b11b6 0xd0427f8ae10dc6 0x211406083010bd6) (w 0x2aac4bd84a68683 0x2c042f5c13d0286 0xe8c533497b8602 0x17ac2188b1f122a))))) (q (q (q (q (w 0xeb448f49158602 0x298e441865b0746 0xc042f58883122a 0x1aa43438974922b) (w 0x5ec2a0891494cf 0x17ac1a0817902e6 0x2c7436c43418602 0xc041a084ff15c2)) (q (w 0x98445c81b08683 0x2a2431186db02a6 0x3043c7880d0bca 0x2bf44228af90476) (w 0x11b41c388709173 0x247c58d83a31232 0x245644182fd1306 0x203448a843314c5))) (q (q (w 0xd0445c81790f1e 0x176a1a0c89100aa 0x2c1426148918e7e 0x38a45cc49502f6) (w 0x26ae0d989159356 0x298e57c81710545 0x183e541860f0d15 0x1dcc15580d51285)) (q (w 0x164c40f879f0fba 0x3545314afd92ee 0x1f543b582650556 0x2bf412183b70c1e) (w 0xd0402a89770b26 0x3040bc88448c1f 0x25de408881d12f6 0x225419c83e312b1)))) (q (q (q (w 0xedc33886751226 0x1544bb824305de 0x11a21a0c3410c1e 0xed4237460f8866) (w 0x5240a2827692ef 0x2fc185840692f7 0x2924167893c94c7 0x2c06286894095fb)) (q (w 0x4bc1a04b058866 0x2c7e41c84a28683 0x2c8613e8a4301f5 0x1a6a591c24f0159) (w 0x2c9640f8013001e 0x2c9e3368843050d 0x144449ac93505e1 0x21f41784b2985a6))) (q (q (w 0x134c115819c9657 0x13444644b2d89b2 0x126e283849a9193 0x6ca597c17b15f1) (w 0x210c14542a5854a 0xfec47889da9663 0x5ec4f348f18502 0x2cd61ee82f69667)) (q (w 0x235a438c87108d1 0x1fc05648d78c02 0x279259cc24f166f 0x4bc53249e585ba) (w 0x4bc180817494cb 0x1fcc3fb878700aa 0x1fdc3c38a650682 0x2cca0bac3410fe6))))))))) (q (q (q (q (q (q (q (q (w 0x9a413e43418486 0x2cce33f831a94cb 0x9f2566c0511599 0xcb40714b3b859e) (w 0x2ad655a82ee865b 0x2cf617f85130945 0xc6a59fc62502a1 0xcca5a0c3310096)) (q (w 0x2d0419c4b438616 0x1b8435583e49683 0x2d1e0c08284968b 0x17c454481830511) (w 0x12fa5a4c8e10db6 0xbc25a5c38306fe 0x62414f423d847a 0x2d3e0fe8150969b))) (q (q (w 0x17125a8c4610bc1 0x2dc1f04b53858e 0x2d5e44a871c96ab 0x21a437c52510dd) (w 0x114c0918121045a 0x149445d4b59869e 0xb840f482e49177 0xb9628689b885c3)) (q (w 0x22824dcc43f07d9 0x284a450c30115fa 0x29f43de4a138b32 0xc4450f4a7d8776) (w 0x2d6e45a8488943f 0xfba5aec3111231 0x2d7e23486c5107e 0xa8a45ec3b71179)))) (q (q (q (w 0xe541934b618062 0x164c1ee84030802 0x149c18784be96c7 0x1534365846e96cb) (w 0x9ec4c8816c8d97 0x167c5ab846682db 0x146c0b184b096cf 0x134c01884d496d3)) (q (w 0x2db624c84b096d7 0x12ba5b7c4eb0b75 0x29a5b8c4e10932 0x6745b9c07f043e) (w 0x32c068869696eb 0x165452089a296ef 0xc441f94a4184ca 0x2dee01f81a096f3))) (q (q (w 0x1644270849916d5 0x164427085ba96fb 0x1f8406185f496ff 0xe3a5c0c6910686) (w 0x21a4294830d071a 0xe3e24a8a8c871b 0x2a360a886250d21 0x1c9250fc051143d)) (q (w 0x236c4de4b83963a 0x87c0d049bd907e 0x2e1e3408336970b 0x2e2619c89130e71) (w 0x28e2298c2d70a61 0x12542524a3987aa 0x43c08a80fc9717 0x11041ec8b5e821f))))) (q (q (q (q (w 0x174c1784115885a 0x21d42eb45d385a6 0xa1c0c08a52971b 0x5041424a538516) (w 0x2e4606283f0971f 0x168c5c9c8430e25 0x2e5e24c858e972b 0x2df25ccc44710bd)) (q (w 0x22641f24b9b8a46 0x168455b84a2973b 0x2e7e09c8488956f 0x49a5d0c3cb0919) (w 0x2b5419a4085810a 0x6dc26a4ad58b46 0x23ce47983f09747 0x2125d2c5970805))) (q (q (w 0xf04247408588b2 0x10041ca8402974f 0x2c7e58f86b09753 0x226a5d5c7330945) (w 0x16442dc489b8812 0x2c9e59382ea975b 0x1bb6376897112e9 0x2ebe2c884e50b71)) (q (w 0x12225d8c4e11759 0x2ed61d08bb38852 0x2ede1fe80410801 0x14f25dcc43b0915) (w 0x136426981990736 0x10242ee85b89777 0xffc5dd8bbd8b26 0xc8c26c803f0812)))) (q (q (q (w 0xc1c2594bbb8b26 0x2f064208b90977f 0x4d42454bc3866a 0x2f1e02880e2978b) (w 0x2e325e4c17b1211 0x84428f4bcb8a4a 0x2f3e24c84b2979b 0x12224b5c2d312d5)) (q (w 0x15325e8c43b026a 0x147a5e9c2470776 0x10e42134bd5841e 0x2f5e1ed8bb6884f) (w 0x19c25ecc4e90b7d 0x90c2a64bdb9226 0x2246300889097bb 0x176a5efc12f08d9))) (q (q (w 0x1c40584885910a 0x1a407d4be18792 0x2f961ed840097c7 0x12325f3c1910399) (w 0x166c1534be98742 0x2fb6021832697d7 0x5a25f7c1910545 0xaa413c4bf18416)) (q (w 0xaa40ae892e97e7 0x10041918b3497eb 0x229259ac59707fe 0x3f2452c32300fa) (w 0x73a5fbc43b00e2 0xa7a5fcc18d049a 0xf544794bfb8b32 0x135c2cb832491e7)))))) (q (q (q (q (q (w 0x6a419a4bfd89aa 0xd0a0d4ca350622 0x251a5ffc3650826 0x10cc42549478b32) (w 0x30060bd88449097 0x8240b4c02102d1 0x126439a4c03895e 0x301e2198870980b)) (q (w 0xa1a604c4331279 0x20fc42180c510c6 0x207c0048b249817 0x30162718c04964b) (w 0x15e2484c3111211 0x4fc06282890c02 0x30361ea81430282 0x16543cb813b1431))) (q (q (w 0x1774457879c981f 0x5d43c588c1115f 0x286c0ad878f0eee 0x1e1c06b80cf0d26) (w 0x9e41678637027e 0x1aba608c2ab04ca 0x2fc60746af87aa 0x183a607c2ab01c6)) (q (w 0x304e2ec873d112a 0x22ba60ac5250f25 0x1b9426048af827e 0x2fd43bb8243136e) (w 0x4fc45785250f1e 0x99413c82cf0286 0x1b962ee879d0556 0x26dc1ea868f0c69)))) (q (q (q (w 0x1ddc20482430f0e 0x50409f8bf50e0e 0x1e4c2ee879d0286 0x2a1a372c2ab0dca) (w 0x1e3c28688811392 0xb3c2ee879d0dca 0x1b96155826504f2 0x1e3c02a83010bd5)) (q (w 0x17ae27484e10eee 0x1e4c18889d50985 0x23043c383d50bd6 0x50c09f86e50592) (w 0xf9c60841438556 0x16f405f81430816 0x1e3a372c2ab0b2a 0x13843ce8777145e))) (q (q (w 0x1b943c984e509d2 0x50c3c5812f0592 0xaac1328279059e 0x13c42f146e5817e) (w 0x15448a8aaa8f1f 0x4bc3c787770f27 0x4bc3c9478f8f16 0x1e4e05f81430f16)) (q (w 0x73c2688047181d 0xaf417588cb0ce2 0x16541328797053e 0x26a2457c2cf0556) (w 0x64434985870936 0x56c457803f0312 0x4ec3c9877717ea 0x1e3c3c5812f0b2a))))) (q (q (q (q (w 0x18dc13c81430dca 0x50e13282ab017e 0x4ee3cb813b1221 0x50c1558595143a) (w 0x50e155826504f2 0x1c5a2c3cafd0d61 0xc0425346e58852 0x16a62d48ac08f1f)) (q (w 0xa7406580d10d25 0x56c09d818905ba 0xaa4132827904f6 0x65c4f1413b8eb6) (w 0x50c2d487a08d27 0x22ca09dc13b0eee 0xa120a1c141027e 0x16a60a0813f172a))) (q (q (w 0x2e3a3adc167060d 0x1540d886331086 0x4ec3bf813d027e 0x1e4e02b88a4827b) (w 0x1e821b1c3630661 0x252c26045a98b52 0xabc09e87768f2f 0xa1448e85d6827b)) (q (w 0x4ec3bf8141027e 0x22961b983068f43 0x13c427581750eed 0xf9c2de85bf0bc6) (w 0x1dde230813d0b26 0x142c2b685b10ad5 0x172411a879d0742 0x10cc0a1895708de)))) (q (q (q (w 0x1e842918777025e 0x197c44a8659108e 0x50409d877f050a 0x30543ce413f827e) (w 0x23042df85dd0bd6 0x1e8409f878b0812 0x292a09ec13d0b26 0x1ac45c8413f8616)) (q (w 0x30343bf41418d1e 0x4f609e87870276 0x172a0a1c4470ba9 0x4f42d445eb8a2e) (w 0xc1a09dc13b0efe 0xee4237413d8a32 0x1dde0c68b168b53 0xc923bfc0bf080d))) (q (q (w 0x1e2e26a8787872e 0x16fa3cec15f096d 0x102c3d0c595055a 0x22ce2238ab0915f) (w 0x26fa349c5990d25 0x8418349158796 0x3ac2e2858e9297 0x1dea05cc2cb0172)) (q (w 0xde45e6413b8276 0x26a61558a408ef7 0x27924eac59116d5 0x164c44d49e38b32) (w 0x27962c88b969137 0x2fe23c9c0d30f25 0x4e45fb4a2f89ce 0x292e27e8bfe9483))))))) (q (q (q (q (q (q (w 0x2aa23bbc4e70eed 0x2c5b14a87886e 0x1b5e1a786d69553 0xe32555c23f1651) (w 0xc030438d889a 0x15f426d405f80be 0xd74557406189ae 0x136e21b8ae489af)) (q (w 0xf921c6c3a50719 0xf5418089319262 0x15cc24f8a0a955f 0x5f402481b0893f) (w 0x165415685ba9417 0x1b7c0d484a69583 0x1a8c35488db0d0e 0x2b9624a83d512fa))) (q (q (w 0x2b0257ec2ab1185 0x10342454b1789e2 0x2d8e27781c89653 0x13025b5c2b90509) (w 0xc4425f49399272 0x2b425cac495171f 0x2d5c2374ad1901e 0xc5c48f4b978b3e)) (q (w 0xfc25e6c13b07da 0x28ac1784bf78622 0x10dc43383e49457 0x17325fcc847111e) (w 0xa3609d8847051a 0x12325ffc1f302a5 0x1532606c3c50876 0x2fca10bc217043a)))) (q (q (q (w 0xb4c2e64bf384ca 0x8f6096823c981f 0x304601a803907fd 0x1422b80cd1669) (w 0x4dc0904c158022 0x112c22688be982f 0x253c38e4c198276 0x19dc174494f8b46)) (q (w 0xf040044c1b8e62 0x4ec4ef4c1d878e 0x293609d8a4c93bf 0x22f2c13b0bc9) (w 0x4ec52240018276 0x17d609d85f4948b 0x17c24c1c13b1305 0x4ec47045f18276))) (q (q (w 0x191e09d864691c3 0x17ba36dc13b0db5 0x4ec0ee45ef8276 0x1f8609d87e083bb) (w 0x22fa064c13b0191 0x4ec57648bf8276 0x247e09d891e95db 0x2d22544c13b1511)) (q (w 0x4ec5294b498276 0x4ee09d8b8094a7 0x12a25c0c4ef0f41 0x16443eb4c1f8602) (w 0x2062610c7a10b7e 0x612611c5290a5a 0x2382612c5f10c5e 0x214c1514c278be2))))) (q (q (q (q (w 0x64427184d49853 0x14fc2b54c2b8932 0x30be1db854c985b 0x4c004800f0da5) (w 0x15d42604c31900a 0x1c4c30088db0512 0x33c2004c338e3e 0x41261ac3dd0b36)) (q (w 0x722084c1030212 0x41261bc1cf0032 0x6f261cc211041e 0x277425141bd828e) (w 0x2cd419383fe93bb 0x17541c085489877 0x1c1438988690a52 0xc8c26c4c3d8e36))) (q (q (w 0x1a4261fc5970326 0x14ca220c4450882 0x6244a84c418432 0xab42ca829d0542) (w 0x310e17e891e92a3 0x1ce25f7c59917dd 0x175c0d78c45924a 0x27ea623c52502f6)) (q (w 0x64426e49fb82e2 0x12bc4a584b09893 0xd2e28385030696 0x26da4a5c17109b9) (w 0x141c282897313f6 0x31362cc8c2a9897 0x203a627c0390649 0x16643f64c51896e)))) (q (q (q (w 0x14140e18ba28fdb 0x10c2694ba38a0e 0x141c2828c5389aa 0x66c4eb84dc98ab) (w 0x208a62bc5070a0a 0x14946174c598b4a 0x31764ef85d698b7 0x1dc262fc52505c9)) (q (w 0x13dc1a54c6181aa 0x22fa631c80f0972 0x15d45c74c658a22 0x31a60bd81b298cf) (w 0x2dee14f8b7b0541 0x260a572c30115c9 0x312a635c691005e 0x1c2438185e91226))) (q (q (w 0x15454d4c6d8a9e 0x13540b881910f6a 0x2a6e28385050b32 0x1f22637c9b70f69) (w 0x14342a54c7182ea 0xa242bb8b9098e7 0x12c40b484ae98eb 0x31de01f819c82d3)) (q (w 0x159a63ccb3b05d1 0x31ee40285dd0796 0x141c281850513aa 0x31fe1e9858e98fb) (w 0x2a6a640c5070a12 0x96c63e8823046a 0x31540ce81e504b2 0x141428384d503d6)))))) (q (q (q (q (q (w 0x1fe406288f29537 0x2a6c2cc85970fb6 0x96c63e88230616 0x2a6e0f581e504b2) (w 0x1dc421f812b1275 0x176401f803b1152 0x134c0308599033a 0x1c4c43482350a0e)) (q (w 0x31f441185050b46 0x7ac0f2825904b6 0x10401e893a98fb 0x2a6e54d8c7c9907) (w 0x140c17d830118a1 0x111c097888898a3 0x111c5cc83f298fb 0x3216180897487e7))) (q (q (w 0xc2c2d3871d12e2 0x1ed2644c7b5190f 0x160463c4c8b80aa 0x5c40a684dd0f92) (w 0x141464581b3036a 0x17a433b82350a0e 0x139441185a10e3e 0x79412d8a9b0f6a)) (q (w 0x13944118c8903d6 0x79412d84df101e 0x316254dca9b03d6 0x14342a74c5989d2) (w 0xedc2cf871b0e0a 0x139c411880f103e 0x2a6c11a84e909c6 0x22a44114c79900a)))) (q (q (q (w 0x14140978c7913aa 0x31e640282350a0e 0x7ac40788a30961 0x3226283850303da) (w 0x1fb628385050fd9 0x9da645c8870e25 0x264c1424c8d84be 0x5c40dd81b705d2)) (q (w 0x180433b8a9b046a 0x29c45c849938e3e 0x1c7c30080c5191f 0x2ff2648c713107e) (w 0x22a43b8812b1906 0x7ac282899300c2 0xa0411a850706a2 0x1f224c9c5a30f92))) (q (q (w 0xb3c0e38ba304fe 0x316438f867705d2 0x2e8e11a8a9b1326 0x70c2c082770f91) (w 0x19dc17482cf1746 0x264c0e38c590e3e 0xc920e1ca9b046a 0x6ec2df89938812)) (q (w 0x13a426a8c5509a6 0x14140e188230b22 0x31e454d850706a2 0x2e8e46f84008387) (w 0x2ff60e18c610fb5 0x71c5fe893717dd 0x2a6c0e187db0fda 0xc9449b8c5697fb))))) (q (q (q (q (w 0x1fb426e81c717fa 0x70c3ed85990322 0x2a6c28383510a0a 0x2ff650088228387) (w 0x70c21f8a9b09d2 0x31662c88bfc98af 0x14140218c5709aa 0x31860e1843f0a0e)) (q (w 0x70c63cc43f1401 0x324c2df88229927 0x141462b84d50376 0xfdc2cb8a9b0a0e) (w 0xd4463083250386 0x14142cc8c4898c3 0x315c0304c498a0e 0x31642694c578a0a))) (q (q (w 0x141c2828c57037e 0x31840e1843f1536 0x2a6e42a88168387 0x1d5262bc8690386) (w 0x315c40f8257025a 0x1c7c33b823505de 0x95c42a881e98af 0x21a40e188170eaa)) (q (w 0x168c62b871298b3 0x31861f5828a98af 0x324e0fc81ff0949 0xa8a08cc11901fd) (w 0x24862ca82651242 0x208c1568c958f92 0x17744c34c9798ae 0x2154180881f0662)))) (q (q (q (w 0x1a1c39e87c91912 0x1f6c5c886b51292 0x1fe41ea8311192e 0x208c28185050812) (w 0x261e0e1881718ae 0x1d5412b8c5b103d 0x244c3828301159a 0x4bc17786710ce6)) (q (w 0x325e0e18817046a 0x325c64cc34b101d 0x30624c3c987100a 0x25ac1f782d10302) (w 0x211c35982e90516 0x1ce45fc86770c02 0x207c42a873f0e6e 0x31f406288050bba))) (q (q (w 0x16fc2c987f907aa 0x205c11a84fb0b82 0x317c40f43ef8386 0x326e15787c8992f) (w 0x177464b43ef87de 0x1e841f787da992f 0xfbe62b8823130e 0x17744028c7d02e9)) (q (w 0x96c11a82b10b72 0x1ed414081eb03ca 0x201448487f8930f 0x17042df85dd0b26) (w 0x266a484c1c3102e 0xe841e58805088e 0x164c2d587f90ace 0x140c2828909130e)))))))) (q (q (q (q (q (q (q (w 0x7ac0f2825b04b2 0x1ed40e1881702f6 0xaac3e445ab8696 0x16fc2d589098fb6) (w 0xfbc2d587db0b2a 0x4bc02a8af88b57 0x266e2238b5c930f 0x102a5aec34b18e1)) (q (w 0x11845ae8c7d87ce 0x31ec1f785ab0f6a 0x96c12c85030a0a 0x16ae0f581e507de) (w 0x314419a84bd1719 0x1540d981b5029a 0x25c438f85e9046a 0x70c40b85a10e3a))) (q (q (w 0xfbc3da85ab1046 0x5ec551828487df 0x1c4c46d871f0c02 0x2a8e16988be8b57) (w 0x4bc44b4c5185a2 0x31ee31286da912f 0x22e264ec42f0b91 0x205c11a8c9f80aa)) (q (w 0x203c3da89090386 0x79412d831109d6 0x70c40b83ef03d6 0x328e1f38c949943) (w 0x32846518c9f0fb5 0x13ac40787b5046a 0x7ac0f2825b0622 0x327e0e1881707de)))) (q (q (q (w 0x96c2758c710f69 0x327c1f781eb03ca 0x1dc405f88d89943 0xc2c31988430516) (w 0x1f6c0bd88b90366 0x1543e485bd0556 0x164c65088050812 0x13ac4078c9f0ff2)) (q (w 0x7943da825b0ac2 0x70c40b823503d6 0x8d462f45bd87de 0x13c440f84ef101e) (w 0x70c40b83ef0b7a 0x35446f84068b7b 0x16f462b882291b3 0x1f240a68c8c91bf))) (q (q (w 0xba414281af059e 0x1c7c33b86010bd2 0x16f441182350b4e 0x205c46f87b502f6) (w 0x71c15948df8386 0x16f41f7828111be 0x163413e87c891bf 0x163c53c814d059e)) (q (w 0x141c28487c904ca 0x17a446f87db0b36 0x19dc11a82e90f6a 0x3541714c8d8e3e) (w 0x71c49b82a3053e 0xfbc0f681eb191a 0x168446f87db0b36 0x1ed2646c5bd1046))))) (q (q (q (q (w 0xb3c62c892714f6 0x17a417782e9025a 0x169c38f87130cee 0x29ee2de8823046a) (w 0x2e342258bf913bd 0xba450082d305a2 0x70c40b82351902 0x169c38a871f0cee)) (q (w 0x16f44118c8d0ff2 0x1584206848e9903 0x4dc1f7825b0ac6 0x79412c8c8d0ee2) (w 0x209a2b1c5bd03d6 0x205c2b18c9f887e 0x169c389883f0386 0x16f44118c8d0ff2))) (q (q (w 0x158e64687f907aa 0x10a404c82cf0209 0x4bc45981270e22 0x158c099880508be) (w 0x22546408293052e 0x9642d387710e3a 0x7ac0f28a7b038e 0xfbc11a835506a2)) (q (w 0x32343fc85bd1046 0x316438940998f92 0x974045825b0b4e 0x16f441181e503d6) (w 0x26446f87da8117 0x322c3008c608133 0x71e0bd871f0b56 0x169c0e389370fb5)))) (q (q (q (w 0x208c0e188170f6a 0x26464687f90b7a 0x8d409687108133 0x208c04c82570eaa) (w 0x30642ec41c78b7a 0x71c64982d1167a 0x203c24a8b950a5e 0x70c40b84fb09da)) (q (w 0x20e404c8c8d0ff2 0x1c4c43488db0e2a 0x16f441183ef0b4e 0x191c37e408b8116) (w 0x22c0b88c6e8133 0x169c38f85e9046a 0x18dc0d141c798ae 0x208c0db81c303d6))) (q (q (w 0x2c4212ec08b038e 0x28fa149c12f0866 0x23043fc83ef818a 0x208c0b881c3102e) (w 0x63c3ed81bb038e 0x8d464b808b04ba 0x6fc64481c71046 0x6fe0e188170116)) (q (w 0x63c3ed81711331 0x9dc12f812f04ba 0x6dc0df88050526 0x6de3e4808b0376) (w 0x8d446089871009 0xf8415587b502e2 0x141c28482650b1e 0x208c3e4819f0b2a)))))) (q (q (q (q (q (w 0x6dc0d0800b038e 0xd540e1808b03d6 0x17745ae8804837f 0xf841f381bf0ac2) (w 0x14243e482650b1e 0x96c3da850706aa 0x16540d0800b03ca 0x22c0f581b7033e)) (q (w 0x22e0e388230386 0x67e28385030961 0x6720dbc2c90f91 0x14142c884d518aa) (w 0x67a0dfc50703d6 0x279c623880f029a 0x6fc121881702f6 0x15a440f8c9b0f6a))) (q (q (w 0x1f6c28185050116 0x1acc5bc41b7836e 0x111c06281430e72 0x70e2c987f90a4a) (w 0xc044de86d90945 0xc44292850d092a 0x25e41a58817101e 0x14140458569103e)) (q (w 0x170420487f90a06 0x70c2dd41c7836e 0x207c28389d5102e 0x140c282808b0ad2) (w 0x3140e341c3836e 0x70c40284090ff2 0x16ea0e1c1b70b82 0x6dc0e187db0b2a)))) (q (q (q (w 0x218c3a585da836f 0x70e22380c51732 0x7220e3c2430f69 0x32240e341e5829a) (w 0x31720e3c88105d2 0x2a1c43485d31106 0x1b1c3628677108e 0x15ac1d0846f0da2)) (q (w 0x10cc2f1881715ee 0x141423089d5025e 0x6dc04585070a06 0x31544c984d284bb) (w 0xa4e28383510a0a 0x12545ca88dd0945 0xc0414988170a4a 0x102440f87f90a1a))) (q (q (w 0x6dc12e88050bba 0x2172149cc990b7e 0x2e641f98863097a 0x70e06281c3088e) (w 0x90c3da81e50949 0x22c24a850d18be 0x79642a87371072 0x1f243da815d033d)) (q (w 0x5c40f2817b101e 0x215439f86010516 0x70c40285dd103e 0x205c3ed87f9018a) (w 0xa4c2c885950b26 0x97464c41e5836e 0x205c1218c5e84bb 0xaac15781bf0f6a))))) (q (q (q (q (w 0x20142ee881f03ca 0xa4e3e481b704ba 0x1ed440b8243188d 0xaac15787db037e) (w 0x20142ee881f03ca 0x67c0a681b704ba 0x67e3e48293101e 0x6de28683b710dd)) (q (w 0x1ba45c581a70981 0xb3c4e541a79072 0x79618889f0837f 0x9760bd80c51471) (w 0x163c0d0800b07c1 0x7ac28482651242 0x1384277850706aa 0x15cc5c74293833e))) (q (q (w 0x1ce435986e9104e 0x21521a5c4470286 0x2eaa1aac6eb0e76 0x125428688550602) (w 0x205c407881f07e7 0x1ed427484ef09e2 0x244c4b9445f833e 0x111c5ef845f0d92)) (q (w 0x140c282856d0742 0x205c3fc83110116 0x12960cf881f09ca 0x17a40d981711929) (w 0x1f6c18083310d16 0x1d5402982411172 0xc4425288050796 0x139440b845f0ff2)))) (q (q (q (w 0xe840cf84eb101e 0x140c40f85050ada 0xf9c63844a58116 0x207c27584a508be) (w 0x230440244c1833e 0x1f22252c4a50982 0x247a260c2cf128a 0x21340618929085a)) (q (w 0x13ec02a812f107a 0x2f2429687db0982 0x117c18884470696 0x177440284e5102e) (w 0x207c275880f094a 0x31c422f4509833e 0x13ac25285dd100a 0x1296284819f103e))) (q (q (w 0x31b2284c25f0509 0x69424e84f30a1a 0x111c44b45618a82 0xbba2b1c3b70486) (w 0x5d22dec6390ce6 0x12742b1c7c90ac6 0xce43428c2e907b 0x12d440b82fb0a4a)) (q (w 0x53441e880f09c2 0x15409785bd036a 0x90c0cf85070a06 0x16f625283b708be) (w 0x20f6470838b0be1 0xb94338852b09a2 0xb4c4a287db05de 0x1f2451582cf05a2))))))) (q (q (q (q (q (q (w 0x117c252824309f6 0x90c455486f901e 0x205c252845f112f 0x21be0cf886f09c2) (w 0x9743ed82930f91 0x1d2a149c4090ff2 0x3142ec885f10c6 0x217e60d88808e97)) (q (w 0x117c25282430982 0x115c5ad44c1901e 0x1d2c39b87f9108e 0xe8426087db0bb2) (w 0x117c121819f0ac2 0x1294407850d0256 0x16f4402886f0ee2 0x1b7424f84a29167))) (q (q (w 0x17243958301106a 0x15841d084890852 0x67c459843f0a1a 0x4ac22f84a50486) (w 0x203c2de880510de 0x127c2c884f2893f 0x150422f81a5033e 0x26044be449f894a)) (q (w 0x10a445cc5c91167 0xe843a5843f091a 0x14342b084c10fb6 0x16b420487f907aa) (w 0x67c407849f0b62 0x4ac22f84a50486 0x127e2de880510de 0x1fe422b80d51745)))) (q (q (q (w 0x12d417d83350622 0x5c40bd814d0fb6 0x17a448989b7036a 0x141c281873f0e72) (w 0x1294121885500aa 0x16f4402877108be 0x67c24f84e1102e 0x1f6c12e87f88983)) (q (w 0x117c25285950b26 0x9760cf84e1102e 0x13022d6c90d118d 0x138440b825d0526) (w 0x117c252819f093e 0x27c212ec5bd100a 0x1ba45c7429386aa 0x16b439c857308bf))) (q (q (w 0x127e1888525118e 0xe84097899b18e1 0x9742d985050ada 0x13ac02a808b0a06) (w 0x13c43da84e5102e 0x6d2252c19f103e 0x2422260c2f111fa 0x1d54120812d165e)) (q (w 0x15425288050796 0x13942b687b5102e 0x140c282881f09e2 0x67c12e85b30116) (w 0x16b664d825c894b 0x1dc424781370ea9 0x158421f83a10776 0x16bc2db85b30e96))))) (q (q (q (q (w 0x1f6c2b188050486 0x138440787c90556 0x12942d687b5033e 0x5e44c1456184ba) (w 0x26ba2d8caf90b5f 0x115c1d0848b0852 0x16c40958771137e 0x217c16882d30db6)) (q (w 0x158c40285610ff2 0xaac3ed82e50a56 0x203c28680550f92 0x16dc2d984fb09c2) (w 0x1ed4121819f04ba 0x26da0cfc4a50b5a 0x90c0bd8855188a 0x215445382e88ac3))) (q (q (w 0x205c2b089088ac7 0x12942d687b5033e 0xffc3fc419f84ba 0x129654486da84bb) (w 0x128a2d6c4331141 0xa122d8c4a7169e 0x14b42ea45bd84c2 0x67c5a8486f8892)) (q (w 0xc2c188825c9143 0x21c49d425d866e 0x3143fc8771187e 0x97440b87ed0fb6) (w 0x14409680e3017e 0x121423f83cb0eaa 0x14142b583a108e6 0x141c281835103d6)))) (q (q (q (w 0x2b1c61340878116 0x13ec5c688a90a5e 0x19dc5758715108e 0x67c41185a30e3e) (w 0x25c4540825d8096 0x67c41185a30e3a 0xc04070833886a3 0x1216225891e88e7)) (q (w 0x1c744b8847306a1 0x1fb60cf88230b46 0x17c428a862702a1 0x2acc18084a3094e) (w 0x20e438f861b01c6 0x168c38988db0e2a 0x203c24a819f1046 0x2bfa12ec80f04ba))) (q (q (w 0x237e18088dd885e 0xc441ec844b07d9 0x1a7c46f866291fb 0x2d2c12e812d077a) (w 0x203c24a8b3d0fda 0x21c27384ed102e 0x1c7c30d84fb034a 0x236c38a8839111e)) (q (w 0x168c38e89710e26 0x67c411881f100a 0x90409688a8810f 0x67c41183cb0eaa) (w 0x1fb62f786f084bb 0xd940fb85171362 0x13ec38b85cb05e2 0x1c4c4348715108e)))))) (q (q (q (q (q (w 0x168c38f867715d6 0x6c2484c19f1046 0x1f2454c814d149a 0x2bac48482cf05a6) (w 0x1c7c2f4867709f6 0x1540cf88230b46 0x6c2484c49d0f6a 0x12d45c6814d097a)) (q (w 0x140c4b9833905f6 0x25c438f85e90a0e 0x67c41185a30e3a 0x2374331490d80aa) (w 0xcac18783bd0d3e 0x10bc573492189f6 0x2e3438b85cb0a5a 0x5340da823b05ce))) (q (q (w 0x248419a82fb096a 0x141c28184fb09b6 0x211c447871f0bd2 0x168c38e89710e2a) (w 0x243424e819f1046 0x12e427a8909025a 0x9742b58055033e 0x207c04588050f6a)) (q (w 0x26da27ac5030a0a 0x137433d817115da 0x14141f385970636 0xc2c40b850709f6) (w 0x53c11d81b48cf7 0x17641f587f89213 0x3214016837f0cf6 0x19dc57580e31506)))) (q (q (q (w 0x25c438988690c36 0x205c26f880f0e3a 0x207c045825d0ad6 0x17a402a85030a0a) (w 0x67c41185a30e3e 0x1c744b88a828cf7 0x67c411890d8b46 0x15ac40b84df101e)) (q (w 0x97428185050116 0xef2490c805103e 0x26061bf8937953a 0x13ec18088df12ea) (w 0x19ec096892109ae 0x13d440b84df101e 0x21c3da825d0ad6 0x1c74447884712e2))) (q (q (w 0x228440285a30e2a 0x207c04585030a0a 0x1d52043c19f1046 0x4bc09688050796) (w 0x141412e856c89eb 0x1a4212ec08b0a06 0x11b42168435070a 0x260c12e880508de)) (q (w 0x25cc02a80e3005a 0x1c7430d8971112a 0x208c27d85a70e3e 0x15b427a83a1033e) (w 0x97604585030a0a 0x205c27a83a106a1 0x1ed4276880f09ce 0x22c2b4856d04ba))))) (q (q (q (w 0x21c40f85030a0a 0x22e57682ee810f 0x247a12ec04b1305 0x104c50043518096) (w 0xb4429584d7117e 0x152c2a78c3d0b92 0x1c1427d850d1102 0x67c411896b0e36)) (q (w 0x2ff227ac715108e 0x165c6254505833e 0xba41688c190ff2 0x153c2a6850f0a56) (w 0x1c7c2f4867709f6 0x1c6c382871d12e2 0x1c54423896b0486 0x67c41180870b4e))) (w 0xcf7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3284998),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,657604719426961424),(24,1121523314164293729),(47,11275468937),(48,1071984270166769830),(54,62871706577752443080212613),(61,45199228300413280565343183557747605510),(66,68009715161149554038136982),(67,1925232),(69,14906410421716085186592),(76,1652879341253935148),(92,74357276780477000348590235),(100,47282624061446),(119,1126021967399051411),(132,1004423675800445068),(133,62870636590030026458628232),(135,1004423673854222476),(138,436899197472735254),(140,8228238753808459759775),(157,103367068710182269697507404),(158,1085497817693724804),(159,9076766473643772076103),(160,3615953696699328159794),(161,210014103674967),(168,160531650773029),(169,160535408902181),(180,71335183677961894102401192),(181,70730462401132714161070230),(182,8412544059460740776068),(183,1026919682631049348),(186,1026920227353051177),(194,10847144907794660253702),(195,10847144912193109417990),(206,819750800968704134),(207,2040043),(208,1035923583082487942),(209,1035927981531652230),(211,8539926918379562255679575762018345),(212,886464203846024866999950450725),(219,508963389520486492),(222,8634116660276118233255),(223,103911432953892),(225,56631359103031),(226,846776247694729353),(227,114859759838070413638639676),(236,1477242806694625321),(238,1769972931565568044),(241,12819210398),(242,1612350795918647383),(256,130870204740245898366582796),(259,9445818464106941382829),(262,72544293978515964895240328),(267,1657386790648406055),(286,175925887344657),(302,3252233),(305,222105241567283),(312,8707709976289488437393),(326,15385061989615694888966),(329,62129320009798),(332,25503309916),(333,105014636109975),(334,855785096552431766),(338,1589797059492626440),(349,1950091627960090650),(351,103915929829531),(356,1153058409375260853),(357,1108009767241474203),(364,1441184868859117585),(368,12819284126),(370,62129789771824),(374,210560503644192),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(387,13691822212),(388,15302434948),(402,117661570228358),(403,126457663250566),(404,126458200121478),(406,1261052430649655318),(416,508963389520142377),(417,1837526928123871308),(419,923326993851793540),(421,60480052535383),(422,932334193106534532),(424,477431043759636489),(425,986377388634980484),(426,24093007975),(427,119860593524899),(433,1477240606530576454),(435,126941195970631135958433804),(453,1261038134985228295),(454,227056735150159),(455,1603343596663906372),(460,8560320698774472663204),(468,15053052129185513554001),(473,13208364209366676987945),(496,119861130453138),(503,56630687752230),(505,7584145509),(511,999917878962077846),(514,3121521),(531,9224385468831423414426),(544,14610298741271156154444),(559,1896075923175522391),(569,180326685605921),(578,3911137633425016061958),(587,213861857525859),(589,15436906723),(591,62129319952471),(594,3910970982644469563415),(608,2213825484169664528392),(610,33249260460539738727956502),(616,3449113),(619,208913987936333),(621,25502031949),(634,1697986259719069744),(642,1925214),(644,170436315242534),(651,13429734148748914294828),(655,131957301805228),(656,130307430383788),(664,1031425482020004013),(665,13503521126143398363182),(669,131957436235950),(670,131957436039342),(671,131407076245678),(688,62129319632937),(689,62129319673904),(700,237501088940082),(707,12655295196408769642564),(724,1585320401322639377),(725,1697913689065578537),(726,828761845359485025),(727,218256749436967),(728,13135396887104307363880),(734,170428262178854),(738,16846110906),(744,454914144463069225),(745,1711543786435616800),(754,3186694),(755,162730472685604),(756,3547433),(757,114861382597533571098312748),(758,176473763921928),(759,1751958533056086060),(760,3317766),(761,436899197473046560),(762,3350534),(763,945855437886111891),(764,27985281116),(765,833265998501306502),(766,3022969),(767,391858252256043046),(768,3547447),(769,188568391827464),(770,106389641590200916993515552),(774,3547409),(775,193520556818464),(778,153934379614230),(780,3514649),(781,3547417),(782,3186971),(784,3350811),(786,3252517),(788,3350821),(790,3252519),(792,3350823),(795,136901480063140),(796,3481897),(798,238047958810662),(799,219906218311731),(800,1860019635412680730),(801,229255758520412),(802,7674638263316085088398),(803,1842030525603495980),(804,1878034033922162714),(808,3350833),(809,1891544832804274202),(810,1751958535203831884),(811,2548009),(813,3579082725450399875080),(816,1044961022799282245),(817,1769972933713313868),(818,1806001730732277836),(819,1824016129241759820),(820,224307217989731),(821,129202415255684),(827,3547457),(828,3252551),(829,1058472912401072169),(830,3318111),(834,3023177),(835,3481929),(836,66525822763016),(838,222108194734179),(839,229254751731762),(840,1783483732595425356),(841,8781695141208258961583),(842,80273342496875),(843,756685010740740136),(844,1026900988382969956),(845,1080944183911415920),(850,29319919505397767626555414),(851,1477242806694625348),(853,3514709),(855,463926292795129878),(857,3449175),(859,31133049957879182753316886),(861,1580821749363753036),(863,963850593599782998),(864,819735405523927094),(869,34156213124709237045723168),(870,1932097572630167569),(871,1035908187637710950),(873,1008886589873487968),(874,98965845491844),(875,557135889458790364289495687303),(877,1783483730447679532),(878,3449189),(879,3481957),(882,14832050236),(884,3449191),(885,3481959),(886,197367035363369),(887,2941239),(891,945820043848148899911497777198),(892,636376444459064147031975338120),(895,1855545176266244144),(898,3481969),(899,1121523316177961144),(901,227055728476210),(902,1031448572636463213),(903,114856402490096809503588412),(904,66524480405536),(907,8120926268),(908,9076870068535266418886),(912,8412544059460740776073),(913,1117012568181407864),(915,180871810433032),(916,8560329705973257527462),(921,3137893),(922,8560329705973257527465),(929,238047958810646),(933,6308945975),(941,1031436478075805861),(946,86871217586308),(955,9076883578782177681577),(957,16108069005),(959,9076798001593970114583),(961,77380144857964065217847501),(962,1080968925809049744),(963,131406002446470),(965,609136625549358436973200851078),(967,195719848542244),(969,8523364128893101547655),(971,495452590437023782),(973,25300533280),(974,8707908163811694420101),(976,1121523865061089449),(980,8120664096),(990,202317723639825),(999,126455917502535),(1008,1788117074863382550),(1009,131956831846511),(1010,66528037044241),(1011,828761849185247365),(1012,522466313918402277334697787524),(1013,6308945942),(1014,1643872141999194156),(1015,1116972980930379896),(1043,1540287703718486098),(1044,2892057),(1045,101167217877125),(1046,9076653869361651949718),(1047,846777897163497605),(1048,188022797295638),(1049,95118830076058),(1050,62129185718308),(1051,4361173682034490242070852326752391),(1052,3416421),(1053,3023205),(1054,693278460674102777438173208608),(1055,3383639),(1056,2810185),(1057,3383607),(1058,247718872373968904),(1059,3416445),(1060,508962289740382240),(1061,59380138229792),(1062,454916894987231264),(1063,112713163833498),(1064,72845455256526777146785932),(1065,1071984270166614182),(1066,25636511847),(1067,8117549265122504097932),(1068,945853788954214547),(1069,3440734),(1070,51680737902630),(1071,62129185456176),(1072,123710025072820),(1073,1540282755446104086),(1074,105015374364819),(1075,208913383923781),(1076,3383679),(1077,3137917),(1078,846764701547389068),(1079,210013633912911),(1080,495449291633688608),(1081,1612349146651205702),(1082,3137657),(1083,3129583),(1084,2891897),(1085,2810197),(1086,3121473),(1087,235303072473180),(1088,208914793406524),(1089,6510305312),(1090,495449291633590304),(1091,3383390),(1092,6308626464),(1093,2941271),(1094,13135613059886018494500),(1095,3416405),(1096,20871757918),(1097,208914793406556),(1098,3514721),(1099,62129319518240),(1100,3449173),(1101,9187491976835109216406),(1102,23019241566),(1103,1873550777474744352),(1105,6863004042621361627236),(1106,15906414724),(1107,3137857),(1108,8120565792),(1109,62129319575584),(1110,7382368288),(1111,9187523506980571766953),(1112,3579082725450534387744),(1113,209463743840338),(1114,25503178860),(1115,135802304004277),(1116,59380406648914),(1117,508966138433749040),(1118,544997683829129248),(1119,32039854985043497118449708),(1120,1153058408905760952),(1121,1153058408301527223),(1122,103366442524819),(1123,210014305050718),(1124,18857984032),(1125,1053947328648847525),(1126,1535786853340037188),(1127,8781695141206178586793),(1128,7010591510958125162646),(1129,9445854497302006636713),(1130,3449209),(1131,238056280350742),(1132,609133602644387472758243901599),(1133,3383655),(1134,22817759300),(1135,22817841243),(1136,1819512527466643500),(1137,508967237341282352),(1138,3022958),(1139,70126220762169645747732615),(1140,8191340745017036816526),(1141,131407076188334),(1142,25637544030),(1143,7932928714643804045462),(1144,569517405619501529370367164550),(1145,66526292525078),(1146,27917778976),(1147,16846151855),(1148,414364154758316070),(1149,3129567),(1150,188023401308247),(1151,6493974569610130817105),(1152,9076816018191502762162),(1153,1540284404713799750),(1154,1652879343401680972),(1155,277332120402588647808677019694),(1156,1333121018059104264),(1157,3137879),(1158,66527232131113),(1159,6308945990),(1160,1053946228801650850),(1161,3449161),(1162,633898146196754211053176610961),(1163,3579082725450534092808),(1164,3579091732649788833800),(1165,3449143),(1166,3137847),(1167,477431043759636486),(1169,72544183298065269352136900),(1170,3449129),(1171,846777897297813668),(1172,436900847075950624),(1173,436899746759016480),(1174,25502916716),(1175,101167352160420),(1176,414376251064090632),(1177,70124486732194071404748933),(1178,486439341317816352),(1179,277330608876325199904686833680),(1180,13209264933140576002086),(1181,67102098387169056237207694),(1182,27985150012),(1183,180326685605958),(1184,1878060425020145732),(1185,609137228278080628430688477334),(1186,136901815623861),(1187,9224412492627606724791),(1188,3514711),(1189,9076870067985174806567),(1190,2924873),(1191,66525822763076),(1192,616564868735153834017265303702),(1193,1585329197751713824),(1194,1080989267109191734),(1195,1585329197751697440),(1196,193521630584924),(1197,25636380759),(1198,170430141227046),(1199,633898146676450631113330262220),(1200,131957435981998),(1201,7248248864),(1202,1333127614860410888),(1203,4169401048307872350216),(1204,14564376673),(1205,25502294061),(1206,2891870),(1207,3121433),(1208,3514697),(1209,180325276237865),(1210,180324605132841),(1211,12986944727638081798161),(1212,1153058409375654072),(1213,103366442524835),(1214,186923755470930),(1215,92370050818182),(1216,277330608876325199904552574992),(1217,3252230),(1218,9076816018191838306482),(1220,8892402627796626964589),(1221,8191210155471317229718),(1222,633898146676450631113330000044),(1223,180326685523976),(1224,101167217918125),(1225,9187491977934352736390),(1226,1044961022799618212),(1227,15302295621),(1230,125356539945014),(1231,990895282853126277),(1232,11275468809),(1233,1121500773102297238),(1234,2793753),(1235,486444291267903548),(1236,1121500773102297223),(1237,1771072099553707737096),(1238,6510272582),(1239,508966137695436848),(1240,25635987503),(1241,6174507040),(1242,1040454673789214919),(1243,162730942472230),(1244,1540353673946349638),(1245,74357129233561402807320662),(1246,15237506057473788264470),(1247,77379554463065167451390111),(1248,9187586566722412093624),(1249,1121528813870391480),(1250,1121523316177813670),(1251,117658348609669),(1252,3121509),(1253,62129185456164),(1254,74357239914028594649227462),(1255,9076811514592278274246),(1256,2810153),(1257,1062975421308764229),(1258,9187550532977523703905),(1259,9076694401758298259591),(1260,103366442524709),(1261,569516195697485668369336287366),(1262,3984951637364395507720),(1263,4095641104608263618604),(1264,188570942341128),(1265,8523224525002509770911),(1266,9224493560170953719986),(1268,7047444454062500708488),(1269,3440750),(1270,2941038),(1271,1612380483202375778),(1273,1657386792527913008),(1274,77380144799408473029337248),(1275,9445746394416664912032),(1276,9445746396066469306528),(1277,9076870067985173766183),(1278,9076626847213795205143),(1279,9224227824150620029087),(1280,991326),(1281,846777897163235461),(1282,990895284665188511),(1283,126458199326803),(1284,1080981565830127687),(1285,1333122117302255623),(1286,124806919266468),(1287,8892371100950437871782),(1288,1477224662806372369),(1289,8523224525002509566087),(1290,3800421137435416903702),(1291,67102393539577835217404049),(1292,74357571811289139212730518),(1293,1031425481885761669),(1294,9076626847213997645974),(1295,508963388580560913),(1296,1612349146651205670),(1297,8523251547150365376687),(1298,8523251547150365401238),(1299,131951059410985),(1300,9076816013242291151026),(1302,67102172214685994126139542),(1303,8892371076208741654664),(1304,72846082459336082153635976),(1305,990895283188793477),(1306,1612345298226176038),(1307,71939277558301698171330705),(1309,68916889132204192324452512),(1310,3800421130838347137046),(1312,123708816703633),(1313,125355601207437),(1314,477427195468939270),(1315,881516073602662532766835114052),(1316,126037453499358650271760452),(1317,1837528577726980174),(1318,3911173646276834435111),(1319,138001260150965),(1320,25636380763),(1321,93695662193778388606566406),(1322,21475631152),(1323,1441214007192395808),(1324,202317723689008),(1325,170427993702433),(1326,968371787091099795),(1327,118209647992979),(1328,11437828101946676273185),(1329,9076798001593969074199),(1330,103366241058963),(1331,187471430713385),(1332,123323420585954960200040480),(1333,544961945942654984),(1334,186923487027268),(1335,193520556793888),(1336,170429872791574),(1337,6308724768),(1338,1026918033095172228),(1339,13208332681418425950249),(1340,162730942472228),(1342,508962287793610760),(1343,7674638256168252801157),(1345,180326685605929),(1346,53199119357156548477517959),(1347,27985223757),(1348,26642669591),(1349,3137817),(1350,32039854985043496178876453),(1351,193520556703776),(1352,25502244924),(1353,8120967216),(1354,3129451),(1355,9150431839006856904868),(1356,1116996073828974756),(1357,210022493372529),(1359,21476384800),(1360,25636462686),(1361,32039854985043497319874606),(1362,1396146124343336982),(1363,25502244956),(1364,9187514495383337353363),(1365,62128581353504),(1366,25502122043),(1367,454914145738424328),(1368,193520556818524),(1369,1612345298225651719),(1370,13209309965288424726560),(1371,544994935318528068),(1372,13208332681420103868486),(1373,66522601144328),(1374,1603340847884836932),(1375,1603336998922854436),(1376,1153058409375260841),(1377,13134536697925876686916),(1378,1720568578212225056),(1379,208913987674157),(1380,108312969494662),(1381,13134536695175419764772),(1382,180326417072145),(1383,153941761663008),(1384,1026940575633997924),(1385,114861382597533572172185644),(1386,66525151657992),(1387,66525822746632),(1388,74356870862035935812698271),(1389,972895727079120967),(1390,12684566620),(1391,25636380751),(1392,195720251220036),(1393,72845418376549429549342860),(1394,463926293131092009),(1395,277331515939669833294834925612),(1396,15053047628335000698926),(1397,21475319840),(1398,1819512527466668073),(1399,74357830281905344559374511),(1400,981902380337037398),(1401,29058621472),(1402,53332622934048),(1403,6174498848),(1404,216195324652552200),(1405,25502916700),(1406,1153058408301519029),(1407,186923151482948),(1408,1878063173799215172),(1409,238046415077384),(1410,1878063173799256132),(1411,1607807609510068232),(1412,31133566403654604560826376),(1413,1715930838434857028),(1414,999917878961037335),(1415,7674638256168252850309),(1417,828761849184616480),(1418,1824016129711661132),(1419,1153058409979240617),(1420,180333127974920),(1421,1783483733065326668),(1422,3383406),(1423,1544794052594778180),(1424,68915708509054978114191514),(1425,72845455265533976401526924),(1426,1080983771162443888),(1427,270246217567698966),(1428,77380403053828803833544864),(1429,209460992016416),(1430,609136625549358428175966994566),(1432,227052842434582),(1433,15053002578593220976646),(1434,69823657410009289765077124),(1435,62870636662092569238446220),(1436,72845455265533977341075596),(1437,99517749035069),(1438,195719848542285),(1439,218256011231269),(1440,99143944944950097314693188),(1441,1477290084553752584),(1442,196269000245316),(1443,1396172513025081391),(1444,767554864691446076313067438124),(1445,1612345298024800335),(1446,74355948497810652570968233),(1449,16846110911),(1450,119861130453143),(1451,3088737),(1452,557139212270719285252192338054),(1455,29319919527919614859411478),(1456,5050929127631403058307235876880481),(1457,75264081708555524902273188),(1458,1612350795918622799),(1459,544988887534764112),(1460,8892375604550803300525),(1461,1396149423549374502),(1462,1062977070912282788),(1463,9445854497302611009720),(1464,1121526065091354820),(1465,52896666541324006669254792),(1466,3691814546196360548097185681571974),(1467,6752265023136403062824),(1469,609136019573626447386241253544),(1470,1121527164602982497),(1471,1153058409308528824),(1472,1121522215793647785),(1473,3121262),(1474,1035925232349929606),(1475,226504764604424),(1476,210561845985288),(1478,991342),(1480,1540278906820018231),(1481,3088695),(1482,1612349146651205719),(1483,544988887400448032),(1484,23019135063),(1485,1121523316177100897),(1486,231453372334148),(1487,8302034753247350751377),(1488,77380144799411771899379857),(1490,8523368657784919343254),(1491,77379554490087314904318097),(1492,9076770979996205965462),(1494,1153058409375654104),(1495,1153058409979633880),(1496,1153058409308528856),(1497,8302034751047790231645),(1498,8302034751044568457297),(1499,9076798002144061571207),(1500,9445746397715736666272),(1501,75264192600716641195188359),(1502,1121528813937500375),(1503,8560320698774405283972),(1504,1481732111664201783),(1505,3210102802482377187336),(1506,9445746397716005191839),(1507,153933775552529),(1509,8121098343),(1510,6936846558870508033942597921243142),(1511,1044962122512498852),(1512,8302034751047790600351),(1513,202317723713553),(1514,131957301805245),(1515,9076798003793396162695),(1516,9187586561223779877033),(1517,2695489),(1518,1657386792661942313),(1520,8892253978219376681096),(1521,846764701211828357),(1522,9076798003793396162710),(1523,70126220762173494038659208),(1524,9445746397716004733009),(1525,7932955736241568268438),(1526,126457663250599),(1527,8523224525002509721750),(1528,810740302977540228),(1529,103366375415977),(1530,125906363785385),(1531,1540287703248683030),(1532,27985068109),(1533,8523251547150365376678),(1535,160535408943141),(1536,3800276999705809043464),(1537,584377824689863841435209760933),(1538,1040457421293019305),(1539,60479649857568),(1540,27985190972),(1541,227055460081719),(1542,9445818456959444689056),(1543,25502122029),(1544,999917878961578119),(1545,6510329888),(1546,8523409190731656716435),(1547,68010268423848631332905102),(1548,32040039493016630860300332),(1549,25568968752),(1550,8634089656273022886021),(1551,1603340847750594596),(1552,75264192533139553281425462),(1553,131956831281231),(1554,459392453443903494),(1555,477413449425846278),(1556,609138438975003848568770707606),(1557,9076870067985376010409),(1558,596758434119235748101247860910),(1559,1657386792662081584),(1560,1008926177124515936),(1561,13909340484164552802326),(1562,999917878961954963),(1563,8560118009301034123397),(1564,130306893258912),(1565,549710667369995814319500083332),(1566,207265526022223),(1567,8560329705974398263431),(1568,13503521126143398363185),(1569,477431043759579142),(1572,1058472919314129065),(1574,1071983720276615337),(1575,117661570228361),(1576,3911115110478942543918),(1577,9076870068535266394247),(1581,1657386792192319536),(1582,14093776392558840594476),(1583,62129320009776),(1585,9150666053674397917284),(1586,279807396018195551251155337262),(1587,1612349146651090995),(1588,10920936392637465042952),(1589,3911115110478942625831),(1593,1657386792662114352),(1594,103374594950228148538884118),(1595,819750800968704151),(1596,1826937),(1597,1319612968828518444),(1598,15034163287),(1599,1126035161940901971),(1601,67102725612504056029503623),(1603,109409527963689),(1604,1058473467928977508),(1605,3088478),(1607,12618969110135272038422),(1608,207263780880439),(1614,25502253147),(1615,1540353675020132434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696086,get4 s2696086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a42e485431719 0x19ec40fc3a1091a 0x1c544238505087e 0x67c41185a70256) (w 0x318c40b467b810e 0x169c2a084f50cf6 0x1ed4121819f1046 0x90c2ef82ef010e)) (q (w 0x1c7c33b88050a82 0x208c04387b50b4e 0x10dc2e444f5833e 0x22860bd85e68cf7) (w 0x24861c085290a99 0x208a4c3c0550671 0x1b6a4ccc19f1526 0x15145c645af8b5e))) (q (q (w 0x21c0cf88231332 0x266e121854e9333 0x26642e4850508c6 0x1c5438d88470e0a) (w 0x1ed404384f50b4e 0xba2231c19f1046 0x104c2e444f58486 0x266606185f48f6b)) (q (w 0xc924f3c435117d 0x138c0e349f18082 0x118c44087c9101e 0x267c33541c7810e) (w 0x17243aa84290f26 0x21c231850d0f7a 0x203c2718c888cd7 0x1f2409a8a5f0cd6)))) (q (q (q (w 0x19dc23181c7059e 0x1c1438a88470e3e 0x67c41185a30e36 0x203c45184b4838f) (w 0xb4c11f82e88cd7 0x1e4e218846e8eab 0x314014802718e9 0xc6462488169147)) (q (w 0x37447985f50616 0xd0c0cf882308c6 0x13ec226844b17f2 0x208c2d387150a0a) (w 0x205e3fc83d5033e 0x112c5fc8c6b0515 0xe1406283d509f6 0xbec33548f38a0a))) (q (q (w 0x104c3da8aff0a1a 0x141c28181ed03d6 0x7ae043850508c6 0x1c7c30088f30e29) (w 0xf54389883f1722 0x1f6c0cf88230b4e 0x12aa0f6c7f9102e 0xf8c314850382a2)) (q (w 0x11344b585c90686 0x141423181a509f6 0x7ac41c80870a1a 0x203c543888f108e) (w 0x1c543e4846317ea 0x118e0cf88230b4e 0x141e4c18bf90d21 0x2e4407183851146))))) (q (q (q (q (w 0x13ec23187db018a 0x1c7c30d86010a0a 0x7ac1ea8713107e 0x1c5444788470f92) (w 0x7b40cf88230b4e 0x77431541eb8ff2 0x2a6a0eec18504c2 0x16843898869038e)) (q (w 0x67c41180870ee2 0xcc20e3c1eb100a 0x279a0f5c381070a 0x4bc4b5895915d6) (w 0x211c38f867709f6 0x169c38e88950e2a 0x110c0cf8823010e 0x14ac0e385050892))) (q (q (w 0x169c38988690bae 0x21e0cf8823010e 0x30620cfc3d517f1 0x25da0e3c5d7043a) (w 0x6c18341ed886a 0x13ee136885888c7 0x1f92282c03d0241 0xc641f8462b825a)) (q (w 0xf92335c9990bea 0x1c2a3b8c3031586 0x2ae231fc1db0c7e 0x17523e4cbcd062e) (w 0x11341f687db870e 0x18fc3e486908fcb 0x20fc1ea80011306 0xe143ed400191b6)))) (q (q (q (w 0x18fe2258342870b 0x1d7a3e4c8df0685 0x17d43e447db826a 0x1fe628a85ca8f93) (w 0x17aa402c1790515 0xf5441345eb8de2 0x205e15c870a901f 0x208e0d88bff0365)) (q (w 0xa2a242c3130909 0x91c2a74859897a 0x23ce18985f49147 0x17c413149778686) (w 0x11340cf834284c7 0xb4c3fc49e78896 0x28ae141870a8ff3 0x247a51cc2d10b95))) (q (q (w 0x5dc45f4a3f861a 0x2a060cd84d894f7 0x152254dc5010e15 0x11254ec37f070e) (w 0x10bc3484ab980fa 0xc4c51f4ac3886e 0x4d45944aff85fa 0x2cbe00e8bf09623)) (q (w 0x2d3e0a48147053d 0x2d46189804d0669 0x2d6e24c84df095d 0x250a0f7c08703dd) (w 0x21c37c4943810e 0x2636043898c8df3 0x248a488c0871221 0x21c0b54923810e)))))) (q (q (q (q (q (w 0x257e043895e82d7 0x2862465c0871195 0x21c0044a19810e 0x3e043800e8013) (w 0x3072009c0870025 0x21c4a84b5d810e 0x21e04381bc92a3 0x1c2a0dec35d0661)) (q (w 0x7f40a9470b84c2 0x2e2e18983f096f3 0x7fc28b40c7818e 0x2e8e2fa89e6971f) (w 0x2b825d5c0090da9 0x4c3604ae18602 0x3c3674bc98012 0xfc25e6c0090026))) (q (q (w 0x21ec5fb4bdf8616 0x2eae0078baa97e3 0x146c2584bfd8026 0x9ea5ffc4ed02b2) (w 0x12da60ec149028a 0x311627681590a36 0x1a5a387c2cf0e1d 0x2f3a623c0090026)) (q (w 0x12542534c4989c6 0x315628684aa9897 0x29a624c15d1891 0x30143e74c5780fe) (w 0x94c0f74c598616 0xb6c0f74c61849a 0x2b0c1f24c6385ba 0x311e0078c4698d7)))) (q (q (q (w 0x2fba5e4c00f1791 0x31c2fa4c6d84ca 0x31c663188d098df 0x1b4a63ac2650fcd) (w 0x279a640c0cb01a2 0x1c4c41f83f111e6 0x23ce2cf871507aa 0x1c52642c22f024d)) (q (w 0x23cc061859f1746 0x3226488827c91e7 0x175a646c0c31885 0xb744684c938a56) (w 0x32561ae833891a3 0x325e21789990685 0x2f3a479c8f31401 0x25846154bcf82ba))) (q (q (w 0x2ff2615c599180a 0xba264cc45308b2 0x326e2e585d70a8a 0x32862eb8c4105d1) (w 0x262e631898b03dd 0x2b0a651c52b0a95 0x2fbc3ca4ca59306 0x21a454a47958292)) (q (w 0x23ce479859f0e26 0x5143be86370f45 0x24446318b4c994f 0x9942ca82791322) (w 0x34406587ee969b 0x22dc631882c9953 0x28b4488827f02aa 0x32ae63a8b4d1952))))) (q (q (q (q (w 0x1cac3e1889912f9 0xb3c10285cd16c6 0x1cc07e80fb0852 0xa7c63181131066) (w 0x34406586d50b2a 0x2fdc4458a34995b 0x13142ee87e2946b 0x1f142778c591582)) (q (w 0x131451a87c2898b 0x5c40c884c58f8a 0x329c1ea80bf195a 0x28d647987cd026a) (w 0x310c19a89e70d05 0x32b606180df1332 0x112c1ea8311098a 0x1f1447987cd089a))) (q (q (w 0x2fbc1518171195f 0x32ac3e68595146a 0x23cc653843f026a 0x1e2e3c584d8946b) (w 0x198419a4cb189d2 0x1f0c02584ef02be 0x279c34384950bea 0x2fdc35886b50d1e)) (q (w 0xf9c65887c50f9e 0x1b5447987cd07aa 0x1f342ca80bf01a2 0x258426a466191e6) (w 0x13a426c89c31967 0x1cf425d85d6996b 0x2fdc35889490d1e 0x1f3c65687c5098a)))) (q (q (q (w 0xf543308a2d196a 0x1654226844b087e 0x32ba262c8f30f9a 0x9b426281710322) (w 0x32ac51a825f0b16 0x23cc21f8ca7026a 0x1db44e18772898b 0xb3c05f86af1396)) (q (w 0x9e450c814d0ed6 0x165431b826517ea 0x198665387750ec2 0x1da2262c8f3098a) (w 0x131440487c1169a 0x131622388f3194e 0x143424a8b1f17ed 0x2c7e09a8caa946b))) (q (q (w 0x287441689110231 0x264463889108233 0x1c8c21d8119116e 0x2c7c654845908a6) (w 0x329c330813518ea 0xb44146411984ca 0x183c494852f0d8e 0x26b418c8433180e)) (q (w 0x32a4636881b025e 0x4643ba880918ea 0x1faa08cc8f3098a 0x4642ca8a19017e) (w 0x46626288f3194e 0x316418687c90f85 0x1acc41883ed0186 0x1cdc39c888f033e))))))) (q (q (q (q (q (q (w 0x46426283d50bb2 0xa3665487748233 0x1316180805114f9 0x30da330c5dd162d) (w 0x73a3e4c4f1049a 0xe5c0f78253189e 0x214c39a822f12c2 0x9ac2c5829d09d2)) (q (w 0x25e253ec5950546 0x2e6c3e24b1789d2 0x1f3258fc8c70baa 0x23cc08c82ad0552) (w 0x1ef420288808233 0x92c1268759104a 0x2fdc2148586880b 0x139c2af881b0912))) (q (q (w 0xc0447983d50bbe 0x1ef602887588b0f 0x197c4f3894918dd 0x1faa5a6c3d50cb2) (w 0x14dc26a4b9b888e 0x313e21c872297eb 0x123c2458c0d077e 0x20fc5ef806098b3)) (q (w 0x129c40d86d90a6e 0x161c0e4814d0d5e 0xc0447983d518b2 0x122c21489a68b0f) (w 0x161c41285df0a1a 0xf541678911080a 0x5c413c88f30f46 0xa1c145825f0aea)))) (q (q (q (w 0x3143a5843f169a 0x1dd409a83e7081a 0x101647987df11e6 0x20242c3c0c51735) (w 0x23cc08c87df080a 0xf041e38722880b 0x2f7e07681ee934f 0x4bc5c8832d08dd)) (q (w 0x4c42d4432d818a 0x31b622c87228b53 0x2fc61ea8bf112f9 0x5c40438a151035) (w 0xb5416b824d0392 0x13b413f87a31222 0x10fc588408782ba 0xf9c2ef874b0eea))) (q (q (w 0x10a404387df1012 0x23cc40987df07aa 0x1cc446b827a810f 0x1f7c0ae82cf0b9a) (w 0x204c0ae808704fe 0x23cc3ef80c511e6 0x101408c87df0b0e 0x15c542408791e6)) (q (w 0xe341868b86880b 0x2856110812691af 0x2fda459c8b30b99 0xcc4340883f018a) (w 0x1ffa542c3d50622 0x22942584c718b0e 0x110263ac4b3114b 0x19dc38444419306))))) (q (q (q (q (w 0x2d165a284a68e13 0xc443eb82930fb9 0x1d0c39842938fae 0x206444080c51957) (w 0xc4424a8140995b 0x9ec167825f195a 0x17740a0c29304fe 0xf540a0429387aa)) (q (w 0x46414988d309e2 0x21544084141810e 0xa4a656c5dd0527 0x1cf465688d309e2) (w 0x202c1888b911292 0x4641ea81410faa 0x92c0e44141810e 0x244413f4293831a))) (q (q (w 0x1f7426287490526 0xa4e27489c30f02 0x1d2c656cb4d050d 0x325448f4caf818a) (w 0xbac186844b01c2 0x25f40638b911062 0x223c34389490cda 0x196432e865f1086)) (q (w 0xf5418080c5050e 0x9fc13d82cf04be 0x21c0a081190526 0x9ec12f8cac8283) (w 0x5043ea874b018a 0x13c44e041418232 0x1f5c292834a8527 0x2e524e0c7d30fba)))) (q (q (q (w 0x3142928bf71116 0xf542c388071002 0x13c427489c118e2 0x504205888b8b7e) (w 0x506043811907ce 0x5044e0c58104f5 0x17d40618b8a8283 0x1b6441f838d0686)) (q (w 0x20d42558437085e 0xc041ea89550fba 0x20fc06389828957 0x2d1422686d91586) (w 0x32bc2ba874b094e 0x1d0a41ac30107aa 0x12aa3a1c6ad0aea 0x5040a68119106a))) (q (q (w 0x2fdc48588548957 0xc4c02589e09217 0x244410a8c25018e 0xa2c143825f04f2) (w 0x255606283d5169a 0xa2c556817f1831 0x19dc30088470eaa 0x310c5c886b90d62)) (q (w 0x25541f182fd15fe 0x1d2c226844b1216 0x2e2e06281a507aa 0x10dc21783a506a1) (w 0x2e561f28331066a 0x12ac3ea8b8b1021 0x51404381190526 0x10bc00044ab8282)))))) (q (q (q (q (q (w 0x2d1406186d9086e 0x1f5c24a86af094e 0x1d2a000c30107aa 0x406286af12aa) (w 0xc042c8814d028a 0x50408c81a50003 0x17d24aac0870956 0x176414589e70306)) (q (w 0x1ac44a486010e7a 0x202c0628bf70d72 0x12ac2c889550faa 0x12ae043811907aa) (w 0x4640d280011115 0x12ac2058141010e 0x31c43ea400187ce 0x608c84ab0002))) (q (q (w 0x147a0a0c59117b1 0x160410783730526 0x9ec13f84b30962 0x102c0ae84ef141a) (w 0x13bc0ae89c10b7e 0x604383e70002 0x21e18c81830d6d 0x9fc133815503dd)) (q (w 0xc66488829384f2 0x2e42202c2510809 0x143c63244ab8616 0x1f2c51a87c48d6f) (w 0xa2a445c4f109d2 0x2556062874b169a 0x7360e68a3582e2 0x1f143e789e117ed)))) (q (q (q (w 0x10e421d8012968b 0x7340a688349717 0x4643dd80c51116 0x41ea88f30f9a) (w 0x1cb449680fe839b 0x15d407384a30dbe 0x15c02c82870daa 0x13143a58747169a)) (q (w 0x1f2c24184770a1a 0x2d144e18b170282 0x1f043b081cd008e 0x265c08c87bb018a) (w 0x447987cd0f86 0x4643dd858707aa 0x161c3e041cd8002 0x21c5d186b0906b))) (q (q (w 0x3141ea87c517ee 0xf4642488b8e96 0x32d465884d50082 0x222c2c88499138a) (w 0xf9c4aa8171026a 0x1d2c21f876109de 0x23cc3e681190f76 0x21c621492d8002)) (q (w 0x73258bc0c507aa 0x4643dd8835125a 0x23341f240018002 0x20d6355887e839b) (w 0x1c24177487f87ca 0x23362c387ba8e13 0xc045f88bb51509 0x4d406283e7081a))))) (q (q (q (q (w 0x3143f5843f0eea 0x23cc08c87df11e6 0x1412496c001055e 0x18407583250082) (w 0xefc2ab83c50e46 0x21a40e34505826a 0x73435182d30a26 0x1224214897d1166)) (q (w 0xa1c2ba82610a0a 0x31644aa8b4d02e2 0xf9c2068301026a 0x1fac21f877507aa) (w 0x140a0e3c8f3018a 0x2cc20e6c2d30b8e 0x144c60c450382fe 0x17245568c0f043a))) (q (q (w 0x21a4397828b0bae 0x1ab435186ab0c02 0x206c27381c6950b 0x23cc08c87df125a) (w 0x2c420e3c001055e 0x71c21483e70bbe 0x20243ba87eb087e 0x4643ef80c51026)) (q (w 0x71e4798001055e 0x1fac1ea8a8512f9 0x85c612492d818a 0x1f7c0e3892c842f) (w 0x415788130232 0x21ec06341c791e6 0x129a43dc3d512fa 0x180a3a1c3e50e86)))) (q (q (q (w 0x71a301c0c70096 0xabc3ef80c51736 0x71e08c88f30002 0x122404385051035) (w 0x5c409a89831652 0x11344aa87751586 0x10fc21480c507aa 0x13b41f3840d11e6)) (q (w 0x2f143ba4087855e 0x2f040f545058bbe 0x1034282492d861a 0x10a4479880907ce) (w 0xabc4048087087e 0x118c0e5408791e6 0x156c2b283c5096e 0x10342768b290912))) (q (q (w 0xabc04387de950b 0xc34652408791e6 0x1f7c043874a9623 0x2a12043c8f3055e) (w 0x1dd251ac3e7146a 0x29943f74a85826a 0x2b4587805701f2 0x299612b8081015e)) (q (w 0x279c598c83f18dd 0x4b407186130c22 0x1dd4532875900a2 0x10ec39183d5018a) (w 0x316451a847b0872 0xf9c206815d150a 0x85c14549e7887e 0x12c300870514a6)))))))) (q (q (q (q (q (q (q (w 0xf9449886ad0d52 0x28d646480e2842f 0x2022529c051048e 0x1416479843f0a0a) (w 0xbec28f81f1042d 0x123c5e784b10742 0x206c09a84e30932 0xf5448585df0eea)) (q (w 0x20940ae80c5034a 0x2024282843b11e6 0x279c15788f3087e 0xf9c20688f31012) (w 0x23cc15787df055e 0xabc3ef874b010e 0x1b1c196408791e6 0x1a8c447861b107e))) (q (q (w 0x180c62142178d5a 0x2d7c222821707ca 0x45406283d5025e 0x314043812f0866) (w 0x21e47982af0fbe 0x71a10bc23905dd 0x21e0008119010e 0x71e063831313c1)) (q (w 0x17d41a1830d1785 0xbaa0e3c3d5038e 0x302c33686d9039a 0x17c41a18627125a) (w 0x71c070804b0bea 0xf8c217843707aa 0xcb621f874a839b 0x732282c1350ec1)))) (q (q (q (w 0x21c08c87bb034a 0x5420e6c0870f86 0xa2c3a1818503a6 0x180436f86270c5e) (w 0x21ec35686a90be2 0xf541808bf112fa 0x69408c87bb018a 0x21c3e181cd010e)) (q (w 0x2a940fa8248839b 0x180417782eb172a 0x1ae433686810d46 0xc344968b911816) (w 0x17d42f883430c9e 0x71c07080510096 0x10dc06283d507c6 0x20fc25541c7885e))) (q (q (w 0xc1c49144ab938a 0x4640e387ba8c07 0x12aa0e3c1a5010e 0x255444586a302e2) (w 0x23cc3e683d507ca 0x32c401285f48957 0x126425981b90b22 0xbf458b83430f8a)) (q (w 0x73427784ab05f6 0x112c22681c70f9a 0x4643dd80c50fd6 0xf9c4798001010e) (w 0x21e0968a528003 0x2eaa08cc43b189d 0xa1a0dcc4391716 0x1ad430086eb18ce))))) (q (q (q (q (w 0x243a0e3cbf70d72 0x328a0e6c44d061a 0x148c03044ab8472 0x1fae0c88a7c8e87) (w 0x32c243dc0e70fdd 0x30e428f488b8322 0x242e25984b106e6 0x254222fc45f0e71)) (q (w 0x1a0c49f492d98c6 0x25564f68a2092a3 0x130a4f0c9d705e9 0x26f45c349e787d6) (w 0x22fa4dec5250622 0x16fa510c437085e 0xc0443f4a5389de 0x1fb63f6851694cb))) (q (q (w 0x30ac542c2dd054d 0x16544454b178322 0x2d162778ac09117 0x1d0a1aac35503c9) (w 0x91c17747438616 0x2c5e2cc8b16969b 0x162c1358bf503dd 0x2e1e2cc8c63054e)) (q (w 0x230a3f5c2ad0fd5 0x13bc2dc48c3855a 0xe541c8848c972b 0xe6c1ce893a872b) (w 0x16543eb4ba38a72 0x2cb24bcc5bb12f2 0x5c44e24bab8f0e 0x148c4ea4bb58616)))) (q (q (q (w 0x179e2f485e6978b 0x40a5e7c9ff03dd 0x14d42b74bd9820e 0xfe01f84d897e3) (w 0x1362605c6c708cd 0x65c5e74c259966 0x2f3e6318599054e 0x1c8a614c5991851)) (q (w 0x3fc08280eb00ee 0x12c41018570989f 0x80c2584c5982d2 0x5c43a14c6582d2) (w 0x11342fa8a4a8e87 0x318c0934a4b8186 0x2db626f8b6c98cf 0x2c4054822304b5))) (q (q (w 0x14945be87d68447 0x1240714c6f8a46 0x32160018baa98e3 0x1bfa542c1971509) (w 0xe361d2838d0a52 0xf8237fc5991509 0xb34211c0bb0846 0x6ca135c26b128e)) (q (w 0x1664577404d809a 0x23662cd88d8859b 0xa4a18ccc1d0631 0x30744a1429392f6) (w 0x1ade27e86b69287 0x235a4a3cc1d1431 0x4cc20248d7874a 0x1cfc2ba863c880b)))))) (q (q (q (q (q (w 0x18f629288c70f2e 0x310a3cbc7c70001 0x114c6364a858896 0x318c50b898a95df) (w 0x13c0968a34942f 0x28d62148aae809f 0x1232636c17b0c79 0xf042464c95826a)) (q (w 0x285650a893a994b 0x22462978891168d 0x2d1e11f82390c8d 0x2db2656c369060d) (w 0xbe2601c4991806 0x32be00780130012 0x122258cc30b1631 0x51c1514cb18782))) (q (q (w 0x65c0f74cb58292 0x4445ae80a8996f 0x32e607e811181d6 0x32ee22c8081024d) (w 0x12e4156879514f9 0x10439a47958322 0xfb2445c4e91116 0x8840f7489d913a)) (q (w 0xbe417a873494fb 0x318c0ab8be6997b 0x3440658cbd0522 0x1a409a811082af) (w 0x32ce65989c48223 0x25da65fc12f0f51 0x38419c833705fe 0xbfe0618c7081c3)))) (q (q (q (w 0x4a5e3c12d178d 0x3143b14c7181de 0x167c5ab89589983 0x7c00d80a896af) (w 0x90c12387449987 0x13741ce8044998b 0x78c3c24cc78642 0x332603e80a88f0b)) (q (w 0x274a574c64715d1 0x137c60149d38a16 0x15fc2c6829e9807 0x30ce61985a49997) (w 0x309a393c727066d 0x31451e4ccd84c2 0x333e0bd83ee947b 0x28260bd8a091479))) (q (q (w 0x29e2055c0ab0e89 0xd5c17b4cd1944e 0x334e10e88be86af 0x7ba66ac23705dd) (w 0xc444ba4cd7849e 0x25ee4bd877c99b3 0x30ce292817b1865 0xdfc39c86b31205)) (q (w 0x240e223846d158a 0x12d425b849909ed 0x6d417d850b029a 0x9140298a110a9e) (w 0x336e2c184dc9423 0x12fa66ec86912b5 0x175a1f4c57307d2 0x318c3af44bf8a5e))))) (q (q (q (q (w 0x338628589f299bf 0x25fa671c0d1054d 0xce05880ad0066 0x192a671c19b19c5) (w 0xa1a325c2490bde 0xfa62bb83e90dde 0x1dba582c3011609 0x14d438c4ce581aa)) (q (w 0x33a643a85d499cf 0x166c3cc82ab1431 0x1e645c688208f33 0x1e663fb84ff19ca) (w 0x1f1a50cc40f07fd 0x172a3ccc7d90f32 0x16ba672c2610d6e 0x116465845af82e6))) (q (q (w 0xfe44eb83249963 0x135426c82a30a6a 0x25560c0895499d7 0x135426980430339) (w 0x15ec2c089fe99db 0x38c531833699df 0x1c7c38e861b12e2 0xa840c482b494c7)) (q (w 0x2ca2678c2dd054e 0x8bc16f4cf3826e 0x33d6096874085bf 0x16e61b805b039d) (w 0x20e467bc3011579 0x12c4105816899f3 0x33ee52681b28417 0x32da67ec4570919)))) (q (q (q (w 0x32de24c84dd028e 0xff267fc4570ec9 0x11545d34d018b12 0x340e29485da974f) (w 0xfe41944d058892 0x8ec16984c08653 0x32a415344c1825e 0xb4460c4d0784ca)) (q (w 0x2ab436d4d0985a6 0x296440e4d0b8ba6 0x12cc00d81ca94b3 0x13842694d0d82be) (w 0x1ce2687c5910932 0x149445d8737034e 0x69e2868495118e 0x38c01380290985))) (q (q (w 0x2ab45514d119566 0x2f2551c847127a 0x344e1ee826d019e 0x22a42d18b931549) (w 0x9840138c269727 0x9e143828b01c6 0x1c7c300861b1726 0x21d44d84b938b46)) (q (w 0x16042c683fc90eb 0xbd417b83fc8b03 0x345e2ee8bae9a2b 0x12ca508c3bb1421) (w 0x2f142ea4d1989c2 0x346e1218562978b 0xb6268ec4f10f41 0x2fc4a142d9825a))))))) (q (q (q (q (q (q (w 0x13a45f34d1f81c6 0x6c1064be7855a 0xd141b48c2c841b 0x34860ba87aa985b) (w 0x348e4cb89870f49 0x34960a3814b09b1 0x32ca693c2430d2d 0xf1c5e84cb389c2)) (q (w 0x51c006878a9a53 0xd840de478b8296 0x1aee35d844e837b 0x17f46394d2b91be) (w 0x1c5442385ca8bfb 0xc3c1984d2d8b3e 0xe441934b4b9696 0x307660e877c9a5f))) (q (q (w 0x2652698c2cf12f5 0x3224cac14b028a 0x1c245ee4d33805e 0xabc4bd4d358486) (w 0x167c16787a30efa 0x1ce433b88d505d6 0x34d43bc88550e7e 0x34d609783b70a4a)) (q (w 0x147a384c709185d 0xbba69bc4b1132a 0x4bc12181d917b6 0x52413e877c97b7) (w 0x4bc3d482cf028a 0x1c2669387089a73 0x440038d350d9d 0x2f6c34b4d27801a)))) (q (q (q (w 0x135426e84e90616 0x51c00680070022 0x13a43844d358296 0x4bc00680070022) (w 0x1c244b08d248e13 0x164c6938d350a46 0x442a084470d7e 0x1e8c0f3800d000e)) (q (w 0x23b469a47099a72 0x231c36748ed8b22 0x1b1443488ed1a4f 0x1c008870908da) (w 0x1e8c09783b7001a 0x3543b247099a72 0x34d62cf87ee91db 0x52c0a281e11a6d))) (q (q (w 0x10cc5828c0a9a6f 0x143c2e44c0b876e 0x34f647987ee9a77 0x34fe2d385f90e29) (w 0x3092659c5911965 0x79c0a581470a82 0x52459d4d418b22 0x1df442f8d43828a)) (q (w 0x350427486970486 0x52c0f38cb30d32 0x1c0088541028e 0xd043604d41801a) (w 0x1b3c15782ab0d2e 0x3400380111a82 0x1cac36e8cf69a8b 0x351469888811a8f))))) (q (q (q (q (w 0x1c0088d410d9e 0x4436a850d001a 0x1b52698c00d000e 0x3516008800d000e) (w 0xc1c1ba83690161 0x1dec1b680b09a93 0x4e46a484b50a3e 0x1b040bd89b686db)) (q (w 0xb643388ca7124a 0x90c6a086cf0b3a 0x17434b836d002a 0x79c69b84ef04b6) (w 0x1c243c68d310f22 0x15040f081450296 0x2cec00680070022 0x7860a281491a8a))) (q (q (w 0x1c540f3c8471101 0x7843f7825b8b4e 0xb660068011000e 0x4d425a8cad0919) (w 0x10a43ae850b08ae 0x5142ef85cd0b96 0xbc21b6c0070296 0x1e42698c247025a)) (q (w 0x1c5442382d906da 0x1c243c685410b4e 0x4400381e10fde 0x1e2216ccd43001a) (w 0x1fbc16c836d91e6 0x34008800703c2 0xb661ca832483c3 0x4400381e10da9)))) (q (q (q (w 0x35450b41e1801a 0x164c20483fc872b 0x5c426e86ce8e13 0x175c14585230a4a) (w 0x101c05f80d50d82 0x78417b82f505f2 0x165c42a86ce9a6f 0x18044348d371a83)) (q (w 0x1fbc2d1871f0e26 0xbd43b284570e12 0x30c269bc1e105ee 0xd341a98d37025e) (w 0x173269bc1e1068e 0x10fc45e4d43885e 0x78417b82f5080e 0x248c2778696917b))) (q (q (w 0x2c141778ad10486 0x255c36886c70cee 0xd1c1a68d3705f2 0xbcc219854106a6) (w 0x13a465e4d4583c2 0x349e43481e11a4e 0x7644db8d3301c5 0x349c34b824300aa)) (q (w 0x1b2430d85e91226 0xedc23686d10d8a 0x101c44d843f1862 0xd4c140876501aa) (w 0xbdc1a3834d05ea 0x164c69b83e703c2 0x10fc567840683b3 0xbbc33884d11112)))))) (q (q (q (q (q (w 0x78417b82f50486 0x9a567c5931a6e 0x30c2013c4d11236 0xd4c21f87091a8a) (w 0xbdc1a3834d05ea 0x13a4269470983c2 0x176c46385230d9e 0x349e0f082f505f2)) (q (w 0x30c2699c0bf004d 0x34cc201840912a6 0x1ce439e88950b26 0x222411f82391a4e) (w 0x1b0456786970e12 0xd4c34a859303b2 0xbdc1a3834d05ea 0x34d40eccd3703c2))) (q (q (w 0x176c3028c308e13 0x101a2edc43f08ae 0x2fc3b285db1a82 0x2254177823f1726) (w 0x1c4c38e867710d2 0xd4c34a87090e3e 0xbdc1a3834d05ea 0x7643f78d3703c2)) (q (w 0x181621b8d3a8bb7 0x101c22b88bd1861 0xbd41a9876501aa 0x78417b8347069a) (w 0x166c0ec87ef1a6e 0x14f20ecc5db0d82 0x176e26c84d30456 0x6da321c6430e29)))) (q (q (q (w 0x10dc35d41b78866 0x1a5400047098826 0xd1c1a681d915e2 0x2b42444c1e106a6) (w 0x22f6285850d16e2 0x9942c78a4f0b89 0xbdc17c85950556 0x24fa4a9c1e106a6)) (q (w 0xf5418683a51782 0x293e1ea8b30927f 0x293c3408b510be9 0x10dc217893f0686) (w 0x1b041ea86951172 0x2cb427086990602 0x254c17a82f90b22 0xbcc45e88890d2e))) (q (q (w 0xd1c1a681d915e2 0x1b0245ec1e106a6 0x222434b8953199e 0x76457888bd0d9e) (w 0x7841a9834d068e 0x254245ec6d51113 0x2bc249fc3b7160a 0xd340ec895191e6)) (q (w 0x1fbc0f08353068e 0x11445db48bd917a 0x163c212801292a7 0x341a527c499063a) (w 0x340a567c7a318c6 0x16244ea4af19242 0x173c43e8a56960b 0x223c41c888c8b9f))))) (q (q (q (q (w 0x223655a88be90fb 0x1e4a473c05711cd 0xc746734793875a 0x13ac28c84ae9663) (w 0x2f0622d8be4976f 0x111622283a30d49 0x165c269839b07f9 0xfe01f8b2c8737)) (q (w 0x1a962cb831d1399 0x273602580c11575 0x412059c0b301f5 0x2f9215fc0fd057e) (w 0x126468c4d0388a2 0x346622b8c3a9a0f 0x349e21984db172d 0xac01689670a2d))) (q (q (w 0x342c2f789830de2 0x2ab43e38cd50b92 0x154219812f0ba6 0xe8c0168a4492cf) (w 0xc044be8a83066a 0x244c02a861512ce 0x1b4436486770c36 0x223c219812f0f8e)) (q (w 0x2c544704967908e 0xdac5fe4d3399aa 0x185269ac4170726 0xefc0dc48299052) (w 0xf045fe4d37878a 0x5ec49c4d41878e 0x8c40444d458a4a 0xece4f683b28113)))) (q (q (q (w 0x1b7425185731171 0x1f124f6c8930e56 0x2ff26a4c4e515ca 0xb4c5104d4b8876) (w 0xb9442f852905a2 0x14a45104d4d8486 0x354622b87609a9f 0x21526a9c2b10b75)) (q (w 0x11bc3628d5590d2 0x33468a4d57876e 0x24e26accb3501a6 0xac249cc6010dd2) (w 0x1bb42614d5b81aa 0xf145fe44c3892a 0x91c50f46ed877e 0x12442288d409abb))) (q (q (w 0x2e9c6a54d5f8916 0x352e09c8d5f0872 0x357e3e184c50e8e 0x352c3a3812d1155) (w 0x1f1427787a50486 0x164c6af8bb10b72 0x30340dc848a8b73 0x115c09a8d4b93ea)) (q (w 0x16e62dc87cb0ec2 0x12c2342c6851335 0x34544ed81650b66 0x2ff42c4831f18c6) (w 0x357e20083ff02d6 0x3545e8848f1a06 0xe8461a8761026a 0x238c3dd87c30a16))))))))) (q (q (q (q (q (q (q (q (w 0x1df463681a71176 0x15043f184090b26 0x69e3d282430f8a 0x2f4424784111abd) (w 0x1f0c35d8c3501aa 0x1eec285850f0742 0x152c2a68c731242 0x1cec37487051a8a)) (q (w 0x11843e3877d0e72 0x1f8c204859307ce 0x1e9412187c50a82 0x18043b08135034e) (w 0x69e3e288550e7e 0xcd245dc42917d1 0xdcc10648e3862a 0x8360af84b10966))) (q (q (w 0x2c7a490cb1d0d45 0x119c3e186c510d2 0x2c7e1db84331816 0x16ba5e8c4230595) (w 0x24e439c4be984c2 0x237a49cc5d70e7e 0x111c4dd4c6d911e 0x15cc58549bb887e)) (q (w 0x265c286897d1126 0x10c16c4b0b8f86 0x138424c8d0f09aa 0x10c2fd42d98b22) (w 0x2ff2021c4d309aa 0x43d245fb8a6a 0x108e21180b89a8b 0xb2c2c784250b89)))) (q (q (q (w 0x10e42fd895e9abf 0x2abc1d0848d181a 0x17ee02a87c3087e 0x2cc2176c2ed0bb1) (w 0x14645ad4b318b2e 0x3542cd84069ac3 0x2261ce80889ac7 0x10a41d0812f172d)) (q (w 0x2d9e2238b66873b 0x1f2c2148b570f81 0x6e635281b8972f 0x14405f812d1575) (w 0x35041c8874707fe 0x11d40dc83db17fa 0x6e61b58d35172e 0x6e45cbc8f30f7d))) (q (q (w 0x1e7269bcd370373 0xbec4cb87a509be 0xcc44b98d590a16 0x211c4b887610b92) (w 0xc2c2cf87150e3a 0x103c2cb877d07fa 0x10a469a81b90832 0xdac21e859d0742)) (q (w 0x2d9c3df41b99a6e 0x1f0421483a10372 0x1f8c5c641b99a6e 0x10403e81208f3b) (w 0x11d46a54b679a5e 0x1f0423d847d1a6a 0x1f8c5e9439d873a 0x1c1421c8d410e8e))))) (q (q (q (q (w 0xe743e5859f0e36 0xd3c21e41b98372 0x6e469bc3cd08fb 0x6e65cb839d06d6) (w 0x2ec43e1850d135d 0x1d1c1238a1f0f8a 0xe843768d410f96 0x1f3423a847b0852)) (q (w 0x1efa1cec4390372 0x6e43e6839d0b72 0xe763e0847508f6 0x13c412b88770ad1) (w 0xac45a18d6288f7 0x259c5b7876105fa 0x11ec3d28d2300aa 0x21a448985c90a16))) (q (q (w 0x1b1c36286c9108e 0xe8423783cd079e 0x11841b58d350852 0xe740978419069e) (w 0xf360dc87cd0b26 0x11ae223896d08d5 0xe8409783cd0f7e 0xdac21e839d0852)) (q (w 0x11aa1e6c39d08c2 0xe7409783a10852 0x11ee1b58d3688d7 0x356223ec36b08f9) (w 0xc9c3b0813317c6 0x1df42da8bd707fa 0x86417749678b26 0x3543dd85d7004e)))) (q (q (q (w 0x1b243e380bf0ec2 0x1b1443486d10cee 0x73c691402788de 0x2d9c04f8b7d0062) (w 0x155c2b281330242 0xb3c4b386c91226 0x101c20e83cf0b9a 0x1b1c4238c0f004e)) (q (w 0xf3423d855f08de 0x2ff420c83a10852 0x34d41ce846108fa 0x6e43e6859306d6) (w 0xc63b0846b0f7e 0xa1c4ef857717f1 0x4bc01841b98bae 0x33436a4031873a))) (q (q (w 0xf3626f8b30873b 0x119a1cac1330729 0x29fa1e7c4490746 0x138c61f441d80b2) (w 0xc424544678932 0x29141f2446b891e 0x11f61918ba488f7 0x166c13680cf0545)) (q (w 0x157e276856a8aaf 0x334a1cec0d30739 0x2e34143828b04c2 0x1d822b2c5d90886) (w 0x2254558439d873a 0x26be2cf871d12cf 0xb7a53fc06f15c5 0x484093839f01d2)))))) (q (q (q (q (q (w 0x2236563888c9563 0xc1a563c22f0a79 0x29f200fc01f06ea 0x18da102c2bd040a) (w 0x126427c4a7d82b6 0x6cc0b8806109ba 0x261c19a85470616 0x252a27cc055034a)) (q (w 0x90c5ee81b30a46 0x24061ef89008a8f 0x99413c82950bed 0x2cc611782a69297) (w 0x2d9e2cc81970d26 0x2c24c87870e51 0xa3c13c478787ba 0x31d2147c265057a))) (q (q (w 0x12641358a2504ea 0x2dc1ee8585000a 0xa3c3c384d4816f 0x2de24c8599016e) (w 0xe5c135c0cf0649 0x2c39484d5054e 0x99405b858f058e 0xb044a585990932)) (q (w 0x166405b858f0596 0x9f205bc2650932 0x83e0b184b1041e 0x99424c819703de) (w 0x2d9a147c0b70022 0xe5c10781ef04d6 0x2dc147872909aa 0x12642cc800b0022)))) (q (q (q (w 0xf8451440b784ca 0x146c1a7827d03de 0xc0b384b1064a 0x111c0978c0684d7) (w 0x1ff2147c8f31012 0x147a147c28f171a 0x12cc2588305041e 0x66c17a816704d6)) (q (w 0x13542698693028e 0x2dc13284990b32 0x99424c820e828f 0x15442a9848684d7) (w 0x10641a48307095e 0xb1c2c783e1083e 0xaac153840d051e 0x1ca44eb804112c2))) (q (q (w 0x99424c85990336 0x1e1e0a38523016e 0x12bc2a882c91a79 0xd3435f82f30bb6) (w 0x12642cc878705ea 0x9ac0f78147016e 0x107c20c84868f0f 0x15442a9858f0012)) (q (w 0x103428f82c10a6a 0xaac182827d051e 0x59c50d84b30962 0x12642cc81ef0f0e) (w 0x9ac0a3852304ca 0x2d9c4f88728851f 0x126414781970a72 0x1e8a147c14704ca))))) (q (q (q (q (w 0x12c42a882c9171a 0xa3c0a281e10f3e 0x51e24c81470a46 0xa3e2d085e70e3d) (w 0x1a6a20cc6970fde 0x15456a441f917a 0x16641918a80890f 0x2429a851e8bcf)) (q (w 0xbcc56483050962 0xb2420c47298932 0x59c0ec869b0aa2 0x1ca425984af029a) (w 0x65c13581ef130a 0x30142698d2502e2 0x2dc132859909b2 0x106624c81470bce))) (q (q (w 0x7bc0cb8bf50a3d 0x12c41828009130a 0x9ac17a81670966 0x179c05b82650b32) (w 0x51c20c831d0932 0x5144ca8bbe816f 0x2de24c80b7000e 0x344a0a3c1e10f3d)) (q (w 0xbd40f0c3dd149e 0x2dc26f81470646 0x2d4a135c59904ca 0xd2413544198692) (w 0x2fac2c782c70b8a 0x166417a80cf07ba 0x13240a382650932 0x9ae05b84df0646)))) (q (q (q (w 0x12d42858b3b0b95 0x121c38a82fb108e 0xc2c13284990b46 0x1edc270882502ce) (w 0x9ac05b84e309be 0x1a6e59d8d3084d7 0x1a261dd89a10d11 0x17a40da814d0d35)) (q (w 0xeec19b868b0cee 0x1a243dc87bd048a 0x10642c7424584ca 0x76406783dd17d6) (w 0x53425a877b0046 0x1c7c17d85e9036a 0x15412185a7090e 0x17c12287590e8a))) (q (q (w 0x138c27082650932 0x137c26483230616 0x171220cc599016e 0xf742fb858f01da) (w 0x99424c8599019e 0x1ee45ed880881db 0x215c520812b0f52 0x1c41a48c6301e2)) (q (w 0x274052823281e3 0xddc0788ad910ae 0xb3c16b891105aa 0xc14011827d096a) (w 0x1c407682f502ce 0x99424c85990832 0x137c0a384e309c2 0x2dc26484c70616))))))) (q (q (q (q (q (q (w 0x27613583490646 0x2782076cbd50969 0x9942cc85571436 0x2dc26484df028e) (w 0x4e4122874081e3 0x103c16b8c6301fa 0x9160a382910802 0xcc409c83b70f59)) (q (w 0x25c419a89a100aa 0x295a20cc5a70e3a 0x1ee402a84c78bda 0x2fc07e812b0832) (w 0x10841678245054e 0x163c13e84250836 0x12d41ed82fb003e 0x12642cc81670012))) (q (q (w 0x138c27084df04ca 0xc7405b84c90616 0x3c604e80f104d6 0x166407881e103b1) (w 0x274135832304ca 0x12b45ea827c81e3 0x137c132809d01e2 0x2d4c2c7409d816e)) (q (w 0xa8c192834f16aa 0x99424c8bfb13ae 0x2742cc80b70992 0x76616085c481e3) (w 0x51c17a816704fa 0x7860208325069e 0x29e2076c27501d9 0x169c3d5871f0bd2)))) (q (q (q (w 0x13843ba424591e6 0x1eac121824484d7 0xb06271826b11e6 0xb040a680ed04f9) (w 0x78400280cb060e 0xd141a78b550b1e 0x99424c8041064a 0x2742cc80b709be)) (q (w 0x114c60b40ed81e2 0x23cc3b340f181d6 0xb5c631877503c3 0x137c0a384e104fa) (w 0x132407682a7013a 0x10661328599016e 0x5340b18c630581 0x99407682a70832))) (q (q (w 0x2dc26f81470992 0x2092076c09d0b32 0x3b43fd82c191e6 0x2dc27084df013a) (w 0x32dc0cb8b30813b 0x51c132859903de 0x3b604e80b709be 0x338a20cc14d1911)) (q (w 0x25943fd441b8b32 0x35c50944218f56 0x12b62918b8c884b 0x27424c859909ba) (w 0x65c20c81b08993 0x1540a3826502e2 0x169438f85e90992 0x2dc26f84e30f6e))))) (q (q (q (q (w 0xf746af8d12832f 0xa9c11789108833 0x5340b8827d09ba 0x166420c8245136e) (w 0x1c7c2f4824304ca 0x32c3b344c98b3e 0x126447984c9019e 0x2dc26f814709c6)) (q (w 0x912264c197013a 0x286c0a6841f01ae 0x1d9a122c26504f6 0x88a20dc41b01ae) (w 0x33d22f6c74d05ae 0x17b406a80891986 0x7c00d8a570256 0x59c13e84b5059e))) (q (q (w 0xe84285841b083e 0x13742918bdd0a96 0x166412282950522 0x23cc04e82650932) (w 0x17a450886770486 0x1c744b884e10e3e 0x137c2cf871b0e0a 0x132405b84e3032e)) (q (w 0x137456382a68113 0x107c0238171198e 0x5340b381b5035e 0x137c13284990b32) (w 0x3b2122c09d016e 0x9f4076c2d505ae 0x132404482450837 0x9942cf871f0bd2)))) (q (q (q (w 0x1062044c1970486 0x65e13284990b32 0x107c0cd887709b9 0x1664076827d02ce) (w 0x27426f82650932 0x23cc27187ab032e 0x3543af4197816e 0x167c3898869032e)) (q (w 0x138c47980890f56 0x16145e74089816e 0x39c13e80bd02c6 0x137c0a3826501da) (w 0x2dc044826b016e 0x66c567877481db 0x16640b38163083e 0x106c05b84e109be))) (q (q (w 0x3b6044826501da 0x1a408c810f19e5 0x4b409787591012 0x1dd406a8ca9098e) (w 0x137448885390bbe 0x24bc13e8295059e 0x51c13284990b32 0x15426f8825013a)) (q (w 0x138404484e30f72 0x27607680bf016e 0x3b404e81670519 0x22605b84e10112) (w 0x27602a8a270365 0x2dc205bcb970f99 0x1712076c37906ea 0x22fa087c96103d2)))))) (q (q (q (q (q (w 0x65e2ec84ab0f6a 0xa2c14381ab03b9 0x2b5c0de83eb0052 0x1c744b8871f0c02) (w 0xa61ae83610b42 0x172c65083651209 0x19dc2e684130e2e 0x21a438a88470e3e)) (q (w 0x28041c485a10e26 0x9a445e419b971a 0x6ae13f816704f2 0xf8c3be870f04f9) (w 0xbec0a581450292 0x2a2410a86da8297 0x12c2f28622848b 0x1f1424c854684d7))) (q (q (w 0x2f74691830b097a 0x26dc02a81a5066e 0x12f43e2428d8486 0xd762a0852309f2) (w 0x31a43dd88d90ec1 0x1f0c0a6870c86cb 0xf5c40b82e886eb 0x188c24b86550bde)) (q (w 0xba21f5c7c702a6 0x152c10e83eb03f2 0x1c4c3e2849906ea 0x26dc38d87050cee) (w 0x90c38f85e914f2 0xbf417d898f0f86 0x25c419b83a5066a 0xdd602a85a70e3a)))) (q (q (q (w 0x12e427b8ce1096d 0xcd43e182fb06ea 0x6942ce8541131e 0x1c1438e897100aa) (w 0x17a453c814d0e36 0xdd612185a70e3e 0xcac3e2859706b9 0xd762a5854f097a)) (q (w 0x12f414685970f89 0xfae12189b70a86 0xd9220cc5f50cfd 0xe9420c831b1aa2) (w 0xfac617854d0f82 0xdd4185802f06ba 0x25c438289b702e2 0x1c7c38e871b0bd2))) (q (q (w 0x23cc12182b50b4e 0x1542ce81a5016e 0x1724014854e86bb 0xb4468486b7075e) (w 0x112c295896b1936 0x262014c5d90712 0x257204ccc4110ea 0xb441698ae9043a)) (q (w 0x19dc3e380290336 0x1c54423871f0c02 0x17641c4871b0e0a 0x167c38988690f76) (w 0x7dc2e540298f7e 0xd8a0fbc2d305d2 0x211c0de85c906be 0x167c38e89710e2a))))) (q (q (q (q (w 0xd8e1ea85fe837b 0xca21b2c0e90249 0x4dc65d43298082 0xfae26f8ce686eb) (w 0xe6a20dc3db12a5 0x165c6ac439b863a 0x131e27f8ae8892f 0x32ca264c133142d)) (q (w 0xdcc61644f78932 0x1116186844489f3 0x13a29cc30110f9 0x1664675404f8482) (w 0x17b65538d0a8a8f 0x2cbc15f82090209 0x1dec61c82be8413 0x135410f8cec8bff))) (q (q (w 0x114c64a46898ad6 0x34242f5469b8872 0x17ae29784ff0caa 0xd0a11ec2d30479) (w 0x3144cc82631536 0x26641a181db0186 0x98e1df839e83b7 0x39c386c009083d)) (q (w 0x574452470f81d6 0x1762394c4991892 0x17323a0c3430896 0xefc56847878826) (w 0x7dc569479f878a 0x211c39f86770866 0x3042fa48178e6e 0xd0c12e887d81c6)))) (q (q (q (w 0x21f2452c4491636 0x4bc1a8c34306a2 0x17d2215c4310856 0xdea218c87d0096) (w 0x2d7a03bc0770a3a 0x9f21bdc12f018a 0x2c02e451d92fe 0xae41434005800a)) (q (w 0x241666788008573 0x2edc007832107d5 0x1a221f5c5910932 0x165c0b3815d195a) (w 0x137c5ad8b6d0932 0x254e2758bbc9297 0x16ba4aec2af0281 0x224a4b2c26103ee))) (q (q (w 0xf2c59149999a9a 0x27c62cd87d69343 0x49c1cf822f0a75 0x122229dc0d3063e) (w 0xa2a508c3c108aa 0x17524b2c28712ca 0x12ca1c0c3830702 0xe0e68684b1027a)) (q (w 0x39c07d82050249 0x4bc41489589427 0x291412e88e29053 0x238e1eb8b4b0d22) (w 0x16c20e3c3e9038d 0x2d321f4c33504d6 0x1a145414959825a 0x28a66218334942f)))))))) (q (q (q (q (q (q (q (w 0x11f65dd858908f9 0xc6a520c9090b5d 0x195c14544198832 0xa542644657936e) (w 0x270c29a820709aa 0xf0422c85950bba 0x23c64eb88f0852b 0x1f9a4ebc2ab128d)) (q (w 0x109a3f3c2650552 0x6442a3442781d6 0xd1400186028a8f 0x176e24c85db165a) (w 0x2be2527c4291475 0xaac2df4a578482 0x30c02489aa9503 0x56415f4a9b82fa))) (q (q (w 0x17fc5b884b1003e 0x358c01f45ff8932 0xf6c2cb845b080e 0x293e1678a4e959f) (w 0x1722477c26511dd 0x26445f86b7086a 0x211c5c682d115be 0x21a452888750e2a)) (q (w 0xbbc0fa85a70e26 0x32fc2d3871f0cee 0x125455b46b7825e 0x10bc21b8936956f) (w 0x5c45838c4a95a7 0x318c4f1829f0fea 0x26440a68911138e 0x18dc4a3827902da)))) (q (q (q (w 0x1e2415582650b2a 0x22020b6c49d034a 0x17d256ac6df0e5a 0x24dc09680e3005a) (w 0x237c541837f0686 0x1c744478a8712e2 0xc042d384870e2a 0x16bc4db4ad780aa)) (q (w 0x24c256fcaed15b3 0xcf421783d7077a 0x90c12080e5067e 0x187c2fa86a10602) (w 0xaec17480551306 0x5d43fb8adf04c2 0x242433b849d0f7e 0xaee2f880550bd2))) (q (q (w 0x5b43fe825b15ad 0xc043fb82bb0fa2 0x12743df817500aa 0x17f456b425b8c36) (w 0x8743e8816d0ffa 0x2bb436d8adf136e 0x17c44c1825b05a2 0x1efc0ba83010fee)) (q (w 0x17a4484861b093a 0xbc210425b80aa 0x1fdc56b84870a82 0x5d402a8301034a) (w 0x17a430d849d0f7e 0x1f4406088048577 0x96c15d87fd02da 0x18043df80550602))))) (q (q (q (q (w 0x15cc59e8a4484b7 0x260c561897c8577 0xdfc01682bb067f 0x1ab43718a8312ea) (w 0xc043fb825b0d16 0xc5459e891e8577 0x15cc4be45fd892a 0x108230fcb3d086e)) (q (w 0xa24272865d0c72 0x5b42c887d1165a 0x15d424985a50ffa 0xaec3df8055034a) (w 0x943fa830b0e3e 0x237c2fe8419005e 0xdfc3fb86e30d5a 0x96c34589751506))) (q (q (w 0x9044d5416d8602 0x128c28683bd025a 0x187c331869f02da 0xdfc2fe8419005e) (w 0x1b8c541897511be 0x96c0ba868b0d5a 0x1fdc02a87bf0576 0x2b7a0b6c301093a)) (q (w 0x111c307425b8be2 0x4bc44786c70513 0x2a3c0cf86c68577 0x4bc15d83e506b6) (w 0x22a15dc7bf07aa 0x19dc30d82ff0be2 0x1efc556812f0f8e 0x22c36882888117)))) (q (q (q (w 0x183a045c7bf025e 0x186c44a82ff0882 0x1f1c04587310e5e 0x22e15d87bf025e) (w 0x8ec16985151269 0x8441bc85208513 0x2ff419389ce8423 0xb4460d85ca8577)) (q (w 0x153c197890886f3 0x17a436e870518aa 0x53c398872b0e5a 0x2882197c50d12d6) (w 0x211c38288931946 0x169438a871b187a 0x14343e3832f06f2 0x244c541432f8486))) (q (q (w 0x1086286854f0e06 0x1bc10a8bdf0da9 0x414323802500d2 0xb44169898301fe) (w 0x10a45618343059e 0x211c4a088df0b96 0x14343e3877d111e 0xb4451083e48883)) (q (w 0x128c3708ad50d56 0x87426e8a450926 0x5c4185802f0a46 0x26dc484897518e6) (w 0x143431a86830e02 0x1102290c0550486 0x1f043a385210272 0xedc1d783a50776)))))) (q (q (q (q (q (w 0x12743e389970842 0x22a210c5910486 0x4bc547408b8866 0xcbc21087cc8883) (w 0x190c2d2432f8f8a 0x90c62f832e8843 0x145452684c2865f 0x12743e3899713ba)) (q (w 0x11ea2a7c49500aa 0x5f40bb888f1442 0x130c28985150d06 0x125402a89dd12ea) (w 0x177420485b88c3f 0xd0c63687368b73 0xc4c3e385f50e82 0x144c21b88b88c87))) (q (q (w 0x237c0ed83f08dbb 0x1a0c340888f107e 0x12744cb864312ea 0xfb20edc3d50dba) (w 0xc3422689751082 0x16e43df83d503b6 0x1f2c24e87cd132e 0x113c2ec41db865e)) (q (w 0xdfc321c6650d7a 0x263c54388df1506 0x118402a87c711e6 0x1c4c4348715111e) (w 0x76c2d2871d12e2 0x8c4117812483b7 0x271426a842312c2 0x195c24c84e102e2)))) (q (q (q (w 0x1f2c19782430f86 0x1f142c880c507ce 0x1eec3a5843f199e 0x123421485fa8847) (w 0x13942ee83cb16fe 0x1f043a381370846 0x111c0278761087e 0x31466787c50e96)) (q (w 0x108e0d282b10f76 0x17ee1688261164d 0x1996421883f191d 0x1af63e384231a89) (w 0x112c0d9860514f5 0xb4416987250c66 0x1f142b18d55093e 0x1b86121838d0f8e))) (q (q (w 0x1acc0d98bb507d9 0x176439f87390bd2 0x172c2a1828c8e5b 0x244c49287050bae) (w 0x19c43398869108e 0x90c174866d0cde 0x271458c8d06851b 0x6cc53c8171029a)) (q (w 0x201602a8913124a 0x28841d782fd1261 0x201439c8c931a12 0x1cb414682d105a6) (w 0x16543e3838d0dc2 0x1f0c12183d50d7a 0x34ea146c055065e 0xb4468485291442))))) (q (q (q (q (w 0xba464985d70bb2 0x19c439587390eaa 0x1f1c1468d44871b 0x82c09c8032851b) (w 0x1d1c1d084b118ca 0x152c5e9854d0a16 0x1e9419787c30486 0x5ae1a2816a8067)) (q (w 0xbb44b18a4b1365 0xb440968241009e 0x21a443b856685db 0xbac4b1866d0a16) (w 0x95466b454d85a2 0x148c5c185ca8acf 0x159c2b8856f0a16 0xb4417687470796))) (q (q (w 0x1f2c2ee877d056e 0xbb63cb87a5051a 0x146434d829517f9 0x17743b084990efa) (w 0xa343e583cb09ca 0x1e5c2ee83cb18b2 0x126414687cb09ca 0x9645f88bfc852b)) (q (w 0x1a6c62c851b0a32 0x82c08242598932 0xc416c85531806 0xb3414a813504b2) (w 0x1d840ed87c30932 0x1f2c2ee83e709ca 0xc63cb87a5051a 0x1d84430807911d1)))) (q (q (q (w 0x1c9c04a80bf0a0a 0x1a2c09682410c1a 0xf1437689730e8e 0x1f3c02a83a10796) (w 0x5dc0fd807a80f3 0x18340da81b302a6 0x2a14413407b8bd2 0x1ec34586b919b2)) (q (w 0x17c44c186270c16 0x2a6c1ea80550f8e 0x2ff42148ae506fa 0x1d8409a869b091a) (w 0x8f467d407b90c2 0x1ae417686770bd2 0x1ec606843f104e 0x17743e38761026a))) (q (q (w 0x1f2c03c83d50f8a 0x1540968241051a 0x29fa03dc7970f4a 0x13246068bfd04aa) (w 0x25609b877d0d36 0x153c29f87830f85 0x116403882ed1672 0x1f2c03c85dd1932)) (q (w 0x1ec3a38137051a 0x1e943e787c50ec2 0x25fc25b41db8f2e 0x330c13180a90aaa) (w 0x2043e18069161e 0x32c5fe8ae50daa 0x3034214832901a2 0x76c235848d012a))))))) (w 0x1ec3a381370d36 0x1f2c2ee80790ec2 0x1f143cb87a5051a 0x7b8062))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11342266455),(2,11275493513),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(15,1613965),(19,532368624125949786526528667680),(20,7896026217644037103718),(24,9187519003928619810903),(25,911193994950519261018085793902),(31,609136625549358428175966994583),(33,609138438975003871658649239729),(38,1333091880732508167),(39,2751643665),(45,70124486732194071538958470),(47,11275468937),(48,1071984270166769830),(54,62871706577752443080212613),(59,8892321549808993599661),(60,72846267147480141373562921),(61,9187523507528247181399),(66,68009715161149554038136982),(67,7583481873),(68,127008962437301),(69,117659824562217),(76,2454448894162254709938827670462508),(78,1333197440761012262),(85,515036255277526834930159779856),(89,846764701010518156),(91,16644751540),(92,74357276780477000348590235),(99,1540278906819895303),(100,47282624061446),(112,812120706032076922696873132065),(118,1121523316177870989),(119,1126021967399051411),(120,8302021208908934291598),(132,1004423675800445068),(133,62870636590030026458628232),(135,1130535463906132167),(136,68007944116079295816859781),(138,436899197472735254),(140,1117016417478754424),(157,103367068710182269697507404),(158,1085497817693724804),(159,9076766473643772076103),(160,1121523315305283753),(161,210014103674967),(163,1966243),(165,208922578542661),(168,160531650773029),(169,160535408902181),(171,4706091014078297540169694620868744),(180,71335183677961894102401192),(181,8301967187706322870422),(182,117654522871849),(183,1026919682631049348),(186,1026920227353051177),(194,10847144907794660253702),(195,10847144912193109417990),(203,63478345025537145619336027051634671660),(205,544997134677360700),(206,819750800968704134),(207,27985109069),(208,1035923583082487942),(209,1035927981531652230),(211,616563661100781968573464903793),(212,886464203846024866999950450725),(213,8449455563656137850993),(219,62129320009825),(220,8458710684608312052084827916435478),(222,8120803398),(223,103911432953892),(225,56631359103031),(226,846776247694729353),(227,4058747619210361757718),(230,712783),(236,16846110909),(238,2150187974379703077300932383662086),(240,14362591353),(241,12819210398),(242,1612350795918647383),(243,229255758520380),(245,180326282944580),(246,1585320400316006417),(247,102266259734690),(251,25503989805),(256,130870204740245898366582796),(258,105016045478050),(259,9445818464106941382829),(260,990890885343649952),(262,72544109497576523545518213),(263,8560320698772861894829),(264,15906668685),(267,175929444130848),(273,594274089346039146732810502280),(290,6456837839248372891671),(301,89464421622465203263578118),(302,3252233),(305,72846562295392469364818062),(309,2400265),(312,8707709976289488437393),(324,454914142919532576),(326,136901278179415),(327,66523205255204),(329,846777897163538601),(332,25503309916),(333,105014636109975),(334,855785096552431766),(338,1589797059492626440),(348,1396149423549374486),(349,4990042282926429514367394291024006),(351,990890885612044428),(352,136355548889175),(356,1153058409375260853),(357,1108009767241474203),(364,5192913424614001442187910292619424),(367,131404458836150),(368,12819284126),(370,62129789771824),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(383,1261055727171272711),(387,13691822212),(388,15302434948),(396,101167217885353),(402,117661570228358),(403,126457663250566),(406,14965989431),(407,98963630628905),(415,12544263407213837139974),(416,508963389520142377),(417,1837526928123871308),(419,923326993851793540),(421,60480052535383),(422,932334193106534532),(424,84628718488134521171927072),(425,986377388634980484),(426,62129320009815),(427,65894242622850078675615876),(430,98964167598121),(433,47833453879334),(434,8191210155471317229710),(435,126941195970631135958433804),(438,14362632313),(442,8301967182756440096913),(444,7248240688),(445,3579091739247999860791),(448,25636249679),(449,596757225082717637036637208740),(450,25636233287),(453,1261038134985228295),(454,1891573973016830000),(455,1603343596663906372),(458,67103315912816914985115793),(460,8560320698774472663204),(461,70126220951342823417462991),(462,118209580818564),(468,15053052129185513554001),(473,495452590638030889),(486,1085494519158989007),(487,193520556802127),(496,119861130453138),(500,107606499464731793147068456),(501,75264524642111616764641415),(503,56630687752230),(505,7584145509),(511,999917878962077846),(514,779215654939140231),(524,459414446226857990),(525,9076811514592278274183),(526,7674638261117061832837),(527,131951194325124),(528,66528037609564),(529,1121496374853689385),(530,8523364137141049639047),(531,9224385468831423414431),(533,10330654116170405888055),(536,224868918812704),(544,23623114832),(546,436896997912608790),(559,1724939137335443543),(561,13691822217),(563,1040457422433755271),(569,180326685605921),(573,102762605791361158047367174),(574,616564265785066216123553464455),(578,3911137633425016062023),(579,66525151658025),(587,69823657410009289765150852),(589,15436906723),(591,62129319952471),(594,3910970982644469563415),(597,202317723697199),(598,1958009),(607,25636429871),(608,436873905618321416),(609,3800484181234002763814),(610,7584129041),(611,33854018585804027250196524),(612,67102135271651103913197713),(616,3449113),(619,208913987936333),(621,25502031949),(634,175929444237353),(635,9187559539626887987366),(636,72846340956972236466946222),(637,945856537733283987),(641,1860016885828075527),(642,15100969121),(643,15385061988517794136070),(644,170436315242534),(651,13429734148748914294828),(654,6936791021115155751046),(655,131957301805228),(656,69124845825540577917336708510818795561),(664,1031425482020004013),(665,13503521126143398363182),(668,229254953140260),(669,39881505377466680951602715807198593159),(670,131957436039342),(675,4888635188482085977067278801715369),(678,9445818460806794666016),(683,968375087236694163),(687,72846562344935913623519401),(688,62129319632937),(689,62129319673904),(690,63476924645320394569289697830724010006),(691,1085469776657268881),(700,237501088940082),(704,999917878962077875),(707,6510272567),(724,193520556802065),(725,1697913689065578537),(726,828761845359485025),(727,3910970982644335321127),(728,13135396887104307363880),(732,1121528813467656372),(734,170428262178854),(738,16846110906),(743,4169450599999676424224),(744,454914144463069225),(745,1711543786435616800),(749,609139043437913680623376449704),(754,3186694),(755,8560329705974398378119),(756,3547433),(757,517247809163369965166629039101440355303468),(758,14611532850164400504864),(759,1751958533056086060),(760,3317766),(761,436899197473046560),(762,3350534),(763,945855437886111891),(764,27985281116),(765,32439284269078),(766,107598309119371915970592839),(767,5050914272654343882950636123529376),(768,3547447),(769,8855482116403384385668),(770,25502294093),(774,3547409),(775,193520556818464),(778,153934379614230),(780,3514649),(781,3547417),(782,3186971),(783,262474421894949317127598194729),(784,3350811),(786,3252517),(788,3350821),(789,8121098257),(790,3252519),(792,3350823),(795,136901480063140),(796,3481897),(798,508963389050380326),(799,15053020597940136820812),(800,1860019635412680730),(801,115456326915335760632201292),(802,7674638263316085088398),(803,1842030525603495980),(804,1878034033922162714),(805,277330607474187983474303238160),(808,3350833),(809,1891544832804274202),(810,1751958535203831884),(811,247724370536218646),(813,3579082725450399875080),(816,1121528813467394217),(817,1769972933713313868),(818,1860034479557894166),(819,1824016129241759820),(820,224307217989731),(821,1842160270995808338),(827,3547457),(828,3252551),(829,25502253133),(830,3318111),(834,1481746407060275241),(835,3481929),(836,40878649520431437027892218338399928488),(838,222108194734179),(839,229254751731762),(840,1783483732595425356),(841,8781695141208258961583),(842,80273342496875),(843,756685010740740136),(844,1026900988382969956),(845,1153045214363517087),(850,8523409190731657134287),(851,1477242806694625348),(853,3514709),(855,463926292795129878),(857,3449175),(859,66527567855713),(861,32040076422541273759072332),(862,136901412946007),(863,963850593599782998),(864,819735405523927094),(869,34156213124709237045723168),(870,1932097572630167569),(871,1035908187637710950),(873,1008886589873487968),(874,98965845491844),(875,557135889458790364289495687303),(877,1783483730447679532),(878,6778667085),(879,3481957),(882,14832050236),(884,3449191),(885,3481959),(886,1085491219885858996),(887,2941239),(891,945820043848148899911497777198),(892,77682671420237203461447816),(895,8523220018653901873302),(898,3481969),(899,1121523316177961144),(900,3911142141423696658510),(901,1860040527677186103),(902,8855419053362740609158),(903,8855365009064680710278),(904,66524480405536),(907,8120926268),(908,9076870068535266418886),(912,8412544059460740776073),(913,1117012568181407864),(916,8560329707621384003716),(921,3137893),(922,8560329705973257527465),(928,15054263597484605030476),(929,1044962114592628775),(933,6308945975),(938,21475762221),(941,1031436478075805861),(946,86871217586308),(952,13135613059886421262413),(955,9076883578782177681577),(957,16108069005),(959,9076798001593970114583),(962,1080968925808935056),(963,208913585365052),(965,1108013067185864867),(967,195719848542244),(969,193520556679200),(970,9187518997881305768086),(971,12080980055),(972,7181353014),(973,25300533280),(974,131956831846521),(975,8892357587952733921380),(976,1121523865061089449),(980,8120664096),(986,208914457813083),(990,136349106503689),(996,75264524430412744175698053),(1005,123706333732904),(1008,1788117074863382550),(1009,131956831846511),(1010,1720563079983022159),(1011,100617462030469),(1012,522466313918402277334697787524),(1013,75264155630643656852258966),(1014,277331515939669825596911108140),(1015,1116972980930379896),(1020,25502195757),(1026,15533280033379619045417),(1031,188023401332823),(1035,14131845332305242234956),(1039,940911809411379065446141403217),(1041,10921787597705579905032),(1044,508960090381164566),(1045,101167217877125),(1046,9076653869361651949718),(1047,846777897163497605),(1048,188022797295638),(1049,95118830076058),(1050,187474316664924),(1051,4361173682034490242070852326752391),(1052,3416421),(1053,3023205),(1054,693278460674102777438173208608),(1055,3383639),(1057,3383607),(1058,247718872373968904),(1059,3416445),(1060,508962289740382240),(1061,59380138229792),(1062,454916894987231264),(1063,112713163833498),(1064,72845455256526777146785932),(1065,1071984270166614182),(1066,25636511847),(1067,8117549265122504097932),(1068,11437481281888174137366),(1069,3440734),(1070,51680737902630),(1071,62129185456176),(1073,1540282755446104086),(1074,105015374364819),(1075,208913383923781),(1076,3383679),(1077,3137917),(1078,846764701547389068),(1079,210013633912911),(1080,495449291633688608),(1081,1612349146651205702),(1082,8120573999),(1083,3129583),(1084,2891897),(1085,9150301218121834332280),(1086,1842126182913671176),(1087,508962289404756036),(1088,208914793406524),(1089,6510305312),(1090,495449291633590304),(1091,3383390),(1092,9187293780513253261425),(1093,75264155684703895750516887),(1094,4237628925241519202632264807957113637934866464),(1095,3416405),(1096,463922442357063727),(1097,208914793406556),(1098,3514721),(1099,62129319518240),(1100,3449173),(1101,9187491976835109216406),(1102,495447641896403014),(1103,1873550777474744352),(1104,1333122118241820708),(1105,1657386792527724561),(1106,693278462113128983364016463904),(1107,3137857),(1108,8120565792),(1109,62129319575584),(1110,7382368288),(1111,9187523506980571766953),(1112,3579082725450534387744),(1113,55531511889980),(1114,25503178860),(1115,135802304004277),(1117,9445746397711977652305),(1118,80273342496881),(1119,32039854985043497118449708),(1120,1153058408905760952),(1121,1153058408301519017),(1122,103366442524819),(1123,210014305050718),(1124,18857984032),(1125,105015844151461),(1126,100067638517847),(1127,8781695141206178586793),(1128,6789226074075533926550),(1129,9445854497302006636713),(1130,3449209),(1131,62128246087688),(1132,67103315980377507874783391),(1133,3383655),(1134,22817759300),(1135,22817841243),(1136,1819512527466643500),(1137,886464203956714344689783373892),(1138,3022958),(1139,70126220762169645747806343),(1141,131407076188334),(1142,7932924193449842884740),(1143,7932928714644005372054),(1144,4990042279903930425820394183606440),(1145,991319),(1146,27917778976),(1147,16846151855),(1148,414364154758316070),(1149,3129567),(1150,188023401308247),(1151,6493974569610130817105),(1152,9076816018189959184531),(1153,12986944724889638658080),(1154,8486511133005321789481),(1155,277332120402588647808677019694),(1156,1333121018059104264),(1157,72544109497576525961396384),(1158,66527232131113),(1159,6308945990),(1160,103915996954786),(1161,3449161),(1162,633898146196754211053176610961),(1163,3579082725450534092808),(1164,3579091732649788833800),(1165,3449143),(1166,3137847),(1167,477431043759636486),(1168,2793582),(1169,8855482116403384385732),(1170,3449129),(1171,846777897297813668),(1172,436900847075950624),(1173,436899746759016480),(1174,75262384554053699334561942),(1175,101167352160420),(1176,414376251064090632),(1177,70124486732194071404748933),(1179,277330608876325199904686833680),(1180,60480052191270),(1181,67102098387169056237207694),(1182,27985150012),(1183,62129185759302),(1184,1878060425020145732),(1185,9076626847213997514902),(1186,136901815623861),(1187,1107986675685302422),(1188,3514711),(1189,596759038729724023150615118005),(1190,2924873),(1191,66525822763076),(1192,981902380337037433),(1193,1121528813736173783),(1194,495452590638030895),(1195,1585329197751697440),(1196,21475762193),(1197,25636380759),(1198,1121523315305259177),(1199,77380144857964065150599372),(1200,131957435981998),(1201,7248248864),(1202,114859760175771108002570262),(1203,235851754487900),(1204,14564376673),(1205,25502294061),(1206,2891870),(1207,3121433),(1208,3514697),(1209,180325276237865),(1210,180324605132841),(1211,3911115115426879209543),(1212,9445854489602203369526),(1213,12617973923),(1214,186923755470930),(1215,92370050818182),(1216,277330608876325199904552574992),(1217,3252230),(1218,9076816018191838306482),(1219,180325276221481),(1220,8892402627796626964589),(1221,549700692219197857197966221462),(1222,77380144857964065150337196),(1223,180326685523976),(1224,101167217918125),(1225,9187491977934352736390),(1226,127558718431395),(1227,15302295621),(1228,14020034461058046738473),(1229,1657386792527724585),(1230,125356539945014),(1231,990895282853126277),(1232,72846082454832482526281868),(1233,1121500773102297238),(1234,2793753),(1235,9150598490336890331256),(1236,1121500773102297223),(1238,6510272582),(1239,66526963810396),(1240,25635987503),(1241,6174507040),(1242,1040454673789214919),(1243,162730942472230),(1244,1540353673946349638),(1245,74356907845604322250072159),(1246,4169428079254102523912),(1247,77379554463065167451390111),(1248,135802035544228),(1249,1121528813870391480),(1251,117658348609669),(1252,3121509),(1253,62129185456164),(1254,66524144730119),(1255,9076811514592278274246),(1256,2810153),(1257,1031448570488528965),(1258,9187550532977523703905),(1259,1121531559427874966),(1260,103366442524709),(1261,569516195697485668369336287366),(1263,4095641104608263618604),(1264,609126650177158998776142250116),(1265,8523224525002509770911),(1266,9224493560170953719986),(1267,108202661326193491427246103),(1268,7047444454062500708488),(1269,3440750),(1270,508966138299514948),(1271,1612380483202375778),(1272,1112515566226948150),(1273,1657386792527913008),(1274,77380144799408473029337248),(1275,9445746394416664912032),(1276,9445746396066469306528),(1277,9076870067985173766183),(1278,9076626847213795205143),(1279,9224227824150620029087),(1280,991326),(1281,846777897163235461),(1282,990895284665188511),(1283,126458199326803),(1284,72543444887801087123709993),(1285,1333122117302255623),(1286,124806919266468),(1287,8892371100950437871782),(1288,68010194893611054184792209),(1289,549698878387692532639506481292),(1290,67102098400679855119319182),(1291,508966138299416617),(1292,9150593988936689303702),(1293,1031425481885761669),(1294,9076626847213997645974),(1295,508963388580560913),(1296,3911128621276616572972),(1297,8523251547150365376687),(1298,8523251547150365401238),(1299,131951059410985),(1300,99135828323510070865362950),(1301,15237452002731239989271),(1302,67102172214685994126139542),(1303,8892371076208741654664),(1304,72846082459336082153635976),(1305,990895283188793477),(1306,995351048825208840),(1307,71939277558301698171330705),(1308,25502253115),(1309,68916889132204192324452512),(1310,463918595073040422),(1311,3911115115426744950790),(1312,732892543517668452320449716232),(1313,125355601207437),(1314,477427195468939270),(1315,881516073602662532766835114052),(1316,126037453499358650271760452),(1319,68915560935096890342219837),(1320,25636380763),(1321,9187586560124268249257),(1322,21475631152),(1323,184668477590741000),(1324,202326246514736),(1325,170427993702433),(1326,968371787091099795),(1327,118209647992979),(1328,11437828101946676273185),(1329,933481146750405785069199556616),(1330,62129185718354),(1331,187471430713385),(1332,123323420585954960200040480),(1333,544961945942654984),(1334,186923487027268),(1335,193520556793888),(1336,170429872791574),(1337,6308724768),(1338,1026918033095172228),(1339,13208332681418425950249),(1340,162730942472228),(1342,1121496924677283973),(1344,9187586561773535682741),(1345,180326685605929),(1347,27985223757),(1348,26642669591),(1349,3137817),(1350,32039854985043496178876453),(1352,25502244924),(1353,8120967216),(1354,3129451),(1355,9150431839006856904868),(1356,1116996073828974756),(1358,1657386792527716423),(1359,21476384800),(1360,25636462686),(1361,126034427818949366864511022),(1362,1396146124343336982),(1363,25502244956),(1364,9187514495383337353363),(1365,62128581353504),(1366,25502122043),(1367,454914145738424328),(1368,4503209977636230447764000377847950),(1369,1612345298225651719),(1370,13209309965288424726560),(1371,544994935452770372),(1372,59847953106111429574983815),(1373,66522601144328),(1374,1603340847884836932),(1375,1603336998922854436),(1376,1153058409375260841),(1377,217710416601166),(1378,1720568578212225056),(1379,131957436039359),(1380,108312969494662),(1381,13134536695175419764772),(1382,180326417072145),(1383,574474002033413920233933308063),(1384,1026940575633997924),(1385,33853834091349940271431696),(1387,84629271989551319101472809),(1388,89464421622465203532038185),(1389,972895727079120967),(1390,12684566620),(1392,23891632229),(1393,72845418376549429549342860),(1394,463926293131092009),(1395,277331515939669833294834925612),(1397,21475319840),(1398,1819512527466668073),(1399,9150598493085333971064),(1400,1720577375378989104),(1401,29058621472),(1402,53332622934048),(1403,6174498848),(1404,216195324652552200),(1405,25502916700),(1406,1153058408301519029),(1407,477431044363575365),(1408,1878063173799215172),(1409,238046415077384),(1410,9187550532977523581025),(1412,31133566403654604560826376),(1413,1531349229712056412),(1414,999917878961037335),(1415,7674638256168252850309),(1416,477432693631016966),(1417,828761849184616480),(1418,1824016129711661132),(1419,594281042772498319145079922838),(1421,1783483733065326668),(1422,3383406),(1423,1121495270845849694),(1424,68915708509054978114191514),(1426,1080983771162443888),(1427,270246217567698966),(1428,77380403053828803833544864),(1429,209460992016416),(1430,609136625549358428175966994566),(1433,15053002578593220976646),(1434,69823657410009289765077124),(1435,62870636662092569238446220),(1436,72845455265533977341075596),(1437,99517749035069),(1439,218256011231269),(1440,99143944944950097314693188),(1441,1477290084553752584),(1442,1153058409173934249),(1443,1842034377115516977),(1444,767554864691446076313067438124),(1445,13209345994085242626116),(1447,1107989974287311011),(1448,1477228511097069575),(1449,16846110911),(1451,66528037576796),(1452,557139212270719285252192338054),(1454,1013429776952729733),(1455,29319919527919614859411478),(1456,5050929127631403058307235876880481),(1457,75264081708555524902273188),(1458,1612350795918622799),(1460,8892375604550803300525),(1461,1396149423549374502),(1462,1085497268072390820),(1463,9445854497302611009720),(1464,1121526065091354820),(1465,52896666541324006669254792),(1466,3691814546196360548097185681571974),(1467,6752265023136403062824),(1468,160536013340709),(1469,609136019573626447386241253544),(1470,1121527164602982497),(1471,1153058409308528824),(1472,1121522215793647785),(1474,1035925232349929606),(1475,4888635188480499354405059534512278),(1476,210561845985288),(1477,123709890871443),(1478,991342),(1479,13429734148748914294845),(1480,1540278906820018231),(1481,4464589477637735579670),(1482,9445854497301805596841),(1484,23019135063),(1485,6510272534),(1486,231453372334148),(1487,8302034753247350751377),(1488,77380144799411771899379857),(1489,72241841050081336164081814),(1491,77379554463065167384281233),(1492,9076770979996205965462),(1493,4990064567963310287404147288637574),(1494,1153058409375654104),(1495,1153058409979633880),(1496,1153058409308528856),(1497,8302034751047790231645),(1498,1121523316176773159),(1499,9187564042126802657476),(1500,9445746397715736666272),(1501,75264192600716641195188359),(1502,1121528813937500375),(1504,9076784491345179041942),(1505,3210102802482377187336),(1506,115461603296707915851505758),(1507,18790662161),(1508,981897982156128310),(1509,8121098343),(1510,1035947774888738918),(1512,1108009767509909659),(1513,202317723713553),(1514,131957301805245),(1516,8117414157683505946764),(1518,1657386792661942313),(1520,8892253978219376681096),(1521,846764701211828357),(1522,9076798003793396162710),(1523,9187518980837935972488),(1524,3910957469646429954087),(1525,7932955736241568268438),(1526,126457663250599),(1527,8523224525002509721750),(1529,103366375415977),(1530,74357830281905344559308966),(1531,1540287703248683030),(1532,27985068109),(1534,119860593524916),(1535,1085493419445690537),(1536,3800276999705809043464),(1539,60479649857568),(1540,27985190972),(1541,62129185759326),(1542,9445818456959444689056),(1543,25502122029),(1544,999917878961578119),(1545,6510329888),(1546,8523409190731656716435),(1548,32040039493016630860300332),(1550,1507491),(1551,1603340847750594596),(1552,75264192533139553281425462),(1553,131956831281231),(1554,74357793388417197140197542),(1555,477413449425846278),(1556,71939646596753318401589398),(1557,8855477612800871088297),(1560,1008926177124515936),(1561,4464621029224144510998),(1562,999917878961954963),(1563,8560118009301034123397),(1565,549710667369995814319500083332),(1566,207265526022223),(1567,8560329705974398263431),(1568,13503521126143398363185),(1569,477431043759579142),(1570,1085493417432424617),(1571,981897982156013608),(1572,1040457421158785193),(1573,1603338098971279396),(1574,1071983720276615337),(1575,614084758006532751171349897336),(1576,3911115110478942543918),(1577,9076870068535266394247),(1578,1603343596529418276),(1579,53199193144132843315757192),(1581,1657386792192319536),(1582,14093776392558840594476),(1584,1085469776657326242),(1585,860288145685758111),(1587,549700692145365843807275499662),(1588,10920936392637465042952),(1589,14611352588530890686532),(1591,75264081699513687138377782),(1592,9224371956932157210771),(1595,819750800968704151),(1596,1826937),(1597,1319612968828518444),(1598,15034163287),(1599,1126035161940901971),(1600,8264965591174996852832),(1601,67102725612504056029503623),(1602,4990064567963310287404147288637573),(1603,109409527963689),(1605,3088478),(1606,3911115115426879152151),(1608,207263780880439),(1609,25636511791),(1611,3911128626225761320983),(1613,1720583986340569148),(1614,25502253147),(1615,1540353675020132434),(1618,77379554490089513927573649),(1619,12282257528),(1620,9150409306713055330424),(1621,209460656488470),(1622,14027366532),(1623,124809201172684),(1624,68010194893606652984156305),(1626,1107986675685154966),(1628,4564086902801810942032961501986949),(1630,574474000446768720772995268740),(1632,100066162040855),(1634,92368641335345),(1636,62870046294216368882516103),(1637,950363987329343654),(1638,3910957469646564196358),(1639,56630687752233),(1640,1333197440761012260),(1642,175925014896672),(1644,1477237308465381417),(1645,9261373541367915528358),(1646,27716755543),(1647,7047480489458133123112),(1650,940868585332058369225214287918),(1652,8121073758),(1654,609138438975003871658447847592),(1655,1112493574183149727),(1656,614092615175773992823112851606),(1658,10604380193),(1659,195720318345317),(1660,229255422992485),(1662,77379554481079565960872095),(1663,8302039254093500825732),(1664,9076820523440800456902),(1665,9076811514592278274198),(1666,210014305001551),(1667,1121523316177797284),(1668,3911137633424881721390),(1670,70126147164344535259332741),(1671,1121527164602982598),(1672,108209191496116882018402311),(1674,609133602681357510002217107588),(1675,1121528813870391512),(1676,4564077015905960722182135312597124),(1677,62129319673897),(1678,1121528812863414441),(1679,693320777726945331011150675976),(1680,8412679167448890220630),(1683,1711434385364459552),(1684,8302034751047588896913),(1685,841831266974953075290665500748),(1686,8121057340),(1687,126457864577158),(1689,6490633545776819385615621797781536),(1692,10939736161),(1695,8121057372),(1696,1013429776953016465),(1697,25502113852),(1699,209464213692517),(1700,616566985941744600120629583913),(1702,4169441597750438641705),(1703,34156250058730329390563372),(1704,123710025162932),(1705,77380440041898038435152040),(1706,27716886631),(1707,508963389252010016),(1709,7932933216593492828311),(1710,62129319895057),(1711,1108009767241400475),(1712,1085494519158907076),(1713,8191322758108935544991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141441f8c9f0919 0x265c2148cd90d02 0x17741ea80791a92 0xc43e287970f4a) (w 0x1f2c03d84eb0f86 0x1e5c3d28423051a 0x1e621c800e8063 0x1ee01885b90f7d)) (q (w 0xc43df8d51034d 0x341a04ac07b0f96 0x262c5fe8165060a 0x343c3498d03063a) (w 0x115c6ad8135092e 0x1c0c01987610a46 0x1c1c40284990562 0x1e94121809509c2))) (q (q (w 0x1f2c20485930efa 0xce01887bf00f6 0x2e439583d31739 0x2f5421480fb0b92) (w 0xbec00f83050a16 0x57c68384b10bfe 0x1e842c98135092e 0x25624c840909de)) (q (w 0x2e60c08183184d 0x158c49c82d105a6 0x115c04a87c50fc6 0x1f2c3e3877d0ec2) (w 0x13bc3d087bb00f6 0xc43df84090066 0xf0420d82ba82cb 0x309a0d3cd41078e)))) (q (q (q (w 0x69c2448429155a 0x24e439b8183108e 0x2543e287e310aa 0x164c3e3877d08ae) (w 0xcc27787a10f76 0x8e401887bf0812 0x91c3a38139047e 0x1d8403d87cb02ca)) (q (w 0x1f0c41a8b0a8067 0x125c03480fc812b 0x12246a081a701d6 0x1d843be8457026e) (w 0x13143a380950852 0x10242c980330f86 0xc43df807b0f96 0xce21f8af48063))) (q (q (w 0x1b1430088690371 0x107203dc6d10d8e 0xee43a382570266 0x26cc16980270742) (w 0x2bd421f84010ec2 0x4bc1ed85930866 0xca013c0310f82 0x164c1ce8be50866)) (q (w 0x9c01887c1025e 0x355c5d887c4804f 0x1f2c2f18433012a 0xc43e0812f004e) (w 0x2542f18b94804f 0xc43e084330a82 0x1d1c3668674812b 0x4bc11a825705de))))) (q (q (q (q (w 0xafa0b2c0310f82 0x162400b8ba917b2 0x69e0af83830396 0x68c30082450515) (w 0x17240d3873102e2 0xc140850b0a36 0x40c0838ba88347 0x12c400f8589020a)) (q (w 0x2ff421e81a3096e 0x2bdc0af80270f8e 0x1d844d982d3059e 0x1f2c2788165025e) (w 0x1f042198593012a 0xc1425b41038062 0x13c40af81030a32 0x40e2c980950f96))) (q (q (w 0xb4c45f89df12a9 0x2bd44d98af70892 0x10cc3e3812f1106 0x227a083c0310f82) (w 0x41c1d68a87025e 0x10cc3e281030f86 0x26ea081c0310f82 0x1f0418e8535160a)) (q (w 0x10c2083c5930062 0xf4c4be86ad0c36 0x68e01887c10866 0x18442fa85031545) (w 0x100405f84310c26 0x10cc2c987c30346 0x1f1c1a180310f82 0x14641828b708347)))) (q (q (q (w 0x41c00483590346 0x220c57a843f0892 0x2543e584f1004e 0xc43e084330b26) (w 0xc43e0812f0206 0xc409787c0812b 0x97410b85ec8207 0x19dc30d884701c6)) (q (w 0x41e4ab86d10d8e 0x68e01884330f81 0x1f0c68e88490f95 0x1f0404a87bb1702) (w 0x25608181a30062 0x40e68e85e31185 0x940078359123d 0xffc22482f7063e))) (q (q (w 0x220c59a84011552 0x1f1c3be839d15ea 0x9c04a81a30b26 0xcc01887c1025e) (w 0xc43e081a3025e 0x17644b3873c804f 0x68c01887c10067 0x245a0d3c43f012b)) (q (w 0xedc0978829161a 0x1e940d187cb00aa 0xc43e081a7004e 0xc2c533897c8373) (w 0x76e20083ff07a6 0x2fc06a8c010f75 0x1544cb876103b6 0x1e940d18593025e)))))) (q (q (q (q (q (w 0xc43e081a7004e 0x13943e284eb0f86 0xddc21e41b98372 0xf6c25984af0412) (w 0x16bc42241fb8b12 0x2fc06a8af70f76 0x1f0c4cb828903b6 0x15409781a30b26)) (q (w 0x1f043e381a70ec2 0x76e01387a50062 0x1e4c55685d31a65 0x19dc363872f0c1e) (w 0x68c356888f0d56 0xc43e087c7025e 0x245a104c0270f4a 0x7ec09987470772))) (q (q (w 0xc2c10483e505f6 0x356c20083ff07a6 0x1543b081db0b7e 0x1e940d381b9025e) (w 0x1f042c981a3004e 0x1f0404580278062 0x1af43df408b8062 0x22c3d28103004e)) (q (w 0x111c01940278062 0x22fc579873e8067 0x2cac3fc408b8bb2 0x3352081c2d30476) (w 0x22c0d3c5d9114e 0xcc216896d1206 0x40c223884d0f8e 0x6e601887c1025e)))) (q (q (q (w 0x76e66a88a712b5 0x148c5ee88050e05 0x7ee12183b716fa 0x225423683a30275) (w 0x1cf421684350d66 0x148c0a188710e72 0xa343e584e513aa 0x4bc3e387bf088e)) (q (w 0x2f1209dc0310f82 0x1f2c36284e510d2 0x1f040978b1f0c1e 0x1b1c3c941438062) (w 0x1b52105cbf90413 0x24b42ab8253186e 0x1df406a82ad0322 0x2a1c1a8421789ca))) (q (q (w 0x175c39f87370c36 0x1f0409787c70f76 0x19dc699423d8062 0x175c4d9873f05a2) (w 0x154144865b075a 0x8f42f382170f4a 0x1f2c27289d50a46 0x4bc3e388490602)) (q (w 0x50c3b084430892 0x91601887c10346 0x175c123c6f3102d 0x1f043e38259962a) (w 0x244c5a142898062 0x1e4c5fe86c9159e 0x1f041ac83ad05fa 0x1e9402a82590062))))) (q (q (q (q (w 0x50c3b0812f0f8e 0x1f045be852309c2 0x1f0c1e685410062 0x1e4c4524259848a) (w 0x1cfc39e861b112a 0x4bc3e387bb0bae 0xa3601887c10886 0x179c3b0821704b1)) (q (w 0x1f045be8523051a 0x1f0c27081430062 0x7ec3d24217848a 0x85c3e585e3168a) (w 0x1f0c5be8523051a 0xc43e08143048a 0x8e452a413b8276 0x2aac0838a890db6))) (q (q (w 0x211c55686d10cee 0x41e09789570d8e 0x1f0409781a31091 0x12643e181438062) (w 0x1acc3f042178276 0x45442687390d22 0x2fc22284470bb2 0x1f043e3877d0fd6)) (q (w 0x246208ac7bf0062 0xf6404583a3061a 0x6e40ed8103109a 0x1f0409787c7088e) (w 0x4543d280550062 0x1f0c01887c1025e 0x1f043df88cd0f7e 0x26c4177408b8062)))) (q (q (q (w 0x2a1c5518869022b 0x1b4436386c50cee 0x354a0dcc1a30f8e 0x81c2b78c6302ca) (w 0x8f20b2c1a30efa 0x76e29184cb1ac6 0x6e422083a102ca 0x10fc22484430ec2)) (q (w 0xc43e0812f012a 0x12643e184e50b12 0x159c0ed856e82cb 0x11041d083b90e8e) (w 0x110c3b081b913fe 0x254167843f0892 0x1f04097877d1366 0x13942c4858b0062))) (q (q (w 0x160c24c87c30346 0x864464416582ca 0x4bc3dd823d0862 0x358a0edc0310f82) (w 0x22fc0ed80d516c2 0x1d840dc87930686 0xb4c21f84490886 0x16d44d9809505a2)) (q (w 0x1f0409787c702ca 0x68c2c4858b0062 0x22c24c87c3004e 0x4ec24c82170f96) (w 0x358c1a78bec8117 0x248204ac5850b8a 0x10cc105897d13be 0x7c4168809518fe))))))) (q (q (q (q (q (q (w 0xa8c63182db1366 0x25621980d50542 0x10c209dca870411 0x76c3dd8aa30c26) (w 0x110c1a1809502cb 0x4ec57a843f0892 0x1df4219840b0ec2 0x1f0409780270f8e)) (q (w 0x1f1424d87c30062 0xc5430f40958116 0x196c1d085f50a9a 0x1124221834300aa) (w 0x6e6097813b15ea 0x6e43d282ad02c9 0x2bd422484430686 0x50c3e589970276))) (q (q (w 0x2542db85b50346 0x1f0409780270f8e 0x22c3e287c30062 0xe8c18788b0812b) (w 0x12c447847a82cb 0x4bc220865b0d8e 0x1a1c471897c8373 0x184430b888f11b6)) (q (w 0x76e24a86150c26 0x1b1c4ba813f08d1 0x4fe354888f0d0e 0x11ec18a802b0985) (w 0x5940ed80bf027e 0x25342d8413f825e 0x12c18a8629066a 0x1f1c46f847b0686)))) (q (q (q (w 0x4bc0b2813b092a 0x7220edc0310f82 0x15ac2da852313de 0x129c285814d0ae2) (w 0x1aa446d86df157a 0x13c412b81db0d46 0xee43a3813f0f4a 0x4ec0b281b90742)) (q (w 0x68c0a187cb132e 0x1f0409780270f8e 0x1f143e184950062 0x102c04a858d0116) (w 0x9a04ac0270062 0x742013c03118fa 0x311412984f908c6 0x178c468892d02b2))) (q (q (w 0x13bc1568ac101aa 0x1ec3c989de827f 0x17c203dc8830bf6 0xb4425241438182) (w 0xb4c146852f00f6 0x4fc3dd89b315ea 0x4bc3e3877d0ec2 0x22c3e280310f82)) (q (w 0x9c3df81a3012a 0xb4416989de804f 0x2bd422182891366 0x15448b83ad076e) (w 0x1f0409780270f4a 0x127404587c50062 0x2b9a013c1a3012a 0x1aac39785c9181e))))) (q (q (q (q (w 0xcac57a847b0886 0xc3c18a812f075a 0x17c425f88e080f7 0x1b1416882d310d2) (w 0x4fe09784411256 0xc5409f83b700f5 0xd0c28b8c9c80f7 0x68c03d41598dea)) (q (w 0x1f1c01887c1093a 0x22c3e28095004e 0x1f140e187be804f 0x16542c885930f76) (w 0x9e01887c1004e 0x1f32018c06f10a1 0x2cfa045c02711e6 0x315461e8ac303f2))) (q (q (w 0x1f1c28688931102 0x169438a88471072 0x25618080270f9a 0x8941368d0d0da9) (w 0x30ac2718467162e 0x3540c88499189a 0x6e609b80ae8347 0x68c0e1c0950f85)) (q (w 0x22c3df87cb0ec2 0x262425141a3834a 0x1c544a788390742 0x3545c382530b4a) (w 0x64426a84930efa 0x9c3e6830b0b32 0x127427388cf132e 0x103c20141db8ec2)))) (q (q (q (w 0x12b40ed420788ae 0x31320edc0270f9a 0x68c0ed87c3095a 0x9c3e6808b0f7e) (w 0x76e5c687cc8347 0x1f2a104c523004e 0x1f343d2820b86ba 0x56210bc0270346)) (q (w 0xbf40a986290702 0x6cc4b9833503e6 0x134c0b8830b0362 0x85c2a084df09aa) (w 0x17a4423886912e2 0x1c7c38a87130e3a 0x126410485a500aa 0x1f342cc87c70f86))) (q (q (w 0x82601381a30f4a 0x6cc23280910779 0xc6c016802f1576 0x195433c869d0bb2) (w 0x237c4ba837f0d22 0x17a418080551506 0x1c4c434888f0e3e 0x1c54543871d12e2)) (q (w 0xcbc25c87c70b4a 0x1762017c0270f9a 0xbc10440918826 0xbe04581a30f4a) (w 0xce433f837f0635 0x22e06f85f5066a 0x17220d1cbff0f85 0x21bc69385d315ce)))))) (q (q (q (q (q (w 0x19dc097843314de 0x21a438a88470e3e 0x168c38e88950e26 0x2acc0d1898a8413) (w 0x1df45e380c90a0a 0x236c38f861b0502 0xbc3e285a30e26 0x115c06a87cd11e6)) (q (w 0x68e3b08027016e 0xdd409b806d17f9 0x70436a81a30e8e 0x1bb415a818f0376) (w 0xf6c5f58cf10542 0x166c2c6858907ba 0x1d8401380b701aa 0xf4282812680db))) (q (q (w 0x1b4203816b064e 0x115c06a859b005e 0x1b63b08027016e 0xbec4cb8c450f49) (w 0x14445483350482 0x168c38e8971025a 0x157a0b5c0270f9a 0x12541f441a38a36)) (q (w 0x6940d187c3132e 0x56455686468347 0x2e341c0852f15a6 0x25cc243898f06b6) (w 0x9540d187a500aa 0x23ac0b587470796 0x20e43e384070616 0x1c4c4348715108e)))) (q (q (q (w 0x1f142d1871d12e2 0x9c05b85410f9a 0x23c20b5c1f10f82 0x6ee2c6859b056a) (w 0x23ac0dd8c610345 0xbc3e2877d0616 0x9c05b83db0dda 0x5443128ac28347)) (q (w 0x12544be8c4b1696 0x6945ff87c3132e 0x1d1a0ddc1f10f8e 0x26dc11a82410372) (w 0x236401b803b02e2 0x6ec3d282b513b6 0x16241ed86ed0346 0xb74631816b07a6))) (q (q (w 0x1f0422b806d05b6 0x223c38f85e90efa 0x1c4c46d87151072 0x1f142d1871d12e2) (w 0x3542cd87cd005e 0xee3b08027016e 0x2a1c575886f1119 0x211c38f86770412)) (q (w 0x1c4c43488db0e2a 0x1c7444a812f14de 0x15043e38a930b46 0x1f3401787c50076) (w 0x1f34017879d004e 0x112c2f5402f804e 0xee29685d903ee 0x261a036c64702b1))))) (q (q (q (q (w 0x2a242b240b785fa 0x110c01787bb0d22 0x9c3e687c7135e 0x68e1d680b682d7) (w 0x10cc4d7844902d5 0x296a0b5c0270f9a 0x1eec6938bf90aee 0x211c01387cd005e)) (q (w 0x21a438f860102d6 0x17342e481ff0e26 0x1f342d18715108e 0x5ae3e08433004e) (w 0x33b20dcc1ff05d1 0x137c24c84c7042a 0x1f0c291838905a2 0x2e340fb85d90336))) (q (q (w 0x150423087c715ae 0x211c38f861b0cee 0x168c38988690e2a 0x1efc3e28597005e) (w 0x9c3e687a511e6 0x98425241bb82d6 0xa1414581f3046e 0x6ec0bd88a118d2)) (q (w 0x18043dd87c700aa 0x1e942d1871f0bd2 0x6ee01387cd005e 0x5ec2d58b0d0515) (w 0x309a0f8c71f0c02 0x7dc0968aeb139a 0x1c7c33b8715108e 0x237c0ac41f38b46)))) (q (q (q (w 0x826361844f067a 0x191c12482d105d1 0x14b40f982090ca2 0x2e342ec81f70a5e) (w 0x15040b584610f8e 0xf9c3e281bb034a 0x21a438a8847111e 0x168c38f86770e26)) (q (w 0x9c3e6802f0f76 0x324430088588377 0x3142d18b8d0e3e 0x1eec01387cd0f7e) (w 0x6ee3e281bb005e 0xbbc0f9c0dd0515 0xe242638099043a 0x10dc21789068133))) (q (q (w 0x264104c1d7155a 0x21a40fb85d90712 0x1c4c33b8601108e 0x168c5c6871f0e2a) (w 0xbc2a087bb0f8e 0x6ec25c80270f9a 0x9c3e6820b0133 0x82e13581508377)) (q (w 0x1f2c0d284e30385 0x1c643e141c38132 0x6ec3d280950386 0x165c29180990f96) (w 0x9c3ce87cc812b 0x25401441bb8132 0xbc0dd84b9171a 0xa204ac0270f9a)))))))) (q (q (q (q (q (q (q (w 0x12e401387cd005e 0x37c15c86da8053 0x14442a1833704ba 0x1f1c35d8c9d0f0e) (w 0x14a4295816b08c2 0x1c54423871f0c02 0x1eec2d0871d12e2 0x280404c87cb005e)) (q (w 0x9c3e681bd07ce 0x76c01480950616 0x1f3404c879d004e 0xd844334027804e) (w 0x126426f8b688053 0x2561308648805f 0x4cc09280f31671 0x168c409409980fe))) (q (q (w 0x114c22c8ad082d7 0x117422d8ad08377 0x111c4318b268387 0xe7a0edc12f1732) (w 0x1b5c05740a38146 0xe405142178782 0x10cc1ea837a8147 0x2fc4d1816a844b)) (q (w 0x9c36488d516be 0x1f54631812f0c1e 0x10fc0378791044a 0x70c3f9843307aa) (w 0x5ae03881bb0ffe 0x3bc13780f913fd 0x2b440f786990b86 0x1e44040807f00fa)))) (q (q (q (w 0x5ac034807100de 0x85c5cd87fe81df 0x1a6406980350fe6 0x39c0f780bf15a2) (w 0x4941b2812701d6 0x1bc099879101de 0x3be0b5806900e2 0x1ffc06985870fe5)) (q (w 0x2bc1c883c1008a 0xb7c11382210146 0x1e4463187d503de 0x175c2838736808b) (w 0xf04225839f0a46 0xf542c387ff0e96 0x320c49d80d30fe6 0x20341be804503d2))) (q (q (w 0x943c88c630faa 0x4cc15e80fe808b 0x161c3ff843901d6 0x1bc0778c630faa) (w 0x28e0388ad10f22 0x143c1f2889906cd 0x310c4c183431586 0xe841e588110bea)) (q (w 0x28c0f78221015e 0x161c3ff874b089a 0x34c01a87f307aa 0x2b4420880eb0242) (w 0x4cc4068025008a 0x1f540b5807100c6 0x1e4403780ef18c6 0x333c00087ae808b))))) (q (q (q (q (w 0x336c6384063901a 0xb7c05783c1064a 0x2c8407c82d5040a 0x1a4038829b00ba) (w 0x202c2c88001016a 0x1a643c8880d00c6 0x23cc40987c300d2 0x1fcc3ea85870ffe)) (q (w 0x1a640738121019a 0x5ac0348133008a 0x1e4403780ef18c6 0xf7c16180bc808b) (w 0x45c56881ef0d32 0x46c040807f00fa 0x1c403480ef008a 0x1fca022c79100de))) (q (q (w 0x1c9452e886912b6 0x2e2c3ff85cd10ca 0x3ec07e82cf0852 0x114099808100fe) (w 0xe4c568406381ce 0x81420b80ad06d6 0x4843c880fb01fa 0x39c022813300c6)) (q (w 0x28e1e08b8a80c7 0x2b405181db0ffd 0x1f5407e87f3059e 0x32c06680b31426) (w 0x18c05f811b023a 0x39c02281330f22 0x28e16781da80c7 0x2e2c04084590249)))) (q (q (q (w 0x3f43f980a30ffe 0x2fc06580cd0faa 0x18c07380450266 0x2d648880268147) (w 0x1e44051811f00fe 0x21b403180e70266 0x2a5a031c0450266 0x28e13f8c110812)) (q (w 0x1f545d18ccf1015 0x1fcc47988130c6e 0x3a446580270146 0x4841cf87af040a) (w 0xd401c8057024e 0x2b405481bb0f22 0x10ec56880810782 0x2852051c1350872))) (q (q (w 0x1a6400c863701b6 0x1e440dd80ad1426 0x20409a83c10152 0x11421c843b15a2) (w 0x23cc409802707ce 0xe6c2b0880a81b7 0x14742d9858b0b1a 0xacc4088409137e)) (q (w 0x3542b38a030faa 0x4941ba836501ee 0x284c34c80590f5e 0x2a43c881bb015a) (w 0x2b4404081350782 0x3be02284390876 0x2a5c44d858d0a39 0x81407d8a030226)))))) (q (q (q (q (q (w 0x36c3f9802701de 0x2a434c801900b2 0x1141e080ad1426 0x6ec21c8ad10102) (w 0x28c3c881350876 0x277c26340a3808a 0x3be229842681b7 0x29c207cc4570ee5)) (q (w 0x2e1462b411b8c02 0x33c20f411d8342 0xd414e416b81ae 0x23cc3fa41bb806e) (w 0x76e256856c8387 0x1c1c10bc2af004d 0x8941588706844b 0x91613a8104847b))) (q (q (w 0x147c1bb83731a0e 0x7c08242598ef6 0x10ec183426b826a 0x12c4010827504d6) (w 0x1c1c2708499095e 0x14f463b8ba284d7 0x9640ef8ced09ee 0x12642c8813504d6)) (q (w 0x1d8c383822509c2 0x9665d885e3047a 0x9ae0978523180d 0x17743e9844713aa) (w 0x138424c87d104b2 0x27543e942599762 0x138424c85dd0aa2 0x77c29e8cec84df)))) (q (q (q (w 0xdcc13782898a3e 0xc745d88d070962 0x12642708003165a 0x9be12c82250b22) (w 0x9bc146c167004d 0xa5660a876284df 0x13543e981990d82 0x12642c889d519da)) (q (w 0x9bc112825909c2 0xc8c14a88888537 0x16442ed85e3047a 0x15041378bb109c2) (w 0x125a11ec22504b2 0xac43b182750212 0x7c18383710f02 0x1f742a884af0962))) (q (q (w 0x964137829b047a 0x1c1c5d884e10932 0x7ec3ee4225844a 0x7bc4888a04847b) (w 0x1e0409a82d90a6e 0x270c1588b690bba 0x102424c876309c2 0x15ba12cc2250fa6)) (q (w 0x10e45e440438086 0xdc43ad426f86ee 0x14d413784af0962 0xac412c84750086) (w 0x177411284e10b22 0x96624c87d31386 0x5a2137c4810085 0x147c18384b102ce))))) (q (q (q (q (w 0x66419283451246 0x33b426a84d303be 0x7c12241698932 0x1d2425784b10272) (w 0x1c0c2a58bd30a16 0x1f7424c8243100a 0x9640b485230f4e 0x164427087d30812)) (q (w 0x2dfc158822516fe 0x12bc3ad84b08333 0x1c0c2a5850b0876 0x6640138243100a) (w 0x148c3d387dd0932 0x1f4c204825902d2 0x6662c884e1044a 0x264c1188041024d))) (q (q (w 0xe5c4b08763158e 0x66423884830bb6 0x13842c8825902d2 0x411287d30812) (w 0x1f643e984090fa2 0x234c0134199844a 0x91627085910463 0x12c412cc15d004d)) (q (w 0x12640cc89d50aa2 0x1ca214ac24509c2 0x834013829b89c2 0x138424c82950b6a) (w 0x662112c225048a 0x89611287a7047a 0xb5411ec0e9109d 0x99c4c28bc91ac2)))) (q (q (q (w 0x14d429b8b6903de 0x1e042c882250ec6 0x138424c819913aa 0x111c4384225804e) (w 0x6644ea8523025e 0x8943e884e10932 0x4a0ccc1990866 0x222c3ca42259202)) (q (w 0x2260448026848b 0xc1400441998332 0xac61cb8992852b 0x162c39a83f90489) (w 0xab42c8829f053a 0x91627487a10322 0x2fbc0b58a7d004d 0x8bc4b087350b16))) (q (q (w 0x5ae15684e9048a 0x8bc0a382050525 0x32f215ac2ad048a 0x2f9c01a80a10166) (w 0x271c3c281e302de 0x120c1228147040a 0xaee2748ac10f42 0x2fbc15d811301fd)) (q (w 0x51c10282ad0b16 0x1e8423b8483048a 0x102c15a84e91582 0x8bc4b087350f42) (w 0x5ac2748199048a 0x5bc15e829282d7 0x32f406581e303de 0x30dc0e481cf006a))))))) (q (q (q (q (q (q (w 0x2fbc0c8814702d6 0x8bc4b087350b16 0xab42748199048a 0x29405080b282d7) (w 0x78c5f9816f17ce 0x8144e380d90f0a 0x3ea050c245028e 0x4340ab89e1002e)) (q (w 0x81405080cb0226 0x91402083f9028e 0x164427482ad0f42 0x1dcc4e5876a802f) (w 0x78c0b78279059e 0x72417a814d0196 0xab40a38017186e 0x10427482450322))) (q (q (w 0x5ac4678c2910a6 0x13a40cc82ad0322 0x28600087d0802f 0x13a42c885e30461) (w 0x2ce1ea8a64814b 0x162c13c40d98866 0x1024050410d987e 0x5e00b87d9014a)) (q (w 0xc2c21f83d307f9 0x10cc49f8c0b14ca 0x13a425c8c208143 0x124200bc017042e) (w 0xf1c4fb40a5878e 0x4e45d389f91792 0x13143a487d10812 0x1e9c01381750fa6)))) (q (q (q (w 0x1411141138faa 0x41422b82d710ae 0xf1c038843b0912 0x162401f40058272) (w 0xc7422a86a507fe 0x160028bc882af 0x12244ba83a10d09 0x10e44e784510616)) (q (w 0x143409c8157000a 0x13143a481130b66 0x9c0ba87d30812 0x5c3d38591133a) (w 0x1f440cc87d50fba 0x4b40328200800b 0x25ac081814f0e62 0x195445f860705a6))) (q (q (w 0xb941bc85290a56 0x10bc21b850d0486 0x66405987d480cb 0x1f543ec800500ca) (w 0x5c3d387dd0332 0x4e452785ca800b 0x143429088471282 0x1f5401383010fb2)) (q (w 0x1f4c1d283af0f4e 0x16441dd8749076e 0x143450b40b38332 0x1e9c0cc87d50166) (w 0x1600287dd002e 0x18dc13c814d037d 0x44e16986468167 0x1ebc13282ab0165))))) (q (q (q (q (w 0x334409c89e88167 0x288c27a8671124a 0x53452182cf1222 0x99431b82790e42) (w 0x9c05982ab028e 0x2ce00b80050332 0x53e4f189111289 0xaac13281470ee6)) (q (w 0x51c0a7416b804e 0x5aa0a7c2650556 0x9a059c0050166 0x1400b875f029e) (w 0x5ae0ba8026802f 0x5c1f3816f8332 0x102c2f18afc802f 0x2cc0028017004e))) (q (q (w 0x9c0a78768802f 0x160598017000a 0x1da200bc6dd0e81 0x1e344a2891113c6) (w 0x1f4c01382ab04ca 0x10ec21c80088167 0x6fe1648026829f 0x1427281e38bba)) (q (w 0x135c1de42018166 0xc342fa86a1040b 0x1cbc4ba8a8316a2 0x4b435486ab0d0e) (w 0x2ce448881048447 0x123422c8bc900e2 0x1a6c111897d0852 0x150409687490796)))) (q (q (q (w 0x1232117c3d50f02 0x25a118c3cb1372 0x8c43a48241074e 0x183441f890900ce) (w 0x25d434586810bd2 0x10a421b8ac3061a 0x4d402a83d50fb2 0x86c04940978c12)) (q (w 0xec44db8067030e 0xc3410280550482 0x1a1c397890912ea 0x1aa435585e90c1a) (w 0x25c4be8aaf0d5a 0x260c31786a10c12 0x8bc17f85f10bea 0xf5425c8763026a))) (q (q (w 0x19e2a087d500aa 0x25f44ba8b511621 0x184c30b888f0d0e 0x1e9c3e883d500ce) (w 0x267401388d3177a 0x8040cc87d50fb2 0x2cc00284e50bba 0xf540b540678b22)) (q (w 0x9c4ad81748127 0x24c1f286a310d2 0x1f5418080670866 0x337439240938332) (w 0x4cc20e86c0812f 0x1d8c52f802504ae 0xf3c1d08a450e92 0x4ec220897d0b52)))))) (q (q (q (q (q (w 0x225404b87d10866 0x1f64395872f1132 0x1b0204bc027025e 0xb3c41788c5021a) (w 0x25c01384330b9a 0x6643ea80930f4e 0x102c00284e500ce 0x24c3d384610282)) (q (w 0x24c3d3821700ce 0x77c127898c8127 0x118427288ae812f 0x2ce002809300ce) (w 0x1fcc059816d0f55 0x5bc03340b38332 0xaac1328b12821b 0x24c08687a5025e))) (q (q (w 0x151a086c0670866 0x29f43d0842505f2 0x155c00284e504ca 0x9c04982ad0322) (w 0x19a059c0b3021a 0x24c15585bf12d2 0x9c00284e50b22 0x25da002c0b307ce)) (q (w 0x15450b8bc3074a 0x299421784370a1a 0x213c3ad406787aa 0x244425784b117a2) (w 0x2da429b855103de 0x2fd2049c4990b22 0x6c37c40b3831a 0x164446987291892)))) (q (q (q (w 0x12c2086c4e10932 0x83414d41418aa2 0x15220b7c4e90932 0x2724449418791ca) (w 0x10c23a82d88333 0x126400282810b22 0x10e5d88b7f09c2 0x90c172852b1331)) (q (w 0xa1c5f4828a8403 0x83628689ec840b 0x291c013421b8602 0x8c6031841e845f) (w 0x3022122c3991a0d 0xa4e2198a49059e 0x211c1438c9319c9 0x19b4337884310d2))) (q (q (w 0x18044b2429b85d2 0x199435c866d0e4a 0xab61ea80c51722 0xd5a15ac0c50ecd) (w 0xc8c03042bb8012 0xb0e062804e857f 0x1d4214dc2430535 0x1c32161c7f30586)) (q (w 0x34843f842c9801e 0x201c53287fe859b 0x1ebc05087b685b3 0xa12050c3e702ea) (w 0x15dc32c86351482 0x200c00282d91602 0x14341bc80550602 0x201c12184e10ffe))))) (q (q (q (q (w 0xb642958d4c85b3 0x201c3ff824305ca 0x164405088030f5a 0x195a16cc4e112ba) (w 0x5d43d742db82f2 0xb6401342ed8ffe 0x5e41d2841885b3 0x1a1c4db8a8312ea)) (q (w 0xc0435686a90bd2 0x3643db43058486 0x20a206cc7ad0f5e 0x269407143258866) (w 0xc94408812f12fa 0x15406283d50866 0x1ffc1808066864b 0x3641928803100e))) (q (q (w 0x257400282d9059a 0x296206cc4e1004e 0x90c0338ae11076 0x2de464e40678602) (w 0x17a4397834314f2 0x24c435686ab075e 0x260c3138ac307ca 0xc4c02a85f50be2)) (q (w 0xf5402a8bc3061a 0x19d432f896485b3 0x2bfa192c005018a 0x25244188b910896) (w 0x20341ea8005018a 0xca439783248653 0x19c406824305b2 0x2c0a033c4e1000a)))) (q (q (q (w 0x2b0c4be86ad0446 0x2f0c18683131306 0x19c40e88110602 0x36423084e107aa) (w 0x19e02a8005018a 0x1062111c91b0409 0x1c1419b8bdd070e 0x19c433981791226)) (q (w 0x90c02a82ef15f2 0x2e2c21c82c8864b 0x5b43f943298876 0xb2600982c88657) (w 0xebc10088470a41 0xb9450b84ff0a52 0x80612183010a1a 0x4e4052432f8b22))) (q (q (w 0x19c4489808a814b 0x4b402782ef0182 0xb22045ca270eae 0x4e405289f9174e) (w 0x18044238964868b 0x1a2c34183578cee 0x2f9418580bf066a 0xd6e02a8451139e)) (q (w 0x2c941e380f90911 0x81207cc1391422 0xf9405f86ad0c02 0xc7422a83d307fe) (w 0x10a419485d10d4a 0x2074045835b01f2 0x164425c8301065e 0x28c244408b800a))))))))) (q (q (q (q (q (q (q (q (w 0x1d443b583c1026e 0x11541ff80bf010e 0xf1c5cf40f9863a 0x4b41dd8324865f) (w 0xc38780fc86b7 0x115c24b8d29008a 0x51c095876b0146 0xa0c334857886bb)) (q (w 0x134452280e30862 0xe94338867702f2 0xc941778af9075e 0x3e41ad875106ba) (w 0x22c40688110486 0x1419580550972 0x28ea07cc4e10117 0x3e2141c1e7059e))) (q (q (w 0x362033c0d900ce 0x9c4ae80670fb6 0x1ebc26287b681f3 0x9c4ae84e100ce) (w 0xd142d98282864b 0x1edc06c8b010852 0x3e427087af0602 0x9c4ae83250e8a)) (q (w 0x2a7419840f980ce 0xc963808683074a 0xd0c21783d714c9 0x14341928b41075e) (w 0x184c218867f0d06 0x1ecc00284b901f2 0x19c3d783010f6e 0xf9c013895d09c2)))) (q (q (q (w 0x27e45ae89be81f3 0x1cdc1928642868b 0x10bc21b828306b7 0xd142d9820d0852) (w 0x1d1422b84970a1a 0x3e4095812d0ebe 0x364230814707ce 0x1ebc18087b70f66)) (q (w 0x9c4ae84e100ce 0xa2c063818481f3 0xa0c29586590d62 0x18b41d085b3030e) (w 0x10fc56184890916 0x1ecc25c874b039a 0x2994214850d018a 0x13143a2813907aa))) (q (q (w 0x257400284e10f5e 0x19c3db80f90f56 0x19e013895d01b2 0x79c4b1868301c1) (w 0xe840c3852b1a12 0x299436e84290912 0x10fc0e683d50a1a 0x180a06cc74b0896)) (q (w 0x38624c8169190a 0x4cc07080d90f5d 0x10fc3af87451a52 0xa042c8874b010e) (w 0x1eac06287b70f66 0x10cc08340d9800a 0x1edc06c87ad01f3 0x27aa06cc0050f66))))) (q (q (q (q (w 0x16440b488050a46 0x41e12180050502 0x203416c82fd1831 0xb4c1688173020e) (w 0x90c14d82010cae 0x3144ae80d90b22 0x143a5844b039a 0x247a0c3c067004e)) (q (w 0xc4c2ed88110dba 0x61c40e82ad0616 0x16440e6874b0896 0x257406c80050502) (w 0x61e1ea8067004e 0x61c19581070ff5 0x19c013895d01b2 0xfe01f83fe81b3))) (q (q (w 0x41e0b382951a0d 0x279447b810f19d9 0x107c61d826907ba 0x55c0a38d03020e) (w 0x16444ae80050502 0x33b20c3c4991776 0x279408785c503d2 0x107c30182690692)) (q (w 0x1414085db0932 0xd2414441e98b22 0x7a40b381070962 0x55c5dd818707f6) (w 0x164424c85e30bb6 0x2eb44ae80050502 0x3f403483d0830f 0x8a0f4c0030e1e)))) (q (q (q (w 0xdbc02f810504ea 0x12240f4832f06d2 0x55c22b8329026a 0x16fc4ae80050502) (w 0xb6c2fa405f8b22 0x237c1d783a50686 0x14341828243142e 0x1ffc40187ad100e)) (q (w 0x115c68a42698972 0x51c60a80d300be 0x61c05080bf04d2 0x1644002895d07ce) (w 0x1d7c1f3808a8507 0x9a4141808b92ba 0x1405083e7017e 0x19c06c81870b22))) (q (q (w 0x3462050c02712ba 0x22c0ab847d00be 0xa045d681470bc6 0x25740c38591000a) (w 0x36401380670142 0xd0c1d1888480bf 0x19e4418431114a 0x4bc0338b1d0c21)) (q (w 0x73436e84848117 0x1eb41ea82ad0e96 0xb342c387ff1006 0x340401f40a1804e) (w 0x3661c486ba807f 0x2a1c43488df0bae 0x25d43418681111e 0xa0421f803f0616)))))) (q (q (q (q (q (w 0x10c201fc30107ce 0xdfc49b8343025a 0x244c46f89751506 0x1ce430d888f150e) (w 0xfc2ec873f0e6e 0x164440187ad0602 0x2a9452a403f800a 0x186454488430cea)) (q (w 0x22fc1a184310c22 0xb4c16884491636 0x4ec44189b315ea 0x1ecc09781578866) (w 0xbb401f8175030f 0x345c2a080a107ce 0x9c02f895d09ca 0x1dbc045403f800a))) (q (q (w 0xc1c24b83590143 0x2dc45b6814502ce 0x145be85230aa2 0x1d3a134c43f175e) (w 0x6c05f810b009e 0x2f942ad855d003e 0x59c08384b11a0e 0x10fc1e68499092e)) (q (w 0x345c13487ad0f1a 0x2ebc4ae859109ca 0x42e68b82690ed2 0xdc45b682750211) (w 0x125c28c80ed1ac2 0x2fc5e081071862 0x1804423876912ca 0x176439f87370cee)))) (q (q (q (w 0x345c3c688030f5a 0x25742c884e50b7e 0x42608583cd000a 0x42c084826b16f9) (w 0x2ebc0498b7c8213 0x42427285910f16 0x42e02f8027007e 0xab418580931a1d)) (q (w 0x42c3f888030f5a 0x2ebc01f81090f16 0x257402f84e51a2e 0xfe01380050b22) (w 0x1acc1458bb51721 0x175c39f87390c02 0x1cfa02fc005018a 0x3142eb805f0236))) (q (q (w 0x10ec03c405f800a 0x259415a813501fe 0x1cdc33b8601108e 0x1eac3fb85d70e7e) (w 0x7bc5e8800500be 0x148c29a85371756 0x16443c580050502 0x102c4e182af005e)) (q (w 0x9c24c84e1007e 0x1644137804280bf 0x138424c80050502 0x4f468340438bba) (w 0x17c00182750962 0x270c15780431756 0x9c00282810b22 0xfc20584e10932))))) (q (q (q (q (w 0x138424c82448087 0x279408785da80bf 0xd241f0805f04e6 0xabc5d5800b01c2) (w 0x1414084e10932 0x138415781690b22 0x164401380050502 0x2c093885680bf)) (q (w 0xf4563834901da 0x3841588041072e 0x11c40b785db02d2 0x17c5bf848308ee) (w 0xa042c8840b0086 0x138401f8027000a 0x10e0758c308083 0x2be202fc94b0a32))) (q (q (w 0x4ac02f88070486 0x8a43b481270252 0xfe41fb8171044e 0x343c26a8ced136a) (w 0x126400282810b22 0x4343d6805509c2 0x17e01f8409004e 0x25c419a830b0bb5)) (q (w 0xbec0a68a790c76 0x152c2858b710962 0x201c12188050e06 0x126400282810b22) (w 0x148c3d6805509c2 0x1da4488823c80f3 0x99c4c28c311ac2 0xbc1e6853703de)))) (q (q (q (w 0x12642c8805f00f2 0x1024013810d0f1a 0x96a020c041007e 0x1c9431982610ff2) (w 0x101c21f888710ba 0x25c0ce8c77004a 0xa040b884cf099a 0x2604541405f8b12)) (q (w 0x2a1c48988df12ea 0xc0439b8739111e 0x1a43908b7480f3 0x101c2da80d305f2) (w 0x134c2c5858900be 0x14140859100c2 0x9c52f84e5007e 0x223c5438d2a80bf))) (q (q (w 0x17c18583350d06 0x175c21f85230712 0x15418083e70bb2 0x1e43a787690256) (w 0x1ffc2a087ad025a 0x17e01f84091006 0x5c42c4877f1089 0x20f203cc06109a6)) (q (w 0x19dc30d8aeb19aa 0x10fc29180788127 0x25d42ec85d70616 0x40c049868b0e7e) (w 0x16443d6805500be 0x10243ff83011006 0x17e2728005007e 0xbbc3378a870d75))))))) (q (q (q (q (q (q (w 0xe2410484c70432 0x237c3fc85d90bae 0x1e635687310e7e 0x30fc0e7858b0389) (w 0x231441786d30326 0xbbc1758235059e 0xf9c25c80790cee 0x56c49940799006)) (q (w 0x297c12b88e70da6 0x1e409687690e9e 0x1504272805f055e 0xfc20487ff004e) (w 0x1eb427488d280bf 0x201c2c882010bc6 0x9c20487ff00be 0x21fa02fc041007e))) (q (q (w 0xfa03cc4370606 0x311a04bc05f0816 0x303421c895f0a6a 0xcb409c83cb091a) (w 0x3862ee84e5000a 0x237c5c880c7147d 0x18444478a87107e 0xcfa076c3d50c26)) (q (w 0x426189830d07aa 0xc341ea85f5002d 0x42435188690626 0x2f0c0fc820a802f) (w 0x25d441c8c5503ce 0x1ac418086b50d0e 0x4261ea80c507e2 0x8543a5844d0ded)))) (q (q (q (w 0x12e43db82af0632 0x1d12085c027000a 0x42c4e182af01c2 0x1cf446f89750212) (w 0x25244478a870d0e 0x5c1f886b10d6a 0x31401380ed178e 0x5e002830107aa)) (q (w 0x2a4412f814d1675 0x20e4423868f0952 0x140427e830107aa 0x3b639b85d681c3) (w 0x9c00b84ff01c2 0x315416789d8802f 0x386180883903ce 0x83421b842f06b6))) (q (q (w 0xabc4e187fb0a1a 0x1fdc0b683010f56 0x77200bc027002e 0xa2c14380c71926) (w 0x196435887370eaa 0x85418c40c78cde 0x1a3434782610c8e 0x2fe44b586670686)) (q (w 0x73422580c7108e 0xabc4e188110e96 0x203401384b9034a 0x31e1ea8005018a) (w 0x90c1c6896b0445 0x14062880d1022 0x1fcc42380c70f5e 0x10fc0518ba08213))))) (q (q (q (q (w 0x1dac3a581350586 0x1ebc00281090bba 0x2042084c7f3018e 0x244403f89a109ea) (w 0x28c0228105059e 0x38c3a8812b0ed6 0x4243378613178e 0x31406387af00aa)) (q (w 0x25c00b87910fe6 0x17c0208027000a 0x118463e803e802f 0xb2c4274041802e) (w 0xf3400783eb1222 0xbc0f78267130a 0x102c5be8537004e 0x164400b8461007e))) (q (q (w 0x27fc050405f8932 0x3c1ac805f0b0a 0x244429183cd000a 0xfc2058267130a) (w 0x9c01781ef08c2 0x126400b8b7d0a6e 0xb2c05e405f8b22 0x2cb41fa83f905ea)) (q (w 0x99c4c2810700be 0x14140859103de 0x9c017849909ca 0x118401f840b079a) (w 0x17e00b8b7d0a6e 0x5144ca83071a0d 0x17e272805f000e 0x17c0ba81870f5d)))) (q (q (q (w 0x1040028017004e 0xbf44898b4080bf 0x255c33f83430d92 0x4bc441842b0862) (w 0x61204bcd05076e 0x18c415c8b6b0182 0x8e411f8343117e 0x1b4417782eb0f26)) (q (w 0x25c30c861b0cea 0x220c42188691a0a 0x10c45344097825e 0xedc04b86110d8a) (w 0x4bc3d987b71106 0xe2c5998332812f 0x1b2430d89130862 0x1e4c1d682fd0da2))) (q (q (w 0x148c40e808b0676 0x5d402a8b7d03f6 0x9c25c812f012e 0x17c045c017000a) (w 0x307c3b540418082 0xbac285866f1072 0x231404f82cf0ad6 0x102c17c805b14be)) (q (w 0x7241198039029a 0x14dc51787c90926 0x6343bb80b3049a 0xabc2c88461007e) (w 0x104274812f004e 0x64c15f4039802e 0x16e27489d505f2 0x9c15780390631)))))) (q (q (q (q (q (w 0x5045be40398082 0x234c00b849902ba 0xe42748591004e 0x11842f140398082) (w 0x164401388d300bf 0x5c01c804109d2 0x102c52f805a8073 0xfc4ea8a0d02b6)) (q (w 0xabc274801708c2 0x14dc18c4041804e 0xe414082e10082 0x178c0028027055e) (w 0x9c2c884e911a6 0x22a020c01708c2 0x118401f840b07ce 0x5a02dc041002e))) (q (q (w 0x213c5db408b825e 0x27e1ed840a812f 0x894050c00f0575 0x12644f2809f012e) (w 0x5c230803f0b22 0xaf4013826700b6 0x25e01c82c5058e 0xbb43d9813b00cd)) (q (w 0x1cfc30d809702ea 0x148c29a82df0bae 0x141408461004e 0xe4020805b0116) (w 0x1ecc0ab4039802e 0xe45be817505da 0x22c0028461004e 0xfc63e80170082)))) (q (q (q (w 0x1722002c01708c2 0x220200bc2050a22 0x115c3f9403990d6 0x334200403f8ed6) (w 0x2884449404187ba 0x164c4e7405b908e 0x22e21d80a480cf 0x25fc034811d053d)) (q (w 0x26440688b7718c6 0x143bc8637128e 0x25e01382650b2a 0x3ac078809b01f9) (w 0x34a40f48c4716ee 0x68204dccb10912 0x9b415082a305ba 0x9a04fcb770d2e))) (q (q (w 0xaac01340b384ca 0x1ec418889ac817b 0xf1c0f440c7800a 0xf1c19481e8819b) (w 0x4cc1e581078782 0x42e2b38b0e8213 0x9a086c9f5188d 0x23cc3d5410f84f2)) (q (w 0x2bc587805c8237 0xa1c13080b8823b 0x1ae43008a3d0eaa 0x31418883d507e2) (w 0x1ba42fe88728253 0x1cdc39c82471072 0xb4c16889df0bae 0x2c54219812f1366))))) (q (q (q (q (w 0x10cc57a84430892 0x1e9c2ca89d6827b 0x9a0a0c0bf018a 0x12c09f41579346) (w 0x10cc00287b10f66 0x12c03d83328097 0x1e4c1d686c91226 0x1ec43d9813b05fa)) (q (w 0x275a025c433000a 0x1ec203dc59301aa 0x1e9c07c8005027a 0x1e943af807b0f66) (w 0x1eaa025c12f0096 0x9a03dc04b018e 0x34a462340c7928a 0xce209ec4571782))) (q (q (w 0x9a09fc029075e 0x584013415d85ae 0x5560aa802682c3 0x9a0b3c277004d) (w 0x20ac013416984f6 0x5d6416802682df 0x9a0c2c27d004d 0x20bc013418784fe)) (q (w 0x56e0ad8026838b 0x9a0e7c2a9004d 0xb5401341dd84ce 0x58e0b1802683cf) (w 0x9a0f4c927004d 0x18dc01341f99286 0x806501802683f7 0x9a102c991004d)))) (q (q (q (w 0x28740134209928e 0x86650d8026841b 0x9a111ca0d004d 0x2924013422594be) (w 0x8e653080268467 0x9a11ec721004d 0x26a401342459532 0x96e2988026848f)) (q (w 0x9a132c5f7004d 0x16b40134267925e 0x9ae512802684d3 0x9a137c8c5004d) (w 0x27040134273916e 0x9de68f802684eb 0x9a13ccafd004d 0x2da4013420f841e))) (q (q (w 0x6ae0d5802684f7 0x9a13ec94b004d 0x1f9c013427f91de 0xa2654080268507) (w 0x9a017c02f004d 0x38401342938526 0x9e0a0802681c3 0x5062eb80d90bb1)) (q (w 0x1c14389886915e1 0xe1419b429b8e36 0x27ec19b42a98702 0x32c35f42ab8366) (w 0x79c0c242af81a2 0x8a405742b183ba 0xad605a8139043e 0x44a15cc2230965)))))))) (q (q (q (q (w 0x1342f8411385a2 0x31ec5bc404d8b5e 0x206215ec50d0a22 0xafe40d880b0842) (w 0x1f543ee8199071d 0xa1c0c18ccc8333 0x18045c6852f0516 0x3032161c5a30e3e)) (q (w 0x15d453b42c7826a 0x472165c8db050a 0x2b2c29c42cd8796 0x316a16ac3011072) (w 0x12453542d78486 0x33dc6aa86d88093 0xe601c885485b3 0x6ba16dc17b1271))) (q (q (w 0x4dc24441af85ce 0xb860b1818485bf 0x171c1e78a5115cd 0x331450f874485db) (w 0x34c69780668607 0x34a409e8489188e 0x4e4508875f08ae 0x1ee43a284090b26)) (q (w 0x127c2cf8bd30f56 0x1ce446a85250972 0x10cc3d6873b0e0a 0x231c39b88470b9a) (w 0x1e9c4488b48827b 0x1ecc087825f0166 0x1e9c05c863c860b 0x18043d98305017a)))) (q (w 0x1cdc423896b0e7e 0x1ee409e82cf05a2 0x231c39c88d50b42 0xa262ca8288827b) (w 0x6e611f81b90a95 0x12e4a9804b0f59 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11342266455),(2,2040039),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(11,940928125777350735484460277782),(15,1613965),(19,1121488672030785559),(20,25501999173),(23,132506655170733),(24,8892267487368991350926),(25,6510313559),(28,62129320009788),(29,7748821399742993130755808440279116),(31,1026944425064693846),(32,9076798002144061153427),(33,8265069198705975058528),(34,1026908135946821732),(36,544961945942654983),(37,9187564042126064156712),(38,1002820896242780487871822659625),(39,2751643665),(45,1032476148829575912613690589228),(47,17248944225),(48,1071984270166769830),(49,1026908136081072228),(50,508965038787895337),(51,9187491979034535583942),(54,7707592979996658606206504201994284),(59,8892321549808993599661),(60,62129185636429),(61,136900472741928),(66,68009715161149554038136982),(67,7583481873),(68,15504023735),(69,1153045214162165905),(72,25636347995),(73,15975357779632495861792),(74,1878034033922203674),(75,616549756904086673528496201768),(76,596754201993243226928542113937),(77,326708461284722066600467968358975397830696),(78,1333197440761012262),(79,4990042270533722166513554712199208),(80,981900731069595794),(81,8412728729034420265060),(82,9445746396616225038481),(85,515036255277526834930159779856),(89,1499315),(90,12685000866),(91,180325276295209),(92,3911173646277572657191),(94,16711622839),(99,16711647415),(100,47282624061446),(102,4868335444392711068527954956001413),(108,33551602636447383093428300),(109,277332119812184743360990658604),(112,229260523348069),(118,3407982),(119,1126023616599310495),(120,8302021208908934291598),(124,62129521303607),(129,55528357437472),(131,72543851153051213502750853),(132,1013424825794961541),(133,596749969941091719748711989381),(134,42540184482970700091045944135030931496),(135,12617973938),(136,68007944116079295816859781),(137,224857241919534),(138,210028196126752),(140,1117016417478754424),(141,117659019452456),(142,62870636630567370907304070),(148,11806425172213035098167),(157,55531847393312),(158,8117324059298920906792),(159,1711548185891676168),(160,14093789906657197342796),(161,27179540503),(163,1966243),(165,208922578542661),(167,123709890871429),(168,160531650773029),(169,160535408902181),(170,11611218085),(171,136901949841558),(172,1010273924142281803141539790892),(173,11342749829),(174,1548461),(176,11611185285),(177,15369347237),(178,3800466178930859606048),(179,103366442500260),(180,12349489316),(181,125350835830825),(182,117654522871849),(183,12349448325),(186,1107989974287310998),(194,12617924772),(195,12617973924),(203,63478345025537145619336027051634671660),(204,72543961711887125242740790),(205,544997134677360700),(206,819750800968704134),(207,27985109069),(208,1035923583082487942),(209,180326417145897),(211,51680200957984),(212,886464203846024866999950450725),(213,1031427681109983345),(215,10920747233755862958113),(219,62129320009825),(220,1657500592316989485),(221,855785096552194183),(222,8120803398),(223,140754200363191),(225,126458199482470),(226,103366442426501),(227,4058747619210361757718),(230,712783),(231,12416639145),(236,16846110909),(237,9445818463005818880121),(238,1532083),(240,14362591353),(241,1121528813937500343),(242,1612350795918647383),(243,1548475),(244,103366442541220),(245,180326282944580),(246,1585320400316006417),(247,102266259734690),(248,113949449825943250681651241),(249,170427993604129),(251,25503989805),(252,1107986675685122198),(253,16711606436),(256,103366442164357),(258,12349489325),(259,614092616651671162300564496534),(260,135252279746710),(261,24191940468745),(262,1107986675685253270),(263,1044961022799397037),(264,15906668685),(267,16711622825),(268,125906430869637),(269,7584129116),(273,15235219620),(274,14429708435),(279,107606942578450010838106180),(280,72543961608327426376499300),(281,15385431335365560205380),(284,1396219249584168993),(286,1026921882056982665),(290,136352059687076),(291,136901949841543),(300,15369314469),(301,125906430910637),(302,3252233),(305,72846562295392469364818062),(306,115459056910483),(307,12349530276),(308,101163190755425),(309,1040435979876753558),(311,12617973907),(312,8707709976289488437393),(313,16577429688),(314,16577396900),(315,84633883999871254749511688),(316,140754200232119),(317,1085495068914892973),(318,72846562344937014544752822),(319,968375087236694166),(321,12282306693),(324,136904768684215),(326,15369281669),(327,66523205255204),(329,1878102206462042180),(330,1031444175261311109),(332,25503309916),(333,207265525784624),(334,855785096552431766),(338,1589797059492626440),(340,210028733259784),(341,54504352029562670621589363097424175112),(342,477429393955151913),(343,7896030709700805820502),(344,1532068),(346,68009752050129703917461640),(348,1044961020786180260),(349,8043730788922128744582),(350,4169455111295751012389),(351,9150666050929645371484),(352,136355548889175),(353,4464589504026752942102),(355,9445818456959444689055),(356,131956026753228),(357,124833028320445410427871270),(358,596755107506917222046277681286),(362,229254952886308),(363,1657386792192319529),(364,62129655570533),(365,60480052191273),(367,68010268698602297355395217),(368,125906699305133),(370,62129789771824),(374,63477776484241734258815853703830413356),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(383,1261055727171272711),(385,6198754589242070589480),(387,13691822212),(388,15302434948),(402,1873559574641500228),(403,126457663250566),(404,131956496638158),(405,125358687567913),(407,8302034753247350726801),(416,508963389520142377),(417,1837526928123871308),(419,923326993851793540),(421,60480052535383),(422,932334193106534532),(424,84628718488134521171927072),(425,986377388634980484),(426,62129320009815),(427,15976758427154892791830),(433,47833453879334),(434,8191210155471317229710),(438,14362632313),(442,8301967182756440096913),(444,7248240688),(448,25636249679),(450,25636233287),(453,1261038134985228295),(458,67103315912816914985115793),(468,15053052129185513554001),(473,495452590638030889),(486,1085494519158989007),(487,193520556802127),(503,56630687752230),(505,7584145509),(511,999917878962077846),(514,779215654939140231),(524,459414446226857990),(525,9076811514592278274183),(527,131951194325124),(530,8523364137141049639047),(536,224868918812704),(544,23623114832),(559,1724939137335443543),(569,180326685605921),(579,66525151658025),(587,69823657410009289765150852),(591,62129319952471),(597,202317723697199),(607,25636429871),(608,436873905618321416),(609,3800484181234002763814),(611,33854018585804027250196524),(612,67102135271651103913197713),(616,3449113),(621,25502031949),(634,175929444237353),(637,945856537733283987),(644,170436315242534),(651,13429734148748914294828),(655,131957301805228),(665,13503521126143398363182),(668,229254953140260),(669,39881505377466680951602715807198593159),(683,968375087236694163),(688,62129319632937),(689,62129319673904),(691,1085469776657268881),(704,999917878962077875),(707,6510272567),(724,193520556802065),(725,1697913689065578537),(727,3910970982644335321127),(728,13135396887104307363880),(734,170428262178854),(743,4169450599999676424224),(744,454914144463069225),(754,3186694),(756,3547433),(758,14611532850164400504864),(759,1751958533056086060),(760,3317766),(761,436899197473046560),(762,3350534),(764,27985281116),(768,3547447),(770,25502294093),(775,193520556818464),(778,153934379614230),(780,3514649),(781,3547417),(782,3186971),(784,3350811),(786,3252517),(788,3350821),(789,8121098257),(796,3481897),(799,15053020597940136820812),(800,1860019635412680730),(802,7674638263316085088398),(805,277330607474187983474303238160),(809,1891544832804274202),(811,247724370536218646),(816,1121528813467394217),(817,1769972933713313868),(818,1860034479557894166),(819,1824016129241759820),(820,224307217989731),(821,1842160270995808338),(827,3547457),(828,3252551),(829,25502253133),(830,3318111),(835,3481929),(836,40878649520431437027892218338399928488),(839,229254751731762),(842,80273342496875),(843,756685010740740136),(844,1026900988382969956),(845,1153045214363517087),(851,1477242806694625348),(855,463926292795129878),(857,3449175),(859,66527567855713),(861,32040076422541273759072332),(863,963850593599782998),(864,819735405523927094),(869,34156213124709237045723168),(871,1035908187637710950),(873,1008886589873487968),(877,1783483730447679532),(878,6778667085),(882,14832050236),(884,3449191),(885,3481959),(887,2941239),(895,8523220018653901873302),(898,3481969),(900,3911142141423696658510),(901,1860040527677186103),(904,66524480405536),(907,8120926268),(913,1117012568181407864),(921,3137893),(929,1044962114592628775),(933,6308945975),(938,21475762221),(946,86871217586308),(952,13135613059886421262413),(963,208913585365052),(967,195719848542244),(969,193520556679200),(972,7181353014),(973,25300533280),(975,8892357587952733921380),(980,8120664096),(986,208914457813083),(990,136349106503689),(1005,123706333732904),(1010,1720563079983022159),(1012,522466313918402277334697787524),(1014,277331515939669825596911108140),(1015,1116972980930379896),(1020,25502195757),(1031,188023401332823),(1039,940911809411379065446141403217),(1041,10921787597705579905032),(1049,95118830076058),(1051,4361173682034490242070852326752391),(1052,3416421),(1055,3383639),(1057,3383607),(1058,247718872373968904),(1059,3416445),(1061,59380138229792),(1066,25636511847),(1069,3440734),(1070,51680737902630),(1071,62129185456176),(1076,3383679),(1077,3137917),(1082,8120573999),(1083,3129583),(1084,2891897),(1085,9150301218121834332280),(1086,1842126182913671176),(1088,208914793406524),(1089,6510305312),(1090,495449291633590304),(1091,3383390),(1095,3416405),(1097,208914793406556),(1098,3514721),(1099,62129319518240),(1102,495447641896403014),(1104,1333122118241820708),(1105,1657386792527724561),(1107,3137857),(1108,8120565792),(1109,62129319575584),(1110,7382368288),(1113,55531511889980),(1114,25503178860),(1117,9445746397711977652305),(1118,80273342496881),(1119,32039854985043497118449708),(1120,1153058408905760952),(1128,6789226074075533926550),(1130,3449209),(1131,62128246087688),(1133,3383655),(1134,22817759300),(1135,22817841243),(1136,1819512527466643500),(1137,886464203956714344689783373892),(1142,7932924193449842884740),(1145,991319),(1146,27917778976),(1148,414364154758316070),(1149,3129567),(1150,188023401308247),(1151,6493974569610130817105),(1154,8486511133005321789481),(1155,277332120402588647808677019694),(1156,1333121018059104264),(1157,72544109497576525961396384),(1158,66527232131113),(1159,6308945990),(1161,3449161),(1162,633898146196754211053176610961),(1163,3579082725450534092808),(1166,3137847),(1167,477431043759636486),(1168,2793582),(1172,436900847075950624),(1179,277330608876325199904686833680),(1180,60480052191270),(1182,27985150012),(1188,3514711),(1191,66525822763076),(1192,981902380337037433),(1193,1121528813736173783),(1194,495452590638030895),(1196,21475762193),(1199,77380144857964065150599372),(1205,25502294061),(1207,3121433),(1208,3514697),(1209,180325276237865),(1211,3911115115426879209543),(1212,9445854489602203369526),(1213,12617973923),(1214,186923755470930),(1217,3252230),(1218,9076816018191838306482),(1219,180325276221481),(1221,549700692219197857197966221462),(1223,180326685523976),(1226,127558718431395),(1229,1657386792527724585),(1230,125356539945014),(1231,990895282853126277),(1232,72846082454832482526281868),(1235,9150598490336890331256),(1240,25635987503),(1241,6174507040),(1243,162730942472230),(1246,4169428079254102523912),(1247,77379554463065167451390111),(1251,117658348609669),(1253,62129185456164),(1256,2810153),(1257,1031448570488528965),(1263,4095641104608263618604),(1264,609126650177158998776142250116),(1267,108202661326193491427246103),(1272,1112515566226948150),(1273,1657386792527913008),(1274,77380144799408473029337248),(1278,9076626847213795205143),(1280,991326),(1283,126458199326803),(1284,72543444887801087123709993),(1285,1333122117302255623),(1287,8892371100950437871782),(1290,67102098400679855119319182),(1291,508966138299416617),(1292,9150593988936689303702),(1296,3911128621276616572972),(1300,99135828323510070865362950),(1301,15237452002731239989271),(1302,67102172214685994126139542),(1304,72846082459336082153635976),(1305,990895283188793477),(1306,995351048825208840),(1307,71939277558301698171330705),(1308,25502253115),(1314,477427195468939270),(1320,25636380763),(1321,9187586560124268249257),(1323,184668477590741000),(1329,933481146750405785069199556616),(1333,544961945942654984),(1334,186923487027268),(1335,193520556793888),(1337,6308724768),(1338,1026918033095172228),(1339,13208332681418425950249),(1340,162730942472228),(1345,180326685605929),(1347,27985223757),(1348,26642669591),(1349,3137817),(1350,32039854985043496178876453),(1354,3129451),(1359,21476384800),(1360,25636462686),(1362,1396146124343336982),(1363,25502244956),(1366,25502122043),(1368,4503209977636230447764000377847950),(1370,13209309965288424726560),(1371,544994935452770372),(1372,59847953106111429574983815),(1375,1603336998922854436),(1377,217710416601166),(1378,1720568578212225056),(1380,108312969494662),(1382,180326417072145),(1385,33853834091349940271431696),(1388,89464421622465203532038185),(1389,972895727079120967),(1390,12684566620),(1392,23891632229),(1393,72845418376549429549342860),(1394,463926293131092009),(1395,277331515939669833294834925612),(1397,21475319840),(1398,1819512527466668073),(1399,9150598493085333971064),(1402,53332622934048),(1404,216195324652552200),(1405,25502916700),(1412,31133566403654604560826376),(1415,7674638256168252850309),(1418,1824016129711661132),(1421,1783483733065326668),(1428,77380403053828803833544864),(1435,62870636662092569238446220),(1436,72845455265533977341075596),(1440,99143944944950097314693188),(1443,1842034377115516977),(1444,767554864691446076313067438124),(1445,13209345994085242626116),(1447,1107989974287311011),(1449,16846110911),(1451,66528037576796),(1452,557139212270719285252192338054),(1454,1013429776952729733),(1457,75264081708555524902273188),(1458,1612350795918622799),(1462,1085497268072390820),(1463,9445854497302611009720),(1465,52896666541324006669254792),(1467,6752265023136403062824),(1469,609136019573626447386241253544),(1474,1035925232349929606),(1476,210561845985288),(1478,991342),(1479,13429734148748914294845),(1480,1540278906820018231),(1481,4464589477637735579670),(1487,8302034753247350751377),(1489,72241841050081336164081814),(1497,8302034751047790231645),(1500,9445746397715736666272),(1502,1121528813937500375),(1507,18790662161),(1509,8121098343),(1510,1035947774888738918),(1513,202317723713553),(1514,131957301805245),(1518,1657386792661942313),(1520,8892253978219376681096),(1521,846764701211828357),(1524,3910957469646429954087),(1525,7932955736241568268438),(1530,74357830281905344559308966),(1531,1540287703248683030),(1532,27985068109),(1540,27985190972),(1543,25502122029),(1545,6510329888),(1548,32040039493016630860300332),(1550,1507491),(1553,131956831281231),(1554,74357793388417197140197542),(1555,477413449425846278),(1560,1008926177124515936),(1561,4464621029224144510998),(1562,999917878961954963),(1566,207265526022223),(1568,13503521126143398363185),(1569,477431043759579142),(1571,981897982156013608),(1573,1603338098971279396),(1575,614084758006532751171349897336),(1576,3911115110478942543918),(1577,9076870068535266394247),(1579,53199193144132843315757192),(1582,14093776392558840594476),(1585,860288145685758111),(1587,549700692145365843807275499662),(1589,14611352588530890686532),(1591,75264081699513687138377782),(1596,1826937),(1600,8264965591174996852832),(1603,109409527963689),(1605,3088478),(1606,3911115115426879152151),(1609,25636511791),(1611,3911128626225761320983),(1613,1720583986340569148),(1614,25502253147),(1618,77379554490089513927573649),(1619,12282257528),(1620,9150409306713055330424),(1621,209460656488470),(1622,14027366532),(1623,124809201172684),(1626,1107986675685154966),(1628,4564086902801810942032961501986949),(1632,100066162040855),(1636,62870046294216368882516103),(1637,950363987329343654),(1639,56630687752233),(1640,1333197440761012260),(1642,175925014896672),(1644,1477237308465381417),(1647,7047480489458133123112),(1652,8121073758),(1655,1112493574183149727),(1658,10604380193),(1660,229255422992485),(1662,77379554481079565960872095),(1663,8302039254093500825732),(1668,3911137633424881721390),(1672,108209191496116882018402311),(1677,62129319673897),(1683,1711434385364459552),(1686,8121057340),(1692,10939736161),(1695,8121057372),(1697,25502113852),(1699,209464213692517),(1703,34156250058730329390563372),(1706,27716886631),(1710,62129319895057),(1711,1108009767241400475),(1713,8191322758108935544991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696086 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee4025880f0f55 0x1edc46a86b30b46 0x1d7a09ec85b027a 0x28043dc423f81a6) (w 0x4f609e87b1000a 0x14182cb8d0f71 0x1a9c3db430d8a46 0x142c257827d05f6)) (q (w 0x168c38e89711a7e 0xc34269830b0112 0x143dc85970932 0x327406c43198866) (w 0x4f43d981bd171a 0x1c54423850b07ce 0x36600287b90b3e 0x362196c3a50a91))) (q (q (w 0x1264269830b0632 0x11c05540d98b2e 0x25c419883350776 0x8a43db85a50e3a) (w 0x1ee40ce8689043e 0xc2c26a8c53000a 0x84656808909a6 0x12bc25882fb003e)) (q (w 0xc342cb849901b2 0x97c159810e8043 0x22fc33483d70d1e 0xe2416782d10226) (w 0x2e3464d896b1926 0x4f424e87b30c0a 0x19dc26f87b70972 0x21a438a88470e3e)))) (q (q (q (w 0x1ee401085a70e26 0x1c4a010c089000a 0x106c19340ab9aaa 0x19e2c9840900ce) (w 0x2e7c1e383c1188e 0x1ee42048bd30e8a 0x1cec46a87050b3e 0x1ec429285d70e72)) (q (w 0x1eb403d830481b3 0x1ec4292843f01b2 0xc1206cc13d0042 0x14bc06c87b712a6) (w 0xc12186c0210f62 0x1ec01087b10a5e 0x260a182c30d0f5a 0x34fc28b81bd062a))) (q (q (w 0x10dc2098c5c837b 0x44c36d86f5037a 0x1c4c43482d105a6 0xe242eb430d8b3e) (w 0x10dc0fb831995ce 0xc3469687870e2e 0xc1433b884710d2 0x167c38f87150e26)) (q (w 0x3643db804b0f72 0x1ec409e849d0f66 0x12e08d80218042 0x1c945fc873d0075) (w 0x149435889490cda 0xc440e38bf70cca 0x143d880c507aa 0x1eac02587b9093a))))) (q (q (q (q (w 0x26a01dc13d0042 0x16d404b409b826a 0x143d883030136 0x1eac3af81350a82) (w 0x1ee4010807b0f5a 0x25e09e843f0096 0x3ac04dc06f01f9 0xf045bb8c470992)) (q (w 0x25c2468109078e 0x143d887790606 0x1ec3d6875f026a 0x843d5804b0f72) (w 0x78a010c13d087e 0x1e9c01087b709d6 0x1ee403d87ad0076 0xd3c03340218096))) (q (q (w 0x86424b403b800a 0x2b740d5404b8b02 0x19e01084290006 0x34c0418ba3073d) (w 0x12c23a80670d2e 0xacc3af8135044a 0xf3418e80890f6e 0x23cc3d584550ef2)) (q (w 0x10ec21c8c470f72 0x20c558404b8042 0x11d423c845501a6 0xa3456e824480cf) (w 0x1d7c11280670d2e 0x10a421d8439188e 0x1ee447987ab0042 0x23842978b8c80cf)))) (q (q (q (w 0xf740678406812f 0x942f840d98b36 0x303c04b80d90d2e 0x19c56e8245051a) (w 0x23cc3d584550f66 0x167c38a8847155a 0x311c3dc804b0f62 0x84214843b0872)) (q (w 0x1a5c112875e8097 0x19e56e8245051a 0x23cc3d5804b063e 0x10ec21c8c470f72) (w 0x19a025c0210852 0x19e3dc80210852 0x25e18f823f07fd 0x1eac22a804b00ce))) (q (q (w 0x10e462387b911e6 0x25a025c0210876 0x145a033c4550812 0x310c64e8c0f0252) (w 0x223c42383e505fa 0x1ae435886f30cee 0xc441ea8b910be2 0x91c12d8cde812f)) (q (w 0x1eac04b87a7017a 0x1de43d9802500ce 0x10e4623837d093a 0x1ec401084290876) (w 0x27c3af4067800a 0x165405980bd0432 0xa2a04fc067000a 0x27c3d380970306)))))) (q (q (q (q (q (w 0x9c5fb86b90c02 0x12743d987ab07aa 0x10ec21c8c4706fa 0x10a402580050f62) (w 0x2ab405c40278042 0x19dc4238755012f 0x215449c873f0e6e 0x1ec43d387b30a4a)) (q (w 0x1a5a04fc7b7000a 0x2cc05e8c350432 0x11542048953013e 0x10a40258067004e) (w 0x8421d8439188e 0x2d5c69382ec804f 0x211c4348895025e 0x7fc38a87130e3a))) (q (q (w 0x1ecc38b8d3f0b46 0x1ee40108429093a 0x8601387ad00f6 0x28e42558c3d00b5) (w 0x1c54423850d12d6 0x169c013c71b0e0a 0x12e3d980210f5e 0x143d883f30f5d)) (q (w 0x12e02587b90042 0x223c29c8a6d1519 0x169c28985150e2a 0x1ee443c8d3f079e) (w 0xc043d9807b0866 0x1c5202dc0210f5e 0x143dc85a7150e 0x2ada033c0210f5e)))) (q (q (q (w 0x843d783010a26 0x311c3ed89f480f7 0x1ee42ee803b0812 0x1edc03387b100f6) (w 0xd6402d87ad0096 0x4d4163810c80cf 0x12c3db85dd08ae 0x16c3d684090076)) (q (w 0x1894635407b8ebe 0x19c3d9815111c6 0x1c4c46d8b4b111e 0x7f438e8971092a) (w 0x169c38a88391896 0x1ec3dc8301156e 0x16c203dc0210f5e 0x15cc1eb83430c52))) (q (q (w 0xce41bf898e813f 0x7f404f820b01b3 0x1ecc2b9878f0946 0x19c01087af0602) (w 0x1c744b887151072 0x1ec400287b90b4e 0x1fe4105409f80f6 0x1c5401087af108e)) (q (w 0x1ec400287b90b4e 0x1fe40a840fd80f6 0x3f406c83430c52 0x19c18087b311ba) (w 0x1ebc38e8971108e 0x169c38a888f0042 0x1ec3d880050f72 0xc6c0168bc681b3))))) (q (q (q (q (w 0xb65618ad30cf2 0x236046808f05e1 0xef4046802d131d 0x198c33c869f1682) (w 0x1c7c30d86771586 0x223c46e871d12e2 0x253a016c5a70e2a 0xb5401683850702)) (q (w 0x1ecc04f83e501b2 0x843d7830107ce 0x223c033805b0096 0x169c38988690e2a) (w 0x1ec3d880050f72 0x2d2c12e8ac2805b 0x1a1c37583e5066a 0xf5435886b5111e))) (q (q (w 0xd0a025c311092a 0x112c22686dd0cd6 0xc04188804b07da 0x143d883d50f66) (w 0xb43d588f30f72 0x3292010c0210f5e 0x145e6402d88b2 0x2b84406404b8e46)) (q (w 0x13602688e080b7 0x31429281c7093d 0x234405a810e80cf 0x1ee0e780b30f46) (w 0x1ee03d82831951 0x35c0ca82dd17d5 0x1b6c37a81bc811b 0x27e16885c70226)))) (q (q (q (w 0x179206cc05314ad 0x23cc3e840fd8182 0x4366aa86328213 0x2d8a08dc913130d) (w 0xeec451412984b2 0x1ea408a8112827b 0x4c40f68a6f0686 0x1c4c434871f0cee)) (q (w 0x4c62d1871d112a 0x1b20cac1d10041 0x964010406d97f2 0x6f63778a768357) (w 0x21ea0e3ca530041 0x48e093812300fa 0x175c093c389098d 0x143fa41d18bb2))) (q (q (w 0xa7c0c480b483c7 0x7b60e780b3169e 0x10dc38988690281 0x23cc38b85a3085e) (w 0x4bc3b441fd8ede 0x1d3447987588417 0x9662ca8208847f 0x7dc15b852f184d)) (q (w 0x5d410682e3171a 0x9421280d70eda 0x1c7c33b876f0166 0xa0e2d18715108e) (w 0x1c7c2f489b70041 0x99215bc1710b46 0xadc0e2876507ba 0x996479876704fe))))))) (q (q (q (q (q (q (w 0x9940678be30ec9 0x33d409582e3058a 0xb9c16788f30ece 0x29a132c46103fa) (w 0x33c3b280690402 0x994106822d0442 0x118409581fd059e 0x23cc3b3828319ea)) (q (w 0x26840138772814f 0x9963b5876f0452 0x10a40a681af0e2d 0x7144cf81870042) (w 0x8640348265016a 0xa7c06781710eca 0x17a414180a702ea 0x23cc2d187670e3e))) (q (q (w 0x33d43ae812b0166 0x29c2cd81e0814f 0x7465c823e814f 0x23cc35f812d0032) (w 0x167409580d10196 0x4ac63c8a2c803b 0x6bc372801c835f 0x9d460e82cf016a)) (q (w 0x762cd80a704e6 0x1afa0d7c8f3055d 0x44407d41c591e6 0x1fea07dc0690402) (w 0xb3c05a88811672 0x1fcc631817501f6 0x2cc10c816f00d2 0xdc66441118f12)))) (q (q (q (w 0x1bc13786bf03c3 0xa8c1068c63016a 0x211c08882af02ea 0x23cc2d187890e2a) (w 0x177c24541118166 0xb24194840d08a6 0x4441e083c70796 0x29c2ce812b047e)) (q (w 0xa3a088c12d003a 0x1fa40f48021029a 0x2d40b789e11ac6 0x5d4106817118c6) (w 0x115c1128cb504fe 0x29c00e811101aa 0x4bc3a7401d8166 0x9546aa8806814f))) (q (q (w 0x109441b87131002 0x1bc09786d30b46 0x32d40ba8c6302de 0x2cc2cd80d5044a) (w 0x4b4053820b0256 0x23cc3f84111803a 0x74088812f03d3 0x4bc12c8808803b)) (q (w 0x2dcc14f4111803a 0x1a463180b50032 0x1654102810f02d2 0x4bc3c688091902) (w 0x82c09680a70222 0x6600e812b0166 0x1a458789a1020d 0xb3420f410780fe))))) (q (q (q (q (w 0x3440c4821f020e 0x2a2088c07f0196 0x1ec10c8069047a 0x16540778ca9134e) (w 0x44414f8ccb0af6 0x2a605982dd00fe 0x19842c78b5316f5 0xbdc17c80050b2a)) (q (w 0x3ec6548353083e 0x32c06880b3016a 0x43a054c0a9194e 0x4a43b540fb8166) (w 0x1db433087730072 0xd408e4039800a 0x346c3b983cb015e 0x8b411080390042))) (q (q (w 0x143b6812b044e 0x1dcc1d089bc806b 0x1d9c166811d00aa 0x1db405f8765019e) (w 0x2d7201cc021000a 0xe458789c70076 0xa7c0f6821f0452 0xb3c05a8035048e)) (q (w 0x16543ae80b301f6 0x4ac00c80a90eea 0x5343574035803a 0x1d4c10c81fb0ea2) (w 0x32c002874d002a 0x33d43ac80d501a2 0x2cc05f8035025a 0x9643ac4035803a)))) (q (q (q (w 0xe601a801d025a 0x1fba054c03504b1 0x318c05a816f04de 0x1fba07dc7a305ba) (w 0x6845c284fb020e 0x9ac14e807b0afe 0x9ca03dc0fb02ea 0x5d414e81bb056a)) (q (w 0x191453a816681f7 0x318c05a825b080a 0x3c44d380fb05ba 0x1e8c03d800300fa) (w 0xd401c80a90eea 0x4ac059801d0032 0x6619e844e8007 0x172464e84370281))) (q (q (w 0xd61af80b6803b 0x237446f814b0f21 0x25c400e80350282 0x1c74447884710d2) (w 0x1e8c2d187150e26 0xbd46b1403587ce 0x1e1a01cc2bb0012 0x1d40828141059e)) (q (w 0x17641ac843b068e 0x2d6404d839480eb 0x115c06a843901d6 0x2d4631808480f7) (w 0x2144c5409b82ba 0x584122408598c6 0xe41a6809b010a 0x1e6422b807500f6)))))) (q (q (q (q (q (w 0x354112828107ce 0x20c18f82628073 0xbec46e407588ae 0x50421d83c500ee) (w 0xf6c5fc80a100ef 0x1e6422b8d6307a6 0x216447828107ce 0x3ac007835900ed)) (q (w 0x1d4042803d0242 0x148c01c808d1316 0x89406a80b3171a 0xa041f3879908ae) (w 0x267a01cc847111e 0x2b8c03e805d029e 0x9540ae80310162 0x115c1ca806f0796))) (q (q (w 0x1c4c4348038807b 0x1e6401a85a30e2a 0x2f4097828107ce 0xc0e780210256) (w 0x1e6401a803d0eb2 0x2f4095828107ce 0x4b400181cf0042 0x5744cf4035825e)) (q (w 0x1fba01cc1230992 0x2ce405a899f03c2 0x46401c8aef00e2 0xf2c05982a706ea) (w 0x45c08c81008073 0x1bc12a803115c6 0xf2c16e8c63016a 0x1c459c81ee807b)))) (q (q (q (w 0xe4577803119de 0x1fbc654812300fa 0xe601e83cb133e 0x1fc4d0807115dd) (w 0x1761e580b50132 0x20465483650215 0x10ec08c8aef06ea 0x39c07f40758796)) (q (w 0x17403a803900ef 0x47a01cc759007a 0x267c0e281af00fa 0xdd4007403d80ee) (w 0x1c40e2805d81a2 0x267c01e80eb020a 0x1bc082403d80ee 0x163a01ec03d18c6))) (q (q (w 0x47c00982f7052e 0x1c40078caf03b2 0x41c22c845301e6 0x93c04c807f1342) (w 0x2cc0ae80b518c6 0xa4409040718796 0x42c17a4075824a 0x318c07380e900ba)) (q (w 0x204131803100ea 0x1764291843f12a2 0x168c3898869171a 0x1c401e84390876) (w 0x2f409680390796 0x8fc01a812b0006 0xd40968003017a 0xe41b687a28073))))) (q (q (q (q (w 0xd600180bd006a 0x2ca403a807d00f5 0xe605e80eb08a6 0x2941e38cfd0819) (w 0x2f419480390592 0x80c1224039828e 0x3d420680ad072a 0xf0403a848f01ee)) (q (w 0xe422c8081005a 0x177c0a381cf0256 0xe600180bd006a 0xf63a980890ea1) (w 0x2f744cd84bd0942 0x123202ec973130e 0x334402e83a118f2 0x177c0958329013a))) (q (q (w 0x1c744b8871f0bd2 0x842d0871b0e0a 0x1d6401a8757039e 0xc05e812d0072) (w 0x1c6095881e80bb 0x266c292850d0079 0x17422c807117ba 0x1c5438d88470e0a)) (q (w 0xe43ac87570b42 0x8405e80350bbe 0xd60968003039e 0x2004044890d0ffd) (w 0x201c01085250a86 0x2e3405e8809039e 0x4bc01a80bd1012 0x9c3ff40398006)))) (q (q (q (w 0xe44f988010112 0x90c2d0871b0e0a 0x200c0e78021100e 0xc05e80351012) (w 0x28044044039825e 0x4bc00180bd006a 0x17650585f0807b 0x76c41983c90085)) (q (w 0x5742e4850b0426 0x4ac12a806f15c6 0x3c1e480308087 0x40436980eb00fa) (w 0x2b8c0218429133e 0xe540ae806f04aa 0x211c2f0878d044a 0xf421f85a10e2a))) (q (q (w 0x4ac09680a70072 0xc05e80351012 0xd440481e9025e 0xd60978003017a) (w 0x223c3b788df0281 0x2a1c479871310d2 0x27a01cc5a10e2a 0x7dc00e81fd0a5e)) (q (w 0x1c7c33b876f171a 0x1c4c4348715108e 0x2243b688f30b42 0x1dd409780390ed6) (w 0x7601a8003017a 0x1dac04488550ed9 0x1c4c434801d004e 0xd43ba876f0b42)))))))) (q (q (q (q (q (q (q (w 0x2d5a001c003017a 0xc1a00ec7df0866 0xd61798027932a 0xdfc18a88dd123d) (w 0x223c4b88987066a 0x16941ac87150e3a 0x843678055060e 0x1fbc01a84ed09be)) (q (w 0xbec34a841f12a6 0x1a0c66c40398612 0x107c2758026807b 0xe435f88f30f46) (w 0xc22013c30905e6 0xc2420f84eb006a 0xe61678184806b 0x5242cf87151812))) (q (q (w 0x1fbc01386d31592 0x1b4a013c2f3006a 0x354157403582d6 0x1be09680a68087) (w 0xb203ac43b065d 0x13f43f6402d826e 0x1ee297895480ef 0x2b9a03fc4ff120d)) (q (w 0x13f415e408589fa 0x266041853a811b 0x8204dc4951a21 0x1bac34381a90002) (w 0x312c24e805b0d6a 0xf545fb86b11072 0x13c401040018602 0x27e1288020813b)))) (q (q (q (w 0x82050c2530041 0x13bc01040a582aa 0x2a62768020814f 0x82056c4e30041) (w 0x95c01040b789ce 0x3a6126802081cf 0x82078c24b0041 0x15c010405980b2)) (q (w 0x3ce0ad802080af 0x8207ac1cf0041 0x62c01040f78312 0x4060c6802081f7) (w 0x82083c1930041 0x57c010410b8322 0x45e0e080208223 0x8208ec18f0041))) (q (q (w 0x724010411f842e 0x860e580208247 0x682092c1a50339 0x6941594129834a) (w 0x5260d284f2828f 0x22a417581f51725 0x10c1038d62829f 0x23ec0f841558b36)) (q (w 0x1b3c2d2871310d2 0x166c476840282b7 0xbdc17a815b0d82 0x156445a848c82b7) (w 0x12d41e581370a16 0x115c120814d002a 0xbe420789b71142 0x17a43b2815b004e))))) (q (q (q (q (w 0x169438a88470e3e 0x1b3c0bd84eb0fde 0x1b0420f80a909be 0x56c47d8d6282b7) (w 0xbd42d2871310d2 0x107c27587ef05ee 0x534259415b8eca 0x17a401382f91142)) (q (w 0x1b020afc5a50e3e 0xbdc17a815f02aa 0x16743b2815b07ce 0x358c21f8ce882ab) (w 0x134c291822b024a 0xbd417c859709b2 0x1b3a0afc15b05ee 0x5563b2815f02aa))) (q (q (w 0x5540afc1ab0965 0x5560ad802705f2 0x56c01382f902bd 0x358c04986c082c3) (w 0x212c2e4843f0e62 0x4bc17b82f50d2a 0x58421980550982 0x12cc618850b029a)) (q (w 0x5543f78953095e 0x107c01382f90eca 0x56c1a68353068e 0x56e054815e82ab) (w 0xbaa0b0c1450965 0x27f42614189825a 0x2dbc34c83010002 0x1b040598595017a)))) (q (q (q (w 0xc4420f85dd199e 0x20c5c0050d9e 0x6fc34c86c1018a 0x17740c5809d02b6) (w 0x1b3c17c8027083e 0x161c360418b800a 0x1b4c20f809d0512 0x6360c583e70816)) (q (w 0x1b0434c84eb0511 0x102c0c68ccf15ca 0xf9c00286cf083e 0x1fbc0c586d30866) (w 0x358c65a82f48317 0x183c21f876501aa 0x1a6418082930d8e 0x47c01382f902b6))) (q (q (w 0x2ef43698593025e 0x1afc3f7841f013a 0x32d417b418d8316 0x10c436080d5031a) (w 0x184c3638a6f0686 0xc043b281650526 0x1b4c219812f0276 0x47c0ad8bbd0d32)) (q (w 0x9c20f8695013a 0x164c00286cf05f2 0x5963f7818b0d7e 0x107c0aa84eb02c1) (w 0x1afc3f782f9004e 0x177446041618316 0x1afc05e8035031b 0x5840b2818b083e)))))) (q (q (q (q (q (w 0x24543b240358fde 0x1774095812d002a 0x5ac3698409083e 0x62c35f816102ca) (w 0x33fc1ff40158fde 0x130c1858409017e 0x1afc0b586d30602 0x5ec0b086990316)) (q (w 0x1436780350d82 0x5442281650fde 0xd4360817b00aa 0x1fbc00286cf02ca) (w 0x32740ff8d42802b 0x17c45fc88e10282 0x11841f386950a5e 0x9842bb8715108e))) (q (q (w 0x1c7c30082850bae 0x542d2871310d2 0x14cc0e98158806b 0x2fe420c86fd131e) (w 0x322c1c480350bea 0x25c414285770bae 0x1c74300884710d2 0x169438f87150e26)) (q (w 0x22f434a88450182 0x1a6201ac01507ce 0xc2c26f8161931e 0x107c2cb84dd09aa) (w 0x56c0b0416585f2 0x594367817b097a 0x2e3438e852312e2 0xbe4013841f0b46)))) (q (q (q (w 0xd601a8171002a 0xbdc0a280390f51 0x166c00a8cff080e 0xe601a86c10166) (w 0x121a0a2c5a70029 0x32d434c80f50296 0xe418582f5131e 0x211c4b880e3017e)) (q (w 0x1c7c38a871d0c36 0xd4360859b028a 0x26c43254035802a 0x1fe40a5c8a90073) (w 0x1a6445e869515d6 0x107c01382f902b6 0xd402a8051002a 0x1c54423871f0cee))) (q (q (w 0xd60a2871310d2 0xa2c130821d03a1 0x7dc06e82c3050e 0x1c7c3008677171a) (w 0x1c4c4348715108e 0x1a5400186c10b46 0xd601a8015117a 0x56c028c2690d31)) (q (w 0x1b4c17c8027083e 0x5520a2c015006a 0xf9c0a2816b183a 0x5520a2c0350da6) (w 0x51407a816b1a72 0x5401a86d307ce 0x5142ce8146828b 0x260c2f64145802a))))) (q (q (q (q (w 0x1adc04dc09b156a 0x5140ad8699025e 0xbe4013841f0d2a 0x1c7c30d86770866) (w 0x1c4c46d8715108e 0x5401a86d30b46 0xd402886d2804f 0x1e6a028c027002a)) (q (w 0x5544bd82cf025e 0x1b4c2d1802700a2 0x52013c015006a 0x9e01386bf11e6) (w 0xd63b580630ea1 0x14607381391461 0x164058406380d2 0x2052035c06b013e))) (q (q (w 0x7ba04fc821000a 0x52050c0a101d2 0xec009800f0012 0x17742ce8bb913ea) (w 0x149c19640158812 0x3a60788b368163 0x4a20a2c0e70329 0x33c2ab82a1044e)) (q (w 0x4340d9412984da 0x6ac133410d8486 0x58664d819a82ab 0x5d20b2c5bd15d9) (w 0x3cc0528c8118c6 0x1640a2418b8f1a 0x7bc0528194828b 0x2fd201bc0fb006e)))) (q (q (q (w 0x12da07dc0b70202 0x48a0c7c0a90356 0x240134037806e 0xefc004c013001e) (w 0x1f4c00e87dc801f 0x35c13f40138b3a 0xd0a00ec0f5023a 0x2e414540d7968e)) (q (w 0x204004411d81ba 0x64e0b881228323 0x676258858b0309 0x59a0d0c2cf0a16) (w 0x23c454416783ba 0x186c1d5834310fa 0xed409785a30e3e 0x69628585f8811f))) (q (q (w 0x41c02b80d31571 0x8d447f41078646 0x32720d4c54b0a92 0x211c44788dd13a6) (w 0x6ce5198184835f 0x26120ddc15d05c1 0x188c41141c183ba 0x172206fc0fd01be)) (q (w 0x172207ec71703fe 0xb4c38841c580ee 0x16420f41c98476 0x2a401041cb80ae) (w 0x3401341cf8356 0x2ba003c011000e 0x360998be10322 0x2f8400683c30011))))))) (q (q (q (q (q (q (w 0x1174633400d81ce 0x3541e180810062 0x32008c0070266 0x1ccc02d400d8266) (w 0x14b44424031952a 0x16ea02dc4490746 0x44401040af814e 0x1400581288043)) (q (w 0xf1c004400b8b26 0x3c462b41118782 0x97454480e281e3 0x4a62958d4e81c7) (w 0x2d20c8c00703dd 0x1c63140b5800e 0x74e003898a83a3 0x159a0ecc0070729))) (q (q (w 0x1c05041db800e 0x1e00380368143 0x202a01bc45703b1 0x2bbc16f41e18436) (w 0x7be03f85d483db 0x82035c06b0321 0x32ac44040218152 0xba445385d683e3)) (q (w 0x10d41d6891683fb 0x140422f8aa083ff 0xc5c44e420189fe 0x2862101c44d0a5a) (w 0x165c4f8420581aa 0x3e1e2800e840f 0x502067c0cf004d 0xaa2106c437085e)))) (q (q (q (w 0x1c744b8871310d2 0x71e08f81c68427 0x642057c11f015d 0x210c16542178562) (w 0xbac3c98c50843f 0x19d436884bf14a2 0x184430c861b10d2 0x39c0e7422180b6)) (q (w 0x26da023c0470f7a 0xd7c04241cf82e6 0xd7c0148986844f 0x2162e480fd010a) (w 0x29ca07ec1110911 0x7fc29783430226 0x111c1a5805b0be6 0x8041888055025e))) (q (q (w 0x6842e441ff888e 0xa942d441a18e2e 0x6ea029c0530482 0x6820ddc27b0b16) (w 0x168c38a88470866 0x3102100c0a90356 0x5942eb817b158a 0x1bec0978a9505de)) (q (w 0x1c5442380848453 0x11a42248a6f12e2 0x168c38e8895025e 0x12742a082010866) (w 0xea432782488403 0x11bc04785f50be2 0x21d40fa80c10866 0xbbc537814f05d6))))) (q (q (q (q (w 0x1c7c33b812f152a 0x1c7444a871310d2 0x90c114408f8b46 0x17c40a7c12f05de) (w 0x21a444a808f0716 0x1c7433b86010c36 0x4bc2d1871f0e26 0x80623082010026)) (q (w 0x11a42378443044d 0x29bc1a84227958a 0x211c14c819c8453 0xe41da80da833b) (w 0xbbc22085d71362 0x67433786c70e6e 0xb4c57a88830892 0x4bc4d982cf05a2))) (q (q (w 0x10cc05488210356 0x17e432c4039904a 0x1cfc11385c881b7 0xb4c04986d10e62) (w 0x53a113c12f1366 0x186442188690cea 0x1e4c1148b150c22 0x53e0978469079e)) (q (w 0x260c2ec81a31635 0x186c43489130716 0x53c36886c50d92 0xe4410812f0866) (w 0x173201cc2010fbe 0x211c0a7c5c9171e 0x2c5411486f30c26 0x68e1e784690f26)))) (q (q (q (w 0x3e20d2c1a50961 0x8043ef80391042 0x61432c85088073 0x146c13841a5834a) (w 0x59e0f381668403 0x654013801b0571 0x8940b380a1000e 0xb3c0c340078356)) (q (w 0x2a9c4358a94832b 0x26ca0f3c433044e 0x6ac08f8195832a 0x12740f38433025e) (w 0x1c3b141e78072 0x47c13a85bf0816 0x118401c84eb0356 0x3241108614844f))) (q (q (w 0x85a115c12f03fe 0x4cc0348b39051a 0x245c02983a10e92 0x9418a817d004e) (w 0x1f4411281bb0456 0x4bc21984eb03fe 0xe400287d700aa 0x79c11387d90ec6)) (q (w 0x22543c9822880a7 0x4bc338867509a2 0x14c0f387dc80d3 0x6ac08f818680a7) (w 0x16ec2a0805e8377 0x6ac08f80a704ea 0x158402fc0530072 0x27c07c41e780a6)))))) (q (q (q (q (q (w 0x14c01c81e70b3a 0x1c0c1f1811a83cf 0x4bc63782d70d96 0x1f5c02f8243076e) (w 0x79c0298039000a 0x47c13a80ae8073 0x211c55640538bba 0x17e0b28aed0cb2)) (q (w 0x1b208dc17b043d 0xe140fb857704c2 0x5ec2d58285097e 0x211c38f86010cee) (w 0x168438988690e2a 0x34b46a1831880db 0x1c5442381590226 0x5662d0871310d2))) (q (q (w 0x79e0e082150321 0x2e3416882d3024d 0x492093c19b1402 0x13546298127042a) (w 0x4965c6852309fe 0x3fc01380bb1abd 0x64405a81dd0366 0x12645078bf50646)) (q (w 0x2ee2cb84df005e 0x14d4041832104c5 0x79c45f408388b2 0x327451c8009086e) (w 0x142c28c83890b92 0x21a413e81f70bb2 0x1c4c2918677108e 0x168c5c6871f0e2a)))) (q (q (q (w 0x165c1e6802f0932 0x66e06f828a81ff 0x1c240d041b382f6 0x175c0d580a90712) (w 0x200c24e806d0bb2 0x1c4c4348715108e 0xe440383e70b46 0x3fa0eec03903d2)) (q (w 0x77440080391006 0xe40f48039100e 0xe4003876881ff 0xba2003c4eb023e) (w 0x1cfc33b860102ca 0x199c1a181130282 0x10bc0bd852f0a5a 0x18cc0cd4165886e))) (q (q (w 0x221c56d811a83bb 0x5ec14580bf03ba 0xb3c0a6819c8237 0x211c31c85cd1142) (w 0x7120eec6590cba 0x211c5fc867303ee 0x98406f86350c72 0x774142828b0aee)) (q (w 0x127416d852f02ca 0x1c0bd83e71006 0x202427580051002 0x1e01c880701fe) (w 0x284091817107dd 0x13ac0d5811f02ce 0x200466780051002 0x1c3f88039000a))))) (q (q (q (q (w 0xe440380ff1012 0x13fc10681a0800f 0x1c4c5c6884710d2 0x3fe01c85a30e2a) (w 0x1cdc091c84703ed 0x62417481410492 0x198c1a1864d0226 0x1bc20b3c52f0a5a)) (q (w 0x68628b80e50c3a 0x211c1688a39012a 0x24e4410849d0172 0x175c39b884703ee) (w 0xe421b842f02ce 0x6ac05480ff1042 0x2e6003895307ce 0x59e4238afb0339))) (q (q (w 0xef43928a2b178d 0x291428586a1193a 0xbf4621818f0bea 0x11c19a833705f6) (w 0x5c40c184bd0976 0x62023c8210072 0x172447080770cfa 0x2a7c0c2418383ee)) (q (w 0xa2c142825f01ba 0x184c2eb852d008e 0x3fc0b386590d06 0x2a4003895307ce) (w 0x2e40b387370356 0x59a023c1ab0152 0x19b43378869041a 0x3fc4108039008e)))) (q (q (q (w 0x254c1f381ab0152 0x6843294047800e 0x2e613082d11472 0x64428c81c10095) (w 0xf342cb80fb16da 0x6ac40d8499005e 0x6ac054804701fe 0x11e003895307ce)) (q (w 0x1c7c30085e90335 0x3ee0bd849d0b4e 0x6c412f814d02d1 0x8dc0e7418f850a) (w 0x17a427f806d024e 0x12742d1871f171a 0x50c02f406d808e 0x17e02a8af9108a))) (q (q (w 0x1cfc55681830bb1 0x210c30088470cda 0x17c0f981438cb2 0xb6c297852d02ca) (w 0xf9c01c849d02f6 0x254c023806d1042 0x48c04941a1800e 0x50439f87370cee)) (q (w 0x7ca091c42f086e 0x1cfc05d860102e2 0x10bc091812b0282 0x20841f38039086e) (w 0x6c64a983cd0232 0x9c39f887718a5 0xb4c146826f0126 0x12644d98195059e))))))))) (q (q (q (q (q (q (q (q (w 0x53417381ac832b 0x211c0b386390b9a 0x5c40f986590cba 0x6c40ca812b0176) (w 0xf342cb811900aa 0x20840d0881b09be 0x11c4a9814700da 0x1540c74047800e)) (q (w 0x17a430081b280db 0x3fa05dc5a30e3e 0x1b20c7c1ab0152 0x51c05d812702e6) (w 0x13fc30085e9031e 0x168c5c688f30e3e 0x14a036c49d0b3a 0x2e460c40538356))) (q (q (w 0x19b4392819f03ee 0x199435886b30302 0x3141888bf706c6 0x2e63a5844b07aa) (w 0x64400d81010041 0x146415883070142 0x12640178b6d02b6 0x20843fe80b91036)) (q (w 0x1b424e81ab00a6 0x28da010c007008e 0x1d40f681190a6a 0x206c3ac843f0796) (w 0x1dd4027874b0616 0x103415680c5199e 0x17a017c8210ffa 0xb6c0b281dd03e6)))) (q (q (q (w 0x333c0bd80390fee 0x148c0cf80ec8143 0x2042fa82630686 0xf2c163869b0096) (w 0x1db43a9843f0896 0xc2c189804f0e96 0x1fd415680c5039a 0x13ac2ee80a1013e)) (q (w 0x1b4010802f000a 0x672010c007008e 0x211c2178d43059e 0x2e3427f8140808f) (w 0x14cc2fa86fc8097 0x2e340cd817902e6 0x84c38f85e90c02 0x3fa036c5a300aa))) (q (q (w 0x60a050c1ab07ce 0x56405dc437155a 0x280425f81f71846 0x19dc4238869171a) (w 0x168c38f87150e26 0xf9c40e8039093a 0x71a076c0210972 0x2094080c5930812)) (q (w 0x3b6010800701da 0x308c29781650285 0x209420482db0236 0x127425c80ed01f6) (w 0x8440e80070072 0x2b4050400787ce 0x1c40c8005104a 0x14412806d0042))))) (q (q (q (q (w 0x8424e80071032 0x10bc35d81ee800f 0x127405c406d886e 0x20940028819103a) (w 0x8400387fb11e6 0x8602c8062800f 0x21a41f387d90281 0x59c21b80470e26)) (q (w 0x254c3ef85a30e2a 0x1f4c3ee80a90356 0x212023c0070072 0x1c54423833d086e) (w 0x1662d1871d12e2 0x18e0fb81590bb1 0x12fc02a821300b2 0x211c38f8677093a))) (q (q (w 0x168c38988690e2a 0x1f744a987df008e 0x1c3ec80390fa6 0x126426f812480b3) (w 0x11c02c87d7040e 0x1f4c3ee89530fbe 0x208a023c0070072 0x16631485f502fa)) (q (w 0x1bd41a1842f029d 0x67c014803c810b 0x1644e8866a8053 0xa4042403d87aa) (w 0x23f46468cd88053 0x1cac41f891307e2 0x15401e80290e4a 0xf543ec82030622)))) (q (q (q (w 0x1f7c02980050fae 0x127402387d10212 0xe400387d30fba 0x5ec06f8c32800f) (w 0x2ac0568800808f 0x168c0d583e701fe 0x16ea029c0070072 0x164c053811f0bc6)) (q (w 0xe42a080531012 0x5340d74053800e 0x21a4121814114d6 0x17a402388010932) (w 0x12741f387130e3e 0x211c302880300aa 0xe402985a30e2a 0x15844004047800e))) (q (q (w 0x14c0238809000a 0x7a4023c039000e 0x9d40e340538072 0x202408f81ab0816) (w 0x14e023803900a6 0x23cc40480051209 0xe402387f100a6 0x14e5e58006808f)) (q (w 0x8e42be858914c5 0x65c0d7825d0a86 0xb3c16881410db6 0x18143aa8c930a52) (w 0x1db422b85d71936 0x6ac1f380470072 0x211c38f86010cee 0x1c1438988690e2a)))))) (q (q (q (q (q (w 0x205400385a70e36 0x1884072405980a6 0x22fc1a182d1012a 0xcc424989d2810b) (w 0xe941878b650162 0x1c1439c86e91226 0x10bc04b40958e76 0x6e43028095010a)) (q (w 0x60433b88470e0a 0x24e439f87370e76 0x1c292882110aa 0x4040d580591036) (w 0x1cfc0a04059808e 0x6943008437085e 0x5c407f8821050a 0x77c1078c2504be))) (q (q (w 0x57c1b9851f17aa 0x12642cb80ad0962 0xe40d5810100b2 0xf9c02380070a82) (w 0x2564348c9280b3 0xb3c53c814d0471 0x18042f484f505de 0x90c2d3871f0cee)) (q (w 0x5a04bc059000e 0x25ac51086db1512 0x1d540264017908e 0x14a400b866f0c6a) (w 0x210c43480950bae 0x1d5456c40178486 0x90c00b866d0c66 0x21420a85d8802f)))) (q (q (q (w 0x19bc29488690c82 0x13d40fe850f0cda 0x75c13082d106f2 0x25c04f801703aa) (w 0x16400382430ac2 0x150c2a282aa802f 0x280402585230f6a 0x21a438f85e9171a)) (q (w 0x1c744b8813f0e26 0x12e2d28715108e 0x1ff2026c2350325 0x2b407f405983c6) (w 0x6ac00b80530386 0xf04194409591e6 0x10fc247848b047e 0x1d2c2ef8087026a))) (q (q (w 0x1dd4062840d0a82 0x1c04a80978ffa 0x24e204ac017008e 0x1642928563009a) (w 0xae2026c11f0b3a 0x1d4c05a80e9003e 0x6ac04380670eda 0x120c23f804d018a)) (q (w 0x9d416780af038e 0x14053811f0376 0x11c00381ab012a 0x350c042404d802e) (w 0x14ac4238bf912d6 0x90c27a81fd0cde 0x13d41678238810f 0x22a433b8601029a))))) (q (q (q (q (w 0x169c121871f14d6 0x15400380170ffa 0x23cc04b4095809a 0x1c00b8047012a) (w 0x16742b08058808f 0xb4416985ae812b 0x31412180870cae 0x2054503805511ae)) (q (w 0x11c0028095199e 0x5e00b8007009a 0x1f4c08080530fbd 0x1aa023c0170072) (w 0xcc414a83a10382 0x148c269830b063a 0x6c09b80f10352 0x7c09e83070e92))) (q (q (w 0x57c285837305f6 0x81c24c80ad0962 0x25c40d580470fae 0x169438d87050e3a) (w 0x4043ef8763000e 0x6e00b80390fa6 0x12242148aad0119 0x2f744f981770742)) (q (w 0x211c38289b7036a 0x1cfc39b873b0bd2 0x149422b805510aa 0x1f7c20481350486) (w 0x1d8c00d800700a6 0x7e01c80170fa6 0xf9c02a84990095 0x143ef801b040e)))) (q (q (q (w 0xe4003801f0fae 0x88c485401b802e 0x16fc2dd848308ee 0x6ac053811f04ea) (w 0x1f7c3e980070a82 0x5c01c801b0212 0x5dc0cf8c18803f 0x43439b82d305a2)) (q (w 0x15424f88551a36 0x1f5c3ec80070073 0x7c08487df000a 0x1e00b801b0fa2) (w 0x5e00380f502a9 0x17a42f88a0b024d 0x1b6c312815311c2 0x127414083e70f32))) (q (q (w 0x19dc66a8aeb0392 0x1c00185a30e3e 0x1242f8401b802e 0x18940a9801b0486) (w 0x2bac66a86db11c2 0x168c38f81c90cee 0xf9c3cc8003093a 0x6e00b80070502)) (q (w 0x1d640ec81630401 0x5c00382350482 0x136c4ef401f8036 0x19d442388950882) (w 0x7c17788ad0cde 0x10fc16782d305a2 0xc57a88831366 0x22440d84330eea))))))) (q (q (q (q (q (q (w 0x209400d8809000e 0x57400f40478036 0x1c3ba8457006e 0x9043ac8825008e) (w 0x6200fc01b002e 0x172408980770d86 0x1c244d98c0f155a 0x14b443488470bb2)) (q (w 0x22b4336866f0a5e 0xc24e801f05de 0x206c14083e70f32 0x11c23080070112) (w 0xc00b88970036 0x1c044801b1036 0x55c12d81d08033 0x1c05e80d50037))) (q (q (w 0xde10c8026803f 0x1da43b6822b004a 0x1e6404480b3003e 0x2f4005828107ce) (w 0x2e00b80070032 0x2c4a9801f0ee5 0x22ac3b6400b8032 0x640058243003e)) (q (w 0x1c00180170112 0x66167810e8017 0x2384312815300b9 0x33540e48aeb0db6) (w 0x168c38f86770bd2 0x1e64001849d0ffa 0xa0400580890fea 0x6a00fc017000e)))) (q (q (q (w 0x23d200dc007017a 0xa340638167059e 0x1fc4219801b0086 0x2f45b784eb0bba) (w 0x1fec3b3801f0b2a 0x9600580070006 0x111c21980191251 0xca023c0070166)) (q (w 0x23f451440338866 0x186c41f891305fe 0xa439887250e56 0x127402a8311007a) (w 0x1261ea8203002e 0x1c044881b0006 0x12e01288f31042 0x1da400d82191901))) (q (q (w 0x2cc5b785dd008e 0x12c05e85950006 0x2062023c025000e 0x224023881d0092) (w 0x9601280070006 0x23cc40d88210071 0x940038089003e 0x864021401f802e)) (q (w 0x2c05987670036 0x2e003801f017a 0x2243b780390ed9 0x940058017000e) (w 0x34406580368017 0x2f4059800b0036 0x32003c007003e 0x1f402b812101d6))))) (q (q (q (q (w 0x52a005c13301a6 0x2bac3fc8ac50262 0x1c54423871f0cee 0x1c7444a871310d2) (w 0x3cc0b4400d8b46 0x237c5438140802f 0x343ea401b911e 0x2a540b5812f011e)) (q (w 0x1c2d1871310d2 0x7e00d87fe801b 0x21a454a8715001a 0x3600385a30e26) (w 0x15040b5808f0025 0x2a54006801f000e 0x168c38a871310d2 0xb3c119400d800e))) (q (q (w 0x15dc2d7885c8027 0x223c42383e5155a 0x7e18085d90e6e 0x22fc2188a8b1361) (w 0x7d409d8aeb0686 0x4bc03482eb05de 0x10cc57a8449004b 0x1f7c09788831042)) (q (w 0x3440480071026 0xde0b781d0801b 0x35411282a1004e 0x7407a859b0166) (w 0x1c134876a8073 0x340b580f50072 0xe43b44043800e 0x1ffc6438204808f)))) (q (q (q (w 0x280421f8769000e 0x10e0068043008e 0x5ac023c0390ee9 0x1c00680431012) (w 0x1fc40b5808e801b 0x10e003800d0ffa 0x1f440b580f504d1 0x1ff43f987f10086)) (q (w 0x61a006c007001a 0x512021c02701e6 0x126005802701e6 0x1c3b5404b887e) (w 0x220c02d8024809b 0x15e0978c1280a7 0x16e3ea80390ed5 0x3cc067405d800e))) (q (q (w 0x47c00e81fb0412 0x15dc5a4401d8b26 0x18044348bf9097e 0x1b1c362834303ea) (w 0xbbc57582eb0da2 0x10cc11081a30862 0x2034405812f00d2 0x2a540124069800e)) (q (w 0x1a418082930e6e 0x112408f80050a82 0x1a600680570886 0x1a0c56680490e91) (w 0x26743b182250526 0x15c21f806900ba 0x3404e811f003a 0x1fdc0294049800e)))))) (q (q (q (q (q (w 0x167402c87f3025e 0xa7a029c007001a 0x31c05a80f705ba 0x1f4405985950ece) (w 0x3408f804900a6 0x203407c88108093 0x20740124053800e 0x220c57a84490436)) (q (w 0x9609780530866 0x10cc3eb899d0331 0x1c002801d004a 0x1fcc0db87fa804b) (w 0x1c2ce802500b2 0x33e2012c00d0092 0x12653987370b8e 0x212029c8690035))) (q (q (w 0x244c37487f91696 0x50439b8739108e 0xc0424a842f086e 0x184c071405780f6) (w 0xb4416982330db6 0x17618089b3059e 0x1762009c0131279 0x89400987370096)) (q (w 0x15c02e820b00de 0x200c00e87d300f6 0x1fc408f809d0602 0x3400288010ffe) (w 0xfcc403401d800e 0x943ff8801003a 0x76003800d000a 0x12e003802582d6)))) (q (q (q (w 0x2fc18581bd0515 0x1a60bd840107fa 0x1ae3a7806f01b1 0x36a037c5810309) (w 0x97c2b482850a16 0x16dc158818503b6 0x15dc459407780de 0x16d403b407d91f2)) (q (w 0x10fc03e82cf00de 0x130c0a6801f0616 0x1541808b090ba2 0x24e4291816500d6) (w 0x5ec3ff88071006 0x12c40080bd0fa6 0x1c00e800d000a 0xb9c31a89b6803f))) (q (q (w 0xc0402f807d0026 0x1ffc401893902ca 0x14025880102f6 0x1ae003801d001a) (w 0x1be30980530c21 0x200c2c9876904ee 0x7402a8003001a 0x1ac3e980070ffe)) (q (w 0x82200fc04b003e 0x1f4c05e876901aa 0x7c2c9801d0682 0x1402588010ffe) (w 0x1fc2006c007001a 0x36003800d004a 0x3d407b82dd0539 0x7e019800c803b))))) (q (q (q (q (w 0xa8c0b889e70bb1 0x165405e80b3017e 0x32012c86911b6 0x4400403391e6) (w 0x3140198809000a 0x1c006801f0ffe 0x2f40c581fa8097 0x1f4c01988090b2a)) (q (w 0x1ae00f87690096 0x1f4c24a80250001 0x14400800d0096 0x7c3ff80331012) (w 0xbfc6134033800e 0x18445758cd500ef 0x1ac08180330cda 0x343ff88030006))) (q (q (w 0x1c00f804b0fa6 0x7e05e818c801b 0x12fc1c480bb00c5 0x203423085d90bae) (w 0x1c54423871f0cee 0x342d1871310d2 0x7cc4544033800e 0x1c7c3008875043a)) (q (w 0x168c38988690bae 0x1b455684c68097 0x203401984610096 0x19dc38a884703ee) (w 0x175c2ec83890e3e 0x342d1871310d2 0x4ac4df4063800e 0xb6c0b2805f0ed6)))) (q (q (q (w 0xec08f879f02f6 0x17740c684091016 0x11840318813000a 0x1fcc408880d001a) (w 0x16c3f94063800e 0x49a02dc00700c6 0x2034001805b19aa 0x19dc01980630faa)) (q (w 0xce00385a30e3e 0x1f54019801f1025 0x204400687f300c6 0xce479801f800e) (w 0x16e08f809d0b81 0x14405880d0171 0x1c00f80331026 0xa44b7827680c7))) (q (q (w 0x15401e82030ed6 0x2f40df809d07aa 0x18c3ea85950006 0x202c00685dd101a) (w 0x7c0198813000a 0x172200fc0071022 0x2c01340299a8e 0x47404d400b8042)) (q (w 0xf5c04884950e16 0x12c5438085024e 0x236c30d8a010712 0x2e3427f871310d2) (w 0x1c54423867703ee 0x7c2d0871f0c02 0x34230801a8043 0x1c4c43487150f32)))))))) (q (q (q (q (q (w 0x86010801f0b42 0xe9c5c440338eea 0x10bc21b8ac30282 0x238201ec00d08c2) (w 0x1cdc33782d1022a 0x26cc169815105aa 0x17c45448627007a 0xc0441087590f7a)) (q (w 0x115c005403d8182 0x1bc5e3400b844a 0x2c3ac812d007a 0xcc410800d08c2) (w 0x8ba005c01f0042 0x26cc35686e3059e 0x118408181230126 0xf618080dd001a))) (q (q (w 0x12e39f83570e6d 0xa2c143890917d1 0x12c00d86590c6a 0x20840068461007a) (w 0x6e140814700aa 0x2e010801f0016 0x1db4091817b00bd 0x3400284610ede)) (q (w 0x27d40458008807b 0x16c01e812b19ea 0x2c01d84090bba 0x4d400a4009801a) (w 0x2c0048457002b 0x1242ec4009801a 0x2413c87628017 0x3401984090bba)))) (q (q (q (w 0x20c03980268067 0x2d40e98c4f020a 0x2cc005881b0dfe 0x10a4001800d026a) (w 0x1a0c02986808017 0x118400586bb03d6 0x10dc2178301001a 0x3411280d508ae)) (q (w 0x13c01580c88017 0x464627402b81b2 0xac3ac801103b2 0xc22b89b3059e) (w 0x343ef8039026a 0x543ef87990016 0x34004803308ae 0x19ea004c01f0042))) (q (q (w 0xcac04e400b8a26 0x4600385dd037e 0x1d341e580e70ae1 0xa402e850b025a) (w 0x118408f809d00ae 0x7c03d85dd0fee 0x5b400680110fa2 0x843fe8059003e)) (q (w 0x463b980098012 0x22cc04c82cf0085 0x44403a83d70592 0x144c39b87570282) (w 0x1740148013025a 0xec03d830100ae 0x118408f80390fba 0x1440c881d003e))))) (w 0x102409a85930082 0x84412801108ae 0x4e00487fb001a 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,56631627538454),(1,1499169),(2,2040039),(3,229),(4,16174153814),(5,25502195789),(6,224),(7,132506252427473),(8,10604118102),(9,7516897320),(11,101167016222760),(12,12349489213),(13,9150125548046331076649),(14,824254949747769384),(15,917604),(16,8121090134),(18,124830778177974532880130071),(19,9798992004),(22,9445746396615620681873),(23,74962293160178108791709737),(24,1867883),(26,125354191388688),(27,860288696179744901),(29,136904298946775),(31,1026944425064693846),(32,9076798002144061153427),(34,1026908135946821732),(35,1117010917369774120),(38,1294436),(39,2751643665),(40,8892344033168151609384),(47,3911124105031464566816),(48,1071984270166769830),(50,508965038787895337),(51,62129319895095),(52,4990022473165680938087302742597673),(56,940911809411379044005127528481),(58,1013431976446238865),(59,693278461744027444512209313824),(60,62129185636429),(61,56631627276335),(63,33854018585810625662386222),(66,1032474032618992192762786725932),(72,25636347995),(75,9150598488131894124599),(76,4868347824397788202099940894433415),(78,136905372803112),(79,8053940326),(81,8412728729034420265060),(82,11611185192),(89,1499315),(90,1548462),(91,132506789404712),(94,16711622839),(102,4868335444392711068527954956001413),(107,34156065519223753127968817),(112,229260523348069),(115,132503030603816),(119,1126023616599310495),(120,52896408282395678191190056),(121,11074052136),(122,12416639016),(126,68010268698603397403902097),(129,55528357437472),(131,8523364123394603802664),(133,127005875298344),(135,12617973938),(136,123709689569425),(137,224857241919534),(139,101716033871912),(143,16711622696),(148,4169464118497354661932),(164,1080992019110461481),(168,160531650773029),(174,1548461),(176,115466436739911513770082364),(178,274854729056035884582192996393),(186,1107989974287310998),(195,12617973924),(196,21475328017),(207,27985109069),(211,51680200957984),(223,140754200363191),(229,1080944184649654312),(230,712783),(232,105015642783903),(240,1035953266204917852),(242,1612350795918647383),(248,4169419057209763315734),(252,1107986675685122198),(253,16711606436),(257,56630687973455),(264,15906668685),(269,7584129116),(274,14429708435),(280,72543961608327426376499300),(313,16577429688),(315,84633883999871254749511688),(324,136904768684215),(333,207265525784624),(342,477429393955151913),(351,9150666050929645371484),(352,136355548889175),(355,9445818456959444689055),(356,131956026753228),(364,62129655570533),(370,62129789771824),(402,1873559574641500228),(405,125358687567913),(417,1837526928123871308),(426,62129320009815),(433,47833453879334),(473,495452590638030889),(505,7584145509),(569,180326685605921),(597,202317723697199),(634,175929444237353),(743,4169450599999676424224),(759,1751958533056086060),(762,3350534),(768,3547447),(781,3547417),(789,8121098257),(799,15053020597940136820812),(818,1860034479557894166),(819,1824016129241759820),(827,3547457),(835,3481929),(878,6778667085),(898,3481969),(929,1044962114592628775),(933,6308945975),(952,13135613059886421262413),(986,208914457813083),(1010,1720563079983022159),(1020,25502195757),(1052,3416421),(1055,3383639),(1057,3383607),(1059,3416445),(1066,25636511847),(1071,62129185456176),(1076,3383679),(1097,208914793406556),(1099,62129319518240),(1117,9445746397711977652305),(1119,32039854985043497118449708),(1145,991319),(1159,6308945990),(1166,3137847),(1168,2793582),(1179,277330608876325199904686833680),(1196,21475762193),(1199,77380144857964065150599372),(1205,25502294061),(1208,3514697),(1211,3911115115426879209543),(1212,9445854489602203369526),(1214,186923755470930),(1229,1657386792527724585),(1240,25635987503),(1253,62129185456164),(1280,991326),(1283,126458199326803),(1284,72543444887801087123709993),(1290,67102098400679855119319182),(1291,508966138299416617),(1306,995351048825208840),(1308,25502253115),(1337,6308724768),(1345,180326685605929),(1362,1396146124343336982),(1375,1603336998922854436),(1394,463926293131092009),(1415,7674638256168252850309),(1440,99143944944950097314693188),(1478,991342),(1497,8302034751047790231645),(1509,8121098343),(1611,3911128626225761320983),(1620,9150409306713055330424),(1632,100066162040855),(1639,56630687752233),(1644,1477237308465381417),(1668,3911137633424881721390),(1686,8121057340),(1695,8121057372),(1710,62129319895057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696086 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1f740bd881d00bd 0x285200ac0051032 0x9c1cf8b0f07f6 0x1d416480990102) (w 0x5409687570222 0x1a4291816507b6 0x207423087dd0766 0x7c0028819092a)) (q (w 0x102409a85930082 0x84412801108ae 0x4c00487fb001a 0x440a482888023) (w 0x209420480050026 0x3400487fb0042 0x464798009800e 0x199414587430bad))) (q (q (w 0x175a009c84310d2 0x21a4332828b097a 0x62412440159086 0x342433382e90c9e) (w 0x1a8c36c87f90ee2 0x1ec00a866d0e4a 0xf54062801f092a 0x243a5844b089a)) (q (w 0x15ac1088050802b 0x1841e580e7022e 0xd8c096830b0eb2 0x1fc4d8821d05de) (w 0x112c22685d70a46 0x1c94005866d0e96 0x5440d80b70026 0x3d43ef80c51042)))) (q (q (q (w 0x7c008800d0012 0x5fc2fa4021800e 0x1cdc300828b010a 0x2c1a180210e7e) (w 0x2dc00987250ff2 0x113422580151036 0x7c06288210e96 0x4407a87df0012)) (q (w 0x26c448e8aa48043 0x4b449b84728053 0x1184684802905de 0x1d2c225844d001a) (w 0x1c9400586810cda 0x5440d80b70026 0x2400880c51042 0xa4124402b803e))) (q (q (w 0x2406282e90312 0x1fe4333802b0c9e 0x4c33687250016 0x112c00a881b016e) (w 0x7c062874b089a 0x2e00480111042 0x61c0ba80f31951 0x5c654401384e6)) (q (w 0x2cc00980b5003a 0x2940ae81868027 0x2c3ef801303a2 0x2e00880210eea) (w 0x32009c0110ee9 0x1f7c00583e7005e 0x18fa00bc0090022 0x21a40cf85d90fca))))) (q (q (q (q (w 0x19b433785f5107e 0x90402782ef0186 0x186c03b401d87aa 0x1764539873f05a2) (w 0x24dc51a4021834e 0xf2c02a86dd0912 0x10fc226844b081a 0x4d400e80210eb2)) (q (w 0x4c00183d50206 0x2c0088821002e 0xf9c00f800d08c2 0x43b6400b8012) (w 0x6fc002801f1982 0x2400585dd013a 0xc444874011801a 0x4e004874b12f2))) (q (q (w 0x10a4291892112f9 0xb1c007848d12be 0x177400f813501de 0x1c00483d5001a) (w 0x15fc2bd8013087e 0x177404e811f0b76 0x3e008800d0016 0x112c15686dd12ed)) (q (w 0x7343a5809f140e 0x1674002801f199e 0x241f3800b001e 0x1b741018c968023) (w 0x1f5c1ea800115ca 0x2400f80110fb2 0x46007800b000a 0x466c80250d01)))) (q (q (q (w 0x7c1808009092a 0x24dc3438a828027 0x74226844b0c2e 0x27c3b6802104ee) (w 0x40c02a86dd0026 0x1400f84610006 0x2f41ea800f0b3a 0x440058595001a)) (q (w 0xb04004400b8012 0x282400a400f8016 0x1440c881d07ce 0x46004800b001e) (w 0x7c00080bf03f1 0x165405e80051032 0x1dcc00780110fba 0x8a000c00b0012))) (q (q (w 0x72c17d823101e6 0xd45a08107008a 0x150c15f876b0ea2 0x113c3da80910a1a) (w 0x584089867f0d86 0x19dc423886912e2 0x1c7427f852b0a52 0x18ac38f87150e26)) (q (w 0x2f2c50085a1171a 0x42a0800d08c2 0x28c2464009800e 0x10443b587510222) (w 0x1b0c4cd844f0a1a 0xbbc089812b00e2 0x19dc423870509ea 0x1c6c21f84ff0a56)))))) (q (q (q (q (q (w 0x18ac14d871f0e2a 0x90c2d28a01171a 0x177c00684610012 0x2600380010a82) (w 0xb424680cd004d 0x1dd422b8107044a 0xb6410d881b0852 0x177c4ac87590272)) (q (w 0x4409850d0a82 0x4a2005c007001a 0x175c4b588931472 0x19b43378869108e) (w 0x2a007c0010a1a 0x20843ef800f0036 0x2e00380091026 0x285c10d81351175))) (q (q (w 0x1434023877508ae 0x2c2ef80091026 0x1c0008541001a 0x2e1f980008013) (w 0x3f2008c0070061 0x19dc4ac87510146 0x202c42a81350e7e 0x4006803f0ed6)) (q (w 0x4445d94013800e 0x1d4c0f08457026a 0x3c4ac800b0eda 0xec00280010022) (w 0x1c004800d0812 0x1024002803b0026 0x542004c009001a 0x20e42f78abf0c46)))) (q (q (q (w 0x1c5416882d3117e 0x34b4209852b0a52 0x28045c68d3f0b42 0x428687f70ffa) (w 0x4600380090fe6 0x4400282d90fe9 0x243f980010a1a 0x1c004832b000e)) (q (w 0x1f7a008c8f30013 0x241f3800d012e 0x202a009c0010022 0x24002800100ce) (w 0x14ac1724015800e 0x41688d0901ae 0x1134008800b013e 0x5e004874b0896))) (q (q (w 0x217c0f8826101ad 0x1e4226844b002e 0x2c04f8a070e96 0x241f380c5002a) (w 0x5600280010022 0x543ea83550fad 0x4c00280090002 0xdc6544013800e)) (q (w 0x42c151829f0eea 0x1b9c0f2881b0b32 0x2cc00480f501c2 0x400888130026) (w 0x3c1774015800e 0xc00888131042 0x400a82430026 0x2c3b6400f800e))))) (q (q (q (w 0x560078005009a 0x72c07880b5021d 0x4d401a8751008a 0x1504006800b1aba) (w 0x4c00a80bd0166 0x1c0048001001e 0x272c0a681fa8017 0x1c041a184ab0226)) (q (w 0x38436e842f064a 0x202c0f0850d0602 0x14008800b013e 0x4c1ea8001017a) (w 0x260038009001e 0xc00488970001 0x642e7400b8026 0x27c405850d00ca))) (w 0x2cc00880030016 0x4c00780bd000a 0x380090002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h10 h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h58 h59 h62 h63 h64 h78 h96 h100 h106 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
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
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u42 (R u12 (R u10 Z463 10) 12) 42)
  have u2 := (R u42 (R u12 (R u10 Z474 10) 12) 42)
  have u26 := (R u42 (R u12 (R u10 Z475 10) 12) 42)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696086 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u33 33),Z4134,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u33 33)⟩,Z1102,Z2219,Z3339⟩,⟨Z335,Z1341,Z2479,Z3652⟩,⟨(R u78 Z721 78),(R u42 (R u36 Z1726 36) 42),(R u37 (R u21 Z2719 21) 37),Z3827⟩,⟨Z954,(R u37 Z1960 37),(R u121 Z2938 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R u101 Z2316 101),Z3449⟩,⟨Z391,Z1390,Z2560,Z3696⟩,⟨Z772,Z1810,(R Z2804 u126 126),Z3866⟩,⟨Z985,Z2011,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4011⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1199 32),Z2383,Z3519⟩,⟨(R u12 Z520 12),(R u85 Z1482 85),(R (R Z2616 u52 52) u59 59),Z3756⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1880 37),Z2859,(R Z3897 u15 15)⟩,⟨Z1023,Z2046,(R Z3104 u122 122),(R Z4041 u26 26)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u57 Z1248 57),Z2435,Z3579⟩,⟨(R u12 (R u10 Z576 10) 12),(R (R Z1602 u96 96) u127 127),Z2675,Z3782⟩,⟨Z926,(R u37 Z1910 37),Z2903,(R (R Z3964 u15 15) u26 26)⟩,⟨(R u85 Z1061 85),(R Z2112 u106 106),(R (R (R Z3313 u96 96) u126 126) u127 127),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4138,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1107 85),Z2255,Z3375⟩,⟨(R Z352 u69 69),(R (R Z1365 u28 28) u59 59),Z2483,Z3658⟩,⟨Z754,(R (R Z1762 u100 100) u106 106),(R u101 (R u85 Z2746 85) 101),Z3832⟩,⟨Z967,(R u37 Z1972 37),(R u121 Z2942 121),Z3998⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1167 85),Z2329,Z3496⟩,⟨Z401,Z1422,(R Z2566 u58 58),Z3712⟩,⟨Z776,(R Z1815 u100 100),(R u63 Z2814 63),Z3875⟩,⟨Z992,Z2019,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4021⟩⟩,⟨⟨(R u12 Z149 12),Z1205,(R u63 Z2390 63),Z3534⟩,⟨(R (R Z538 u9 9) u15 15),(R u85 Z1490 85),Z2630,Z3760⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R (R Z2880 u52 52) u64 64),Z3902⟩,⟨Z1037,Z2053,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R Z4045 u26 26)⟩⟩,⟨⟨(R u78 Z284 78),(R u121 Z1271 121),(R (R Z2458 u44 44) u64 64),Z3596⟩,⟨(R u78 Z647 78),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2682,Z3787⟩,⟨Z930,(R u101 Z1932 101),Z2907,(R Z3972 u15 15)⟩,⟨(R u85 Z1066 85),Z2181,Z3319,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4144,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1112 85),Z2276,Z3432⟩,⟨Z373,Z1373,Z2487,Z3665⟩,⟨Z761,(R u36 Z1773 36),(R u62 Z2768 62),Z3854⟩,⟨Z971,(R u101 Z1985 101),(R u121 Z3027 121),Z4002⟩⟩,⟨⟨Z113,(R u85 Z1171 85),(R u42 Z2340 42),Z3506⟩,⟨Z405,(R (R Z1441 u76 76) u96 96),(R Z2589 u122 122),Z3718⟩,⟨(R u32 Z797 32),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u63 Z2826 63),Z3879⟩,⟨(R (R Z1013 u28 28) u52 52),(R u36 Z2024 36),Z3095,Z4027⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1220,Z2409,Z3551⟩,⟨Z555,(R u62 (R u32 Z1504 32) 62),Z2639,Z3764⟩,⟨(R (R Z904 u2 2) u26 26),(R u101 Z1896 101),Z2887,Z3910⟩,⟨Z1041,(R Z2060 u100 100),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4055⟩⟩,⟨⟨(R u78 Z288 78),Z1282,Z2467,Z3616⟩,⟨(R Z670 u69 69),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2691,Z3810⟩,⟨Z936,(R u101 Z1936 101),Z2911,(R Z3976 u15 15)⟩,⟨Z1076,(R (R Z2194 u44 44) u59 59),Z3325,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4150,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),(R u101 Z2307 101),Z3437⟩,⟨Z382,Z1378,(R u121 Z2516 121),Z3674⟩,⟨Z766,Z1785,Z2791,Z3861⟩,⟨Z981,(R u101 Z1997 101),(R u121 Z3040 121),Z4007⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1191 32),(R u78 Z2359 78),Z3512⟩,⟨(R u65 Z449 65),(R u21 Z1452 21),Z2594,Z3724⟩,⟨(R u78 Z818 78),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2851,Z3883⟩,⟨Z1017,(R u36 Z2029 36),(R Z3099 u122 122),Z4031⟩⟩,⟨⟨Z179,(R Z1229 u96 96),Z2417,Z3574⟩,⟨(R Z560 u76 76),(R (R Z1548 u96 96) u126 126),Z2644,Z3775⟩,⟨Z922,Z1905,Z2896,Z3915⟩,⟨(R u21 Z1052 21),(R u57 Z2076 57),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),Z4059⟩⟩,⟨⟨Z300,(R (R Z1337 u74 74) u122 122),Z2474,Z3620⟩,⟨(R u78 Z717 78),(R u101 (R u65 Z1704 65) 101),(R Z2699 u100 100),Z3823⟩,⟨Z944,(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3982⟩,⟨(R u21 Z1081 21),Z2205,Z3331,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4135,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),Z2220,Z3340⟩,⟨Z344,Z1355,Z2480,Z3653⟩,⟨(R u78 (R Z722 u74 74) 78),(R u42 Z1729 42),(R u101 (R u85 Z2736 85) 101),Z3828⟩,⟨Z956,(R u37 Z1961 37),(R u121 Z2939 121),Z3990⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4157,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1158 85),(R u101 Z2320 101),Z3488⟩,⟨Z392,Z1391,(R (R Z2562 u52 52) u58 58),Z3707⟩,⟨Z773,Z1811,Z2806,Z3868⟩,⟨Z988,(R u36 Z2016 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4012⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1200 32),(R u63 Z2385 63),Z3521⟩,⟨(R u12 Z521 12),(R u85 Z1484 85),(R (R Z2618 u52 52) u59 59),Z3757⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2862,Z3899⟩,⟨Z1028,Z2047,(R u121 Z3150 121),(R Z4042 u26 26)⟩⟩,⟨⟨Z247,(R (R Z1256 u9 9) u26 26),Z2437,Z3589⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R (R Z1603 u96 96) u127 127),Z2677,Z3783⟩,⟨Z927,(R u37 Z1911 37),Z2904,(R Z3965 u15 15)⟩,⟨(R u85 Z1062 85),(R u42 (R u10 Z2135 10) 42),(R (R (R Z3314 u96 96) u126 126) u127 127),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4141,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1108 85),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3385⟩,⟨Z353,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2484,Z3660⟩,⟨Z755,Z1765,Z2753,Z3833⟩,⟨Z968,(R u37 Z1973 37),(R u121 Z2943 121),Z3999⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R u42 Z2330 42),Z3500⟩,⟨Z402,Z1424,(R (R Z2567 u52 52) u58 58),Z3713⟩,⟨Z777,(R u36 Z1819 36),(R u63 Z2815 63),Z3876⟩,⟨Z995,Z2020,Z3085,Z4024⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1214,(R u63 Z2394 63),Z3545⟩,⟨Z550,(R u85 Z1493 85),Z2632,Z3761⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1892 101),(R (R Z2881 u52 52) u64 64),Z3905⟩,⟨Z1038,Z2057,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z4046 u26 26)⟩⟩,⟨⟨Z285,(R u121 Z1274 121),(R Z2459 u64 64),Z3613⟩,⟨(R u78 Z648 78),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2684,Z3789⟩,⟨Z931,(R u101 Z1933 101),Z2908,(R Z3973 u15 15)⟩,⟨(R u85 Z1068 85),Z2188,Z3321,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4145,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,(R u37 Z2278 37),Z3433⟩,⟨Z374,Z1374,Z2488,Z3666⟩,⟨Z762,(R u36 Z1774 36),(R u62 Z2770 62),Z3858⟩,⟨Z972,(R u101 Z1986 101),(R u121 Z3028 121),Z4003⟩⟩,⟨⟨(R u65 Z115 65),Z1180,(R u62 (R u42 Z2341 42) 62),Z3508⟩,⟨(R u65 Z443 65),(R (R Z1445 u76 76) u96 96),(R Z2591 u122 122),Z3719⟩,⟨(R u78 Z805 78),(R (R u36 Z1840 36) u44 44),Z2829,Z3880⟩,⟨(R (R Z1014 u28 28) u52 52),Z2025,Z3096,Z4028⟩⟩,⟨⟨(R u36 Z160 36),Z1221,Z2412,Z3559⟩,⟨Z556,(R u62 (R u32 Z1515 32) 62),Z2641,Z3765⟩,⟨(R (R Z908 u2 2) u26 26),(R u101 Z1898 101),Z2888,Z3911⟩,⟨(R u21 Z1044 21),Z2064,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4056⟩⟩,⟨⟨(R u78 Z290 78),Z1316,Z2469,Z3617⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1692 65) 101),(R Z2696 u100 100),Z3816⟩,⟨Z941,(R u101 Z1937 101),(R u57 Z2926 57),(R Z3977 u15 15)⟩,⟨(R u21 Z1077 21),(R (R Z2195 u44 44) u59 59),Z3326,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4151,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),(R u101 Z2310 101),Z3439⟩,⟨Z383,Z1384,Z2537,Z3680⟩,⟨Z767,(R Z1791 u33 33),Z2792,Z3862⟩,⟨Z982,(R u101 Z1998 101),(R u121 Z3041 121),Z4008⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1193 32),(R u78 Z2370 78),Z3514⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),Z2607,Z3752⟩,⟨Z830,(R u37 Z1873 37),(R Z2854 u127 127),Z3884⟩,⟨Z1020,(R u36 Z2030 36),(R Z3100 u122 122),(R Z4034 u26 26)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1230 u96 96),Z2421,Z3575⟩,⟨(R Z562 u76 76),Z1591,Z2645,Z3776⟩,⟨Z923,(R u37 Z1906 37),Z2899,(R Z3961 u15 15)⟩,⟨(R u21 Z1057 21),(R u121 Z2102 121),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4060⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z1338 u74 74) u122 122),Z2475,Z3645⟩,⟨(R u78 (R Z718 u74 74) 78),Z1712,Z2700,Z3824⟩,⟨Z945,Z1957,(R u121 Z2935 121),(R Z3983 u26 26)⟩,⟨(R u21 Z1082 21),Z2211,Z3333,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4136,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),Z2221,Z3341⟩,⟨Z346,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2481,Z3654⟩,⟨(R u78 (R Z723 u74 74) 78),Z1757,(R u101 (R u85 Z2742 85) 101),Z3829⟩,⟨Z959,(R u37 Z1969 37),(R u121 Z2940 121),Z3992⟩⟩,⟨⟨⟨Z88,Z4162,Z88,Z88⟩,(R u85 Z1159 85),(R u101 Z2322 101),Z3491⟩,⟨Z396,Z1392,(R (R Z2563 u52 52) u58 58),Z3708⟩,⟨Z774,(R Z1813 u100 100),(R u63 Z2811 63),Z3873⟩,⟨Z989,(R u36 Z2017 36),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4017 u26 26)⟩⟩,⟨⟨Z139,Z1201,Z2387,Z3524⟩,⟨(R u12 Z522 12),(R u85 Z1487 85),(R (R Z2619 u52 52) u59 59),Z3758⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),Z2863,Z3900⟩,⟨Z1029,Z2051,(R (R Z3155 u126 126) u127 127),(R Z4043 u26 26)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),(R u121 Z1265 121),Z2444,Z3591⟩,⟨(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),(R (R Z1604 u96 96) u127 127),Z2678,Z3784⟩,⟨Z928,(R u37 Z1913 37),Z2905,(R Z3968 u15 15)⟩,⟨(R u85 Z1064 85),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3317,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1109 85),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3399⟩,⟨Z371,Z1369,Z2485,Z3661⟩,⟨Z756,(R u36 Z1770 36),(R u62 Z2764 62),Z3835⟩,⟨Z969,(R u37 Z1974 37),(R u121 Z2944 121),Z4000⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),(R u62 Z2332 62),Z3501⟩,⟨Z403,Z1429,Z2580,Z3715⟩,⟨(R u32 (R u12 Z794 12) 32),(R u36 Z1825 36),(R u63 Z2823 63),Z3877⟩,⟨(R Z1010 u28 28),(R u36 Z2022 36),Z3086,Z4025⟩⟩,⟨⟨(R u36 Z151 36),Z1215,(R u63 Z2399 63),Z3546⟩,⟨Z551,Z1496,Z2633,Z3762⟩,⟨Z883,(R u101 Z1894 101),(R (R Z2884 u52 52) u64 64),Z3908⟩,⟨Z1039,(R Z2058 u100 100),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z4047 u26 26)⟩⟩,⟨⟨Z286,(R u121 Z1277 121),(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨(R u78 Z650 78),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2686,Z3791⟩,⟨Z932,(R u101 Z1934 101),Z2909,(R Z3974 u15 15)⟩,⟨(R u85 Z1073 85),(R (R Z2191 u44 44) u59 59),Z3322,Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4148,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,(R u37 Z2291 37),Z3434⟩,⟨Z378,Z1375,(R u57 Z2490 57),Z3668⟩,⟨Z763,(R u36 Z1775 36),(R u62 Z2771 62),Z3859⟩,⟨Z979,(R u101 Z1995 101),(R u121 Z3029 121),Z4004⟩⟩,⟨⟨(R u65 Z116 65),Z1182,(R u62 Z2343 62),Z3509⟩,⟨(R u65 Z446 65),(R (R Z1446 u76 76) u96 96),(R Z2592 u122 122),Z3721⟩,⟨(R u78 Z807 78),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2838,Z3881⟩,⟨(R (R Z1015 u28 28) u52 52),Z2026,Z3097,Z4029⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1224,Z2413,Z3560⟩,⟨Z557,(R u78 Z1532 78),Z2642,Z3773⟩,⟨Z920,(R u101 Z1901 101),Z2889,Z3913⟩,⟨(R u21 Z1046 21),(R u57 (R u42 Z2067 42) 57),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4057⟩⟩,⟨⟨(R u78 Z291 78),Z1325,Z2472,Z3618⟩,⟨(R u78 Z706 78),(R u101 (R u65 Z1698 65) 101),(R Z2697 u100 100),Z3817⟩,⟨Z942,(R u101 Z1938 101),(R u57 Z2927 57),(R Z3978 u15 15)⟩,⟨(R u21 Z1078 21),Z2198,Z3327,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4154,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),(R u101 Z2311 101),Z3441⟩,⟨Z384,Z1388,Z2541,Z3689⟩,⟨Z769,Z1808,Z2795,Z3863⟩,⟨Z983,(R u101 Z2000 101),Z3052,Z4009⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1196 32),(R (R Z2376 u106 106) u126 126),Z3515⟩,⟨(R Z455 u74 74),(R u85 Z1475 85),Z2613,Z3754⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1875 37),(R Z2856 u127 127),Z3885⟩,⟨Z1021,Z2035,(R Z3101 u122 122),(R Z4037 u26 26)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1232 u96 96),Z2426,Z3577⟩,⟨(R u12 (R u10 Z566 10) 12),Z1596,Z2646,Z3778⟩,⟨Z924,(R u37 Z1907 37),Z2900,(R Z3962 u15 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),Z3307,Z4061⟩⟩,⟨⟨Z331,(R (R Z1339 u74 74) u122 122),Z2476,Z3649⟩,⟨(R u78 (R Z719 u74 74) 78),(R u42 (R u36 Z1723 36) 42),(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨Z946,Z1958,(R u121 Z2936 121),(R Z3984 u26 26)⟩,⟨(R u21 Z1083 21),Z2217,Z3335,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4137,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1106 85),Z2222,Z3372⟩,⟨(R Z349 u69 69),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2482,Z3656⟩,⟨Z751,(R (R Z1760 u100 100) u106 106),(R u101 (R u85 Z2745 85) 101),Z3830⟩,⟨Z962,(R u37 Z1970 37),(R u121 Z2941 121),Z3997⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1166 85),Z2325,Z3495⟩,⟨Z400,Z1393,(R (R Z2565 u52 52) u58 58),Z3710⟩,⟨Z775,(R Z1814 u100 100),Z2812,Z3874⟩,⟨Z990,(R u36 Z2018 36),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4018⟩⟩,⟨⟨Z141,(R u32 Z1202 32),(R u63 Z2388 63),Z3525⟩,⟨Z532,(R u85 Z1488 85),Z2626,Z3759⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),Z2869,(R Z3901 u26 26)⟩,⟨Z1033,Z2052,(R u62 Z3178 62),(R Z4044 u26 26)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u14 14),(R u121 Z1268 121),(R (R Z2456 u44 44) u64 64),Z3593⟩,⟨(R u78 Z645 78),(R u32 Z1620 32),Z2680,Z3786⟩,⟨Z929,Z1931,Z2906,(R Z3971 u15 15)⟩,⟨(R u85 Z1065 85),Z2170,Z3318,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4143,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3427⟩,⟨Z372,Z1372,Z2486,Z3663⟩,⟨Z757,(R u36 Z1771 36),(R u62 Z2767 62),Z3841⟩,⟨Z970,Z1983,(R (R u121 Z2945 121) u122 122),Z4001⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R u62 (R u42 Z2335 42) 62),Z3505⟩,⟨Z404,Z1435,(R Z2588 u122 122),Z3716⟩,⟨(R u32 (R u12 Z796 12) 32),(R u36 Z1831 36),(R u63 Z2824 63),Z3878⟩,⟨(R (R Z1011 u28 28) u52 52),(R u36 Z2023 36),Z3087,Z4026⟩⟩,⟨⟨(R u12 Z158 12),Z1218,(R Z2404 u15 15),Z3550⟩,⟨Z554,Z1500,Z2636,Z3763⟩,⟨Z896,(R u101 Z1895 101),(R (R Z2885 u52 52) u64 64),Z3909⟩,⟨Z1040,(R Z2059 u100 100),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4052⟩⟩,⟨⟨(R u78 Z287 78),(R u121 Z1280 121),(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨(R u78 Z651 78),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2688,Z3792⟩,⟨Z934,(R u101 Z1935 101),Z2910,(R Z3975 u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2193 u44 44) u59 59),Z3323,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4149,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1130 21),(R u101 Z2304 101),Z3436⟩,⟨Z379,Z1377,(R Z2511 u33 33),Z3670⟩,⟨Z764,Z1782,Z2776,Z3860⟩,⟨Z980,(R u101 Z1996 101),(R u121 Z3039 121),Z4006⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1187 32),(R u62 (R u42 Z2346 42) 62),Z3510⟩,⟨(R u65 Z447 65),Z1447,(R Z2593 u122 122),Z3722⟩,⟨Z812,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2839,Z3882⟩,⟨Z1016,(R u36 Z2028 36),Z3098,Z4030⟩⟩,⟨⟨Z173,Z1227,Z2415,Z3572⟩,⟨Z558,(R u78 Z1543 78),Z2643,Z3774⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),Z2893,Z3914⟩,⟨(R u21 Z1050 21),(R u57 (R u42 Z2070 42) 57),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z4058⟩⟩,⟨⟨(R u78 Z293 78),(R Z1336 u122 122),Z2473,Z3619⟩,⟨(R u78 Z707 78),(R u101 (R u65 Z1703 65) 101),(R Z2698 u100 100),Z3820⟩,⟨Z943,(R u101 Z1939 101),(R u57 Z2928 57),Z3981⟩,⟨(R u21 Z1080 21),Z2201,Z3328,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4155,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1156 85),(R u101 Z2313 101),Z3445⟩,⟨Z386,Z1389,Z2551,Z3690⟩,⟨Z771,Z1809,(R Z2803 u126 126),Z3864⟩,⟨Z984,Z2009,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4010⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1197 32),Z2382,Z3517⟩,⟨Z512,(R u85 Z1481 85),(R (R Z2615 u52 52) u59 59),Z3755⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),(R Z2858 u127 127),Z3886⟩,⟨Z1022,Z2045,(R Z3102 u122 122),(R Z4040 u26 26)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1235,(R Z2429 u127 127),Z3578⟩,⟨(R u12 (R u10 Z567 10) 12),(R (R Z1601 u96 96) u127 127),Z2674,Z3780⟩,⟨Z925,(R u37 Z1908 37),Z2902,(R Z3963 u15 15)⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),(R (R (R Z3312 u96 96) u126 126) u127 127),Z4062⟩⟩,⟨⟨Z334,(R (R Z1340 u74 74) u122 122),Z2478,Z3651⟩,⟨(R u78 (R Z720 u74 74) 78),(R u36 Z1724 36),(R u37 (R u21 Z2716 21) 37),Z3826⟩,⟨Z953,(R u37 Z1959 37),(R u121 Z2937 121),Z3985⟩,⟨(R u21 Z1085 21),Z2218,Z3337,Z4133⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
