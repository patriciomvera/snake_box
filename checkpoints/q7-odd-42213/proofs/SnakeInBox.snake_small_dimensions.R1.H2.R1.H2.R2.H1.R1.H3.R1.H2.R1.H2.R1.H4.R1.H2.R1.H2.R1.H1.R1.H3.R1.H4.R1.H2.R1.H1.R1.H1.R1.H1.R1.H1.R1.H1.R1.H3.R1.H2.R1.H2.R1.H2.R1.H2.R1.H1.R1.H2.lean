import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2676383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350717116456) (lf 57349) (lf 57349)) (lf 876603) (lf 1712209) (lf 141304224768221)) (node (lf 112709673787525) (lf 3691421747) (lf 16846151899) (lf 3195179)) (node (lf 118208171532423) (lf 12685107355) (lf 128108474179749) (lf 3359063)) (node (lf 99517413531813) (lf 12027736550504854511622) (lf 1076488969238724782) (lf 3506559))) (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 5839151123) (lf 3162371)) (node (lf 927837190414786694) (lf 1387141674136125460) (lf 15101305037) (lf 3391797)) (node (lf 120409073901723) (lf 12685107381) (lf 1071984270166999238) (lf 3490145)) (node (lf 56628003282983) (lf 180325276221448) (lf 1153051262549885104) (lf 138548129792016))) (node (node (node (lf 1543577607) (lf 14362173526) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 120960776290452) (lf 3244303)) (node (lf 5570224147) (lf 1499191) (lf 122609976598687) (lf 3473729)) (node (lf 122606218076303) (lf 105015642808479) (lf 1925227) (lf 3244397)) (node (lf 127005875364007) (lf 7315529805) (lf 3080313) (lf 11275624488))) (node (node (node (lf 2751537159) (lf 15772467302) (lf 2751537159) (lf 2751537159)) (lf 1450033) (lf 999917878962077846) (lf 3490073)) (node (lf 12147925139) (lf 855785096552431766) (lf 9445746397716005191840) (lf 3490121)) (node (lf 1351843) (lf 5167947781) (lf 15906676941) (lf 3473785)) (node (lf 97318121824421) (lf 7449747535) (lf 1024123) (lf 1925155)))) (node (node (node (node (lf 1161947396767268868) (lf 117659824472116) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1925293) (lf 6510223377) (lf 1139548160517701820)) (node (lf 11610988677) (lf 3691405331) (lf 1810525) (lf 3326251)) (node (lf 963857191810515078) (lf 12550824091) (lf 1044961022799544484) (lf 3490135)) (node (lf 125906229469349) (lf 127008023044231) (lf 17248936113) (lf 10939924496))) (node (node (node (lf 4630683653) (lf 138550679928886) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 1728659) (lf 3252619)) (node (lf 10035244958226898321416) (lf 103916265447603) (lf 15101305037) (lf 3522869)) (node (lf 12684845197) (lf 16980091061) (lf 1071983720075411622) (lf 3375461)) (node (lf 56628540203047) (lf 1695949) (lf 811091) (lf 12080889908))) (node (node (node (lf 4764917767) (lf 125359358771296) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 1761367) (lf 3178773)) (node (lf 14161191059) (lf 1396149973036711974) (lf 193520556802128) (lf 3178821)) (node (lf 8191210140627843104910) (lf 105015575691422) (lf 1007723) (lf 3244399)) (node (lf 8486322024707362447522) (lf 100344827939109294114897932) (lf 3080313) (lf 12215148598))) (node (node (node (lf 73733) (lf 16644923512) (lf 73733) (lf 73733)) (lf 3288702993) (lf 136904298930391) (lf 3227941)) (node (lf 12147925125) (lf 136901614297257) (lf 1859683) (lf 3244363)) (node (lf 1351717) (lf 13758931077) (lf 15906480301) (lf 3219847)) (node (lf 128104984289447) (lf 7449731087) (lf 1007675) (lf 16644333688)))) (node (node (node (node (lf 1597573) (lf 12080472116) (lf 1597573) (lf 1597573)) (lf 1532067) (lf 14027448465) (lf 210014909087806)) (node (lf 1216014783430647814) (lf 12148170899) (lf 1567320846489067610) (lf 3244337)) (node (lf 153933104447496) (lf 4094124085) (lf 61029808136231) (lf 3277149)) (node (lf 125905692565637) (lf 5436399685) (lf 15906513073) (lf 13087408144))) (node (node (node (lf 13221568645) (lf 15436636262) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 14832836819) (lf 3326211)) (node (lf 6493974569610265067656) (lf 103916265447573) (lf 2072797) (lf 3473719)) (node (lf 990895282853200020) (lf 4228341815) (lf 16712016103) (lf 3506533)) (node (lf 88859811120685952352403462) (lf 1695939) (lf 2056419) (lf 15033679968))) (node (node (node (lf 13355786375) (lf 136354475212896) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 188022327394326) (lf 3227927)) (node (lf 12013756563) (lf 101717107957927) (lf 123710025212065) (lf 3342661)) (node (lf 15100813471) (lf 21475344432) (lf 2056427) (lf 3482023)) (node (lf 26940786663461) (lf 14832738501) (lf 141303956054201) (lf 14362632278))) (node (node (lf 335881) (lf 11879702697) (lf 6241869907) (lf 3326247)) (node (lf 3691175943) (lf 136351858475176) (lf 8634112179769926238370) (lf 3440973)) (node (lf 29139809902597) (lf 5839118407) (lf 7449927759) (lf 3441021)) (node (lf 128105521225897) (lf 16040730831) (lf 1135045110511911098) (lf 100066832859176)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 15101206673) (lf 141304224751841)) (node (lf 113810124972175) (lf 6863008549520194945170) (lf 15101305051) (lf 3195187)) (node (lf 10671579283) (lf 8389107765) (lf 1612349146650951718) (lf 3375457)) (node (lf 8412526037914533249156) (lf 180325276237892) (lf 1153052362330144944) (lf 126453501706256))) (node (node (node (lf 13221666949) (lf 16913031292) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 14832836805) (lf 3514795)) (node (lf 7674638256168252850312) (lf 846777897163571348) (lf 123710025162959) (lf 3350935)) (node (lf 105014166282395) (lf 516143) (lf 15638241449) (lf 3424615)) (node (lf 100616656707719) (lf 1053962173398220994) (lf 1859763) (lf 1925278))) (node (node (node (lf 13355901063) (lf 15772450916) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 122609976533143) (lf 3375385)) (node (lf 3556941829) (lf 105015642742935) (lf 141302345441489) (lf 3375433)) (node (lf 303139) (lf 1728707) (lf 68726792233005) (lf 3375481)) (node (lf 1333091880732508196) (lf 14832738445) (lf 140754200232120) (lf 15302156388))) (node (node (lf 92368641532038) (lf 11879686289) (lf 14832853203) (lf 3457321)) (node (lf 100615985488019) (lf 8254890043) (lf 1603340847750594628) (lf 3244369)) (node (lf 55528894275589) (lf 6912794631) (lf 16040911055) (lf 3359103)) (node (lf 8560118009301034123400) (lf 13893165199) (lf 1711436586065690716) (lf 125355600674856))))) (node (node (node (node (node (lf 155653) (lf 138549740404776) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 6510223439) (lf 1153060609606910172)) (node (lf 11611021453) (lf 3959857203) (lf 14967070875) (lf 3244331)) (node (lf 118209782210711) (lf 16845873339) (lf 130307497435301) (lf 3408215)) (node (lf 95119098552453) (lf 127008023109831) (lf 17248936173) (lf 3539327))) (node (node (node (lf 2483101701) (lf 12214689846) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 1522266157846519826) (lf 3187075)) (node (lf 927837191354310790) (lf 1387137825643986964) (lf 16980386013) (lf 3424565)) (node (lf 981886983952621714) (lf 16980091067) (lf 1071984270166999206) (lf 3514795)) (node (lf 30239321546759) (lf 745549) (lf 1007715) (lf 1294371))) (node (node (node (lf 2617319431) (lf 15772336214) (lf 2617319431) (lf 2617319431)) (lf 7449485359) (lf 118761350267028) (lf 3293455)) (node (lf 10134659219) (lf 34638307680295) (lf 1008928926708973774) (lf 3506497)) (node (lf 7010483411371519295630) (lf 105015844192430) (lf 893035) (lf 3309933)) (node (lf 127005338427527) (lf 6241755205) (lf 3080313) (lf 12080021539))) (node (node (node (lf 73735) (lf 136354877866086) (lf 73735) (lf 73735)) (lf 3288719401) (lf 999917328870719638) (lf 3522841)) (node (lf 12147925125) (lf 855784546461073558) (lf 9445746397716005126304) (lf 3539273)) (node (lf 1368227) (lf 6778560517) (lf 15906676909) (lf 3506553)) (node (lf 101716168335525) (lf 5436465167) (lf 8389615707) (lf 1335403)))) (node (node (node (node (lf 1106053) (lf 123157382692916) (lf 1106053) (lf 1106053)) (lf 1433763) (lf 12396644407632502292496) (lf 1153060608667254972)) (node (lf 13758472325) (lf 92484965266054652776169490) (lf 68725987057755) (lf 3457327)) (node (lf 963870386419851410) (lf 16845856923) (lf 1062975421309026468) (lf 3539287)) (node (lf 125905424130181) (lf 1035945575865442498) (lf 15906709713) (lf 92368640737296))) (node (node (node (lf 4630814725) (lf 14362894422) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 14698602707) (lf 3260675)) (node (lf 10035389090457605734408) (lf 101716973740197) (lf 16980386013) (lf 3359031)) (node (lf 14832328845) (lf 16980091053) (lf 15638257893) (lf 3391845)) (node (lf 56628540137479) (lf 1679555) (lf 811059) (lf 12215107638))) (node (node (node (lf 4765048839) (lf 126458870415456) (lf 4765048839) (lf 4765048839)) (lf 4228243471) (lf 188022327492678) (lf 3227925)) (node (lf 10403111059) (lf 1396149973036711958) (lf 23623114844) (lf 3227973)) (node (lf 8191210140627843072142) (lf 4228358193) (lf 1941739) (lf 3285391)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 3080313) (lf 1597475))) (node (node (node (lf 2751602697) (lf 16912449643) (lf 2751602697) (lf 2751602697)) (lf 3288670225) (lf 16711950553) (lf 3211559)) (node (lf 1237015) (lf 136901614280873) (lf 6913040483) (lf 3260747)) (node (lf 29140078370853) (lf 15369543813) (lf 139104127590573) (lf 3375485)) (node (lf 101716705222821) (lf 12322920481182758518798) (lf 16980599003) (lf 16912449571)))) (node (node (node (node (lf 1204359) (lf 15772057652) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 15101206733) (lf 25636585534)) (node (lf 87420906365063) (lf 12550856883) (lf 1567320846287716428) (lf 3309873)) (node (lf 18790662152) (lf 8389107771) (lf 1612349146651181126) (lf 3293533)) (node (lf 125906229436549) (lf 4765294601) (lf 17248886961) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 1597547) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 14564352197) (lf 3350935)) (node (lf 7674566190327676371080) (lf 101716973625493) (lf 16980353229) (lf 3506487)) (node (lf 990895282853200012) (lf 516155) (lf 15638257833) (lf 3539301)) (node (lf 100617059377319) (lf 1794255) (lf 2056403) (lf 15302115428))) (node (node (node (lf 11208351879) (lf 138553498501216) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 122610110881991) (lf 3277079)) (node (lf 7748434236364146507923) (lf 105015777091751) (lf 141302345490641) (lf 3211591)) (node (lf 123705863954577) (lf 21475328048) (lf 1941613) (lf 3359091)) (node (lf 26940786663433) (lf 15906480325) (lf 136904835801273) (lf 15033172003))) (node (node (lf 92918464454791) (lf 11879702673) (lf 8255152219) (lf 3375401)) (node (lf 5838659591) (lf 136351858458792) (lf 1876069) (lf 3359055)) (node (lf 55528894308389) (lf 6912860231) (lf 7449927727) (lf 3473789)) (node (lf 8560118009301034123428) (lf 14027448463) (lf 2072701) (lf 13087604776)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 1008921229322190992) (lf 17249050849)) (node (lf 96217938911367) (lf 1482805) (lf 16980353243) (lf 3227955)) (node (lf 12550660251) (lf 8389107757) (lf 128108608413863) (lf 3408225)) (node (lf 8412526040113556504708) (lf 1477224662940811272) (lf 1071986469257216176) (lf 9664552976))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488437388) (lf 14832836757) (lf 3547567)) (node (lf 7674638256168252833928) (lf 828761849185206420) (lf 123710025162911) (lf 3375425)) (node (lf 122606352326807) (lf 4228341815) (lf 136904835899561) (lf 3457383)) (node (lf 127005875314855) (lf 1679437) (lf 1728691) (lf 16644292728))) (node (node (node (lf 13356032135) (lf 136354743648356) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 999917878962176198) (lf 3408153)) (node (lf 1243022085866012676) (lf 855785096552530086) (lf 141302345375905) (lf 3408201)) (node (lf 319523) (lf 1859779) (lf 13429720636300764741676) (lf 3408249)) (node (lf 1333088032240467976) (lf 8707854109071898083468) (lf 136904768684216) (lf 15435874339))) (node (node (lf 92368641532036) (lf 11879653521) (lf 16846135515) (lf 3506473)) (node (lf 118208171532435) (lf 4228341811) (lf 1603340847750594596) (lf 3293521)) (node (lf 88253503491431971867082756) (lf 56630687948871) (lf 16040911023) (lf 3383707)) (node (lf 8560118009301034107016) (lf 16040845519) (lf 1711436586065690684) (lf 126455112319016))))) (node (node (node (node (node (lf 286725) (lf 100067638165556) (lf 286725) (lf 286725)) (lf 1433773) (lf 6510223437) (lf 1153060609606910140)) (node (lf 13758505101) (lf 3557187603) (lf 16846119067) (lf 3260715)) (node (lf 118209782145159) (lf 12819325083) (lf 1062977070778040516) (lf 3424599)) (node (lf 125905692598437) (lf 118211393151111) (lf 16040960209) (lf 10604380176))) (node (node (node (lf 4630585349) (lf 15772074038) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 1761491) (lf 3195139)) (node (lf 1187857) (lf 11363464594523139899412) (lf 1843421) (lf 3473717)) (node (lf 10805797013) (lf 12685058221) (lf 1044962122311188646) (lf 3539297)) (node (lf 56628540153895) (lf 745551) (lf 1007699) (lf 1335454))) (node (node (node (lf 4764803079) (lf 136353804124246) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 120960373522580) (lf 3440913)) (node (lf 10403094675) (lf 30239992635415) (lf 1008928926708908190) (lf 3522881)) (node (lf 8191075032088930599054) (lf 105015844192414) (lf 909419) (lf 3342701)) (node (lf 127005875298439) (lf 7315497029) (lf 3080313) (lf 12080930868))) (node (node (node (lf 2751537159) (lf 138553901154406) (lf 2751537159) (lf 2751537159)) (lf 3288719377) (lf 15101272279) (lf 3244315)) (node (lf 1220741) (lf 101717107974313) (lf 9445746397715736690848) (lf 3162443)) (node (lf 1466531) (lf 1459221259950268420) (lf 16980484301) (lf 3539321)) (node (lf 128104447402149) (lf 7449731143) (lf 8389615675) (lf 1925283)))) (node (node (node (node (lf 1204357) (lf 125356405981236) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 15101206735) (lf 8255299647)) (node (lf 13758734477) (lf 12282405043) (lf 68725987057741) (lf 3178801)) (node (lf 1543675913) (lf 9224227824150620029082) (lf 1062977070777794724) (lf 3490139)) (node (lf 99517413499013) (lf 963883583311200390) (lf 15906709681) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 15033983072) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 14430134419) (lf 3293443)) (node (lf 114909770817679) (lf 103915996995749) (lf 16980353229) (lf 3408183)) (node (lf 12684894357) (lf 1135011022429913260) (lf 136904835916005) (lf 3424613)) (node (lf 88858040197222780681601030) (lf 1794253) (lf 679987) (lf 1597598))) (node (node (node (lf 10134560903) (lf 15033262176) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 188022327492630) (lf 3277077)) (node (lf 12013723795) (lf 1396146124410372118) (lf 23623114832) (lf 3260741)) (node (lf 8191210140077751713934) (lf 175926021685296) (lf 1958123) (lf 3309935)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 141303956185305) (lf 1597603))) (node (node (node (lf 139273) (lf 16913358972) (lf 139273) (lf 139273)) (lf 11215841098488869093392) (lf 136354476007638) (lf 3227943)) (node (lf 3691175955) (lf 101717040857256) (lf 13060772241828668530722) (lf 3293515)) (node (lf 24741763391493) (lf 1026932878448541828) (lf 9298226494919463764140) (lf 3391869)) (node (lf 101716168319113) (lf 14027448519) (lf 16980598971) (lf 16912769148)))) (node (node (node (node (lf 1335431) (lf 136351522422836) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 123709085556881) (lf 25636487230)) (node (lf 96216999387271) (lf 12282388627) (lf 1567320846489067596) (lf 3326257)) (node (lf 18790645768) (lf 68723570860085) (lf 1612349146651181094) (lf 3342685)) (node (lf 6641602578041397330052) (lf 5436399625) (lf 15638077617) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 1925315) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 14832787653) (lf 3416479)) (node (lf 7674638247921714299016) (lf 103915996881045) (lf 123710025195735) (lf 3522871)) (node (lf 990895282450497676) (lf 4228309039) (lf 136904835915945) (lf 3359079)) (node (lf 96218610196615) (lf 1925327) (lf 2056371) (lf 15436333158))) (node (node (node (lf 13355835527) (lf 126459138850916) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 122610110881943) (lf 3293463)) (node (lf 1220629) (lf 101717107859607) (lf 141302345490593) (lf 3227975)) (node (lf 15100813457) (lf 1614019) (lf 68726792429645) (lf 3391859)) (node (lf 26940786647049) (lf 13758931085) (lf 140754200363224) (lf 15033720928))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 12765696388745191374874) (lf 3408169)) (node (lf 5838921751) (lf 1531963) (lf 55531981545509) (lf 3457359)) (node (lf 55528088969221) (lf 6912925767) (lf 7449731119) (lf 3506557)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 68727732019293) (lf 117659019165736)))) (node (node (node (node (lf 873787397950718084) (lf 123157516910646) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288702989) (lf 1728595) (lf 17249018081)) (node (lf 113811198697607) (lf 33538661720085) (lf 1810651) (lf 3309875)) (node (lf 14698143899) (lf 68723570810925) (lf 127008828350631) (lf 3440993)) (node (lf 1368103) (lf 180324605132808) (lf 1153052362329948336) (lf 15771762704))) (node (node (node (lf 7231862348606289805445) (lf 125358687682646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 14564237461) (lf 3383707)) (node (lf 1543675923) (lf 846776247694688404) (lf 123710025097375) (lf 3408193)) (node (lf 122606352326799) (lf 4228309039) (lf 16712016041) (lf 3539303)) (node (lf 127004935774343) (lf 5436448837) (lf 137454121795762) (lf 16912728188))) (node (node (node (lf 7305658333200028598407) (lf 138553766936676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 999917878962176150) (lf 3424537)) (node (lf 12147925139) (lf 855785096552530070) (lf 9445746397716005191888) (lf 3424585)) (node (lf 417827) (lf 1613893) (lf 13429788191944845393964) (lf 3424633)) (node (lf 1333091880732508168) (lf 1695823) (lf 1153058409375531192) (lf 15436374118))) (node (node (lf 1155085) (lf 797232803100295312) (lf 14832853147) (lf 3522857)) (node (lf 118209782145171) (lf 12819341499) (lf 1603336999258325028) (lf 3162451)) (node (lf 88255274378863047984037892) (lf 47834057990151) (lf 16040714415) (lf 3408255)) (node (lf 385069) (lf 14966972559) (lf 1711436586065559612) (lf 11275165736))))) (node (node (node (node (node (lf 286739) (lf 13087703092) (lf 286739) (lf 286739)) (lf 1532077) (lf 53331750395921) (lf 1153060609606779068)) (node (lf 112711552868493) (lf 3959873587) (lf 9224371956933029675162) (lf 3309867)) (node (lf 819742003734659206) (lf 16845889723) (lf 1062977070778040484) (lf 3473751)) (node (lf 99517145063557) (lf 127007486173319) (lf 16040960177) (lf 9663963152))) (node (node (node (lf 2483200005) (lf 136351656640566) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 1794259) (lf 3227907)) (node (lf 44533509398537) (lf 1387141674136010772) (lf 139103322218701) (lf 3506485)) (node (lf 14832378011) (lf 139100905971885) (lf 1071984270166769830) (lf 3195235)) (node (lf 56627600613383) (lf 1486246157188972620) (lf 1007667) (lf 11275583528))) (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 3154436111) (lf 120960776175764) (lf 3457297)) (node (lf 12013707411) (lf 34638307581975) (lf 1843297) (lf 3547567)) (node (lf 8191210140627843104918) (lf 105015844126878) (lf 876643) (lf 3211631)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 3080313) (lf 12214255651))) (node (node (node (lf 2751537157) (lf 16643981419) (lf 2751537157) (lf 2751537157)) (lf 3288703017) (lf 16711885015) (lf 3178789)) (node (lf 1482901) (lf 136901614297269) (lf 9445746396616225063072) (lf 3195211)) (node (lf 1859747) (lf 15369609413) (lf 16980484269) (lf 3187075)) (node (lf 101716705222823) (lf 5302181903) (lf 1007707) (lf 16643981347)))) (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 123709085573265) (lf 25636585582)) (node (lf 1215997189231337478) (lf 12550840499) (lf 1567305453124927564) (lf 3211569)) (node (lf 18790662164) (lf 1548349) (lf 1892455) (lf 3178845)) (node (lf 125906229502117) (lf 1035941177349128326) (lf 17248919729) (lf 100065222246416))) (node (node (node (lf 11074084997) (lf 15302418532) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 14698569875) (lf 3318163)) (node (lf 97317584773261) (lf 103916265447589) (lf 1810637) (lf 3424567)) (node (lf 990879889287708812) (lf 1564735) (lf 128108608659625) (lf 3457381)) (node (lf 88859811084653856798556166) (lf 1925325) (lf 1666398938913718322) (lf 14362591318))) (node (node (node (lf 11208302727) (lf 15772418144) (lf 11208302727) (lf 11208302727)) (lf 91277957943850287122137102) (lf 1540278906820018198) (lf 3326229)) (node (lf 14161207443) (lf 1396149973036613654) (lf 193520556802128) (lf 3293509)) (node (lf 10805829777) (lf 21475344444) (lf 1925347) (lf 3342703)) (node (lf 1384489) (lf 15906513101) (lf 141303956185273) (lf 14362001443))) (node (node (node (lf 2751602697) (lf 138555109113976) (lf 2751602697) (lf 2751602697)) (lf 97318524493969) (lf 1794139) (lf 3309863)) (node (lf 5838659603) (lf 136351858475188) (lf 15504023779) (lf 3342667)) (node (lf 55528357437477) (lf 1630279) (lf 1957999) (lf 3416479)) (node (lf 101716705222793) (lf 14966989007) (lf 16846119099) (lf 98967321215016)))) (node (node (node (node (lf 1597575) (lf 138550545711156) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 14027432081) (lf 17249050873)) (node (lf 96217938927759) (lf 12550824083) (lf 15101305051) (lf 3162419)) (node (lf 155035032051730) (lf 4094074925) (lf 1612345298024710182) (lf 3318163)) (node (lf 8412490009117514285188) (lf 5436383241) (lf 1153052362330144976) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 16644595832) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 14161584277) (lf 3449251)) (node (lf 7674638256168252850316) (lf 846777897163571364) (lf 123710025195679) (lf 3178813)) (node (lf 990895282853150860) (lf 516151) (lf 16712016101) (lf 3408231)) (node (lf 127005338443943) (lf 1794243) (lf 1859795) (lf 1294443))) (node (node (node (lf 11208417415) (lf 15301697636) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 119311441649815) (lf 3326231)) (node (lf 3556941843) (lf 105015642841255) (lf 141302345474209) (lf 3342663)) (node (lf 1335331) (lf 1630403) (lf 68726792429613) (lf 3252619)) (node (lf 10920688686960707141640) (lf 15906611405) (lf 140754200363192) (lf 15301640227))) (node (node (lf 92368171745412) (lf 11879686313) (lf 14967087323) (lf 3424553)) (node (lf 10256777044238822162438) (lf 4228358203) (lf 59930162274341) (lf 3211601)) (node (lf 55528894341157) (lf 5839052807) (lf 13503516619794991923246) (lf 3539325)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 68726792364093) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 125356540198966) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 6107619411) (lf 141304157634784)) (node (lf 113811198828687) (lf 1387141674136125476) (lf 16980353243) (lf 3375413)) (node (lf 102815008776339) (lf 11658900734477227950124) (lf 131407143297191) (lf 3473761)) (node (lf 30239724216359) (lf 180325276237832) (lf 1153052362061512880) (lf 136349106503696))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 120960776290500) (lf 3211535)) (node (lf 3422724115) (lf 846777897163456660) (lf 122610245099679) (lf 3440961)) (node (lf 122606218076311) (lf 105015911309471) (lf 1117020816129425576) (lf 3178861)) (node (lf 100617059360903) (lf 6241787981) (lf 2039929) (lf 11274616867))) (node (node (node (lf 1122313) (lf 15435915366) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 972895731106496662) (lf 3473689)) (node (lf 1220755) (lf 828762948696850582) (lf 8302034753247350751392) (lf 3457353)) (node (lf 811043) (lf 6778626117) (lf 16980484325) (lf 3449251)) (node (lf 1333091880732491784) (lf 5436465223) (lf 2056315) (lf 876579))) (node (node (lf 9731940485) (lf 1466419) (lf 14967070931) (lf 3162411)) (node (lf 100615985488007) (lf 12685107379) (lf 1603340847750348836) (lf 3277139)) (node (lf 88255274414894044026257412) (lf 56630687883271) (lf 131407143362735) (lf 3441023)) (node (lf 483373) (lf 8781650092566125265038) (lf 1711436585126035516) (lf 15771959336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x112a438c3750895 0x12c4304487386f6 0x1c7243bc30f10eb 0x132c43cc65d0ebe) (w 0x63419282be90f7 0xa3416e418d81c6 0x38c0c382be90fb 0x22062f0861290ff)) (q (w 0x1caa441c5a50c25 0x1c04228472b8ede 0x44c442c6590c7a 0x22263bd8700910f) (w 0x1dec355488b8db2 0xb2c447c659111b 0x1db2448c281021e 0x225638d88938ede))) (q (q (w 0x123444bc4cb0bf2 0xf4409a48998aaa 0x67c164489b87aa 0x1a0c0be8203067a) (w 0x189c31186290cce 0x148a44ec0090c42 0xe41b6489f8b72 0x180c21f84410abe)) (q (w 0x1962450c4270bd6 0xb2a451c44d1112 0x1acc452c6130b4e 0x1c2431b86390efe) (w 0x12dc1dc48a78e0a 0x16b422648a9897a 0xe406f801c9157 0x1102456c43f0882)))) (q (q (q (w 0x22c630188af8b66 0x1de2459c2810595 0x22de3b588b58ef6 0x144a45cc8a70899) (w 0x1dec3ac48bb89d6 0x171a45ec5c50ef2 0x1c7445fc6370eba 0x230e3b786bc9183)) (q (w 0x1c62462c7690dcd 0x23263bc88c78ef6 0x1d4c2d748cb899a 0x1de430947538c7a) (w 0x233e35d88cd8c7a 0x1c1a468c75f0d45 0x1412469c73b0ea2 0x231c38048d58abe))) (q (q (w 0x1a7a46bc44b118f 0x1c8c39048d98c7a 0x1a8246ec6c311b7 0x178430748df9186) (w 0x238e01082a291c3 0x183a472c4bb08b9 0x23a622588e78b4a 0x171a475c76f0e35)) (q (w 0x23be31a88ed8eb6 0xd4a478c5e10c21 0x216410a48f38d7a 0x23d60b081810312) (w 0x178447bc3370c25 0x23ee3bd86ba91f3 0xd4447ec8bf0d7d 0x18f435d835091ff))))) (q (q (q (q (w 0x223435d49018ef2 0x24161a882c91207 0x1a82483c1810429 0x242615188ef91de) (w 0x242e01180210502 0x91e12582470591 0x23f4486c33706a1 0x244614082a2921f)) (q (w 0x182a489c5a70c1d 0x18bc32a49158abe 0x195646084cc8c5f 0xe9c34387170dd9) (w 0x6e416f49178406 0x38414882b89233 0x2476070801c9237 0xf9e1f383e911d1))) (q (q (w 0x1a221f4c32f05b9 0x1d6a344c2030c66 0x1102474c6a10ede 0x220c225491f884a) (w 0x248e2d584fc9243 0x112a492c3290c0d 0x1d5c328492786de 0x24a625884408ca3)) (q (w 0x24ae24e84af0771 0x85232bc6330cad 0x1dbc350492d844e 0x1fa441b801c925f) (w 0x24c62b2860a906f 0x46400e49338966 0x24de19482b8926b 0x24da49cc1b305c1)))) (q (q (q (w 0x24ee0738937851a 0x185249ec8fb0ef1 0x2404440493f9202 0x250617585d69203) (w 0x182a4a1c4d50c0d 0x1d7c3ae49458aa6 0x1cd24a4c6bf128f 0x2536394894b8ef6)) (q (w 0xb7a4a7c5e70c25 0x169c30949518b76 0x255625d87a692a7 0x1132343c6870405) (w 0x1eb400e49579106 0xb7c3e447ad8f4a 0xd3a4acc16302ca 0x23443b849039206))) (q (q (w 0x24ae49588ac91a3 0x24724adc75f0ee1 0xcdc1a7495d81d2 0x1a8431a86bd12bf) (w 0x17f24b0c2810542 0x17842fd49638bc2 0x17ea4b3c55312cb 0x22343b54969916e)) (q (w 0x178419b85fd0592 0x25b6212892a92d7 0xb224b7c8251255 0x18f43558971866e) (w 0x25d635d834e92e7 0x240e19b89030591 0x19d2461c8c30ed9 0x1afa4bbc6a10ede)))))) (q (q (q (q (q (w 0x130a4bcc6770ebe 0x180422044838906 0x25cc35d46018b7a 0x17bc2de4973921a) (w 0xe4061801c92f7 0x120421f844108ba 0x1d1a4bec42508f6 0x23162bb83a7118a)) (q (w 0x25b41c6497f8672 0x260602d816306ae 0x18e43bf87091241 0xb2435786b30c6e) (w 0x1d7c3824639866e 0x112c4c1c77f1243 0x169c2d688f7130b 0x53c0a546398c72))) (q (q (w 0x26263af86dc930f 0x26361cf898b8e3a 0x2646037898f899a 0xb243bf875f0d5d) (w 0x1b741cf46af8c26 0x1d5c31346dd8c6e 0x19da4c9c0090d06 0xce42bb49958ebe)) (q (w 0x265e2f088810c1e 0x17f24ccc30b0be1 0x1dac2fd4895912a 0x241e48382ba9337) (w 0x13ea4cec281053d 0xa3415d499f8b46 0x268e24f84869343 0x121a4d2c07503f5)))) (q (q (q (w 0x4744d149a7823a 0xa5c2f685bc9347 0x26a62d582c8852f 0x8524d5c2810591) (w 0x13f24d6c3230656 0x232430949af82e6 0x51418283429363 0x18cc31849b38296)) (q (w 0x18ce14880d28c63 0xae419f822f0429 0x26d6146887d0576 0x14224dbc2930b79) (w 0x22243b541918322 0x1c2639187089373 0xa4c10a49bb8d66 0x24de0718936937b))) (q (q (w 0x26aa4dfc5e10bf1 0x23ac35049c1866e 0x270e0b482a291d7 0xd3a4e2c17309fd) (w 0x272626589c791ba 0xd3a46bc8d70995 0x272e15088df91be 0x165a44ac8950995)) (q (w 0x132a116c59f045a 0x119c2ea49cd918e 0xd4c46185fa939f 0xc6448149d18632) (w 0x9442cf49d38502 0x26ee4dd82cc93ab 0x275e07a828108a2 0xe344ecc3ed0b3d))))) (q (q (q (q (w 0x71c12889db86ae 0x8524eec05b02c6 0x16f24efc11b045a 0x277c0a649999332) (w 0xe341da83ed07ea 0x154c2cb49df86ae 0x9842cf49e193a2 0x277a4f0c7a913c2)) (q (w 0xe341f689e107f2 0x70416982d505ce 0x58c1ab85e113ba 0x277628d851f00b6) (w 0x19ec370c7230dc1 0x27740f389da93bf 0x276e28d851f00b6 0x198a4eec14f028d))) (q (q (w 0x278608a86638c76 0x276e28d89cf13b5 0x44a4f1c071073d 0x146c2eb49e581d6) (w 0x189c00449db93b6 0x76a314c62913cf 0x21ec08a49e9833a 0x27ae24280d290f7)) (q (w 0x1c44f6c65b0229 0x27c610385f093df 0x51a4f9c4010b3d 0x1ac08949f58236) (w 0x27e6215897a93ef 0x1d3a4fdc0710739 0x154c2cd49fd8d12 0x3ac08749ff8802)))) (q (q (q (w 0x280e1e285f89403 0x2472502c4010b35 0x26f416e491d806e 0xada503c1630382) (w 0xc1c2de4a09851a 0x58c10a8a070526 0x18ec33e4a0b8382 0x1ad631d86b48cfb)) (q (w 0xa4400e4a0d8592 0x85243fc2b910fe 0xcbc3084a0f836e 0x18ee31d86a89423) (w 0x26824c9c9930405 0x1a0c1014a1385ce 0x28562d184f88d07 0x85250bc6e9074d))) (q (q (w 0x21fc50cc3250642 0x230c2ff487f85d6 0x16d418189068bff 0x17b44db49078aa2) (w 0x9440f38215038e 0x286e0b1859f045a 0x287649285b50579 0x1dbc32d4a1f8652)) (q (w 0x1cac36d4a218d42 0x289637083989447 0x19d2513c14f0161 0xdc15c4a298e56) (w 0x1e2c4c387a69457 0x28be0178076945b 0x1b7a518c22f0571 0x28ce32f86df8ea2))))))) (q (q (q (q (q (q (w 0x2412068c0d10531 0x23da482c33704c2 0x1aac3bc89710b4e 0x133438c8a358c7a) (w 0x28e61738a08946f 0x1e2a51dc6bf06a1 0x133a51ec07100da 0x21f251fc11510f2)) (q (w 0x15ac2834a4185ce 0x29164a989709487 0x291e167888f0225 0x188631186210011) (w 0x27ea311c07103b5 0x247415c4a4986de 0xa341738a191472 0x33c2de491d8382))) (q (q (w 0x19e63a88678819f 0x1c408a4a4b8cbe 0x275e4eb8828949b 0x11424ddc9bb089d) (w 0x18e44024a4f81d6 0x24760b1891c94a3 0x21fe0b1887f038d 0x294e31a876d12c5)) (q (w 0x44a52ac95f0d7a 0xe5c2664a5781e2 0x296e08e83b894b3 0x1afc52ec75f0cb9) (w 0xe32530c10f14bf 0x29964e78a6386ae 0x146c28f805b13b2 0x26b43034a6784a2)))) (q (q (q (w 0xccc4fe44318862 0x183c309824d0aee 0x45451082a293fb 0x29ae258860a94d3) (w 0x10c650d85b30861 0xe341da83ed02c6 0x286e02d844906ae 0x23ee1a988fb0e01)) (q (w 0x299c2ea851d1435 0x286e28f851b0bae 0x298c42183ed0861 0x58c5338a1b08ce) (w 0x175428e851f00b6 0x1102218c51b0bae 0x117250dc0d50912 0x85c5054a67884a))) (q (q (w 0x10c630b843094db 0x21fa537c7670ccd 0x176c233838d076a 0x146c0dd81b705d6) (w 0xd5c0b1805b12ba 0xecc21885f090ff 0x29c602d8357071a 0x166a539c36b0a11)) (q (w 0x745398a758ada 0x29c42de842914ef 0x147c28d82a9055e 0x81421881630a3a) (w 0xfb41d48251041a 0x16c1078357071a 0x29c61488a768553 0xfb41d4895d0576))))) (q (q (q (q (w 0x29d253bc357071a 0x29e600e8a758326 0xfb41d485bd0852 0x29dc1568357071a) (w 0x81410782510552 0x146c28f851d0862 0x10c42f8816300b6 0xd5c1c683b3041a)) (q (w 0x25b2154c05b041e 0xaa4156c38308ce 0x83c02d816306ae 0x58c02d82ac8553) (w 0x25b610782ad86ae 0x147c28d85d113b1 0x276602d8357071a 0xae415f829114f1))) (q (q (w 0x29c61558a7094ef 0x10a422185030b35 0xaf453a801d032e 0x146c53b89d914e2) (w 0x58c4ae851d0a3e 0x944102843110fe 0xe341f683a90552 0x16c107835712da)) (q (w 0x257603881128553 0x119c1c683b51239 0xaa40e382e70bb6 0x16c0b1835710fe) (w 0x36408a42a98a36 0x17ec13089fe90ff 0x1c643b58353099a 0x5cc0ed491d8d76)))) (q (q (q (w 0x18f435582cc92db 0x25be212896e8d57 0x25bc4e9886d1255 0x16c0ce816306ae) (w 0x10c41c1842508ce 0x25be4eb88469257 0x4c24ebc05b14c5 0x274c4b749d98232)) (q (w 0xdbc0ce84311256 0x17c406885bc93ff 0xfe41fa814d0236 0x3ac19789d70766) (w 0x114444087ab083a 0x18f438087790896 0x209440d8319123a 0x24ac4b785e113fe))) (q (q (w 0x146c0ce816306de 0xaa4218851d0a3e 0x24ae04180b681a3 0xa844ffc5a70bf9) (w 0x29c631a86a10eda 0x26064eb84671301 0x4dc098807f1269 0x133249ac43d0872)) (q (w 0x2da463c451118e 0x10244c84a7584f2 0x26461b789870f42 0x19cc4b6819110b9) (w 0x112c00e87010c7a 0x16f420e84290866 0xb5c19f85f1042a 0xdbc1ab85db1322)))))) (q (q (q (q (q (w 0x21b402d819d02c6 0xdac2234191908e 0x25b406a885d05af 0x18f432c8673022a) (w 0x235c00e87010912 0xd5c20e84290896 0x5344cc807106de 0x6442e882d305a2)) (q (w 0x1c43de888701d6 0xdbc1d983f907ea 0x146c02d819d02c6 0x200c43681c10a3a) (w 0x10c442380d10376 0xab4218886d1302 0x26020c8c43110da 0x176c16885bd0aa2))) (q (q (w 0x146c1c18467084a 0x130a156c0d10a3a 0x22b24c8c3f50902 0x22b602d816306ae) (w 0xa9c05381d51459 0x1a8c08a8353099e 0x18dc32d86bd0e36 0x17f43b687710c6a)) (q (w 0xb4c45683190912 0x282a456c5db05aa 0x26662d9855113e2 0xd4c2a982610b35) (w 0x18dc3b686bf0bf6 0x43c32d865d0c6a 0x22b42e8899901d6 0x177c2d983190a3a)))) (q (q (q (w 0xfe41d984c71322 0x64415689d707da 0x147c21880d10376 0x2bc098465d8a36) (w 0xc2c181827d026a 0x154c2cd85f1040e 0x15442fe85fb0912 0x1c43d340af8bbe)) (q (w 0x17c4103856c915b 0xdac4c8c5510b36 0x16b4227879293e3 0x5a4019829f016a) (w 0x133c05389910a12 0x744f884450912 0x17c13088ad01f2 0x1c6c351811306a6))) (q (q (w 0x18dc380865b0d7a 0x1db43b8863d0c6a 0xd5c07580af0ed6 0x2be2d9831906de) (w 0xdac18580d30039 0x16cc2a889910be2 0x49c0a546378b6a 0x98431b4127829a)) (q (w 0x1db431a86bd06a6 0x110422184890bfa 0x35405789990ba2 0xecc1fc83ed0cba) (w 0x16cc2ef89d70752 0x146c02d816306ae 0x6ec218851d0a3e 0x64418c80d10382))))) (q (q (q (q (w 0xb4453640af855a 0x1e8c07585bd13fa 0x112c228841d0f6e 0x1c043bc85e10f5e) (w 0xed428e850f06de 0x259c2cd463587ba 0x1aec3b5835304c2 0x146c31a863d0c6f)) (q (w 0x18d61f683190a3e 0x52a31bc3190c6d 0x1c40a7811301d6 0x354222463d8f26) (w 0x1074244865d8542 0x1c6c22584cb0b5a 0x1b1c354876d0ede 0x18f431a46a38eee))) (q (q (w 0xfe41fa826b015e 0x1dbc32d80d10706 0x166c2a985fb0eda 0x147c1f6851b04c2) (w 0x1fd40c885e10632 0x166c2a985fb0d46 0xd3c1a9832f04c2 0x18dc3bd87010632)) (q (w 0x147c1f683830bc2 0x18d60c8836f0a36 0x1efc3fc855713f9 0x197231ec5430bc2) (w 0x25b232ec5ad083a 0x112c41e86a380e2 0x1224282863d0cba 0x19dc2fd85fd0aa6)))) (q (q (q (w 0x1dbc3af86a10eda 0x178431a86bd0d7e 0x18dc3bd87010ef2 0x146c1b7850f033a) (w 0xfb41ee851f0a3a 0x18d60c883190706 0x294c31bc71b0995 0x64432ec3190c7b)) (q (w 0x10a414a85bc8cef 0x27ec4ef896c8d43 0x3cc4f346a980e2 0x1ba4443875701de) (w 0x1f5c42b883d074e 0x265a354c0710d52 0x1da43bd87470ef2 0xe9c2f086e7123a))) (q (q (w 0xdac00f86a90ffa 0x122c05786a1003a 0x18d41ae8677091a 0x67406881910632) (w 0xd5c1b7850f02c6 0x147c28e851b00b6 0x235a057c38307ba 0x14762458191883e)) (q (w 0x1c8c18d878113f9 0x17842658721112a 0x19de08c80d28c6b 0x10a414a86a981be) (w 0x2400f801d0e03 0xe9c37487570c4e 0x3cc28e8635091a 0x201444380eb01de)))))))) (q (q (q (q (q (q (q (w 0x1fbc3d480710c72 0x202440b87c31022 0x143c0b1819d015e 0x10c402d835706de) (w 0x2be1c183dd0552 0x6ec0688a511011 0xaa41b7819d015e 0x6744b740af8706)) (q (w 0x9f44c387bc81a3 0xb4c16a859f045a 0x205c06882e90382 0xe0c05789db0bae) (w 0xdbc1fa83ed07f2 0xaa4218851f0a36 0x3544f08724815f 0x204c4c040d18996))) (q (q (w 0xaa41ab838d055a 0x132a057c05b015e 0x2374267422d8e32 0xab63bd86728553) (w 0x4c2169c6170b3d 0x237c14f4431823a 0xe361fa838c8a37 0xc2618583090b79)) (q (w 0xc2e1ab84590719 0xd4a180c3010659 0xb9c2eb438d84d6 0x51c1fc8a5a88b3) (w 0x189e1ab88a90296 0xd4a31ac35d088d 0x109422146e994c2 0x1db63bd87288e43)))) (q (q (q (w 0xcfc07c811f0299 0x22b62d584fa823f 0x119c2ed48dd8546 0x25be03881dc923b) (w 0x260600c80150211 0x261e22785a90a25 0x17624c8c46b0bb1 0x25c05c499788d2)) (q (w 0x1db63b687789333 0x1ce43af877f0c1d 0x276e3af877e93af 0x27861028207068d) (w 0x279e29684ef0a49 0x27c6006800b0211 0xae4148828d0215 0x26040cc8197045e))) (q (q (w 0x256c396410b93e2 0x282e25c845a9303 0x28ae1468a2b1471 0x80c0bf8a6f0cfd) (w 0x10ac25a845a945b 0x294e07e883694a3 0x296e27c85a30bf1 0x1c143af877f1101)) (q (w 0xa3c0cb82b68e0b 0x16c16f4a61840e 0x288c1ce4a6d80b2 0x29de118813694df) (w 0x29e62b88573122d 0xe7253dc5a90a2d 0x13bc2914a7d9116 0x1cb63af872c94ff))))) (q (q (q (q (w 0x1de2540c7230e61 0x276c39c477991b2 0x204c45487a891b3 0x1d4439d48a9900e) (w 0x103425c84e48e77 0x2a0e24c84e093b7 0xab439a4a85896a 0x15bc1b78528855b)) (q (w 0x1cbe3a8872e8e6b 0x97a543c52d0bb5 0x70416d4a89812e 0x1d764ad875c9517) (w 0x17844adc5c10bfa 0x11444448758951b 0xc32547c3750b82 0x22f44404a918236))) (q (q (w 0x299e2328a669527 0x181254ac35d09f9 0x94c4964a978abe 0x2a660288524925b) (w 0xaea54dc5b9056d 0x18c40044a9d8b72 0x13bc29585248c63 0x2a863ae85c0953f)) (q (w 0x52a551c1c505bd 0xbf41a34aa5812e 0x2aa60c982ba954f 0xb7a555c25905b5) (w 0x2ab6146887d04aa 0x1702557c4eb0a29 0x2ab45534ab18eb2 0x28c415d4aa790fa)))) (q (q (q (w 0x1b1636386c49463 0x4da363c4190175 0x13ac28b4ab38066 0x2a9a55bc375156b) (w 0xa3415c8aad136a 0x2a0654086609573 0x185255dc0c90b79 0x1d7c39c4abd91b2)) (q (w 0x1d7e25184408e73 0x220255fc4ef0a41 0x16c4285496992d2 0x8c40cb4ac18c06) (w 0x722561c1610066 0x59414c41c982c6 0x17c62a885f08533 0xe2a2c0c54d0b01))) (q (q (w 0xd5c1c7438b86ae 0x13c61ad84f0871f 0x71a1b6c35506d9 0x58c0e641c782c6) (w 0x72e0b181ca839b 0x65a2b6c54b0ad9 0x5840ca419782c2 0x6660b08198832b)) (q (w 0x24b20cdc1610335 0x150c2ae492d82c2 0x156e2a1855a8abb 0x6c20d6c15b0359) (w 0x56c0d741b182b6 0xa2e0ae828a835f 0x15da0bdc15902f5 0x151c27645778a8a)))))) (q (q (q (q (q (w 0x5f60ac817c89db 0x28aa0bfc15902fd 0x18644c84a2b85ce 0x189e0a88626958b) (w 0x2282530c21114c1 0xedc4be48a1876e 0x29e62a28a7892fb 0x24d24dacaad1369)) (q (w 0x56444e493586aa 0x18b63168008913b 0x22312c6250011 0x19fc10140098c56) (w 0x19fe34082028c57 0x93a101c6850405 0x1a6c145424f8d16 0x1a1634c828a8d03))) (q (q (w 0xa2a345c69d0515 0x1b941d3428b8d2e 0x1a6637383a68d2f 0xe9a34dc6eb074d) (w 0x1bbc1d3469d8dda 0xf2637883c8874f 0xfaa372c6f307d5 0x1bfc21143eb8dea)) (q (w 0x108e37e84228dcf 0x13b223ac70d08e9 0x1d542d744ed8e4e 0x1b963bd86e48b5f) (w 0x191a2d7c76f0b5d 0x1d4412746478ea2 0xfae3a883ea849f 0x11d2330c7230cc1)))) (q (q (q (w 0x1d9c31544758e46 0xa2e3b3828a8c57 0x108a34bc7670d2d 0x1da431244238ece) (w 0x19fe3b4867e8c4b 0x1a62342c7690d09 0x1da427646998ed2 0x192e3ab864a89db)) (q (w 0x19b2334c7570cd1 0x1d5c365466d8eae 0x1b563ab86d48d97 0x1b32340c7570d01) (w 0x1d2c00446cd8e96 0x80e3a582028013 0x190a34dc74b0d35 0x1c5c36746438e2e))) (q (q (w 0x1bae38b86fa8d9f 0x18b2376c7170e25 0x1c5c34e462d8e2e 0x19c635c86708d3b) (w 0x1a52327c6b90c9d 0x20d400e46958d72 0xec61d8801c8d73 0x721acc3590039)) (q (w 0x1f2c00e435586aa 0x1bc6419801c8ddf 0x721abc3570039 0xeac00e435b86b6) (w 0xede1db801c8757 0x72379c7f30039 0x20e400e46f5905e 0x1bf6415801c8df7))))) (q (q (q (q (w 0x7237fc8190039 0x20b400e470d9062 0x1c5e403801c8e27 0xee200ec7910039) (w 0x1f341dc401b8036 0x4600883b88e47 0x1c8a00bc0170771 0x1f9435c43b98fca)) (q (w 0x13c60b384f08d73 0x1bc2377c1570ddd 0x59c1ad46f18fc6 0x13b60af84ec86b7) (w 0x1bd2379c7c10de5 0x1fb437d46f58fb2 0x1bf63e886fc8df7 0x1c3237fc7c90dfd))) (q (q (w 0x1f54389470d8fba 0x1c5e3e287168e27 0xb8200ec7890039 0xeb44504723940e) (w 0x1d2e0a789348e4f 0xd4a3a8c17311b9 0x248c14f475591fa 0xa0c4c9475782e6)) (q (w 0x1cac3ab4767850a 0x6c41b4769925e 0x1dbe4348011002e 0x14923bdc8ad053d) (w 0x1ad416547898376 0x23a415047918f06 0x1f3614087cb8b86 0x1f962e28949069d)))) (q (q (q (w 0x150c10f83c5122d 0x203a3f9c4fb09fa 0xddc314480786ea 0x206622684510842) (w 0x148a415c1870575 0x1cbc27d482d8376 0x1224265482f8d4a 0x20ce1ae84449063)) (q (w 0xd4a41ac0eb08bd 0xdc15b4839861e 0x22b6530828f1143 0x13f246ecac3026d) (w 0x119c2ec48e982d2 0x6840d3899291fb 0xa3c45682b8926b 0x25260768628915b))) (q (q (w 0x1822306c60d0b5d 0x16cc22f4a078b6a 0x2b1e0d28aae94c3 0x2b2608982c703b9) (w 0xb240ba82871325 0x1adc18f4acb83b6 0x5640ec431f8c56 0x10ac4d146b782b6)) (q (w 0x34a4d1c5eb097e 0x464148842d01f6 0x198c5644acd81ba 0x243294ac98cfa) (w 0x1843184acf81ee 0x23242654ad180ce 0xa1c07682ca95a7 0x68c0cf86890c62))))))) (q (q (q (q (q (q (w 0x77c0ee817502de 0x3b414482ca95ab 0x2b5c5688ad495af 0x2b5633c876095a3) (w 0x13d42d745cb8b96 0x44c0ef81dd058a 0x13d62d682ca858b 0x2b6606a81690579)) (q (w 0x193256dc5ed0c0d 0x36c0788add8012 0x44c0ef8ad7004e 0x198c35a8ac9022a) (w 0x1c3c2494adf8cfa 0xec1b64ae18d2e 0x2b4656883a695c7 0x1102572c07103bd))) (q (q (w 0x2ba62588ae781ce 0x1dba575c0e90881 0xb22576c4c1097e 0x20c0584aef8b4e) (w 0x13ec3eb4af18126 0x2522579c15902be 0x36c088494981e2 0x2bde45a88a495eb)) (q (w 0x2be639287190d6a 0x150c2a485fb10d5 0x2bf606a844095f7 0x11141ea803506d9) (w 0x17e257fc0e7026e 0x17942fe4b018a92 0xaf42dd8afe9607 0x26fa582c1371586)))) (q (q (q (w 0x40441b4b079126 0x4145294b0981f6 0x904121861094a7 0x90412186149617) (w 0x2c3e06a8114961b 0xafc15e828d05e1 0x44c02381da9623 0x2c4e33e866300c2)) (q (w 0x150c34b873f0ab9 0x2c2a58bc21f162b 0x2bbe120823f15de 0x157258cc5770c1d) (w 0xd045444b1b843e 0x2c7601481149513 0x13ea32bc657074d 0x1a043414b1f8a8e))) (q (q (w 0x15dc30842fb85f6 0x41407e86fa9643 0x2c9634a83a69647 0x2c9e120823f059d) (w 0x36a580c5431601 0x16ba594c0f70002 0x5640ed4b2b89d6 0xc4c5814b2d82b6)) (q (w 0x15541de8a5a9607 0x2b7656e80da94b7 0x132a597c1691621 0x17243b18b3191b6) (w 0x2cd602485169667 0x2cde121823f155d 0x13ec59cc72f0ec1 0x293259dc4eb0b8e))))) (q (q (q (q (w 0x19c58e4b3d95ba 0x2cd60238b34963b 0x44c59fc6630ec9 0x18a43484b418b8e) (w 0x2d0e27584f88d23 0x2d161e183c709fd 0x2c5a5a3c3291621 0x1d1c5904b49878e)) (q (w 0x151c48b86990666 0x2d1427d8b3b0b46 0x1d6445a875b0e56 0x1a243a24b218b92) (w 0x183a58dc5431636 0x36a5a2c5490a8a 0xd3c19982030c9a 0x35405e8b11061e))) (q (q (w 0x7540ba8113022a 0x73c14d816902b2 0x98c3b286630d8a 0x1d6445a8b4504ce) (w 0xccc4a742038b92 0x27f25a4cb1b1692 0x2d2427d8b3b0b46 0x22d45a2875b0e56)) (q (w 0x13ea5a4c5c90eb2 0x183c19985a31636 0x1cac5a483e10c2a 0x17243ac88b50eb6) (w 0x1c45964b49877e 0x13341018b491697 0x236c3b2867d1666 0x99c13185c90ec6)))) (q (q (q (w 0x2d262f486128407 0xf1c27c4b4d8666 0x2d4659f85c8969f 0x11125a9c4eb1669) (w 0x154c3014b55884a 0x18be31780f696af 0x13f427581b10cde 0x13341f0860e96b3)) (q (w 0x2c7e2a18b1e96b7 0x2d762ab821b0bf5 0x8042a3828b0b5d 0x3c432484230d2e) (w 0x45405e8add01b6 0x7560ea81750226 0x17dc145c333069d 0x75458f8b21122e))) (q (q (w 0x122c246829b16b6 0x1cac3b286630d8a 0x22d4585876311b6 0x224c2f08b5d0eb2) (w 0x20ca0eac5c90eb6 0x57c27e842501ce 0x28542fd442382b2 0x1926201839e8bef)) (q (w 0xd5250ac0bd15b9 0x2d640ed4b218076 0xe0018067163a 0x2d7258ec4090741) (w 0x7525acc557133e 0x17243ad872b0846 0x75659984890406 0xe040ed81a501ed)))))) (q (q (q (q (q (w 0x285432986d5004e 0x1a6c50b8049017a 0xe742018113022a 0x2d541ae80710742) (w 0x39c331867d0dc2 0x122c2e487650ec6 0x1f5c42b829b091a 0x2bfa101c48903aa)) (q (w 0x108e2128329029e 0x122413587970f66 0x2c4c56c81148ca7 0x295a56cc66300c2) (w 0x194c42e4a5780c2 0x25720eac1d50406 0x9c0ed420381d6 0x108e25884228ca7))) (q (q (w 0x4400d80170de9 0x7560ea8b329627 0x77a5aec35d16a9 0xd425afc17500ce) (w 0x1d943628b618672 0x11c50a4b638b92 0x1adc0ee8113022a 0x2d9e330810e96cb)) (q (w 0x43a5b4c0e90df5 0x172c0ee4b5196a2 0x45452581de96d7 0x2dbe370876296db) (w 0x2d925b8c5c90742 0x198c33e8b5f00e2 0x75414d85c70eca 0x77c06a8b2e96e7)))) (q (q (q (w 0x100c2664b75822a 0x2de6073844496ef 0x23745884b7b884a 0x2df6197861291bb) (w 0x2d92590c1611641 0x40c1714b6596be 0x198c33e8b7496ff 0x1d242bb4b75839e)) (q (w 0x1a0c32880f69703 0xd445818ac9048a 0x11c58086b70d8a 0x45405e867d03ba) (w 0x184235bc6630226 0x1cec3b04ac98bd2 0x2da581c5c71603 0x28425c1c0990822))) (q (q (w 0xe0c1ff4a118ade 0x130404c84110af2 0x7641108a2c970b 0x2dd41718067033a) (w 0x207c3d9828d0206 0xcbc17b83370672 0x1d94362867d06a2 0xa6c3aa85c9061e)) (q (w 0x2dcc3eb885703aa 0x1a743a1855a83ab 0x2dce3a78576945b 0x99c2d184eb13f9) (w 0x28540ba8b5f09fa 0xe741d0804907be 0x45406a844706ba 0x131c23680710226))))) (q (q (q (q (w 0x198c42087cf0536 0x1d6c39587650cfa 0x1d8c3708759116a 0x7560ea883d0b92) (w 0x1a1a145c3130515 0x2d1a5c3c26304ce 0x7042914b4781ce 0x12c44234b898af6)) (q (w 0x2e362448b329717 0x5c37e41d583aa 0x2e3e421801b0022 0xa5c8c0e71609) (w 0x2c441318add02d2 0x73c14d8b7515b2 0x2f436d872b0cfa 0x1b8c3318113022a))) (q (q (w 0x1dc05180b48007 0x1e7c0a781230026 0x81c11383a9075a 0xdb42008409040a) (w 0xec1d08135032e 0x237458880031586 0xa3442d87e7039e 0x1c45bd835d104e)) (q (w 0x754422848901ce 0x13344c583a08007 0x29744ca8b648147 0xa2a4c5c3530d7e) (w 0x233c1454ac38d8a 0x28c20189170666 0x8f44c582670bc2 0x1c4001830f1432)))) (q (q (q (w 0x12342458b7b06ba 0x1f9c3f4829b0912 0x211442d886910ce 0x25e40ee400383aa) (w 0xd2c440498b86a2 0x2b6403886b695b3 0x1c6418d8893116a 0x132c44a87250e36)) (q (w 0x262a001c0030bc2 0x2e1a35bc19f066a 0x1b1456f869d0516 0x23dc05187830806) (w 0x2d541ae8ad980e2 0x1224246848b01ce 0x178443387e70536 0x2b7c56988f695bf))) (q (q (w 0x75442280030bc2 0x1b1441c8b748007 0x26364c684ce9073 0xb8a56fc8cf069d) (w 0x1b8c4f0867d13d2 0x5a401d839d032e 0x39c5bd82bd06ba 0x118c1b784230652)) (q (w 0x1224146886f039e 0x27a6212826b0f3e 0x2d525b2c1030f75 0x1c941ae8663161e) (w 0x2b8a5bac4cd0146 0x2dec26282bd0752 0x11bc211832901ce 0x2dd41df840315c2))))))))) (q (q (q (q (q (q (q (q (w 0x21bc43384c713d2 0x9ac3cf8489051a 0x184a4f4c07116ca 0x108c3dd4ae38f06) (w 0x10243cf886f0847 0x27a441c8725099a 0x2d3448b49e980e2 0x9ac211879e96cb)) (q (w 0x132c39288390847 0x21bc422882713d2 0x27a60ea80710006 0x2e4e52e86bf069d) (w 0x2b42211c42310dd 0x1afc4a7888d132a 0x20e41a887830d76 0x2dd41df84030846))) (q (q (w 0x216c43387e70912 0xc7a211c33700e2 0x98c13388f70bd2 0x1b1441c88b5069e) (w 0x108c26587250e32 0xa6c03889e9066e 0xc42288670fce 0x127c3b7400383aa)) (q (w 0x53c3dd41d58966 0x12ce2f686088847 0x1aec41cc88d15ed 0x1b7c1d049e986a2) (w 0x44c2048ad18cbe 0x2e561b1839c95ef 0x69427e8a2903b5 0x15bc3074a2989d6)))) (q (q (q (w 0x148412c8214972f 0x159c2d885ed0a4a 0x2da5ccc60b0c0e 0xc0c5154b9b80fe) (w 0x3f44be83570be2 0x117422d85bd020a 0x23f421284670c2e 0x22b24bec2e7051a)) (q (w 0x16f424085f10606 0x247430b853109e2 0xdb2456c8fd084a 0x2e76220844307a2) (w 0x2ca5cfc00d01c2 0x2e8604c8411029e 0xcdc569cad31101 0x223e4478ad69747))) (q (q (w 0x22b429884f112f9 0x2e9614682e7123a 0x82c108834705b5 0x153c4be434782c6) (w 0xa341a3897d974a 0x4521a3c1cf05ce 0x28ac0cb4a819502 0x149a5d2c2e71412)) (q (w 0x292c0ed4ba78af6 0x25640e7897c9753 0xd1e17383470206 0xe724acc0030f56) (w 0x1b7c221897d86ba 0x44c1ab865f01d2 0x116c075810106de 0x10942338b9f08ba))))) (q (q (q (q (w 0x1c41a387c912b2 0x153c2de43478006 0xa3421288ad0aa2 0x27845d248ad85ce) (w 0x22b24acca41154e 0x5c59048ad839e 0x2a9e008836c93c3 0x117a5d5c0e70885)) (q (w 0xdb41fa800b020e 0x110423b83d1098a 0x2e7c2638bab01ce 0x11025cfc467084a) (w 0x2eac55380e707a2 0xf445534bab904a 0x2eaa5d6c4410886 0x119c5cf84bf0982))) (q (q (w 0xc1a388ad084a 0x22b635a873c868f 0xb1235bc2630d6d 0xa1c331867d170e) (w 0x1abc3c1877d0b5a 0x100c50b85e7129e 0xd7c4a4862d146e 0x291c07880ed06c6)) (q (w 0x5bc56542c5866e 0x1ad433e872b09fa 0x1abc3c1877d0b56 0x86c48b4acb8c26) (w 0x17a42f3890312e6 0x100c2028acb0b4e 0x3b407882c5146e 0x240e35b8337148e)))) (q (q (q (w 0x2524314888f0225 0x198c56b8b3c911f 0x263a4b9c7830d6a 0x185450b83e50806) (w 0xd7c4478973129e 0xc7a447c33706c6 0x159c2bd821505ea 0x86c13085a10b3e)) (q (w 0x132a17ac34f06a2 0x236c4a7897395c2 0xbd435d86c3116a 0x28c2008403080a) (w 0x110c24480d085eb 0x3462128467087e 0x223451bc8b51489 0x10942338440948b))) (q (q (w 0x2cf606a84891597 0x196438c81150996 0x29160018337148a 0x25ca41ac36f1069) (w 0x1c7c4a78881168a 0x25ce36c86df116a 0x15dc5cfc7830c29 0x3ac3a481130cc6)) (q (w 0xdbc1c0845f0daa 0x2eac4b989fa9757 0xd740518403080a 0xc212846701a2) (w 0x69419b819f0346 0x1b7c52440d1948a 0xd1c03880d092e7 0xd1e525811281a3)))))) (q (q (q (q (q (w 0xada203c407099d 0x118a522c16502c2 0x292e0758a4986de 0x2eae08a88790999) (w 0xb2a5d7c273016d 0xd4a5d8c6bb111a 0x230c1a945ff8bfe 0x20e619b88389187)) (q (w 0x14942908259038d 0x28ee52e8a3a9767 0x27a2278c54f09e1 0x6944c549e9866e) (w 0x228415c4bb5866e 0x2ede23d85f09143 0x183a5dcc42d06b1 0x4da464c4cb1192))) (q (q (w 0x25c05b4bbb810a 0x42c5094bbd84e6 0x42e173895901ce 0xae24acc3411515) (w 0x2ea2545c0e71432 0x5a416d8113033a 0x2ae4509834101d6 0x42e08580e71516)) (q (w 0xc0e7828d05ce 0x34403887d11086 0x12342f08ad89753 0x223a56ccba30916) (w 0x206c56c82c50346 0x21043e7829b1752 0xb16068883d00e2 0x68c41f888f05e9)))) (q (q (q (w 0x1f444218903034a 0x1adc42388410f9e 0x206c19b883d00e2 0xb14423861708b2) (w 0xb1606880030536 0x1f4442181cf0215 0x206c173828d00e2 0x240a085c00301a2)) (q (w 0x14c441f810b034a 0x21043e78003058a 0xe068883d00e2 0x2c72068c0930161) (w 0xb9440f410b80da 0x39c15e42c58ff2 0x1ade59b835085eb 0x223e1af855509f1))) (q (q (w 0xe02481c3d306d9 0x2b661d0839900c6 0xb2258ec05f03e9 0xb32164c3350352) (w 0x18b44a48ba38356 0x144a5d4c6870d06 0x13345dfc3e107be 0xdb40c6856c9783)) (q (w 0x9a41a9418d87a6 0x2f16263861e9787 0xc2a5e3c3190bf5 0xc1c2f8430b80b2) (w 0x2f2e46d87629793 0xb825e6c4090999 0x18642ec4bcf81d6 0xd14106834897a3))))) (q (q (q (q (w 0xd262688942868b 0x111a268c61b0c05 0x157c30149438946 0x2f561f68a6297a7) (w 0x263a54cc04f1531 0x22242264bd786ea 0x16942264bd98e32 0x2f665ec84ca97b7)) (q (w 0x17625eec5a51129 0xdbc4c74bdf8c2e 0xfd41c74be188be 0x14040cb4be388ba) (w 0x16945ec45018076 0x28c40cb4be5912a 0x109c2224be78576 0x2fae44f82da97d3))) (q (q (w 0x141a53dca7b10e1 0x175a5f6c563031e 0x2bc2914bef8a62 0x13bc2834bf18a42) (w 0x193e32783a697e7 0x14125fac5370bad 0x2aaa5fbc52d09de 0x3fc3794aab84b6)) (q (w 0x109422f4bf981f2 0x3a407086f297f7 0x2ffe0e289e697fb 0x16725fac61717e9) (w 0x132a600c5530802 0x13bc5f849b19362 0x14b42eb4c038a5a 0x3bc0798630980b)))) (q (q (q (w 0x301e50b83a71032 0x145a1f3c3e70dc9 0xd7421f46e591a6 0x247e232891e9813) (w 0x261e444894b130d 0x182a605c2510395 0x23643084c0d8946 0x2aa60718aa8981f)) (q (w 0x13ea608c10517f5 0x4fc0974c1389d6 0x107c5ec413b8276 0x22f43084c158916) (w 0x3d42274c178bc2 0x306e59c85c09833 0x171460ec88d0eb1 0xa04610c2cb183f))) (q (q (w 0x309627785bc9847 0xb2a613c2810541 0x2d9c3534c29866e 0x30ae36f839c96cf) (w 0x30b621f80390881 0x30be358873b0a2d 0xafc15c82911641 0xcdc4534c31888a)) (q (w 0x1d94362895e9867 0x2ce427c495f8b8a 0x10642714c358b86 0x27c0a54c378c36) (w 0x17145b7839c9873 0x30f611981949877 0x30e261fc5030889 0x1b141a94c39897a))))))) (q (q (q (q (q (q (w 0x310e31d87329883 0x311622e83f508bd 0xa82623c46708b9 0x2392624c7530d3e) (w 0x19d40ef48e588d2 0x3136235875e9897 0x313e22083d10885 0xd3a628c77712c5)) (q (w 0x9ac1a84c539762 0x315e46c851298ab 0x175262cc5310ba9 0x12842234c5b8a5a) (w 0x317e0388a6e98bb 0x318622d805908b9 0x318e080838508c1 0x3196212846718c1))) (q (q (w 0x7d2633c05108bd 0x118a634c05f04f6 0x18742ea4c6b8202 0x141a637c46918db) (w 0x15c22f4c718abe 0xe744458c1898e7 0x544270488b80e2 0x30a61408c2898eb)) (q (w 0xb32157c2af0a0d 0x15941b64c7781ea 0x1b40894c798abe 0x18e60d2863898f7) (w 0x3182610c5a71841 0x10a42204c7d8b66 0x3206277850898ff 0x180a641c3370699)))) (q (q (q (w 0xf3c21f8c858b66 0x3d46144c878796 0x322e29a85da9913 0x2e7a646c319053d) (w 0x232c30a4b9f8d6a 0x324621e82ba991f 0x324e20b80850175 0x10fa64ac3291229)) (q (w 0x15f42cc4c978962 0x326e1c7845a9933 0x117264ec32f05c5 0x30f42824c9f8856) (w 0x32862db8c3d8a12 0xb82651c61b1229 0x185c2eb4ca596fa 0x32a602d838e994f))) (q (q (w 0xb7a655c4a3087d 0xeb42624cad8376 0xcbc130834c995f 0x32ce2988ca69963) (w 0x65265ac66d0361 0x1bac3374cb78462 0xb940c489a09973 0x32f621e85089977)) (q (w 0xb3265fc319069d 0xe245dc4cc19156 0x16625dcc46108ba 0x182c4d6857b04e2) (w 0x6dc13881f89987 0x331e23585d4998b 0x8bc664c03b0329 0x16c42838ccb8a0a))))) (q (q (q (q (w 0x185c2af89150c06 0x145c12481ac999b 0x13bc3c44ccf8a26 0x334e07382ba99a3) (w 0x12ca66ac28d05ce 0xb2a259c215135a 0x222444680f51156 0x1d9e3b382a099af)) (q (w 0x334266cc31d0bf9 0xcdc4ab4cd18a5e 0x1ad4384878312af 0x5746464cdb8d66) (w 0x55c55c4cdd82b2 0x237c66e4cdf8fc2 0x114246fc7c30632 0x234e1ba8ab711a6))) (q (q (w 0x44c06a80eb19bd 0x19ec3308cdf822a 0x14f43df807103b6 0x3386173815902b6) (w 0x2cb266fc2e719bd 0x337c671c65f0cf2 0x193c06d4ce580e2 0x1c643c0810f16b6)) (q (w 0x1c2c44487090cc6 0x145ec844d091a 0x30542f087df000e 0xdb41e5859a800b) (w 0x32ec138818d000f 0xec6708ce50f7e 0xc3c44a8489088a 0x39c66a8aab0572)))) (q (q (q (w 0xa343f081571516 0x10743f585e105ce 0x1614d87eb000a 0x329a0c6c1bb05b5) (w 0x2a2a327c2e719c2 0x193c00280eb155a 0xb9c14687e102ae 0x3fc3d140058006)) (q (w 0xc1c55d464f8dde 0x6ec10a86ef09e2 0x1f840ab81810372 0xcfc3d14abb851a) (w 0x143e94ce1842a 0x339607186ee800b 0x339e06187a301fe 0x26425c9cb93021d))) (q (q (w 0xd1c5964ce98c3a 0x14f43df8b2d80e2 0x2cb60758b2c99d7 0x7e452e805f19bd) (w 0xbf41a7892d0d7e 0xa343f082db065e 0x33a66fc30f05ce 0x6ec377890709e2)) (q (w 0x61c66f80570366 0x55c59687bf1976 0x339c50982b919d6 0x33e14682e701d6) (w 0x2cb60388ce30229 0x32ee3f081571431 0x337e06782e7155a 0x7943df80d51659)))))) (q (q (q (q (q (w 0x2aee0c48aba83cb 0xb9c556815719c1 0x63c0678a410fc2 0xb9c1468cdf056e) (w 0x2cb430e8004965b 0x2aec3df81e50bae 0xae451582b705be 0xb9c556828d19be)) (q (w 0x145a002c0cf1482 0x33e0af815b06ea 0x19f45a585390f7d 0x3a441541e58eca) (w 0x2ab448382b89057 0xb9414680fd01c2 0x24660828918920f 0x16f441589070dde))) (q (q (w 0x1f6c27880cf0f9e 0x10743df82e50a66 0x19f42d7894b1696 0x1d943ad875903ca) (w 0x55c0ae85e10b82 0x143f3828d02be 0x172e2e58b4a82af 0xb940ab893b0fd5)) (q (w 0x241e172893a82af 0x1f9c0ab85cb0f7d 0x17243f34157800a 0x170c58085149277) (w 0x171459f81149577 0x3392596c05f1603 0xa3416f81b901ba 0xb40fb4b3f85ca)))) (q (q (q (w 0x55c16c864f030e 0x33920abc0c305ca 0x30c0ab82db00ae 0x15e172828d167e) (w 0x1bba0abca950889 0xd0417080f901fe 0xaec0c38cbb0366 0x15c172828d0572)) (q (w 0x40c3d140578f46 0x193e0e08a7e85b3 0x113253fc55309f5 0x172c3f348e791ce) (w 0x1602b87bf000a 0x25c202bc06b0229 0x2a560ae815b183e 0xaea581cb03019d))) (q (q (w 0x30741664b3f8b76 0x6c3774cbb8b8e 0x25c266fc011002e 0x76c339888d02ba) (w 0x1f1c0ac815b00e2 0x3d42284ce1800a 0x33965a587be99c7 0x1f9a673c3c50731)) (q (w 0x2af428a4a95952a 0xbac67087be957b 0x14dc00187be99c3 0x338422485db0a7a) (w 0x18744cb4ceb88ce 0x265e6708ceb0fa6 0x33860ae815b18ed 0x1f3c675c0f519b6))))) (q (q (q (q (w 0x2a5400287c7132e 0x76a002c0050f8e 0x263a4cbc5c515aa 0x10242674a958812) (w 0x2e9e0db8ba695ab 0x2ce62e18b3915e5 0x148c676c3f714c5 0x1f0c4978cdc99df)) (q (w 0x127466f4cf1800a 0x1e22679c7e1095e 0x19d45a54cf599de 0x1efc67cccf119ef) (w 0x1d6c2e287e705d2 0x31dc3e34cfb99e2 0x1ab40ae815b19f6 0x33c44764c7799e2))) (q (q (w 0x6ec1978bea91db 0x1f1c3df834f0ade 0xc646708cf711c2 0x1f0c06787db0a62) (w 0x1cdc35686bd000a 0x1f9c63b8cf10efa 0xba42ed40cf91da 0x2fae31d829e8d5b)) (q (w 0x2bcc4a2c30f1289 0x5640ae890898ef 0x331a484c0050f86 0x33c3f58cf18c32) (w 0x33ee258860699ef 0x10e45fb4cfd861e 0x333463b829e99ff 0x1cac46d84cb0912)))) (q (q (q (w 0x339433a867b125e 0x175c67587c705d2 0x143e1815902ba 0x33dc3e980cf0fd6) (w 0x33962d9844498ef 0xc3c06a84b110ea 0x31da675c35d0aa6 0x31de06787eb0c2e)) (q (w 0x31da31ac0d50c69 0xab455b4cf78a6e 0x1f5c29887db1696 0x2d2e63b815b19ee) (w 0xa7c5798ceb09f9 0x1cdc31d872b0546 0x1f5c3ed8ab70e7a 0x5740ad853b0a6a))) (q (q (w 0x143e1815f02b2 0x2bce63b80cf0fd6 0x2bce5798b4b0f7d 0x26625a5c8ef053d) (w 0xfbc273426f84de 0x107c2f385ae98ef 0x124a675c15f02ba 0x189c55f4cf7877e)) (q (w 0x2c0c0f280ff0fb6 0xd41ea836d0dde 0x183c222832f0ade 0x1f842d2841d1106) (w 0x1d6445a8af30fce 0x1f1c06787eb0962 0x7963b286b519c2 0x16bc2ef861b19f9)))))))) (q (q (q (q (q (q (q (w 0x4dc3ad815f03ca 0x12c40a881310232 0xc3c06a80cf0fd6 0x17143b2863b053e) (w 0x1f0c484815d02b2 0x2bcc3f387a3000a 0x236c26581e58fa6 0x2bcc3f385c50ec6)) (q (w 0xf7c2d2844a8ddf 0x1c3c34b87a396b6 0x236c2668cf7077e 0x1d8c6758889116a) (w 0x1f7c2e2875b0eb2 0x1bbc57987e7019e 0xa4c54840cf83ca 0x1bbe20084cc83cb))) (q (q (w 0x16e4228873511cd 0x1cd617082db01d6 0x1faa3efc00511bd 0x145a46fc61719f2) (w 0x1cbc0ed84fd0726 0x1a7c352894b0cf2 0x2a460af815902b6 0xa8c3f580d51251)) (q (w 0x1f5c3ed8a9119ba 0x237c4e785370a62 0x143e1815902ba 0x33c3e78467084a) (w 0xcdc3ef87ea91bf 0x1ab44e787c70c2e 0x119c46f87bf0a7a 0x337a3efc0cf0f9e)))) (q (q (q (w 0x1f7c49d47e18fc2 0x16841f8858091bf 0x307c4d5493b8b32 0x1f7c59c87e69523) (w 0x159420985a095e7 0x1094232875e9607 0x24542a98af28ebf 0xa7c18784b10c16)) (q (w 0x143e1815902ba 0x1fac3ef87e711de 0x1f7c47687e68fd7 0xe0c66847eb8fd6) (w 0x17ac1b387c70fc2 0x157c3048b5512e2 0x1f3c0ae815b0962 0x15bc50248ed819e))) (q (q (w 0x1fac232861e91df 0x1fae3ef80cf0f9e 0x15bc3f084110b35 0x1f6c43a85150bd6) (w 0x23b42af836704f6 0x42c3eb87870a72 0x12c45aa835d09fa 0x1ad40af815b0fd6)) (q (w 0x1d644a5875b0e56 0xa7c18787630dc2 0x5640ae82a301aa 0x1d9431d84650fa6) (w 0x1f9c2e587bf11be 0x1f3c00287c30fbe 0x2ac43f34005819e 0x33cc22041598fbe))))) (q (q (q (q (w 0x1422e845f07ea 0x1606787cf084a 0x144b882d90f8d 0x56c06a8159111a) (w 0x242406787cf02ba 0x311a002c7df0fce 0xf3464340cf884a 0x56e2998cc482b3)) (q (w 0x1c9a0aec533174d 0x8645ac415f8936 0x172e2998cc285b3 0x1e603c800b00f5) (w 0x296a03dc5371999 0xf540994727877e 0x13ac4d7478787a2 0x1f0e2558c948f7f))) (q (q (w 0x182c50e85b3187d 0x39c19484b10c0e 0x1f3e00d89e08f8f 0x16cc222803b1205) (w 0xca44928a1d0c16 0x264a3e9c4b101ce 0x90417b80bd166a 0xb340ec82a3053e)) (q (w 0x1ad433e863b1356 0x1f5e00281a50502 0x1f5c0ec821b053d 0x694140867d0c76) (w 0x1f5e140863b11c6 0x1f5c399839309f9 0x145c0ed8ac70a8a 0xa8a3edc4eb034a)))) (q (q (q (w 0x1840ed47df82f2 0xba42eb47e1834e 0x159c13c85a08fcf 0x17ac24f89248fd7) (w 0x238e29e8ca691bf 0x1762476c3d30c15 0x222466045d985ce 0x15bc4f94909911a)) (q (w 0x1084077844e924b 0x30024f0c3751327 0x77c1cf84fb04c2 0x27ce33c86df0e5e) (w 0x13f2502c53d0fcd 0x7ca50ec2a31886 0x1a441364a5b8a76 0x26a428a4691800a))) (q (q (w 0x144a4d4c2430482 0x2bce2758ac786ea 0xe6459cc41d1065 0x1b843ac88890896) (w 0x3d40884b598ec6 0x2c4e42c8b12974f 0x30062b383270c15 0x133a60fc0ef0899)) (q (w 0x113a5e5c5c11796 0x8640bf4c3f86ea 0x311e2048bca82ff 0x9742be838b00b9) (w 0x31de63b84e084bb 0x138a643c4ab0c11 0x32aa64ac4130952 0xc6c2fe4cc188ca)))))) (q (q (q (q (q (w 0xa045d8834c9987 0x179c3074bb1866e 0x30866108610998b 0x28962e28a250ec5) (w 0x132a666c5b70889 0x175266ec4cd077e 0x144fe4cdf8c2e 0x29e60028a7893fb)) (q (w 0x1fca49ac0051269 0x1431047f3800a 0x2600280088c43 0x18c2312c0050c49) (w 0x143144631800a 0x18b6002862c8c53 0x1a22343c0050d0d 0x143414689800a))) (q (q (w 0x18ae002862a8d07 0x206233fc0050cfd 0x145674819800a 0x2d960028b64959f) (w 0xbea48bc005122d 0x145c342fb800a 0xc7e002831e970f 0x285256ec00515b9)) (q (w 0x1458d4a15800a 0x252600289489637 0x301a5d4c0051751 0x143b34c07800a) (w 0x1d9e2018916800b 0x2812670c53b0d59 0x33741d34ceb8c2e 0x18b433781ae99e7)))) (q (q (q (w 0x33dc34d871099f3 0x33f6316868699ef 0x2cd4316866f0359 0x18a43a44d01817a) (w 0x112c1f283770aee 0x14bc2914d0390e2 0x1fd2682c4ef0376 0x1e82683c83d02e6)) (q (w 0x16042cd4d098812 0x13ec1e2855c9a17 0x34360b984eb0f7e 0xdc01981230269) (w 0x19b40d64123801a 0x11a45e84d0f8d06 0x4400b871297a3 0xe9a688c84f0036))) (q (q (w 0xf444764d138c62 0x34560b982a291db 0x7ca68bc72f0f7d 0x180a68cc1f9005e) (w 0x8dc09b4d1b8b6a 0x58c50742398472 0x13e268ec527141f 0x1c3c2474a6f94de)) (q (w 0xb94504470f8d2e 0x6f41c485249a3f 0x348e12185769a43 0xb8416e81b31379) (w 0xb9441549bd85d2 0x349607484449057 0x1812693c0f50595 0x298a694c54b0aa2))))) (q (q (q (q (w 0x5cc0ef4d2b80a2 0x1482697c67d1a5b 0x1534698c52300b6 0x29b42944d338a9e) (w 0x34d62a7854d038a 0x14a2635c38918d5 0x34a44364d3794c6 0x34e60d289aa9a53)) (q (w 0x326a69dc1030f71 0x25ba69ecc65084a 0x6940ee4d3f855a 0x209469d82e09a83) (w 0x351621285bc9a87 0xa346a3c54f0aa2 0x352e1b785269a93 0x35362a7854d0a41))) (q (q (w 0x6ec3ff807116d5 0x153c2a68523033a 0x35464b787fe9a9f 0x293a6a9c4bb0f71) (w 0x14a46aac2e306de 0x356607186b89aaf 0x180a6adc87510d9 0x14126aec54b0aa2)) (q (w 0x8246afc5071992 0x165a6b0c54f0a96 0x358e427861d0832 0x153c2a5854d17e2) (w 0x154420e85bc9acb 0x9846a74d678a9e 0x82413e8d6510d2 0x148c1078d33038e)))) (q (q (q (w 0x20926a7c54d0a9e 0x3141ab4d65921e 0x3d44f440398072 0x27a66198450818b) (w 0x17244098d2f0ec9 0x34be42c82610006 0x354c27281530f71 0x1ffc0388d2f109e)) (q (w 0x14ac2ca859304fa 0x8246a7853110d2 0x34ba2cac449041e 0x1654232884f00e2) (w 0x14c4434852b0ffe 0x112a2cac4491a9e 0x204c1b7828d1ace 0x77c0ce81730a52))) (q (q (w 0x153c2a6807103ba 0x1d9433e87ff04c2 0x210c2e387591112 0x21a429588590b2a) (w 0x34a22cacd4f0a62 0x3592694c30f0632 0x353c29888690b2a 0x6ec6b2459584c2)) (q (w 0x34be5f8852310d2 0x141a6a7c5330b29 0x84c107885911ea 0x20b247ac54f0a96) (w 0x34ba416c54f0a9a 0x9842a7854d1a9e 0x28da697c595109e 0x28de3b287590d6a))))))) (q (q (q (q (q (q (w 0x13d460c4d698b8a 0x1d9435a80f51ad7 0x243a6b6c7591112 0x321c436490f84c2) (w 0x321e1a6830f0632 0x152c2a883191ab5 0x11a45314d5b861e 0x34cc29081e70bb6)) (q (w 0x243c43485350a46 0x16542a783b50a9a 0x10946604d339a5e 0x128c2128c2c9983) (w 0x35c64a8845c9adf 0x35ce6998d3b1049 0x34bc6b984651ae1 0x209441681f10376))) (q (q (w 0x321a6b8c5951a66 0x1d9419788130d8a 0x34d42e082e1051a 0x21a46b88a6300b2) (w 0x20b4294853503e2 0x34bc69988250376 0x152c1da854d0aa2 0x321e2ca82610a9e)) (q (w 0x169465288f71049 0x1d6444488b50896 0x14d40f888690b82 0x321c185836f0b2a) (w 0x148c1c4884300b6 0x32962a7854d00b6 0x148c0ce83371ad1 0x21a2697c54d0a9e)))) (q (q (q (w 0x148c0f38d2f0bb6 0x16542a7854d1a9e 0x23fa229cc8708a6 0x7c443482e1065e) (w 0x20940dd882d0a6a 0xc2c6528a6308a6 0x321c2ca8261076a 0x15346a785268617)) (q (w 0x114c0f4852088a7 0xc2c2ca854f0a9a 0x1b14130890c8617 0x7ac15e44538eca) (w 0x3d408780d50572 0xcd448b41eb861e 0x321e6ad83528b2b 0x17143b286c504c2))) (q (q (w 0x34be50082e2994b 0xb6a35cc1870d71 0x320c41282e5051a 0x17043b286c51962) (w 0x32c6652881304c2 0x359c699c0eb187d 0x2184172828d05be 0x7aa69ac8430616)) (q (w 0x7ae2e087650cc6 0x9fc3b286b51a4d 0x222469a882503d6 0x210c65885c10eb2) (w 0x209419b8ca51026 0x17043ac88891a6a 0x13ea0f5cca51026 0x7da658c221044a))))) (q (q (q (q (w 0xb9414689190d72 0xb9414682df01fa 0x3294409890f104a 0x34ec16f46b983d6) (w 0x1ae40f78d65051a 0x984652881303d6 0xc4418b868883d7 0x11446ad88fa83df)) (q (w 0xb8414680eb1026 0x21c235cc26105b6 0x23ee44488b51106 0x1ae419783510d76) (w 0xdd4062882505d2 0x218413084671086 0x32960f588690616 0x31c42788311595))) (q (q (w 0x10942de88e50532 0x3d446d88430f72 0xd345d886c301d6 0x84c2a888131ab6) (w 0x209419b82610a9e 0x247406288428427 0x1ab4412821305d6 0x7ac4348ca504c2)) (q (w 0xcdc356882483d7 0x213c06280028427 0x98417685d50c3a 0x20c62ed87ff0582) (w 0x314472c4251085 0x35842ed82ab0b7a 0x152c2a888310a0e 0x24d2418c2610a9e)))) (q (q (q (w 0x7645d8c283050a 0x24bc4ca829f16be 0x274435e86bf0aae 0x178418c817306a6) (w 0x185c6b0886d10b2 0xc2c43082610a82 0x1754652c8130ffe 0x176c418882505ce)) (q (w 0x236c266483183d6 0x5cc693c1df0cf6 0x204c6b0807110b2 0x34d63ff826105ce) (w 0xcdc4c5c0711315 0x34d469dc825034a 0x165c2008419109e 0x9842a5854d0ba2))) (q (q (w 0x9f43ff830b10c2 0x210a69ac20f0412 0x21845eb8d4f88ce 0x24026b2c0710616) (w 0xdd441286b9065e 0x185c4368d4f018a 0x15346b284010b2e 0xc2c43082610a96)) (q (w 0x7ac41887ff1a6a 0x9f42a5854d1ac6 0x1ae6107820903d6 0x216420584eb177d) (w 0xef4314850d0df2 0x69c0b4802b06ba 0x278c0ee81df073a 0x9842a5807113c2)))))) (q (q (q (q (q (w 0x1be6185886106ea 0x252c44487650cfa 0x170c3b186e10eb2 0x20c423288429063) (w 0x318464d4831909e 0xc2c1da8d53084a 0x240437c88429203 0x252c44487650cfa)) (q (w 0x170c3b186e10eb2 0x1ae4434884f1062 0x83c104827d014a 0x245a13ec1eb0ffe) (w 0x20c618986f98636 0x69c05e8027159d 0x7740ef8113022a 0x198c22480711a82))) (q (q (w 0x1ffc2e487650cfa 0x21a40f5830b10c2 0x77a480c2610d72 0x9c6034c9b82e2) (w 0x1c466e811503be 0x169420f860f0ae2 0x236c480884310e2 0x198c33e8889116a)) (q (w 0x17243b287590ec6 0x150435c886904fa 0x1ffc185886104c2 0xdd453d41eb83d6) (w 0xd7c2b88c0684fb 0x13f4579841f06c6 0x1c1c395894b0896 0x77c4f986750ce6)))) (q (q (q (w 0xb9c409807102e6 0x1ffc13085410a9a 0x14dc42c84eb0b26 0xc2c43081eb06ea) (w 0x356c5f587828d73 0xd32383c44b1106 0x1c1c38586c51ab6 0x9fc146881302e6)) (q (w 0x98417082df065e 0x21841ba8639104a 0x198c4ae47078616 0x1c1c07584510e16) (w 0x2164185886106ea 0x1ae43ff81eb0a6e 0x21841ba8639104a 0x321a35cc7ff0616))) (q (q (w 0x5cc0ef86790d82 0x984173881300e2 0x21642c987ff11fa 0x1ae442181eb0a6e) (w 0xc2c43082611a76 0x1ae60f5853d0ffe 0x1c1e19783371a85 0x240635c890f10d1)) (q (w 0xc64409828d1a89 0x154429f8a9710da 0x2404412830b0a9e 0xd3418781eb0b26) (w 0x1d9436286b904c2 0xb8c14682f2921f 0xcbc38387b90206 0x240441286b9121e))))) (q (q (q (q (w 0x7c43838350921f 0x9843b286c5121e 0x1ae443485c303d6 0x243e4448c3e83e3) (w 0xd424f9c5c90eb2 0x359c69982e3065e 0x1b14185886104c2 0x17243ac88890eca)) (q (w 0x1ae443481f11086 0x29ee1978bce83e3 0x7c60f889011049 0x17240d28337146d) (w 0x21a413087549203 0x23e44124a378d72 0x1814409886d051a 0x164c51b830f1a52))) (q (q (w 0x22d40f8854b0aa2 0x21a40f585c90eb2 0x16c60841eb8d72 0x31ca0f8c1cb0392) (w 0x252c13e46b980b6 0x7842834a379112 0x7ac2a7854b03d2 0x2fae2d4844a979f)) (q (w 0x22240f5819d04f9 0x21842e487591296 0x354c22d427d8616 0x10941da81b9071e) (w 0xc2c0f5846503e2 0x114c4124c73841e 0x9f442185c918e6 0x9ec5e6879c84fb)))) (q (q (q (w 0x9f4427876311b6 0x1d9433e8d510b92 0x7ac0ce82610b92 0x114e344874e84fb) (w 0x31ce255861b0c15 0x284c2de80c91ab1 0x83c2a881cd051a 0x21a40f0830b0a9e)) (q (w 0x1ba2064c1eb04fa 0x98448e884301ea 0x79c0f4827d10d2 0x7ac06481b9104a) (w 0x24120e6c30f01aa 0x3240dc8825033a 0x73415b80c984fe 0x7360f581e703c2))) (q (q (w 0x79c0e680c90575 0x1cf2064c1eb03c2 0xd4a0e6cab71882 0x79c48e41e1853a) (w 0x9f443481eb03d2 0x9846ad81cc83cf 0x7ac0ce830b10c2 0x2f3c42c80c91026)) (q (w 0x19ca064c1e71086 0x353c03881dd146e 0x21840ce82610bb6 0x21a418581eb0b26) (w 0x73606487ff04fa 0x164c0e682e71949 0x3240e4827d10d2 0x73618581eb041e)))))))))) (q (w 0x3242eb8d350ba9 0x7360e6827d10d2 0x2ada0f3c46703e1 0x21640f388431a7e) (w 0x218413081cd0a6e 0x83c06487ff033a 0x9f4434830b03d6 0x193)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(2,6247244619348885847475056300572676),(3,71939794175233697900789892),(4,220453289377796),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(28,7342691439533838475398),(43,153934379515921),(60,11275468937),(61,9335174023513095176360),(81,53331683213320),(87,1121523314164293729),(98,5838921776),(100,1925297),(103,136904097587350),(104,53198639737299335484866695),(133,180326417072145),(143,8191196642473344655502),(145,66498963705999737574637701),(147,8191349768708965974158),(157,8228238736213790589068),(171,107602515458931721138618404),(172,1153060607324987597),(173,1040432680737775752),(174,127006881996969),(175,140754468692184),(189,10773132750418941878276),(190,10773348923201055662084),(191,10773348927599706152964),(198,8523251547150365376681),(200,436899747497435206),(202,810742502202318980),(203,1026915284316102788),(204,1026919682362613892),(205,1026919682631049348),(214,10846928735012546469894),(215,10847144907794660253702),(216,10847144912193109417990),(227,819750800968704134),(228,1035927981531660455),(229,1035923583082487942),(234,1139547059999326328),(240,1441181021038223381),(242,9224227824150620070047),(243,9187514494830830223527),(247,1842030525804879918),(257,18791718953),(265,9187537022177634492479),(278,27649646684),(284,1067474069577007252),(291,1396146124410445839),(295,128452426897000134244352014),(302,591804859909034297331337461895),(311,62870599741582824055120008),(325,21475860539),(331,1139534964633067667),(332,837769598330101906),(340,176478126571600),(342,2941225),(343,71335183677961894706487477),(354,8412548563055132721192),(356,1396172513025081391),(361,9335174028461703037104),(363,1031445275443626117),(364,14021128846212858257453),(378,103366241173668),(381,262462330902642123870004674578),(384,1135011022027194523),(388,124258908332187),(399,37480611392548597437677612),(418,12819284126),(419,19931512840),(420,9335178524913900683425),(426,887298196832829572),(427,896305396087570564),(428,950348591616016516),(429,124804368744580),(438,125358017388676),(453,126458200178887),(454,175925887311889),(455,126457663250566),(467,1837526928123871308),(469,923326993851793540),(472,932334193106534532),(475,986377388634980484),(476,119860593524899),(484,126941195970631135958433804),(499,1022653937483565694363330273350),(500,828762948696719423),(501,15680227902597896912910),(515,1585320401323008017),(529,136350247559288),(536,8117553784115428581524),(553,1652879341253935148),(556,1153058409375260853),(570,15827855904980976943130),(577,1008928926440472731),(601,76473266007791356970631330),(616,1139548160517742812),(630,216060880781411),(632,15436906723),(634,1396161518378606614),(640,1049447026616762533),(653,279256165802983460),(654,563003285842878534),(685,1639370194458083372),(686,1639378441399271468),(694,1135037413527748780),(699,1648378493358686254),(704,131407076245678),(714,262470492037476331143924473900),(727,1878068121400131634),(741,633901773380122498155723169954),(748,1153058408301519029),(760,138555311210682),(763,114861087508179586625601596),(767,563009333223718960),(768,77682818980673498643841172),(774,15385084510913977376818),(784,213856219611140),(785,162730472685604),(786,216055242866692),(787,70730462401132714161070230),(788,218254266122244),(789,1751958533056086060),(790,222652312633348),(791,14942250038961048272902),(792,224851335888900),(793,7748447747163028619411),(794,120960775135253),(795,27918082140),(796,463918595073040425),(797,3547445),(798,68725987049532),(801,3318031),(803,3481873),(804,1477234009393643528),(805,3252501),(807,8781695141208258961583),(808,3252503),(809,10920657160112907026437),(810,8120967248),(811,1256562576193077324),(814,68725987049525),(816,3514649),(817,3547417),(820,3252517),(822,3252519),(824,3350823),(827,7748434239112925577363),(828,3481897),(830,3547433),(831,1769972931565568044),(832,14646976032994075500562),(833,1783483730447679532),(834,14499402080404399087634),(835,1819512527466643500),(836,1842030525603495980),(837,14905230450026009223186),(840,121332028120386467543837097988),(842,3350833),(843,1751958535203831884),(844,1769972933713313868),(845,1806001730732277836),(846,1824016129241759820),(848,137454121574547),(849,1333121018595975206),(852,945853788954214547),(853,1860016886029533206),(854,1121523865061089449),(855,549473243091058726),(858,3547447),(859,13209309965288424849455),(860,972895731106242695),(866,3547457),(867,8301827554674377588872),(869,3252549),(870,3285317),(871,3318085),(874,3252551),(878,231452566929416),(879,3481929),(880,3514697),(882,1544791303614152742),(883,1801489334743490578),(885,3318097),(886,3318109),(887,23624032353),(888,80273342496875),(889,756685010740740136),(890,1026900988382969956),(892,309517049676330112222100930606),(893,1134987379439861884),(894,963850593599782998),(895,819735405523927094),(896,100615985479827),(898,23019364414),(899,1058464122281443391),(900,3514711),(902,1035908187637710950),(903,3911142140323983638604),(905,1008886589873487968),(907,810728206269186100),(912,118761685811348),(913,70730683699002957085638806),(915,14021128846212858519629),(917,3416421),(918,3449189),(919,3481957),(922,945889561694859127967733563479),(924,3449191),(925,3481959),(933,65591494578024475350147206),(936,107605761626495690282967060),(937,1860053722890649650),(938,8120664112),(939,107605761594952351419375657),(942,3121529),(943,139103322169492),(947,262472608100405039658971807788),(948,15385039458423552778281),(950,3137893),(951,1117012568181407864),(956,3137845),(957,107605761626495690752827428),(963,923346238124064922),(964,8560329705973257527465),(968,1724912745834758166),(977,115465403821309382422569039),(982,86871217586308),(991,13134545706772720951337),(993,1153060608197533877),(995,140754468774069),(997,544968543817842708),(998,544968543952085012),(999,8634058124478226407589),(1001,140754468765877),(1003,71951726636971100703095590799884451849),(1005,886454532439467932373360123940),(1007,11363649242107861958661),(1008,1333122117302255623),(1010,8120680508),(1011,1153058409375260841),(1013,9445872504002324045969),(1017,7220787912409933663545093641322532),(1027,1035926876180766772),(1036,1788117074393088004),(1045,824258249557876869),(1046,1058473471284535465),(1047,1391671665264181284),(1048,37782842978067640652111918),(1049,120960373129285),(1050,972895731105456151),(1051,1116972980930379896),(1052,27716411414),(1080,188023401275474),(1081,1540287703248683087),(1082,139105000063164),(1083,139105000063037),(1084,2892057),(1085,53332488126472),(1086,855785096552554646),(1087,153935184723973),(1088,25636610110),(1089,25636266046),(1090,154487222747158),(1091,47833453608968),(1092,3383639),(1093,3210102802482377187369),(1094,3383607),(1095,1603350193599430733),(1096,279253417023684628),(1097,3416445),(1098,563017030140919868),(1099,563017030879158364),(1100,563017030409396301),(1101,923346238124015764),(1102,421967749281292422864199527452802608578564),(1103,1071984270166614182),(1104,846777897163571333),(1105,154487222845462),(1106,1720545486119034902),(1107,188570405363734),(1108,1013432525396541492),(1109,188022327238678),(1110,2941239),(1111,138003475005588),(1112,9445872506202152960148),(1113,1396149973036736534),(1114,3383679),(1115,3137917),(1116,391858251719172118),(1117,1612349146651205702),(1118,3137657),(1119,3448953),(1120,2891897),(1121,25568968752),(1122,33551602663466231273193518),(1123,436896997980028950),(1124,67077592064092),(1125,25703489616),(1126,27716960318),(1127,21542944830),(1128,3121461),(1129,463926292795146262),(1130,1139538264443338948),(1131,436899747228958790),(1132,3137895),(1133,3514721),(1134,614087176374680818892150145172),(1135,140754468692149),(1136,25636610158),(1137,139104932528297),(1138,15772311638),(1139,1720563081526566934),(1140,1603372183831986244),(1141,2892085),(1142,1153060606586691772),(1143,1062977067220328529),(1144,210015110414398),(1145,27917778992),(1146,1058473467928977508),(1147,25636585527),(1148,25636610103),(1149,227056064061502),(1150,140754200223928),(1151,8120680496),(1152,66527366144041),(1153,130307430326404),(1155,139100503318697),(1156,1860034478551121942),(1157,544965795038437381),(1158,21475287088),(1159,1860043276791988246),(1160,1387138925356941332),(1161,25636487219),(1162,1153060608197492924),(1163,32039854985043497118449708),(1164,7932928714643804070023),(1165,103366442524819),(1166,136904768676024),(1167,123709823836308),(1168,3449175),(1169,1603336997244919844),(1170,1153049059767738449),(1171,188029843726418),(1172,139102718148756),(1173,7674638263316085088398),(1174,1053947328648847525),(1175,3416373),(1176,1153060607593390268),(1177,140754468577468),(1178,262474420308376188456381071364),(1179,1139511873076895877),(1180,7010591510958125162646),(1181,9445795942810135167150),(1182,3137857),(1183,7382482992),(1184,1153058409375244457),(1185,1139534415279980692),(1186,1153060607592603709),(1187,3449209),(1188,218256749289476),(1189,3383655),(1190,2941285),(1191,25636331582),(1192,950360688727212182),(1193,25636094003),(1194,1013432526134640680),(1195,1720563079982800918),(1196,8523224525002509770911),(1197,563017031751532604),(1198,18790817814),(1199,8120664119),(1200,32989040254996),(1201,208915598639164),(1202,208915598770236),(1203,208923115102268),(1204,563017030878871612),(1205,4612100382582146220070),(1206,10920927384338228887560),(1207,162730942472230),(1208,170427993702438),(1209,233659576123433),(1210,27649359932),(1211,2531625),(1212,2629929),(1213,1017933926403367090),(1214,180333127974920),(1215,33551602663466231273193535),(1216,3121509),(1217,3137879),(1218,210562315862086),(1219,15237506057473788264470),(1220,3449161),(1221,34088082022438),(1222,436899746759098376),(1223,53331683229704),(1224,140754200305848),(1225,188022327394323),(1226,3449129),(1227,544958097450631176),(1228,62870636662092569238446216),(1229,1855551774141546556),(1230,1387141674270367780),(1231,1603349094557589540),(1232,828762948898160788),(1233,139102919516319),(1234,70124486732194071404748933),(1235,9224371956933029675167),(1236,108210298300736012535848998),(1237,1396149973036736550),(1238,1139539361270186146),(1239,13134536697924198768681),(1240,67076719607870),(1241,67102098387169056237207694),(1242,579411555725583813176189960340),(1243,1126024165750956215),(1244,3121495),(1245,26297162157928486757777430),(1246,616564868735153834017265303702),(1247,208915598770268),(1248,170427993727014),(1249,1387199398496583700),(1250,13134568224770857803817),(1251,23689936956),(1252,53332488470588),(1253,279256165802983444),(1254,23019135068),(1255,140754200363223),(1256,563017030878797872),(1257,68723168157734),(1258,9445804950007913504935),(1259,24093081710),(1260,8117414157133750108307),(1261,9445746394417134690464),(1262,8191210140077751713937),(1263,2695465),(1264,188023401275411),(1265,180325276237865),(1266,18791718920),(1267,1121523316177813670),(1268,47833453879318),(1269,75868175800576053846638739),(1270,27917451272),(1271,27917623316),(1272,117658348609669),(1273,544992185599803414),(1274,8191210155471317229718),(1275,153934379532305),(1276,1017933926738911410),(1277,180324605132841),(1278,14093861969749598650412),(1279,1711436584052031539),(1280,18791718932),(1281,14020088513049064480837),(1282,140754199961769),(1283,1139540462862303411),(1284,846777897297813668),(1285,8302007728900404797638),(1286,1950092727203282982),(1287,8634116660276118233255),(1288,210022761488506),(1289,1121496924677243028),(1290,234199826416320516),(1291,1783483732595425356),(1292,1053946228801650850),(1293,118761349423125),(1294,30528992813381748808515604),(1295,9445872497403442266260),(1296,2531609),(1297,2924873),(1298,66525822763076),(1299,6493970066010637697160),(1300,31133566403654604560826376),(1301,1121499673590669445),(1302,32947139744651717431099436),(1303,92370050818182),(1304,828761849185280148),(1305,2695449),(1306,27716411430),(1307,227056064061478),(1308,1121499673590669476),(1309,18858098736),(1310,11275468809),(1311,436899746758688776),(1312,1121500773102297238),(1313,9335097462319832473764),(1314,103366442524835),(1315,279253416017051656),(1316,999917328870326343),(1317,999917328869679127),(1318,18790817812),(1319,188026622500934),(1320,1013430327178879174),(1321,9150553435095270719608),(1322,68725651243063),(1323,153935319212039),(1324,193520556613641),(1325,75264081708555524902273188),(1326,3449113),(1327,2629913),(1328,1130522268155822230),(1329,117661570228358),(1330,9445854489603680559238),(1331,123709958054038),(1332,238718270457413640),(1333,140754468831420),(1334,896317493198864519),(1335,3984951637364395507720),(1336,15385147558008749203476),(1337,1044961022799282309),(1338,7674624745369370738828),(1339,8117414164280978440340),(1340,4095641104608263618604),(1341,828762947890700311),(1342,188570942341128),(1343,1603411766250586148),(1344,23958028296),(1345,9445746397715938082976),(1346,9445746396066469306528),(1347,1121523316177961144),(1348,71937838568131166416920721),(1349,8633904988345255444642),(1350,68727597662268),(1351,66527366406166),(1352,544969643463712806),(1353,8389599294),(1354,53331011706888),(1355,1153060609606852796),(1356,1044962122310688903),(1357,1022420481855627428),(1358,1022418282630906004),(1359,127008962560166),(1360,3121273),(1361,8523224525002509566087),(1362,67102393539577835217404049),(1363,8634103167071704154309),(1364,1031425481885761669),(1365,1076461478293684399),(1366,828762948898250902),(1367,1612349146651205670),(1368,3375225),(1369,8117414159882596286597),(1370,1612345298226036774),(1371,1612345298226176038),(1372,70728949673533180319285396),(1373,544996034964373542),(1374,495452590436761638),(1375,1071984270167023814),(1376,77380587570812985120686244),(1377,29059162171),(1378,139104932864184),(1379,1612349146651181143),(1380,210014103388219),(1381,136903963369620),(1382,118209647992979),(1383,3173083187703512612868),(1384,154486752968712),(1385,68725987049534),(1386,193520556802065),(1387,170428463505427),(1388,99143944944950097314693188),(1389,1153060607593251003),(1390,234198726703366148),(1391,8187789372),(1392,4575269962973801201740),(1393,28992028734),(1394,162730942472228),(1395,120960776290485),(1396,139102718148789),(1397,990910679371653253),(1398,9150589481488032718968),(1399,1720545485649223727),(1400,53199119357156548477517959),(1401,1612349146651205719),(1402,84634990209952006361120772),(1403,436886548726816776),(1404,194067963502614),(1405,208924121587772),(1406,120960776290325),(1407,8412706204990915911840),(1408,8120336392),(1409,9445872504003465158832),(1410,68916889132202542184530068),(1411,229256563884124),(1412,9150553421901131186296),(1413,210014908588079),(1414,25635987503),(1415,18791702536),(1416,9150431836806961201300),(1417,1026940575633997924),(1418,4575283472122610548780),(1419,4575283472122610548785),(1420,14094960856854770073646),(1421,37480722140567033904218156),(1422,8560081976655523119113),(1423,195720251220004),(1424,108312969494662),(1425,9298127387684947132540),(1426,1373656166504710220),(1427,1396146124343336982),(1428,688378080897308045903734677522),(1429,15385134053259932745778),(1430,9194905620),(1431,9150431836806961070117),(1432,28790497372),(1433,8120967260),(1434,1612345298024325127),(1435,1612345298225864751),(1436,120956211847237),(1437,544994935452770340),(1438,136903626825749),(1439,950360688592978068),(1440,8120352776),(1441,1603340847884836932),(1442,3129451),(1443,1139547057314660516),(1444,25636094011),(1445,544968543817842724),(1446,3129403),(1447,13134536697925876686916),(1448,8120352788),(1449,1612345298225651719),(1450,120960709066900),(1451,1153060609606778989),(1452,13909835904864723009606),(1453,1720568579890094159),(1454,120960708673605),(1455,1333121018260430853),(1456,21475229743),(1457,8120565807),(1458,115456326888307565126860844),(1459,20736819220),(1460,9297974246605583335548),(1461,544961945942671368),(1462,216195324518236168),(1463,3088713),(1464,66525822746632),(1465,1837529677708247086),(1466,990910122031710216),(1467,23623114831),(1468,120960373522613),(1469,120960709066933),(1470,25637150842),(1471,7932955736241568268447),(1472,1783486482179801134),(1473,7637744768021773295756),(1474,1040449725315408017),(1475,1819512527466668073),(1476,1044962122311065775),(1477,121510397182038),(1478,14832050273),(1479,981902380337037398),(1480,8412706192895818137760),(1481,34088887173140),(1482,1477236207812411397),(1483,25637544058),(1484,5192923326925426808108076729073826),(1485,7674638256168252850309),(1486,1026939476390346884),(1487,20871757886),(1488,932332543772033160),(1489,11437445226701466550279),(1490,75264044833085625088704680),(1491,1261055728110698504),(1492,51509735027116656698627264127892078596),(1493,53331682820104),(1494,70730573144656898392965268),(1495,7674633752568625479820),(1496,262474420123940274566078980100),(1497,70126220951332925597876358),(1498,463901001410486280),(1499,138555311235258),(1500,69823657410009289765077124),(1501,8117490733720645304465),(1502,7674633752569565028492),(1503,1612345298024800335),(1504,13209454080476299665487),(1505,175925887344657),(1506,141304157634657),(1507,1711436586065690677),(1508,138555311210687),(1509,66526963794000),(1510,23623114769),(1512,1139547610023649464),(1513,1153060609606852828),(1514,117661771554950),(1515,463924093772234760),(1516,436899747228958742),(1517,188024743452694),(1518,563003285909954620),(1519,139104932790456),(1520,65289927304980062171430920),(1521,69521204589670402033369222),(1522,4612122918174616682518),(1523,68915560935102388437680260),(1524,120960977502356),(1525,188023132840006),(1526,1044961022799421613),(1527,140754200355000),(1528,9187550532977523703905),(1529,1062977070912282788),(1530,139104932896952),(1531,1121526065091354820),(1532,6752265023136403062824),(1533,118761685827734),(1534,815243901531111464),(1535,9187519006128649724039),(1536,1153060607593193645),(1537,1121527164602982497),(1538,1153058409308528824),(1539,103367068692166221316587524),(1540,120960776290373),(1541,1035925232349929606),(1542,1153060608667295932),(1543,197370525368382),(1544,972895730301067399),(1545,1603340847884836900),(1546,563003285842878486),(1547,68727597809726),(1548,1540278906820018231),(1549,2924665),(1550,3088695),(1551,188022327492627),(1552,14093857468346309992470),(1553,544969643463712790),(1554,1126026915805282482),(1555,1387141674270367764),(1556,170427993726998),(1557,233650919079944),(1558,120960776290437),(1559,1400676115538296870),(1560,66498668558093459783843974),(1561,23018790934),(1562,544994935318528068),(1563,9335065933273747423377),(1564,68009715161149554038136982),(1565,66525151657992),(1566,70126147164355531113824388),(1567,1540287703248683030),(1569,2924853),(1570,972895731106570390),(1571,66526963793937),(1572,36875853429412795251048468),(1573,1873523836016951304),(1574,1139547610023608468),(1575,118761350340756),(1576,237502900961340),(1577,279256165937201174),(1578,175926021529617),(1579,1724939137335443526),(1580,140754200355032),(1581,1153058409308528856),(1582,1013428677173084308),(1583,196267523735593),(1584,999917878962176135),(1585,8191327264457945768071),(1586,136904097587335),(1587,7969961829221199323271),(1588,8560050449808729710601),(1589,8523395679382683246727),(1590,136904768757976),(1591,136904768757975),(1592,1139538264443338916),(1593,139104060448956),(1594,9445746397716005191839),(1595,9445746396616225054880),(1596,139104127328388),(1597,18790662161),(1598,1130525566757953671),(1599,120960775782547),(1600,1044962122512498852),(1601,175925887426608),(1602,1153060608667254995),(1604,170430141227061),(1605,1121523315305283753),(1606,1387177408264028196),(1607,60479649742910),(1608,8006774238283755307172),(1609,923334691372802184),(1610,1153045214564819104),(1611,139102718148804),(1612,9445795942808591663279),(1613,10920711208807335788549),(1614,824256599484973119),(1615,999919528296767638),(1616,70126147096801536703266948),(1617,1139536614907412668),(1619,139104932921528),(1620,126457663250599),(1621,1139534415280095428),(1622,8523224525002509721750),(1623,1008928925903593630),(1624,1603336999258267693),(1625,139104932913336),(1626,14647174191377277050886),(1627,810740302977540228),(1628,2760999),(1629,544965794837348374),(1630,8560320698775277699221),(1631,175930249560117),(1632,139103322169540),(1633,1711436586065559597),(1634,25636487259),(1635,140754200363233),(1636,887308094182588581),(1637,584377824689863841435209760933),(1638,124809335308436),(1639,886453927976544622506294968326),(1640,1040457421293019305),(1641,101167217918116),(1642,136901480063140),(1643,227054990114871),(1644,14020088513049064284205),(1645,170979897040918),(1646,23623114829),(1647,139104932921560),(1648,1121522215793647785),(1649,188022327394359),(1650,138003474841748),(1651,1477240606530576454),(1652,16711950520),(1653,139104932520105),(1654,131406002446470),(1655,70126220951341722831732870),(1656,139104932921569),(1657,15054128489496455102542),(1658,574474002033391384641664237702),(1659,37480611536681379645997132),(1660,30829305680793252013326340),(1661,140754468946108),(1662,32038674249289996760563716),(1663,9187541525228378890457),(1664,59485042142216731330278984096908746756),(1665,103367253146093408602963972),(1666,1071983720276615337),(1667,8412679160296561352741),(1668,1134986279256858705),(1669,71335183682455599869984942),(1670,901327947572958998693593579561),(1671,262460819745340580137078677510),(1672,1008926177124515936),(1673,32039854985043494433767428),(1674,11363649242107862130708),(1675,15680196388944639074345),(1676,8560118009301034123397),(1677,1153060608667254963),(1678,589330189420618157237992784041),(1679,846777347407683748),(1680,8560329705974398263431),(1681,1648378493358686257),(1682,990907379897245829),(1683,3579028664660873478152),(1684,140753259438133),(1685,117661570228361),(1686,10920927384338698674184),(1687,10331032465823809978388),(1688,1071984270166999175),(1691,71939609680763667063554182),(1692,11437445230550093045801),(1694,9187514498681939878094),(1696,10920936392637465042952),(1699,15772344498),(1700,129207046168757),(1701,1071984270166507591),(1702,129208187412678),(1706,103370500236976677299994711),(1707,6937173413731375992851509940633687),(1710,140754468823260),(1711,71335183677961894102401192),(1712,1058473471150293160),(1717,103374594950228149008785430),(1718,1697904892972613687),(1719,1139534415280136325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676383,get4 s2676383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7362a7854b0a0d 0x152c2a680c90b31 0x22ac3c8861483d3 0x7ae07a83371866) (w 0x274a0f8c61703d1 0x18b4337427d834a 0x3bc185cccf056f 0x1a4038894b01ea)) (q (w 0x2f5c38c88c700c6 0x100426684eb06ea 0x210c5f8859b10c2 0x1534235891d109e) (w 0x164e064854f0a96 0x100405146e98bb6 0x11ac427859b00e2 0xd74064854b0a9a))) (q (q (w 0x216447a85050ffe 0x176c2a7854b0dd2 0x1334475829e8dd3 0x16f42cd827f0802) (w 0x15442358433109e 0x21b418c80c90a9a 0x152c2a7850503e2 0x164c42c81cd02d2)) (q (w 0x164e2ed86e91026 0x27a445585110d5d 0x3d419b81eb1866 0x20943ff80030dd3) (w 0x17842c982e705d6 0x2fc443081f110da 0x238247ac54f0a9a 0xa2c1a982d914f2)))) (q (q (q (w 0x1b143958893116a 0x1c9438d87190916 0x17842668899112a 0x10042a78bf110c2) (w 0x152c2a680c90b36 0x13cc47a88130632 0x29e247ac1f110da 0x1ba447249058916)) (q (w 0xb9c15588250b7a 0x21b42f085930aa2 0x15345f8886103e2 0x23d442c81cd0a9e) (w 0x84c140851a91cb 0x358418c82e9104a 0x7340b488e51026 0x7c443688f510b2))) (q (q (w 0x7360f485930ba2 0x7a40e6861d109d 0x7a60b482a6839b 0x1ce443885a9158d) (w 0x7c6470877f1242 0x84e27c8a230731 0x164e0e6853d0ffd 0x164c38e898913c5)) (q (w 0x15342ce8401099a 0x210c1ba80c90a96 0x23960e6853110c2 0x23f44728991109d) (w 0xc645d2881291cb 0x164c0e78209061e 0x185c43681cd0a6e 0x317c27e420991ca))))) (q (q (q (q (w 0x285c314817506c6 0x3cc07788950916 0x150403888871132 0x18e42b888250412) (w 0x13ac2c9837503e2 0x1874427853110c2 0x239430b886d0bc2 0x8260e6853710b2)) (q (w 0x16f4383827f0a35 0xc640b9842503ce 0x83c2a880031026 0x14c42c981cf0a9e) (w 0x185c436861d109e 0x73429b885911ca 0x65a104c2091086 0x22ac3c841238246))) (q (q (w 0x164e07a88f9114e 0x1ce45634639866e 0x1e460b9829e8e0f 0x1ee4081842517c1) (w 0x2f5c421800305da 0x15342ce84010ba6 0x3242a582090b9e 0x14c4430853700e2)) (q (w 0x23960e6853d0ffe 0x23d61a9897903bd 0xb9c4098d2902e6 0x1e741358bb5104a) (w 0x1c4472884f0832 0x16743ff886110b2 0x153429e85310a6e 0x8242e780c90a96)))) (q (q (q (w 0x1541c741cd839a 0x12ec23284608413 0x3ac07a88430f72 0x239623088428b9f) (w 0x16ba5d2c0370329 0x35c14281110182 0x2ed61d083630c52 0x344a5e7c32f129d)) (q (w 0xa0c14f4bd781ae 0x31062b8860e97c3 0x2f1262fc0291429 0x23925e2c1cd0be6) (w 0x23961cf836f06ea 0x1ee469080a11365 0x20b441280f51086 0x44c07588e510c2))) (q (q (w 0x136420c879d00da 0x166c20084d309b6 0x152c1da820f0a9a 0x2ed2050c0c90a9e) (w 0x9b4036811316a6 0x2c2c341867f0d1e 0x1b142a0828b06a6 0x22d44a587650cc6)) (q (w 0x13ac3b186e10eb2 0x224c18c85fb0aae 0x73443485c50eb6 0x119426f420f8bc2) (w 0x2d4c31644d38976 0xa14036811310fe 0x11c437587530816 0xd4c58589170d0e)))))) (q (q (q (q (q (w 0x198c36285410516 0x1d6445a894b0eca 0xc642fd855709d6 0x21a42e2875b1126) (w 0x83c5df85e1039a 0x1d644a58319151a 0x1d6c39584eb111e 0x13660e688690b8a)) (q (w 0x173c26dcd491049 0x153e089839f06de 0x2b5c2b982d919f9 0x150419b8c1711fe) (w 0x1d6c449872b0d6a 0x17143b286c50516 0x136c16cc1cd10d2 0x198c2a7806900c6))) (q (q (w 0x17143b186e10eca 0x136e40981cd10d2 0x189416c866b199d 0x27841cf806900c6) (w 0x222426d884306ea 0x1d8c37087591296 0x73c0e688690b8a 0x129426944db89d6)) (q (w 0xdb400f82d889a7 0x10946a48443104a 0x44c5a983af08ca 0x3543ac894b10b2) (w 0x17143b28663022a 0x153e40981cd10d2 0xb642058cb9199d 0x1a40368063072a)))) (q (q (q (w 0x2efc3ad872b111e 0x17143ac894b09d6 0x340216cc1cd10d2 0x3d41ce857306c6) (w 0x210c1ba8ab715e6 0xb6408981150a9e 0x252c3b28663109e 0x17143b186e10eb2)) (q (w 0x216427581cd10d2 0x153e20f844a85b3 0xb6426d45cf86ea 0x14e4430885909b2) (w 0x198c0e780a10a66 0x17143b186e10eca 0x2860e68869109e 0xce401380bd19f9))) (q (q (w 0x44c08a831b0096 0x25bc47f81df0516 0x278c3ce826b06a6 0x1b142a084010832) (w 0x1b843b2867d0cc6 0x73443485c50ec6 0x18ac39f42d980e2 0x87c2ad8b0b09b3)) (q (w 0x2a342fd8353078e 0x1d6c44985e10a82 0x1b141458759116a 0x73443485c50eca) (w 0x305c288839c8dd7 0x77c49a834b0052 0x204c588816903b6 0x1bac18783190636))))) (q (q (q (q (w 0x44c08a80bd01aa 0x198c36285410516 0x1d8c37087650cfa 0x1c40e688690b8a) (w 0x2a32375c4f30ffe 0x1bac29f47b98e1e 0xb642cd81cd0a1e 0x1534064884f0ffe)) (q (w 0x18b45c346eb8a96 0x25b443f8353008e 0x44c05e85410632 0x2b72409c071022a) (w 0x278c1d0804906c6 0x77a472c0bd00e2 0x27f24d9c16f04ce 0x1c825dac54107be))) (q (q (w 0x3cc56e4c8788ca 0xd741b18c871086 0x204c4728bb513f6 0x44c08a80bd01aa) (w 0x198c36285e10516 0x1d8c3708759116a 0x218429588591366 0x153406482d90b36)) (q (w 0x1d9433e80710a96 0x1bac0e688690b8a 0x2f1442780a10ffe 0xa5407c86a88143) (w 0xdfc55a46a98852 0xb642ce46eb834e 0xb66064854b0a9a 0x236c16c84cd109d)))) (q (q (q (w 0x73443485c90ec6 0x152c2a6859d0802 0x83c26d42d98192 0x216429988610802) (w 0x167416c87ff0a72 0x152c2a680c90b32 0x73432a8868841f 0x1674200820f109e)) (q (w 0x3242a5854d0142 0xe742448b388143 0x83e1ba84cb10e2 0x15441998877069d) (w 0xf0c26742d98a96 0x18ba26dc4050742 0xe745c3833706f2 0xc3c1ae8353069e))) (q (q (w 0x132c2448609088a 0x83c421842505b2 0x1b142a585410aa2 0x2f406a87591112) (w 0x1d943318113022a 0x17243b186e111b6 0x73443487ff00e2 0x284436861b109e)) (q (w 0x2d945c38b60841f 0x100c4fe85e70d3a 0x21644d98b4d099a 0x150410788610a56) (w 0x1d6445a867d0d8a 0x1b8446d84db0eca 0x1ffc03885c90ec6 0x186c42781cd10d2))))))) (q (q (q (q (q (q (w 0x166a107c0a110da 0x236c10782d98dde 0x186c42785c90ec6 0x21a4064854b0a9a) (w 0x83e050886d039a 0x88419c829d063d 0xd4408a81df05ee 0x1b14331867d06a6)) (q (w 0x21a42a085c90eca 0x1e74038826b039a 0x16743ff80a10832 0x3242a5854d041e) (w 0x133c2448d5c8aa3 0x213c2e4876311b6 0x83c2ce84010aa2 0x21a4064854b0a9a))) (q (q (w 0x83e050886d039a 0x10141af8b4f099d 0x9fc6a388428aa3 0x11cc238875310e2) (w 0x132c57084cb1112 0x15042758bc10aa2 0x1d644a5875b0e56 0x21a42e4876311b6)) (q (w 0x14e416c4541839a 0x3242a5854d10b2 0x18c312868e85b3 0xe7c317c26d00d2) (w 0x2b5c1b78aef0436 0x35340528351069e 0x2094200841b066e 0x2184299882d0b36)))) (q (q (q (w 0x1b8446d82d90a82 0x1d8c36286b5116a 0x15342e487650eb2 0x3242a583b5075e) (w 0x21b430d884f039e 0x210a16cc1cd10d2 0xe7c1ae83751982 0x10643ce806d0742)) (q (w 0x150442743af8802 0x171c3b186e1075e 0x14cc29c886110b2 0x83c16c85990b3a) (w 0x152c2a680a110da 0x2860e688690192 0x1112064c3331591 0x69431141cd894a))) (q (q (w 0xb6603883a0841f 0xebe34181a30c51 0x18a21dac3c71795 0x3cc31845418842) (w 0xb9443e454b81de 0x40c25d8a668a9b 0x6bc33f866a8f3b 0xce41998686835f)) (q (w 0xb5e07282d68fff 0xa7a409c19d059d 0x168c28a48258432 0x101e2468406905b) (w 0x1456122824d0a29 0xd344d581d1053d 0x74636286b50c76 0x76a421c3371845))))) (q (q (q (q (w 0x1f5e0b984eb0fae 0x213e03080f30221 0x216630d84ab143d 0x2382430c4730ea5) (w 0x21b6225886987ca 0x17ea43bc1510f4d 0x8fc0d8487d8aae 0x76a472c1db03be)) (q (w 0x3cc030844f0096 0x1f0e30d87c28097 0x77250fc3370c21 0xb3a0bfc1db02fe) (w 0x15245e34b398a22 0x18b43454b4f8a86 0xc5c0bb82a68d17 0x21f618d887c976b))) (q (q (w 0xb8a5e0ccb50d05 0x7142924bc58b72 0x177c5be82dc9847 0x194e0108652990f) (w 0x3296010802703bd 0x32d62a485470ea5 0xa9a65cc66b11c9 0xe9a680c16b062e)) (q (w 0x184c1f28d298bce 0x87c0ef4d338c2a 0x2d2619d8b489a6b 0x5cc140816b1139) (w 0x34ee049805c913b 0x34fe2f482f70c25 0x2f826a1c4ab1091 0x92c0484be1862a)))) (q (q (q (w 0xc3c0f48ac09a8b 0x32da0f4c55f122a 0x1041cf4cb78066 0xddc032839c9a8f) (w 0x352630d880a80cb 0x20726a6c5b10a09 0x14ac2824d4f8c36 0x28410a4d5189de)) (q (w 0x1c8e0508722842b 0x26b24dac0a11369 0x28450c49ad8142 0x189e05086269433) (w 0x2ae2496c0a11259 0x2840084ab98142 0x5e05080168023 0x2e6200dc0a10035))) (q (q (w 0x2845d64b998142 0x2a9e0508aa6975b 0x172a545c0a11515 0x28425945cb8142) (w 0x1f3e05087ce8967 0x34724dec0a11379 0x2845074d1d8142 0x283e1df83988143)) (q (w 0xb826a9c0110e2d 0xcd43434d5981fe 0x9241228c16866b 0x4400d86fe9ab7) (w 0x9cc2bd8a889abb 0x30dc3c74d618382 0x359600d86fa9ac7 0x4400d80170e19)))))) (q (q (q (q (q (w 0x354e00b8d529acf 0x158c2834d698036 0x35ce29c81851ae3 0x35d60b281610575) (w 0x14e40c285630a19 0x4400d86f29aef 0x35ee59a8cce9af3 0xa7a6bec07f0079)) (q (w 0x14bc6404d7f8b4e 0x4400b8d649903 0xc4418b86869acb 0x360e07c86f49b03) (w 0x13f26c2cd7f0bf9 0x3c37f4d8789d6 0x22437f4d898032 0x4c408d8119042a))) (q (q (w 0x245a044cd89026e 0xc4c3f24d89862e 0x32060c48c809b17 0x8526c6c0970161) (w 0x2226c7c27104ee 0x852044c7c9135a 0x4c40418d918236 0x347a6c9c9ad026e)) (q (w 0xcfc10a4d958312 0x26c02e4d978682 0x5dc14f4d99836a 0x5c6bc4d9b862e) (w 0x357600b8d5c9af3 0x35626cec28d1959 0x154c5374d598372 0x3e407f87129b3f)))) (q (q (q (w 0x88410c87549b43 0x113c020839c9b47 0x1b843ac888906ee 0x6046cb444f8ec6) (w 0xd0449c4d1f9a3e 0x347e1948d1e9b4b 0x2226d3c3bf0741 0x149a044c1b7037a)) (q (w 0x88c14f41bd8b0a 0x186c20684e29b53 0x365c4fa82149b57 0x36b6585834c93eb) (w 0x1f7253eca7d0895 0x29f26d7c165195a 0x157c6a64a7d86ea 0x36c65e985391a9b))) (q (q (w 0x36ce07f80f9106d 0x14d4677ccef0a49 0x36de079862c9b6b 0x85413b8d2b03f1) (w 0x227c3c4825b07ee 0xa4c2dc82e10a6a 0x14d42eb4db985be 0x290e0c28a429b77)) (q (w 0x148a6dec06d0f3d 0x1b9460c4dbf8af6 0x186c20c84e68dcb 0x370e25e876e9b83) (w 0x2bc26e2c4bd1b55 0x186c5e94af180e6 0x157c29c85069b8f 0x14f430e85dc9b93))))) (q (q (q (q (w 0x18442b785228bbb 0x18b43a1855c9b97 0x22b64568aae9b9b 0xafc14781810429) (w 0x374650c8dcf8572 0x1c4a578c27515e1 0x2c0cd4dd381ba 0x1264254801a9bab)) (q (w 0x375e0a887ba8953 0x1ea26ecca3b0225 0x2b440894ddb82a2 0x37762558c7495a3) (w 0x126624c84a91aa5 0x28610a80a11b7d 0x149a254c3391b59 0x6ec6dc4d538ade))) (q (q (w 0x36d60dd8db49b5b 0x26f2383c7070efd 0x303c55749bd9b2e 0x377e5368356981f) (w 0x378607c80ff0df5 0x156a6f1c53b0bb5 0xd0417144d989b2 0x379e20984e69bcb)) (q (w 0x4ba3f3c53b0fcd 0xba46dd4de9823a 0x5840b181f29b77 0xdfc1bd8d129bd7) (w 0x354e1b78d529bdb 0x5f26f7c0230739 0x5f615082a3062e 0x4da19ac3310669)))) (q (q (q (w 0x36fc10a4df1861e 0x365c17185b90526 0x37d6204839e9be7 0x2e626d6c2e91b59) (w 0x181a5ccc15d135a 0x5846e44df7935a 0x37ee5cb8bf09bf3 0x215244ec1711139)) (q (w 0x2eca6fec5310a6e 0x6744f34ced99da 0xc3c1534dff86de 0x380e31d82a69c03) (w 0x251615389450ea1 0x852311c67d0c45 0x1cec3ed4e058136 0x1ac60b986b10cf2))) (q (q (w 0xa9a39dc5651af1 0xee410a4e079442 0x17b45f8857b0af2 0x15942b385b10bd6) (w 0x382e2b382149c13 0x16c42f68b890c16 0x9cc4cc4e0d8c0e 0x37cc07f8a629333)) (q (w 0x5440e08dc50a4e 0x9442cc4e0f935a 0x384e0f282149c23 0x365c171825913a9) (w 0x1ac469c49d5842a 0x96470846b1866e 0x384649e89529a73 0x357c28382270b41)))))))) (q (q (q (q (q (q (q (w 0x357c11385069c2b 0x17ac24f86089c2f 0x354e0ce8d52893f 0x184c307833314f1) (w 0x154c1b782129c33 0x2e2410a4e1b8802 0x383a70ec5b10bda 0x383e4d6832b0af6)) (q (w 0x383270fcd970295 0x14ac5f94e219c1e 0x16c42ef8dfa97e7 0x380e1878e029bf7) (w 0xc3c2a9882f053d 0x1c8e6cb8722905f 0x384a711c62d1b01 0x384e304856b1b2e))) (q (q (w 0x44a712c69d0ffd 0x1c45d5406180c2 0x38a614189169c4f 0xf6a715c22f0a15) (w 0x5ac14f4e2d810a 0x384670889ca9c5f 0x35ba415c28d1055 0xb946ce4d6f88ca)) (q (w 0x2c0e30d8b029b3b 0x37e2269c15109a5 0x87c58d4df982ce 0x34f62338d3c9637) (w 0x373a6e8cd751ba1 0x14c47044a45948a 0x26d66ba89b49b9f 0x97255ccd751571)))) (q (q (q (w 0x6a44d4425d8af6 0x321e2da8c869353 0x2223edc1730fb5 0x2d144fe40898376) (w 0x2e662998b9893fb 0x140c618800b1205 0x16d430485bb088a 0x39c15f84b10572)) (q (w 0x1f1c3e94c318652 0x1f4e0a78af08f8f 0x34ca12cc25904b9 0x26b4709425d968a) (w 0x34ce5368bfe95e3 0x28325d3c071174d 0x283655e87830b56 0x382a55ecd9705b5))) (q (q (w 0x26b4303860b0bda 0x17b452182149aeb 0x452704caf10b62 0x32cc4074e0b80da) (w 0x252c33c87da9c27 0x249e49387888fb7 0x370a718c5b505c5 0x29344004dc3896e)) (q (w 0x365c55289f4949b 0x2a963a2855c93eb 0xa8a355c6ab0cb1 0x38441a74e3382e2) (w 0x1b942d589ba9c23 0x1ac6ec46e581ea 0x99c69f831e9bb3 0x38d61a8834f04c6))))) (q (q (q (q (w 0x1e7a0ebcb8703ad 0x198c09b89f7029e 0x11345ec870b0912 0x5446e184e29c6f) (w 0x15cc5cf82c89c73 0x185c62c4b9f866e 0x38f61948a449c77 0x2fca71fc5b905b9)) (q (w 0x1852665c4ef1996 0x16e42b782e3065e 0xdbc07585250a4e 0x222445a844b089a) (w 0x157c25585ca9c83 0x852721c61b1bf2 0x347256dc32915b6 0x8342bd815b1a56))) (q (q (w 0x34762d8860682b7 0x2c6a722c4b11c19 0x19646974e478622 0x38442dc8e41065e) (w 0x35d41878b890382 0x293a697c4b11c1a 0x1a7c171836f1112 0xa842dc8527065e)) (q (w 0x2e242bd81c11c22 0x12c47068d75061e 0x183c5ad897e949f 0x33745a2897f9106) (w 0x452724c7250f06 0x7040388e410cb2 0x12c46978d750fde 0x392e4d989fc9a5f)))) (q (q (q (w 0x10242cf82730f19 0x1fbc2bd8e270802 0x293e2588a4f1aea 0x293a724c5a51c91) (w 0x27f2527cd2f0b5a 0x24bc45a82a30b4e 0x2db432d865904ce 0x389c0b981150806)) (q (w 0x2054400885b00e2 0x293e2878a4f0c2e 0x25b402582831781 0x24bc44486790546) (w 0x196432f826304ce 0x5cc08a8b6d0cb6 0x1fdc424884d00e2 0x5cc4978e009a5f))) (q (q (w 0x200442d865b1c1a 0x29366638a4d0946 0x202a697c50f1a5e 0x34be6978815198e) (w 0x1e542588d611ae9 0x5cc5344e018f62 0x202c726c07114d3 0x2052727c7f71092)) (q (w 0x16b47278cc7149a 0x186c4284a4d9a5e 0x29365278a4d0c2e 0x1d4426d82831635) (w 0x1cac36f87250546 0x197c3318263125e 0x1c408a8b6d0cb6 0x1cac4a2475182e6)))))) (q (q (q (q (q (w 0x35d24a2c173125e 0x1eec0758723040a 0x128c4a2865b0222 0x1c43a888510c36) (w 0xbcc40a880110b6 0x29362f98a4d0a62 0x185c66387510fa9 0x1f043ec87c50a62)) (q (w 0x29362f98a4d0fd2 0x293441382ed1965 0x228e451810e949b 0x2d9c1514a4f81d6) (w 0x27f25b3c28501de 0x3bc4514d2f96b6 0x10a433b48a38842 0x2216442810e8cef))) (q (q (w 0x2ed415381790009 0x3946079844c9c9f 0x2122729c7ff069d 0x1fda72ac85b19e2) (w 0x1ea72bc80119e2 0x396671d855f19fe 0x3374712c4031c49 0x22d46628e270c2a)) (q (w 0x45433187250cb2 0x39645264e5b80e2 0x396c4778e269cbb 0x13bc295855f1c2e) (w 0x196c4978d0110ce 0x328a477c071022a 0x396e295855f1996 0x397447788510946)))) (q (q (q (w 0x12b46bc48ef949a 0x39644004e5d8936 0x2052477ca4d11de 0x23be52688ef1cb2) (w 0x293606f84291251 0xdac5398037088d 0x39860388b009cbf 0x153c6034e6391de)) (q (w 0x153e0348403072a 0x454732ccdd099a 0x198c4448e6791b6 0x17143b287590ec6) (w 0x398e4778e630ffa 0x1822734c311170d 0x39ae39189ad0ace 0x39b60b2816305bd))) (q (q (w 0x1fc2737c7a30999 0x321c3034e719cc2 0x346c1f44e738946 0x39cc1878237069e) (w 0x1e9c3fb87230946 0xbcc0758e6d1cc2 0x1d6445a87650d8a 0x18b21f4c5bf0b8a)) (q (w 0x186c3fb4e7380d2 0x23bc73183e91cc2 0x398e73087ee87d3 0x198c08783e91ce1) (w 0xfa647785c50eca 0x4da391ce6d0e45 0x2e2477c07f01ca 0x39b604c814b07de))))) (q (q (q (q (w 0x143c1748daf1b71 0x1643c44daf8376 0x66a6dac5351b6a 0x66e0f98d190466) (w 0x66c1308a3b021d 0x13bc30482db065e 0x3ac6da85b10b72 0x112429a82e91b5e)) (q (w 0x157c42d4a3b8376 0x8f46c0862d02f2 0xa8c1508567042a 0x38c413f82930c12) (w 0x36e63f4886705c6 0x249c11d85ad1385 0x1dfc3b78921011a 0x1e24291861307ee))) (q (q (w 0x18242d885df0bd6 0xcfc2b385331b1e 0x1eec6dc832f1b2e 0x6ec07580ef01e6) (w 0x107c724408d8fd2 0x198c444844d124f 0x2344e1c10f0cb2 0xfa428784b11476)) (q (w 0xb8c1978e10811b 0xa8413f85ad149e 0x94e12982149477 0x23418781bb1475) (w 0x249c720408d87d2 0x18ec0dd850f0a66 0x2361f4808d0d3e 0xfa40468ceb10a1)))) (q (q (q (w 0x2346758814811b 0x15bc473408d87d2 0x1c642938889116a 0x249e46384cd06de) (w 0x9ec2d08dcf0c0d 0x132c3c784010912 0x28ee29a8bcd099a 0x1c6445a8dfb19f5)) (q (w 0x207a51dc5351476 0x35d42af823d1c9e 0x208c3e484b10b96 0x19847334a4f900a) (w 0x293c34f86a71112 0x208c0798a3b061e 0x207430b850f1386 0x2361f4808d104e))) (q (q (w 0x38824e1c6191b75 0x270c25187e90892 0x293e0dd8cf49477 0x33d61b480e50889) (w 0x270c3dd85331475 0x14d467849c38c36 0xfa404689c3104e 0x2d6c19c8d88811b)) (q (w 0x169420f88830542 0x39045a68cdd0b5a 0x1d6445a87650c76 0x270e2e2876311b6) (w 0x383468e8015149d 0x4541308b1c9477 0x1f547004b1d86a6 0xa9c0b48b1c99f7))))))) (q (q (q (q (q (q (w 0x270a6c4c30f163b 0x17143ac88b5168a 0x284429149c38376 0x18242d885df1c62) (w 0x2804508cdf30ace 0x6ec3ac88b50962 0x198c4e187b10faa 0x18ec6c485c50eca)) (q (w 0x17143b286c50cc6 0x107c4bf49c38376 0x1d6445a8e410b4a 0x202c4608cdd0b8a) (w 0x6ec28789c31022 0x13bc0c58a7292ff 0xfa44bf808c9387 0x149c44f8d5492ff))) (q (q (w 0x220c307832f0ade 0x22d44448e410b4a 0x186c2518a3a9aab 0x198c2248b1d061e) (w 0x17143b2863b0d8a 0xd5c3c44a3b8376 0x186c7104b1d86b6 0x28ec22484a30f8a)) (q (w 0xfa40468a3b0f52 0x14cc1f4497f92fe 0xd8c491497f92fe 0xdb2491c1790fbe) (w 0x2c0c6ae4a3b8796 0x358c6e2827b096e 0x1eac705878f02a6 0x17143b284a30cc6)))) (q (q (q (w 0x362601284fc9ac7 0x358a6dcc0df0dfd 0x208c7324d638a66 0x1d8c46d87591112) (w 0x17143b28663022a 0x2344bf8d63103a 0xa0c150408d87d2 0x14a42dc82da87d3)) (q (w 0x220c1b7856f065e 0x22d4226845111ce 0x3d4421497f9112 0x15bc6a58d6c9087) (w 0x3d445a8c210b8a 0x204e07a888d1026 0x14cc4098659021d 0x2ac26a5c0f5066e))) (q (q (w 0x352c0464d639026 0x24246a988e69a97 0x37c38b490999c6 0x210c5d387ee9aa7) (w 0x352c2e287650cc6 0x37c4ec4843811a 0x23407a810e93b3 0x19644468c289a97)) (q (w 0x352e04680f51a96 0xc5c153821906a5 0x222445a89089b9f 0x1ad4571490981ea) (w 0x43c484865895c7 0x3d46a588150a6a 0x384a700c843011a 0x2054160850f05da))))) (q (q (q (q (w 0x2347008d4b1086 0x210e2588df6811b 0x352e0b181b71ae9 0x372e2d885df1b95) (w 0x16140fa8d2b0a4d 0x14cc2718dab0b22 0x546c78b028b0b 0x11142bc8a63154e)) (q (w 0x17b42f585230a4a 0x14cc25185b10b66 0x16146ea8a628b23 0x14cc27181bd1b56) (w 0x1f6471087b2837b 0x3fc5ea4585903e 0x9c42bd8df30b3e 0x38345cc8d750656))) (q (q (w 0x2f5625881bb0a66 0x16d42ef8b971aad 0x222445a8b7d0b62 0x10045ac4b7d8bbe) (w 0x363c2bd836f0b3e 0x1e942e289ad1732 0xc8e19185330f76 0x12dc1dc8bd51ab9)) (q (w 0xcac0a88dc5037a 0x164430185650c0e 0x164430383230946 0x352c72184a30892) (w 0x6f604680d50946 0x20743ea8bd50f61 0x11120dec449037a 0xc8e2d985eb154e)))) (q (q (q (w 0x16463e08e0f0fe1 0x16443bdc1730ef5 0xc3c2a9858b0b0a 0x138c19186070c06) (w 0x128c0a88c951b8a 0x16160aa8c3689c7 0x1646038826b03bd 0x1e9c3d9878502e6)) (q (w 0x19f431d872b09c6 0x396c2e287650eb6 0x25fa271c4a30b0a 0x26b439181c101d6) (w 0x161619587c10fe2 0xee400b801b06a9 0xb825cbc36b06ce 0x16144994c37838a))) (q (q (w 0xf5409d45859af2 0x16cc1918c87088a 0x6c1ac84448277 0xee400b8011154e) (w 0x207c1ae87688647 0xc3c2d9813b088a 0xc8c2b289330c06 0x128c25e84b70b0a)) (q (w 0x36dc4bf413b916a 0x35d40ef81c1170e 0x1e940b98071169a 0x4ec3d387b30f56) (w 0x36406a844909c6 0x128c72d808d01ae 0x2d143b2867d0eb6 0x4ee2e28759116a)))))) (q (q (q (q (q (w 0x34da271c1c11ae9 0x1c8c6e285b901fe 0x704102815112b2 0x35d43dd85858af6) (w 0x112409d88270fd2 0x1c8a09dc2f30946 0x33ec102806b13ca 0x1d943d886631aea)) (q (w 0x1fdc3ea85c50962 0xbcc09d881d10a2 0x6ec6aa406b837a 0x157c138819a8277) (w 0x12c42e58d751a96 0x66e29987c905de 0x17143f48bd50f75 0x14cc0cd813b0eb2))) (q (q (w 0x58c271419b8892 0xcbc18787e4837b 0x6f45be87350c0e 0x207a177c8b51112) (w 0xd742a9855f138a 0x1fc423684471162 0x1d6439584b105de 0x131c22485c50eb6)) (q (w 0x16ec236844085df 0x138c4ac87ba89c7 0x209c3f484b11aea 0x11240cd82f305de) (w 0x1ac263808d01aa 0x66e299813a80d7 0x239c40c83e51701 0x16417042ef88a2)))) (q (q (q (w 0x18c1bb888692ff 0x27961b5835486ef 0x293c4d680ff1421 0x11b449485b71b7e) (w 0x11240dd85330962 0x5cc4724a118faa 0x2bc43358849154f 0x107422789590c4a)) (q (w 0x24a41ae85b30b76 0x11242368071088e 0x19f425887d50a1e 0x284417987f70eca) (w 0x17143ac87b1116a 0x35430d8d4f10a2 0x1ac04680d701b2 0x26b42c18608889f))) (q (q (w 0x16cc2db8dbf0a46 0x284423689289423 0x1d642e287e90962 0x131c224813b0376) (w 0x53c0444af18a66 0x24a45e68a110f1e 0x1f2429984c708da 0x1eac46d80898962)) (q (w 0x2bc441385c50ec6 0x340a508c0d50892 0x2bc6662894f0672 0x2df62018c07083e) (w 0xb7466e832f04b9 0x112c22680eb0a96 0x11b449485bb083a 0x131c06c80d50892))))) (q (q (q (q (w 0x236c3ac88b51112 0x38da12ec5c50ec6 0x26b40758db3006a 0x1eec3f489591cd6) (w 0x11042d985bb083a 0x131c224846d088e 0x35412e88010962 0x10745788ae084bb)) (q (w 0x112423684410806 0x131c06b80d901aa 0x1d6445a88891046 0x236c66e84cb099a) (w 0x209c2e284b10ec6 0xbcc50885f304ba 0x234035844f1422 0x9763128cb880d7))) (q (q (w 0x35d45ea82f30b09 0x20143e284490946 0x2ac2227c06b0f52 0x138c16d45858336) (w 0x6f45ea834105e6 0x112422784b11aea 0x20143e2808d01aa 0x182227c06b0f52)) (q (w 0x3cc1bb406181e6 0x44c0778b7c89c7 0x1cd40ce80710ca6 0x38d42668cdd065e) (w 0x19f444488b511b6 0x1d643b186c50cc6 0xbcc3f785c50eca 0x17cc2278d490b0a)))) (q (q (q (w 0x20544028811011a 0x934441406b80d6 0xbbe17788e7089a 0x12c42f58427134d) (w 0x161666d8c28889f 0x3d44ab473581ea 0x1ad4384878312af 0x20e43ac4a118d66)) (q (w 0x2054578c0f50b82 0x2992035c06b0e6a 0x33341f6836d0016 0x36fc2b2855f05a6) (w 0x2e642bd8a6584e2 0x352c3e48d750b96 0x3542588617140a 0x2e060358535011a))) (q (q (w 0x77a5eac34703bd 0xd746cf41e183c2 0x13a4666860306de 0x15ec5c48e1d0a4e) (w 0x35d472a81bd040a 0x1f5472c80710962 0x14c423582ed1cae 0x35471d8cb30c2e)) (q (w 0x2e04046806b0b7e 0x136c5be84cc990f 0x32e65a286e111b6 0x239414e816b1ca5) (w 0x2d1465c86c30cf6 0x35c312866b0c5a 0x704421429d81b2 0x22d46aa8dfb02c6))))))))) (q (q (q (q (q (q (q (q (w 0x8f43c08b189087 0x35d438487470bce 0x1f04228862515c2 0xe541bb84030ffa) (w 0x35c06c85f300e2 0x133466e81130912 0x37ca1bbc50f0996 0x1e9c58cc1bd0fd6)) (q (w 0x1e5a66dc7c10f16 0x2c663ec87b31632 0x336c58c82b7154d 0x3cc086850f179a) (w 0xddc244840101d6 0x19cc38c84cb099a 0xbb472c88430cb2 0x321c65986170a62))) (q (q (w 0x23406b80d900d6 0x26b472243779702 0x14c430b8d550382 0x22d4177484380d6) (w 0x1cd41bb4b199112 0x2e640db8a6486ef 0x35d42bd85310b96 0x27ea2e5c6170962)) (q (w 0x149c666836f06ba 0x7042bd8b890db2 0x35d43f782ed1086 0x3543e284b10b96) (w 0x14c430b850f1c26 0x1ae1bb806b011a 0x2c64046c6590225 0xd3c1998b8686ef)))) (q (q (q (w 0x3d43d545cb86a6 0x1b1433e81e09087 0x2996642844483c3 0x364a5c0c41f0899) (w 0x67c4d54b99829e 0x24c0594c85867a 0xf2c1f88016990f 0x21242a9877a87e3)) (q (w 0x20ca66dcbd30c06 0x20ce4a2876901aa 0xa9a67dc17309f5 0x2dca31ac7690c6a) (w 0xdb46554b738d12 0x25de4bb82a69a57 0x34de24d8427087d 0x32ee14081a51975))) (q (q (w 0x24bc44488ab0541 0x3526087865b0cb2 0x157c665c52b1995 0x353e07a8cba9a97) (w 0x55e20e85a902ad 0x39b40a184830295 0x31c14c4483812e 0x10fa6abc5bd088a)) (q (w 0x35763018c2d1206 0x1e446c9c5ad0895 0x1ccc394863b1112 0x67407588d29b3f) (w 0x181a469c2db05ba 0x38c413f8d1b105e 0xab44b6482f85c6 0x381c08a4db7956e))))) (q (q (q (q (w 0x37de21c85049bab 0x2f4c6d885eb172d 0x2e5c2f58bd29b63 0x300c5fb85790872) (w 0x30ba6fdce3b0abe 0xb364dd82cd0b52 0xb324ddc4390a19 0x336a166c6e50b5a)) (q (w 0x1d9431d88330b66 0x2712372c75b0e56 0x16cc2a9844506ba 0xc3c303860b138b) (w 0x1cac4a280d50dca 0x104c6bc46e58eb6 0x128c2738c7702be 0x16ac53f84d0985f))) (q (q (w 0x128c41987910b66 0x181a53fc1730e56 0x29fc1878c0d138a 0x1cac251894501aa) (w 0x2bcc49289e2938b 0x1fbc29f880f100e 0x16cc21f4925901a 0x1d6c31d89c494ff)) (q (w 0x310c1534c778eca 0x1f6463b85c69887 0x111406a81e899b7 0x142c5d2844483d3) (w 0x271649789c4974b 0x13f2700c1a5156d 0x3442703c17506c6 0x85224dc49b095a)))) (q (q (q (w 0x17b45218d8f1932 0x12b629c855f0b62 0x57c45885650645 0x326625b844e9487) (w 0x34ae2518c2d1a55 0xb326c7c4ad1b61 0xb360d2837501ea 0x15fc0e183870a51)) (q (w 0x1ec2d882ae8a53 0x157c5e98bf5122a 0x16cc69542af8a6e 0x1a941ae8d168aff) (w 0x2d43c54d17887e 0xc401a83fd00da 0xd7448184dd14de 0x250c20685530b1a))) (q (q (w 0x29be2518a431162 0x35e426e84bd0f4d 0x57c25185650b16 0x38340968c0c9c1b) (w 0x13ac617837514de 0x9ac3cd893494df 0x77c0ed8283050a 0x18ec038829f1366)) (q (w 0xc3c1fe8733016a 0x304c00f8031006a 0x1634481860709ba 0x250c2d9840d0aa6) (w 0x17546268a431162 0x19d40b9846b0946 0x380c1a4458d938a 0x137427387330b66)))))) (q (q (q (q (q (w 0x15942c58c131a56 0xd260b984a30aa6 0xc3c2d98d17054d 0x3541a48c0d09a2) (w 0x175453781730b1a 0x1e621a4c46b0946 0x1ed413581511b82 0x5cc4e2867503be)) (q (w 0x128c1a487fb00e2 0x29f21a4c46b1c76 0x31344a1841d06ba 0x1074438458b88d6) (w 0x1b7c1ce835d1956 0x45432c865f1112 0xdd4038858b01aa 0x1fe423585d51bfa))) (q (q (w 0x22c61dc83588b1b 0x2cec1af8cb11629 0x13ac0b987bf0f22 0x22241b78d6a9287) (w 0x67432c8527111a 0x290e07a8a470226 0x7e2537cc0115b5 0x6943eb4a7d84f6)) (q (w 0xb1c44147d78cfa 0x222451b8a8f10e2 0x171456dc759116a 0x107c2b88942962b) (w 0x250e4388af30b5a 0x112c1f2824916e5 0x27045a688830c2a 0x2c546cd8b45066e)))) (q (q (q (w 0x1d9431d86b50502 0x17143ac88b51112 0x16b46cd8d0e985f 0x2a3c438857316a6) (w 0x1d9431d8ab715e6 0x2d345a2894b1112 0x31362e28759116a 0x1d9431d85f31286)) (q (w 0x252c444875b0e56 0x1fea4a1c5c50eb2 0xa72655c29b00d6 0x3540ab804b00e2) (w 0x1d9433e84b1128a 0x5cc45a875b0e56 0x32ac2e287591112 0x1b9214ecc2f1286))) (q (q (w 0x171414e87f70962 0xcbc17982e0853b 0x207c0ce80eb1106 0x353c51b8a8f10e2) (w 0x1fe4444829b0b7e 0x1b962e28759116a 0xa74372806b10a9 0x1f1c405429d8536)) (q (w 0x220e13183508dcb 0x179c4a1c87113f9 0x26cc5b28c2f883e 0x9cc04b80b900be) (w 0x1e340a78d75047a 0x100420184090912 0x19f426684cb19ba 0x1ea440887c51112))))) (q (q (q (q (w 0x1d6445a876311b6 0x1f1c3f785c50eca 0x32ae14e86e5053a 0xa7465587c71019) (w 0x32ae03389b2853b 0x1672441c3391105 0x13343aa840104c2 0x22d446d860f0ade)) (q (w 0x157c2e287590ec6 0x24541878bd30bbe 0x2b0415a84449963 0xa742588cb0856b) (w 0x32c613982149583 0xd7468bc37513f5 0x18ec37081e91a57 0x35ae2e187650ec6))) (q (q (w 0x1fdc14d8d4b1096 0xa745e985b31582 0x1b962588ac10dca 0xcdc40e8da105c5) (w 0x12c448a4ac1865e 0x181a14ec29d0dca 0x30bc34e46e594fe 0x133466e87ff0f46)) (q (w 0x222445a88db069e 0x1d643b182670d8a 0x24562e287550eca 0x20cc3bd85b316ad) (w 0xc5c4a1477b8e56 0x13fa419c41f0bce 0x88411289438722 0x1cac3fe8833063e)))) (q (q (q (w 0x13343d18b4d0eb6 0x253c19c876311b6 0x222420f844b116a 0x29fe3fc85c50eb2) (w 0x1ff472780d91a05 0x5a44a14b5781de 0x1fbc19480e71622 0x29fc1a98b1b16ae)) (q (w 0x1d9431d86c50b7e 0x33145a6875b0e56 0x112c024894f0672 0x1e8c67b841f089a) (w 0x1ff466e88b5099a 0x17cc3b188db0996 0x1fe42e287591112 0x250e033854a8f47))) (q (q (w 0x13fa53fc06710fd 0xd8c0ba8b5f162e 0x22247374b17980e 0x236c3ac8b1b916a) (w 0xe547254b578ec6 0x17cc58b4c2f90e2 0x1cac3b2867d0f46 0x22d45a288890eb6)) (q (w 0x30ba58bc5c50eb2 0x112c45a87650cfa 0x19543ac8889083e 0x236c26584730f46) (w 0x195658b85c50ec6 0x195458bcb570b89 0x39c19488dc8cab 0x337432a48dd8962))))))) (q (q (q (q (q (q (w 0x19562e2876311b6 0x13345ad83df1309 0x329413389fc930b 0x2c5c7308b7d10e2) (w 0x133445a87650cfa 0x1134077876311b6 0x2df62e487591112 0x20ce58b88331229)) (q (w 0x53c0b485910f2d 0x39c19488dd1622 0x132c5708833101a 0x19f444488b511b6) (w 0x17243b287590ec6 0x2c5c3d985bf0be6 0x195632a87a310ae 0xdb23d1c8c119b9))) (q (q (w 0x1e8c32a483380fe 0x183c12685768cab 0x230631086c88f47 0xdd420e8c090739) (w 0x35ec228491590e2 0x302643883750b52 0x1fec29581c50a4d 0x11b416b88710de6)) (q (w 0xdbc38084c70892 0x1134225856f01d6 0x1e9c3f8841f198a 0x1ff458b895719ee) (w 0x22d432a85bf0be6 0x2b8232ac4891112 0x236c66e85f316ae 0x1d6445a8b450ec6)))) (q (q (q (w 0x33745be4b178b92 0x22d45a2876311b6 0x107c23985c90eb2 0x1d8c46d84cb162e) (w 0x1d6466e86550b92 0x1d8c46d84cd0996 0x9cc24144738b92 0x2c5e0758a8e8cab)) (q (w 0x107c3368c41142d 0x22244388c090b4a 0x19b645a8b451296 0x209613689131049) (w 0xe7c1cc802506c9 0x36406b8630804b 0x222445a89569227 0x2d5e21e8b9892af))) (q (q (w 0x2bc423981cf0cd9 0x236c66e85c70eb2 0x36225bec5c70ec6 0x18b2617c87f02f2) (w 0x35c65c4d0390fe 0x198c2a7811510fe 0x1d6444488b50eca 0x1d8c46d8cdd099a)) (q (w 0x2df442f880f0b92 0x39c044454f80d6 0x11cc2df84490f8e 0x1eac5be88210a9e) (w 0x2bc42e4876311b6 0x226239854f120e 0xf3e1e783cb0a09 0x365c49c8d591b05))))) (q (q (q (q (w 0x11ce1728c0114de 0x16e471f81e305c5 0x21243eb880a8a9f 0x213442587f7103a) (w 0x203c700880c8faf 0x1fc25bec7ef100a 0x30063b286b51912 0x31dc42a8d4f103d)) (q (w 0x1f5c30d8b7d1802 0x170c3b287591296 0x240440e47d78112 0x2406044884b0fee) (w 0x24045bec61b0f8d 0x37145cb47d78fae 0x31de187895e9803 0x32e62af861b181a))) (q (q (w 0x1fc44108d6b1009 0x13442d9861b1972 0x240425187d70abe 0x1fc468b88209973) (w 0x17243b186e112be 0x16cc65c82b506ba 0x186c60684d1061e 0x1f5c2af89010946)) (q (w 0xd941358c9a856b 0x285c37b86cb0816 0xe741cf83bd0d32 0x1c425889148817) (w 0x22242df844908da 0x170c3b186e10eb2 0x2372365c0890fee 0x1b2c42546f7829e)))) (q (q (q (w 0x31343f746cb8112 0xad416087fb0ff2 0x107c5df840a8faf 0x1c44f188710b52) (w 0x2244e2885706ea 0x1d9433e875b0c36 0x1b843ac894b1112 0x24d2205c5c90ec6)) (q (w 0x9841b1834d0666 0x278455a89b313f6 0x201c406892500e2 0x186c2df840b1022) (w 0x22243b2867d0d8a 0x1d8c37087591296 0xc3c36585c90fae 0x203c4e288548817))) (q (q (w 0x2c5c4ea49018c36 0x336c58987b3081a 0x17243ad861b138a 0x8541288abc93ab) (w 0x27543e289250f52 0x159c2da85ed0bd6 0x102c60686070aca 0x128c29f87d71202)) (q (w 0x1d6c2df82f30c36 0x1d8c37087591296 0xad636582b50b92 0x371403681530f15) (w 0x7a41ae8b97073a 0x1fec3f787a706ea 0x371c2f585b30c36 0x38ac5d241e98946)))))) (q (q (q (q (q (w 0x14fe0a88dc48817 0x102c5cb8d2b0f6a 0x16c42d985eb03d2 0xad42af8ca31b8e) (w 0x1d943b1863b0dc2 0x1f1c36584a30b92 0x1b420f4c6cb0c36 0x3fc17142b58a96)) (q (w 0xdd46bd8a8e8817 0x1a431246cb89d6 0x1b2c5a9866b122a 0x112423689e1151e) (w 0x38471e47d78b7e 0x35646d087131272 0x1f5a480c2e51056 0x2b6c3b186e11112))) (q (q (w 0x73c2e487591296 0x347c48047d78962 0x1f5c42449018faa 0x2d4c15b47d78112) (w 0xade4f08a8f0d96 0xadc365c0691729 0x1b844a581cf06ea 0x17243ac88890ec6)) (q (w 0xade0f485c915b6 0x189418b80d90541 0x3cc2d6866b0cfe 0x18ec54788711812) (w 0x22244f0894b0eca 0x172456d85c90eb2 0x249619c833310ae 0x11ce3ec882b08e5)))) (q (q (q (w 0x11cc406892511f5 0x2b6c15b87b3103e 0x1d643eb84a30c36 0xade0f481cf0b92) (w 0x1142239c0d90c59 0x307a3ebc0f306fe 0x2784185482b8842 0x363c6e3430b86ea)) (q (w 0x249630d8df90946 0x2b1c0f684e91b91 0x24e412f856f04b2 0x382413883410136) (w 0x36840dc84490a72 0x11b452682d70e26 0x252c3ea85bf0892 0x1ec4044881d0962))) (q (q (w 0x17243ac8089162a 0x1ec4480881c9273 0xadc49289389203 0x36417742b783d2) (w 0x17c20c826e85df 0xbbc70581110f32 0x128c0a887dd1aea 0x32646b3426f8c36)) (q (w 0x3ac71884d10aca 0x37140d9834104de 0x128c3ee861b1aea 0x1ad4644882102a2) (w 0x1d6444488b50f6a 0x212c2e087650cc6 0x7a615b81e90112 0x212c0f48b7d101d))))) (q (q (q (q (w 0x1ac0f4c089056e 0x5a42c8879484df 0x1ec446e8b47029e 0x170c3b2867d00d6) (w 0x2240f485bf0fee 0xcdc2998812856f 0x9bc483881d05df 0x2240f485c30eb2)) (q (w 0xcdc40942b7856e 0x9bc5be82b69027 0xb041788c30856f 0x102e0e2840a920f) (w 0x24e6108820d14dd 0x111a483c5bf120d 0xca45a388750a06 0xa3430085b30962))) (q (q (w 0x11242368907103a 0x7a415b84ef0b7e 0x39c044826f053a 0x204c480429d84de) (w 0x14bc13785c90eb2 0x7a415b8089053a 0x328c194826e8113 0x22615b80890946)) (q (w 0x1fba0f4c8131561 0x9be39a880f059a 0xa76444894b0615 0x133403180690e32) (w 0x1a3215bc375131e 0xce4185c26d0c56 0xd3c1a981770666 0x181c2a9830f09f6)))) (q (q (q (w 0x15f439d46018c06 0x85413982d30b42 0x2a92169c7c10fd6 0x2d0c0878bb50a96) (w 0x10fc220835d01aa 0x173a346c4eb185e 0x184c3bf8ae11242 0x1a342e988d3065e)) (q (w 0x177c2f685eb05a6 0x122430085b30b6a 0x1a7c38c87290996 0x19b43c586bb0cb2) (w 0x100420184050812 0x1fe43f884eb056e 0x17cc40087fb0ffa 0x19f44d942d38112))) (q (q (w 0x367c2258d0d0e16 0x1d0450b8d81083e 0x18a43168403080a 0x3640d381a1131e) (w 0x208c3a88db701ae 0x16ce0388375103e 0xd3c1a88e471825 0x5cc47d86bb0e52)) (q (w 0x263c2028db70342 0x20ba300c07106ea 0x3ac300832f0962 0x5cc2758375110e) (w 0x1c46db819d0be6 0x6fc71886068c03 0x2ef40a180770252 0x25c13989991736)))))))) (q (q (q (q (q (q (w 0x12c40a78d750682 0x102407587970cdb 0x1ecc4c788870802 0x1c42d986010fb2) (w 0x1dea2d9c5f306ea 0x36045538675125e 0x3cc11e862d0cde 0x3641bb84b11aea)) (q (w 0x21543a8807101ae 0xb4c2d9885f0fba 0x55c61f42d38be6 0x196c32c872b1112) (w 0x3ac6d080e50226 0x1f546ba8341105e 0x36dc0ce817309d6 0x20743d880710962))) (q (q (w 0xb4c42588490fee 0x2544494415784de 0x354443819d01d6 0xbcc03887511b6e) (w 0x216c400846d104e 0xdd422485f30c2e 0xb4e0ab826f0112 0x224169861710c5)) (q (w 0x185c42842d382ae 0x55e044815705a6 0x1024075866d0f19 0x185c4c788870802) (w 0x1c43e28089102a 0x201c40287ef0f52 0x55e13781571016 0x2714135806f1895)))) (q (q (q (w 0x186c42d879f02e6 0x20041a487f884df 0x27b2169c61b0112 0x16342c589c501aa) (w 0x2a221bbc0710c36 0x35d43dd82610ade 0x1cdc0ce81df15e6 0x27146db826f0cea)) (q (w 0x1fa442d882702e6 0xb4c03882cd06ee 0x55c25180890c36 0x215430c834884df) (w 0x55c044826f10c6 0x222436f891484df 0x35408a86590cbe 0x1fbc23580710b16))) (q (q (w 0x128c1378815101e 0x27a20abc08902ae 0x1f1c0ab426f81ea 0x102437b879e85a7) (w 0x200403887bb131e 0xdd40ab861710a2 0xb4a0abc08905a6 0x2240ab88630c2e)) (q (w 0x1ba46198bda82af 0x186c169434981ea 0x1bc693415782ae 0x1f1c035815685a7) (w 0x162e6b08b9886ef 0xb4e135840905a5 0x2e1c3ff82830a35 0xa6c035458d84ce))))) (q (q (q (q (w 0xb4a300c1570b67 0x2c14211879f165e 0x200425880e70652 0x214430088150112) (w 0x185c1bb44238112 0x1fc2211c42306ef 0x1da44794601866e 0x2246eb88dc8cdb)) (q (w 0x55c035842306ee 0x108e17281f282af 0x116a337ccfb10ad 0x2042346c42508ca) (w 0x151455d46f7978e 0x24f430847378a8e 0x1d06555859c8e77 0x1eda3a8c0eb0221))) (q (q (w 0x15e455f477b8206 0x1fae45b8bc68f2f 0x674038834b03b9 0xa342a682e30ffa) (w 0x1dec533434b865e 0x1eda2a6c8231082 0x1536420854d0976 0x20be07e81050de1)) (q (w 0xcbc3db810305b9 0x22de2a285490c22 0xb7c543853b03cd 0xb9c233891d155a) (w 0x22d45a241e7851a 0x219c46ec5c50eb2 0x20ba479c77b03ce 0x22da417c2e5126e)))) (q (q (q (w 0x217c0ce8aaf11b2 0x20bc45bccad05be 0x215c00187fd05ca 0x2134146854511e6) (w 0x151445b482f9082 0xc3fe82e50ef6 0x22de146884110ae 0x19f4449834b15f5)) (q (w 0x171460b87650eb6 0x22dc3bd81e710ce 0x21342a2882f10d6 0x151428941e79082) (w 0x12c45aa434b8a8e 0x1dec22f482f81aa 0x1dee433842508ce 0x232245bc6171bf5))) (q (q (w 0x1524675807b0912 0x315c5a248d98a8a 0xd541c4885f11e7 0x2b2c616843f01be) (w 0x225c244842508ce 0x1f8c2a188d910d6 0xdbc2a385450a92 0x2d143b68b4291b3)) (q (w 0xd741aa838910be 0x2b2c616843f01be 0x225c244842508ce 0x1db62a487e30a86) (w 0x23ce2a3854511e5 0x23cc42f84671c75 0x236442b876d10d6 0x1db6433877b06de)))))) (q (q (q (q (q (w 0x5cc45d894d163d 0x23743b6477b8a8a 0x21042a6884d03ce 0x67c1d741e79046) (w 0x15362a98bc6875f 0x156a3b6c61d10a5 0x2fac5df43c5878a 0x237613c821491b3)) (q (w 0x117422f84c1071d 0x115c5368a6291e7 0x148c29282df0af2 0xcf40d48c0e9203) (w 0x148402d81c6920f 0x292c1cf49298a46 0x1d8c33186e10226 0x113c3d749378eca))) (q (q (w 0x25360af808908ca 0x4524a8c7d11359 0x96c1a149c58082 0x5940b385bc8687) (w 0x27a602d82e293ab 0x77a4f6c0890fa1 0x5cc038896d047e 0x29b61fb859c9497)) (q (w 0x29be28382311abd 0x2a3e1f68017071d 0x2a9608280fd06a9 0x2a9e0898021021d) (w 0x23d6133831b11e9 0x1c6408980a70999 0xd4407a8cd70cb2 0x2ac466b86ba9563)))) (q (q (q (w 0x13bc29685209563 0x2aee18e8e2e956b 0x2a760c98a9d14e5 0x337455ec48b074d) (w 0x1a242f08b5b0996 0x10c0228516957f 0x247a563cb530226 0x3074593491f81ce)) (q (w 0x33f256dc8ff0b8a 0x2a9c08982870086 0x198c56d82cb059e 0x17143b286b515ae) (w 0x22f645e8aee8087 0x2b6e1ab835908b5 0x2dea582c61d18b1 0x306c2fb4b178912))) (q (q (w 0x25322fbc8bf0ee2 0x14b428448bf896e 0x2cbe29e86ac929b 0x45407580d51369) (w 0x9dc6cb4b478226 0xf2c6854b7d9a32 0xc645a54b958752 0x2e962b6859a9697)) (q (w 0x14925edc0030fe9 0x20225f5c16302ce 0x14dc61e4c098112 0x304c10f81d8981b) (w 0x1cac3b2867d02de 0x157c5f9416f8eb6 0x303e21289d483b3 0x59c0b1801519dd))))) (q (q (q (q (w 0x3076252843e9837 0x1c3a507c3c3141d 0x86c5b24c1f878e 0x59c0b08506985f) (w 0x1d6c4498964987b 0xdcc1cc4c4b8b82 0x157c2854c4d977e 0xee262bc16702c2)) (q (w 0xe3a64cc4bf0982 0x120469e4c9b87da 0x334a651c5f10766 0x1e92656c16102ca) (w 0x6419b86ff16fe 0x58c00a800f02ca 0xbd43e24cb9865e 0x2b2619d8ac885eb))) (q (q (w 0x2c1e2e48b070eb5 0x1bfa669c32f197d 0x1f6c3524cdb8692 0x35c67e47db8d3e) (w 0x2aec0d1831501b2 0x292c4b6899d1a2a 0x5cc3f1867d0c76 0x1f120d1c28100e2)) (q (w 0xc6417a47e3995a 0xbd60b08165061e 0x247a656ce61106d 0x107c728491f894a) (w 0x36406b848f0c5a 0x40c4fa4cef8dda 0xa0418c8c5299f7 0x343623384429a17)))) (q (q (q (w 0x2de268ac465087d 0x8bc53b4b798912 0x307253bc2390a16 0x3d415b4c1d88d6) (w 0x169c4ad4d198b52 0x12d46304d1f8f96 0x44c62f811498c3 0x34ae06b86249a4f)) (q (w 0x145627585150d6d 0x24bc44989ff0f21 0x24bc4498d848d6f 0x35c0b98b6693ff) (w 0x29f629e8a7c9a97 0xa7603480630539 0x133a6a7c371110d 0x1e5a6acc405091a))) (q (q (w 0x8cc49d4d618706 0x375249dc205044e 0x15842824d6b8632 0x327a6c2c5371b07) (w 0xc6428d4c9f897e 0x1024154838c9b13 0x363e20188c68553 0x18c0d586ab0225)) (q (w 0x1aae2128d0c8357 0x109401d80371a19 0x11dc1fa8b969a1b 0x367e2128bb908be) (w 0x370603180470225 0xd1e038834712d9 0x371e257849d0021 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227353051177),(2,6247244619348885847475056300572676),(3,71939794175233697900789892),(4,220453289377796),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(18,12102523333613684621382),(28,7342691439533838475398),(33,4464589481486764572694),(37,103374078441400680801665031),(43,153934379515921),(48,153937466695687),(50,1477228511097069575),(53,139103724535895),(60,11275468937),(61,9335174023513095176360),(68,16979533911),(70,27649032200),(80,70126220951326327857029282),(81,53331683213320),(87,1121523314164293729),(98,5838921776),(100,25636487227),(103,136904097587350),(104,53198639737299335484866695),(133,180326417072145),(143,8191196642473344655502),(145,4624934149143260406514033687306398),(147,8191349768708965974158),(157,15238055567003514904663),(171,139103523110999),(172,1153060607324987597),(173,574474001590633498625774551209),(174,127006881996969),(175,140754468692184),(183,13909308957866978517030),(189,10773132750418941878276),(190,762659319474213650280250245124),(191,732948758531360015135107252228),(198,8523251547150365376681),(200,436899747497435206),(202,810742502202318980),(203,1026915284316102788),(204,1026919682362613892),(205,1860113651979329623),(209,130872234174857119925706793),(213,463901001544548359),(214,10846928735012546469894),(215,262474118076930293647676858374),(216,10847144912193109417990),(222,9445872503453373620391),(227,819750800968704134),(228,1035927981531660455),(229,1035923583082487942),(230,123709152592020),(232,130868507639794965915516969),(234,1139547059999326328),(235,1000345016164209719624771862536),(236,139103724937380),(240,15975119085003753037832),(242,9224227824150620070047),(243,7181353014),(244,1044962115263848503),(245,7382687799),(247,1842030525804879918),(248,68726859554903),(257,18791718953),(260,126457663250575),(263,1333122118241820708),(265,3984951637365066612804),(266,102266259734690),(278,27649646684),(284,1067474069577007252),(291,1396146124410445839),(295,128452426897000134244352014),(297,860289795288826018),(300,8818507533770757832839),(302,6003845798770920023015486570676228),(311,5839044663),(318,563006581961564201),(325,21475860539),(331,1139534964633067667),(332,837769598330101906),(334,124825391345890242318368777),(340,436899745416683537),(342,2941225),(343,9445872513349582553256),(346,178676478173188),(347,31133455853812146300698664),(354,8412548563055132721192),(356,1396172513025081391),(358,56630687752233),(361,53329065705489),(363,125908847100037),(364,180325276221481),(375,15238051029314865651767),(378,10939768893),(381,262462330902642123870004674578),(384,1135011022027194523),(388,124258908332187),(389,32038674262801896899411984),(399,37480611392548597437677612),(401,8412706209390170570900),(410,1819512527802261548),(417,131404458836150),(418,12819284126),(419,454892702174330902),(420,6912925751),(421,196819762864198),(426,887298196832829572),(427,896305396087570564),(428,950348591616016516),(429,124804368744580),(438,125358017388676),(443,1139547610224590935),(453,126458200178887),(454,175925887311889),(455,126457663250566),(467,1837526928123871308),(469,923326993851793540),(471,262460819782225059435908317188),(472,932334193106534532),(474,544995484805759053),(475,986377388634980484),(476,119860593524899),(482,1639370194458026028),(484,126941195970631135958433804),(487,1044961022799651021),(499,1022653937483565694363330273350),(500,1387141674538803220),(501,15680227902597896912910),(504,1076480171736342663),(515,1585335794821341201),(517,8523251546600273862791),(529,70124449861227770748911780),(536,8117553784115428581524),(551,139103120875679),(553,1652879341253935148),(556,1153058409375260853),(569,1823986987552620550),(570,15827855904980976943130),(577,37222724788103240020365959704943403144),(588,8302030241950336450612),(589,1139533865859792992),(591,139104060399804),(596,1720550987703746607),(598,77380587638366978658607266),(601,9335115471767049961634),(616,1139548160517742812),(617,123709488234655),(620,32947139744644019507281964),(621,1585447395251560456),(625,712711),(630,216060880781411),(632,15436906723),(634,1396161518378606614),(640,1049447026616762533),(650,1612464595372122159),(653,279256165802983460),(654,563003285842878534),(660,1040455772629491847),(671,1139534415548506271),(672,1787976886391980036),(677,224855966539780),(678,1711498158918287413),(679,8375677594009993519254),(680,13135667103081949831245),(685,1639370194458083372),(686,1639378441399271468),(694,1135037413527748780),(699,1648378493358686254),(703,9335183030162929942732),(704,131407076245678),(706,47832447229974),(709,626467483461876804168921022609),(710,122105418761066291059302436),(712,162730472669201),(713,68725315715127),(714,262470492037476331143924473900),(727,1878068121400131634),(729,139103723774005),(741,1819630178432155689),(743,188023401308247),(748,1153058408301519029),(750,1121520016770400425),(760,138555311210682),(763,4612231013362706186300),(767,563009333223718960),(768,100066832932904),(774,15385084510913977376818),(784,213856219611140),(785,238047019188260),(786,216055242866692),(787,8301953676907440758934),(788,218254266122244),(789,1751958533056086060),(790,222652312633348),(791,14811038588914363713847305),(792,224851335888900),(793,7748447747163028619411),(794,8458527442285835888176340052287524),(795,27918082140),(796,8389320759),(797,3547445),(798,68725987049532),(801,3318031),(803,3481873),(804,1477234009393643528),(805,3252501),(807,8781695141208258961583),(808,3252503),(809,1333088032240345093),(810,4543789646985221830505886876049544),(811,1256562576193077324),(814,68725987049525),(816,3514649),(817,3547417),(820,3252517),(822,3726548580652896616489),(823,107602810147447198309589033),(824,3350823),(827,801728154913898643),(828,3481897),(830,3547433),(831,1769972931565568044),(832,14646976032994075500562),(833,1783483730447679532),(834,14499402080404399087634),(835,1819512527466643500),(836,1842030525603495980),(837,17531416866987303042596868),(838,123709958054086),(840,121332028120386467543837097988),(842,3350833),(843,1751958535203831884),(844,1769972933713313868),(845,1806001730732277836),(846,1824016129241759820),(848,137454121574547),(849,1333121018595975206),(852,12282224787),(853,136903627669652),(854,1121523865061089449),(855,549473243091058726),(856,463926290647785513),(858,3547447),(859,126035128835757662777286697),(860,972895731106242695),(866,3547457),(867,8301827554674377588872),(869,180326685523973),(870,3285317),(871,3318085),(874,3252551),(878,231452566929416),(879,3481929),(880,3514697),(882,9445872497405791338684),(883,1801489334743490578),(884,67077122220087),(885,13208332683068834127879),(886,3318109),(887,23624032353),(888,80273342496875),(889,756685010740740136),(890,1026900988382969956),(891,14020336212679850819691),(892,309517049676330112222100930606),(893,1134987379439861884),(894,963850593599782998),(895,819735405523927094),(896,100615985479827),(898,23019364414),(899,1724939137335443543),(900,3514711),(902,1035908187637710950),(903,3911142140323983638604),(905,1008886589873487968),(907,810728206269186100),(912,118761685811348),(913,8523224525002106986646),(915,14021128846212858519629),(917,3416421),(918,3449189),(919,3481957),(922,5838921781),(923,66527634972710),(924,3449191),(925,176479804440638),(928,633896634412146261481529671855),(933,65591494578024475350147206),(936,153941761490952),(937,1860053722890649650),(938,8120664112),(939,107605761594952351419375657),(942,3121529),(943,139103322169492),(947,262472608100405039658971807788),(948,15385039458423552778281),(950,1157563659410440288),(951,1117012568181407864),(956,3137845),(957,3948067158065498464297),(963,923346238124064922),(964,8560329705973257527465),(968,11363649245956354228265),(971,1044962122512588998),(974,123709488029855),(977,14094960856854770073663),(982,86871217586308),(988,309521583738530549931226791996),(991,13134545706772720951337),(993,139103590686901),(995,17181941941),(997,544968543817842708),(998,544968543952085012),(999,981897982156251301),(1001,779215654939140231),(1003,188023401275399),(1005,11400551763843150684201),(1007,11363649242107861958661),(1008,1333122117302255623),(1009,12349366324),(1010,8120680508),(1011,1153058409173934249),(1013,1724947384947802165),(1017,7220787912409933663545093641322532),(1023,222108462866476),(1027,1035926876180766772),(1033,15238055566999353483319),(1036,1788117074393088004),(1042,63476884533588449205045978889273540624),(1045,22951944211),(1046,1612356293946564646),(1047,139102650925077),(1048,37782842978067640652111918),(1049,1026932878448140429),(1050,972895731105456151),(1051,1116972980930379896),(1052,27716411414),(1057,100066162040855),(1063,1261055727171174407),(1068,1139534412930908308),(1072,15237452008780970213426),(1076,210015110160455),(1078,14094852772111974023247),(1080,188023401275474),(1081,1540287703248683087),(1082,139105000063164),(1083,123706333732904),(1084,2892057),(1085,53332488126472),(1086,1711436586065633325),(1087,153935184723973),(1088,25636610110),(1089,21475221545),(1090,47833453608980),(1091,47833453608968),(1092,3383639),(1093,3210102802482377187369),(1094,3383607),(1095,1603350193599430733),(1096,279253417023684628),(1097,3416445),(1098,563017030140919868),(1099,563017030879158364),(1100,563017030409396301),(1101,923346238124015764),(1102,6287809437951800097015480319098886),(1103,1071984270166614182),(1104,846777897163571333),(1105,5838635027),(1106,1720545486119034902),(1107,188570405363734),(1108,1013432525396541492),(1109,188022327238678),(1110,1400679964164792358),(1111,138003475005588),(1112,65894242622850078675615876),(1113,1396149973036736534),(1114,3383679),(1115,1139547610426417249),(1116,391858251719172118),(1117,1612349146651205702),(1118,1396182408629723183),(1119,9445872500154771431545),(1120,178671847522308),(1121,25568968752),(1122,33551602663466231273193518),(1123,436896997980028950),(1124,67077592064092),(1125,25703489616),(1126,27716960318),(1127,21542944830),(1128,3121461),(1129,57430765657770606170251351),(1130,1139538264443338948),(1131,436899747228958790),(1132,108211478892374324280942662),(1133,3514721),(1134,837766849148240017),(1135,140754468692149),(1136,25636610158),(1137,139104932528297),(1138,732949363068065805943653335046),(1139,1720563081526566934),(1140,1603372183831986244),(1141,2892085),(1142,1153060606586691772),(1143,990895282853126277),(1144,210015110414398),(1145,69521204589670399349014662),(1146,562974695184695304),(1147,25636585527),(1148,25636610103),(1149,227056064061502),(1150,140754200223928),(1151,8120680496),(1152,574474002033404895991241785510),(1153,130307430326404),(1154,309518561313305554164793163820),(1155,4501501006575768625199),(1156,1860114204955697207),(1157,544965795038437381),(1158,21475287088),(1159,1860043276791988246),(1160,1387138925356941332),(1161,224853684822022),(1162,103375259632073820093472776),(1163,32039854985043497118449708),(1164,7932928714643804070023),(1165,103366442524819),(1166,136904768676024),(1167,15101255861),(1168,3449175),(1169,13135468944695324999685),(1170,139103590686889),(1171,70126220681061416242380822),(1172,71939646596776408078729384),(1173,7674638263316085088398),(1174,105015844151461),(1175,3416373),(1176,1153060607593390268),(1177,140754468577468),(1178,262474420308376188456381071364),(1179,13909844948905871671304),(1180,1153060607593242805),(1181,1153049063392125093),(1182,3137857),(1183,7382482992),(1184,1153058409375244457),(1185,1842020079101992969),(1186,1032519373351505834276999733268),(1187,3449209),(1188,218256749289476),(1189,3383655),(1190,9187519006130528878756),(1191,25636331582),(1192,1139528366153908310),(1193,25636094003),(1194,1013432526134640680),(1195,27716673591),(1196,8523224525002509770911),(1197,563017031751532604),(1198,18790817814),(1199,8120664119),(1200,32989040254996),(1201,208915598639164),(1202,208915598770236),(1203,208923115102268),(1204,563017030878871612),(1205,4612100382582146220070),(1206,10920927384338228887560),(1207,162730942472230),(1208,170427993702438),(1209,233659576123433),(1210,27649359932),(1211,1337602078234935316),(1212,2629929),(1213,1017933926403367090),(1214,180333127974920),(1215,7342659926432953974919),(1216,3121509),(1217,3137879),(1218,12987057320378216628303),(1219,15237506057473788264470),(1220,3449161),(1221,34088082022438),(1222,436899746759098376),(1223,53331683229704),(1224,140754200305848),(1225,188022327394323),(1226,3449129),(1227,544958097450631176),(1228,7674633752569565028488),(1229,1855551774141546556),(1230,1387141674270367780),(1231,1603349094557589540),(1232,828762948898160788),(1233,139102919516319),(1234,70124486732194071404748933),(1235,9224371956933029675167),(1236,13209264929289064030255),(1237,1396149973036736550),(1238,139100905914530),(1239,13134536697924198768681),(1240,67076719607870),(1241,1333121018059104264),(1242,6789226077373397647508),(1243,1126024165750956215),(1244,3121495),(1245,8707908163813372534948),(1246,75262384554053699334561942),(1247,208915598770268),(1248,170427993727014),(1249,1044962122512277637),(1250,153933171556359),(1251,23689936956),(1252,53332488470588),(1253,279256165802983444),(1254,23019135068),(1255,140754200363223),(1256,563017030878797872),(1257,68723168157734),(1258,16778936483),(1259,24093081710),(1260,990895282853240979),(1261,9445746394417134690464),(1262,8191210140077751713937),(1263,2695465),(1264,188023401275411),(1265,180325276237865),(1266,1031432627436011654),(1267,1121523316177813670),(1268,7342659925882862485639),(1269,75868175800576053846638739),(1270,139102583545977),(1271,27917623316),(1272,117658348609669),(1273,544992185599803414),(1274,549700692145365843807275499665),(1275,153934379532305),(1276,1017933926738911410),(1277,180324605132841),(1278,1720442134710566956),(1279,15385147558008749203492),(1280,18791718932),(1281,14020088513049064480837),(1282,140754199961769),(1283,1139540462862303411),(1284,846777897297813668),(1285,8302007728900404797638),(1286,14130701413049537323046),(1287,180326148710470),(1288,20871569463),(1289,1121496924677243028),(1290,234199826416320516),(1291,1783483732595425356),(1292,103915996954786),(1293,118761349423125),(1294,30528992813381748808515604),(1295,210014909087799),(1296,2531609),(1297,2924873),(1298,66525822763076),(1299,6493970066010637697160),(1300,31133566403654604560826376),(1301,1121499673590669445),(1302,32947139744651717431099436),(1303,92370050818182),(1304,828761849185280148),(1305,2695449),(1306,27716411430),(1307,227056064061478),(1308,1121499673590669476),(1309,125358352932996),(1310,11275468809),(1311,436899746758688776),(1312,1121500773102297238),(1313,71939646596699983966560264),(1314,6936804533563708219540),(1315,279253416017051656),(1316,999917328870326343),(1317,1333121018596024361),(1318,16980312211),(1319,70126220951341721758015622),(1320,1013430327178879174),(1321,9150553435095270719608),(1322,68725651243063),(1323,153935319212039),(1324,193520556613641),(1325,75264081708555524902273188),(1326,3449113),(1327,2629913),(1328,1130522268155822230),(1329,117661570228358),(1330,9445872506202152796308),(1331,123709958054038),(1332,3726481021160122384392),(1333,140754468831420),(1334,9445795929614452318384),(1335,71335183677961894102368397),(1336,15385147558008749203476),(1337,1044961022799282309),(1338,7674624745369370738828),(1339,69219342092158518741434516),(1340,4095641104608263618604),(1341,828762947890700311),(1342,9187307303958666682504),(1343,153935184994309),(1344,23958028296),(1345,9445746397715938082976),(1346,9445746396066469306528),(1347,1121523316177961144),(1348,71937838568131166416920721),(1349,828761849185288354),(1350,68727597662268),(1351,1035947775090065607),(1352,544969643463712806),(1353,8389599294),(1354,53331011706888),(1355,1153060609606852796),(1356,1044962122310688903),(1357,1022420481855627428),(1358,8560320675683117465733),(1359,127008962560166),(1360,3121273),(1361,8523224525002509566087),(1362,7932987261437885997188),(1363,18790662149),(1364,1031425481885761669),(1365,1076461478293684399),(1366,828762948898250902),(1367,1612349146651205670),(1368,436896996771946513),(1369,8117414159882596286597),(1370,1121527164602982598),(1371,1612345298226176038),(1372,828762948898046100),(1373,11363757328498919055401),(1374,123315045764145496264917068),(1375,945892580098320070708400865324),(1376,67706413686994432560988223),(1377,29059162171),(1378,139104932864184),(1379,13209129821303330324487),(1380,210014103363639),(1381,136903963369620),(1382,118209647992979),(1383,3173083187703512612868),(1384,43985028694024),(1385,68725987049534),(1386,193520556802065),(1387,170428463505427),(1388,99143944944950097314693188),(1389,67103352950414751847989380),(1390,234198726703366148),(1391,8187789372),(1392,4575269962973801201740),(1393,20871856190),(1394,162730942472228),(1395,120960776290485),(1396,139102718148789),(1397,990910679371653253),(1398,9150589481488032718968),(1399,1720545485649223727),(1400,8120885303),(1401,1612349146651205719),(1402,84634990209952006361120772),(1403,436886548726816776),(1404,194067963502614),(1405,208924121587772),(1406,120960776290325),(1407,8412706204990915911840),(1408,8120336392),(1409,1139538264174731440),(1410,136904701649112),(1411,68727597793372),(1412,9150553421901131186296),(1413,210014908588079),(1414,25635987503),(1415,18791702536),(1416,9150431836806961201300),(1417,1026940575633997924),(1418,66527366406199),(1419,118210654806109),(1420,1860042727035682820),(1421,1860180166660776015),(1422,574474000446768720772995268740),(1423,195720251220004),(1424,108312969494662),(1425,9298127387684947132540),(1426,1373656166504710220),(1427,1396146124343336982),(1428,688378080897308045903734677522),(1429,15385134053259932745778),(1430,9194905620),(1431,136903694672041),(1432,28790497372),(1433,8120967260),(1434,1612345298024325127),(1435,1612345298225864751),(1436,93695846661227923003334678),(1437,544994935452770340),(1438,136903626825749),(1439,950360688592978068),(1440,8120352776),(1441,1603340847884836932),(1442,3129451),(1443,10331005444226247024648),(1444,25636069431),(1445,563016477431971876),(1446,3129403),(1447,208915598762037),(1448,8120352788),(1449,1612345298225651719),(1450,120960709066900),(1451,626464158805255456488487641233),(1452,13909835904864723009606),(1453,1720568579890094159),(1454,120960708673605),(1455,1333121018260430853),(1456,21475229743),(1457,8120565807),(1458,115456326888307565126860844),(1459,391842307055452179),(1460,9297974246605583335548),(1461,544961945942671368),(1462,216195324518236168),(1463,3088713),(1464,66525822746632),(1465,33551602663459632861003820),(1466,990910122031710216),(1467,23623114831),(1468,115461875736669),(1469,120960709066933),(1470,4705991976759534525424300859842693),(1471,7932955736241568268447),(1472,188022595969046),(1473,7637744768021773295756),(1474,1040449725315408017),(1475,1819512527466668073),(1476,1044962122311065775),(1477,121510397182038),(1478,14832050273),(1479,981902380337037398),(1480,8412706192895818137760),(1481,34088887173140),(1482,71335183682453949998563502),(1483,125908712800453),(1484,76472675441733133778714769),(1485,7674638256168252850309),(1486,1026939476390346884),(1487,56628540227631),(1488,932332543772033160),(1489,11437445226701466550279),(1490,623993719446414914264226988204),(1491,1261055728110870548),(1492,51509735027116656698627264127892078596),(1493,53331682820104),(1494,8412697201091672653972),(1495,7674633752568625479820),(1496,262474420123940274566078980100),(1497,70126220951332925597876358),(1498,1387164214124453908),(1499,138555311235258),(1500,69823657410009289765077124),(1501,8117490733720645304465),(1502,7674633752569565028492),(1503,1612345298024800335),(1504,262474118076966323544475885574),(1505,175925887344657),(1506,1022421581300023446),(1507,1711436586065690677),(1508,138555311210687),(1509,66526963794000),(1510,23623114769),(1511,25637150811),(1512,1139547610023649464),(1513,1153060609606852828),(1514,216195324518252552),(1515,262470492037476325643882905604),(1516,436899747228958742),(1517,8412679167448890220630),(1518,563003285909954620),(1519,139104932790456),(1520,1387177408666705956),(1521,69521204589670402033369222),(1522,4612122918174616682518),(1523,68915560935102388437680260),(1524,120960977502356),(1525,127558852591779),(1526,1044961022799421613),(1527,140754200355000),(1528,9187550532977523703905),(1529,129757876101284),(1530,139104932896952),(1531,1121526065091354820),(1532,6752265023136403062824),(1533,118761685827734),(1534,815243901531111464),(1535,9187519006128649724039),(1536,626466879183601101566517706911),(1537,1121527164602982497),(1538,1153058409308528824),(1539,103367068692166221316587524),(1540,1139528365549494324),(1541,1035925232349929606),(1542,75264081897717705106325636),(1543,16778977443),(1544,972895730301067399),(1545,1603340847884836900),(1546,563003285842878486),(1547,68727597809726),(1548,1540278906820018231),(1549,127558852722851),(1550,136904298873028),(1551,4021867642411983519822),(1552,14093857468346309992470),(1553,8560329705973257527431),(1554,1126026915805282482),(1555,1387141674270367764),(1556,170427993726998),(1557,233650919079944),(1558,120960776290437),(1559,945818229869015573520250708014),(1560,16980050101),(1561,23018790934),(1562,544994935318528068),(1563,8523251547150365147271),(1564,68009715161149554038136982),(1565,66525151657992),(1566,129757943210147),(1567,1540287703248683030),(1568,210014909030479),(1569,1607818055877165076),(1570,972895731106570390),(1571,66526963793937),(1572,36875853429412795251048468),(1573,68727597793340),(1574,13209345994085242626116),(1575,118761350340756),(1576,237502900961340),(1577,279256165937201174),(1578,175926021529617),(1579,139103590449315),(1580,140754200355032),(1581,1153058409308528856),(1582,1013428677173084308),(1583,310776963134562310),(1584,8302021240249378291847),(1585,8191327264457945768071),(1586,136904097587335),(1587,7969961829221199323271),(1588,8560050449808729710601),(1589,8523395679382683246727),(1590,136904768757976),(1591,136904768757975),(1592,1139538264443338916),(1593,139104060448956),(1594,9445746397716005191839),(1595,12684566583),(1596,139104127328388),(1597,18790662161),(1598,1130525566757953671),(1599,120960775782547),(1600,1040457421158785193),(1601,175925887426608),(1602,1396146124611772457),(1603,62870046294216368882516103),(1604,170430141227061),(1605,1121523315305283753),(1606,1387177408264028196),(1607,60479649742910),(1608,8006774238283755307172),(1609,923334691372802184),(1610,1153045214564819104),(1611,139102718148804),(1612,1004420928095150239),(1613,126457864577158),(1614,824256599484973119),(1615,986407080079646870),(1616,70126147096801536703266948),(1617,9298289553560718467258),(1618,1333091880732368901),(1619,139104932921528),(1620,126457663250599),(1621,1333121018059104261),(1622,9150242659781671460884),(1623,1008928925903593630),(1624,837766849014022289),(1625,139104932913336),(1626,227056332455986),(1627,98967322140813),(1628,14429741119),(1629,4464575966839457521686),(1630,8560320698775277699221),(1631,175930249560117),(1632,139103322169540),(1633,1711436586065559597),(1634,25636487259),(1635,140754200363233),(1636,887308094182588581),(1637,8707903660211597377704),(1638,124809335308436),(1639,886453927976544622506294968326),(1640,1040457421293019305),(1641,175934679261237),(1642,136901480063140),(1643,227054990114871),(1644,14020088513049064284205),(1645,6715272442052011155543),(1646,23623114829),(1647,139104932921560),(1648,1121522215793647785),(1649,188022327394359),(1650,138003474841748),(1651,1477240606530576454),(1652,16711950520),(1653,139104932520105),(1654,591805464999363113123472277638),(1655,1002834798520928818214163882005),(1656,139104932921569),(1657,15054128489496455102542),(1658,120960373596293),(1659,37480611536681379645997132),(1660,30829305680793252013326340),(1661,549710363957796167558135799953),(1662,32038674249289996760563716),(1663,9187541525228378890457),(1664,1387137825308483604),(1665,14943123736738666708998),(1666,1071983720276615337),(1667,8412679160296561352741),(1668,1134986279256858705),(1669,562984041973194774),(1670,136903627415685),(1671,262460819745340580137078677510),(1672,1008926177124515936),(1673,32039854985043494433767428),(1674,1013430876867543236),(1675,1477237308465381417),(1676,31133418915285803584520215),(1677,1153060608667254963),(1678,1153060608063275196),(1679,4612231004563861577748),(1680,8560329705974398263431),(1681,1648378493358686257),(1682,990907379897245829),(1683,1261045832304623622),(1684,1837536275046449228),(1685,1769943792024076292),(1686,10920927384338698674184),(1687,14094897806459987042348),(1688,1071984270166999175),(1689,75264155698198201958285447),(1690,10920963408737201324040),(1691,139102919524548),(1692,1153051262549614759),(1693,59847953106111429574983815),(1694,1121522765952377038),(1695,25636085819),(1696,10920936392637465042952),(1697,1139536064882180192),(1698,1216014784571498502),(1699,1477224662940442631),(1700,391846156487016468),(1701,454911394677334035),(1702,1139548710005153988),(1703,47834057588744),(1704,129757876101316),(1705,810729855536627764),(1706,15238055567003514880087),(1707,619038332069011620116506788020),(1708,193522435891277),(1709,68727597293607),(1710,77380587633862830148223186),(1711,71335183677961894102401192),(1712,1044962122512654543),(1713,8560329648241446993975),(1714,1135026966690889852),(1715,1035947774888738918),(1716,981897982156111924),(1717,562979092895531016),(1718,1697904892972613687),(1719,139103322169477),(1720,1044961022799356068),(1721,125909249401001),(1722,1153060607593136290),(1723,125907236135081),(1724,981897982156013608),(1725,886453927976544622506294968343),(1726,7231862348606625349765),(1727,1387176309222187044),(1728,1819512527668027438),(1729,1044961022799618244),(1730,1121522216464916676),(1731,1603338098971279396),(1732,562984041838952484),(1733,68727597416507),(1734,53199193144132843315757192),(1735,436896997912920086),(1736,783720904035393691),(1737,188022327394355),(1738,1031427681043259561),(1739,860288145685758111),(1740,59848285192545700758487175),(1741,1387164214124494893),(1742,1040432131384615062),(1743,4685803661782650067628055927636100),(1744,8264965591174996852832),(1745,8120541221),(1746,6789226074075533926550),(1747,1477231810236153864),(1748,11363685274753373192237),(1749,9335065933273747808416),(1750,75264155630643656852258966),(1751,9187518997881305768086),(1752,9445872502353862181033),(1753,9150409306713055330424),(1754,75264155684703895750516887),(1755,31133566489221897969254408),(1756,819737054791368758),(1757,1153058409308151977),(1758,136349106503689),(1759,1044962122311000230),(1760,18790801415),(1761,9150598493085333971064),(1762,9335065932173363380383),(1763,14832746629),(1764,1139536614974103716),(1765,14094443003379419758654),(1766,37480722140559335242121220),(1767,1441321209106374676),(1768,828761848916811924),(1769,8264956578477043122272),(1770,270245117116448776),(1772,279249567927681041),(1773,123707139039284),(1774,9445872500154973225119),(1775,60150848751903525773131908),(1776,9297983259302731743356),(1777,1121522215793655977),(1778,6752310067929776644246),(1779,9445746396616225038496),(1780,8117553768722198593676),(1781,1044936280432255139),(1782,262474421489161483201370275844),(1783,1477219165248200709),(1784,990879888884990013),(1785,574474000446782233771974582422),(1786,1477234008789229576),(1787,8707908163813708112089),(1788,139103590228131),(1790,136904834859108),(1791,1121523316176773159),(1794,6862963503626974257287),(1795,1603336999258103813),(1797,18790645777),(1800,34088887427092),(1802,633896635297792662644333117608),(1803,71335183677961894102442152),(1804,14093861968099525885996),(1805,8744698052668633661508),(1806,76473819401112416920371362),(1807,549700692145365843807275499662),(1809,32038784961280735921094660),(1810,32040113293506474567786540),(1811,53331682992148),(1812,262470492037476325645896499244),(1814,8707854109071898083473),(1817,11363433067675876753413),(1820,633900261816956547207403921528),(1821,139104932913368),(1823,1022421581367271574),(1830,454892702778335252),(1831,762603104460526585018107199494),(1833,1819630178432155692),(1838,1139532215585407016),(1839,8560320698775479451781),(1840,8120508436),(1841,810740300024021012),(1844,14905446626656480796713),(1849,222652312657926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ea505c3831415 0x287209ec0b5027a 0x12846f34dd789d6 0x37ee10f87549bcf) (w 0xc0409b4e01844a 0xef41b24301825e 0x375e0b98dd69c07 0x3826206861d09b9)) (q (w 0x2e5a4a6c4ef1299 0x12742204e0d897e 0x384e29b8cde9c1f 0x1102710c36b1af9) (w 0x2052715c42901c2 0x1c744a38e2f8b8a 0xfbc1e68d689c63 0x21e44ae4e3588ee))) (q (q (w 0xd9c62e4e37899a 0x104c206849898bb 0x10542078d689c7b 0x39061a4880e881f) (w 0x205a721c81700d6 0x33ac1bb4e4597ea 0x20121bbc8171c8a 0xaba1bbc3771c86)) (q (w 0x55c721c6170962 0x2012723c8171c8b 0x391c174806b1c82 0x337a1bbc81706ee) (w 0x2024720c4670a7a 0x1602723c81706ee 0x119c4044e499706 0x2b6a728c3771c97)))) (q (q (q (w 0x2b6e5dc810101f6 0x20d671b8835131d 0x384a5dcc10305d9 0x197a709c8171ca2) (w 0x2a9408a8a6112e6 0x30b46ae80d506ba 0x10942588acb087e 0x1fbc3e2807105da)) (q (w 0x2f7c30b8e131c8e 0x205c1bb88091ca2 0x25ce07d87a886ef 0x139a530c53d19e1) (w 0x12642704d5d82aa 0x12ec0a889db192a 0x32a417144998f52 0x8261fc82089953))) (q (q (w 0x3042709c3790739 0x14dc2ea4e478712 0x395608087a89ca3 0x35a2506ca0d0c21) (w 0x12042de4e57823a 0x31e06180c708ba 0x11ec6cf80cd0b79 0x109406384410886)) (q (w 0x15846a840c789de 0x40c23140cd972e 0x1a4031862888f7 0x12242008bca9b3f) (w 0x51272cce3d1016 0x109422d4e5b8126 0x38f671e880a88b7 0xb6222dc46708b5))))) (q (q (q (q (w 0x399603880611a4e 0x122426789570e31 0xfb422d88090802 0x38f424e8e351ad2) (w 0x255e72c8815079a 0x201c275829d073d 0x1f9c6dd880d101e 0x1fba733c805039e)) (q (w 0x255c7338e6b9cca 0x1c6438e86631312 0x116c40484cf0e4a 0x100424e8d6907da) (w 0x38f41e68e350912 0x39aa733ce59102a 0x1c744c487250cc6 0xf142fc4e6b899e))) (q (q (w 0x168c27587431986 0x18c034829d0c5a 0x1c6c449898d0732 0x22244f0871d1312) (w 0x203c40384cf0e32 0x38f473581cf078b 0x122472c881506ee 0x2014735813b0802)) (q (w 0x100424484cf0e32 0x396440a85cd1c7a 0x21cc48b45a39cce 0x49e1f981268e87) (w 0x11f40a680ad028d 0xcbc0938d690836 0x257407587a91102 0x198c26383cd1c6a)))) (q (q (q (w 0x133c38c88b50e4a 0xddc71e84010912 0xf12056ce59102a 0x2b43f782e91916) (w 0x38f424484010b46 0x201472c881506ee 0xfb422d40ad92ae 0xf1624e8d68824f)) (q (w 0x20541e68e35024e 0x2b605688091cb2 0x49e1d984b51a79 0x35a21e6cb351745) (w 0x1c5a1f9c4bf0982 0xea4657447d81f6 0x255e1f987a88b47 0x184a5d1c52b1ac1))) (q (q (w 0xf941cc47a38f46 0x33ea657c4030c1e 0x100c2644cfb829e 0x38046d184fe9ac3) (w 0x13fe2e0875b0e56 0x3486277852f1a41 0x368e27280ad09c1 0x1fba71ac38908bd)) (q (w 0x17c03982611a82 0x24c0a78c87016e 0x10fc3c683d50796 0x40423083f3179a) (w 0x1ea46088805084a 0x1d943b1867d11b6 0x3f416f4d418b92 0x150450b4e3d852a)))))) (q (q (q (q (q (w 0x1ea22a0c57110e2 0x273c067853d1772 0x122c70c48fd91fa 0x19e439289b30996) (w 0x196432f8663116a 0x2eb25dcc5e11132 0x354622844108ee 0x2ee44ae811501d6)) (q (w 0x203c3f7880d00e2 0x109462c853d0a6e 0x126440589cf06ee 0x319c643449991fa) (w 0x168c1ea8101029e 0x10fc06f836d0e2e 0x10042448c2d1596 0x2f3426684cb0f1a))) (q (q (w 0x313a47ec80b084a 0x1fbc1f98071161e 0x23e44028b2f0f52 0x1c9438c8663116a) (w 0x18741bb842511fa 0x3946a948fd8932 0x13f44fd817a961f 0x1a0c39589890cd2)) (q (w 0x15cc38d871d0626 0x23242658895044a 0x7c27585e1112e 0x202c1bb8811173a) (w 0xdbc40684990c3a 0x1104244844306ba 0x23f422d880f084a 0x5ee47e8c65161e)))) (q (q (q (w 0x319406780c306ad 0x2cbc3f7489788b6 0x45447b8071100a 0x1c9438c8663116a) (w 0x23f61bb85e10996 0x23f25dccc65161d 0x126430e880b01aa 0x25cc1ab4c678912)) (q (w 0x1f1422d8c65019e 0x313c221836b12ae 0x25ce0bd842518ce 0x10fc44b836712ad) (w 0x5ec4b98c2d1596 0xdb20bdc4250f8a 0x4044f389738b46 0x30b471a83890d72))) (q (q (w 0x18745878425087e 0x23f2633c17b0932 0x18744058c670912 0x12665dc80d50932) (w 0x255c22d83830789 0x5ec24c8c4f0882 0x40423e417b884a 0x12660a787a888fb)) (q (w 0x5ec40a8b8d1015 0x110425284250882 0x34fc37c48fd884a 0x178430988e1049a) (w 0x53c0288c868df3 0x38d440787a91a82 0x5ec40a8425161e 0x1b84085878d11fa))))) (q (q (q (q (w 0xf2c1ea85c10ec6 0x1094405843f06ba 0x255e257817b102a 0x1e3420784d30f51) (w 0x1d9433180d51c16 0x23f41d689570b82 0x2c3a0bdc17b102a 0x5ee47e817b1caa)) (q (w 0x35a4207c49d134d 0x4042308c7d070a 0x109458787a907e6 0x285a0bdc17b11fa) (w 0x36440a248fd9292 0x40404987d31b32 0x31dc3a54957829e 0x119c40a87c516aa))) (q (q (w 0x109423d880502f6 0x1d2e3e28957161e 0x1ea43a584891795 0xe8402f810b0f1a) (w 0xb643f7839906de 0x202c2e487630dc2 0x5ec233881508ca 0x1c5c0c1803c92af)) (q (w 0x1c043e98083161e 0xf63e28cfb0206 0x1d2a380c49d1bd1 0x26405980ad07da) (w 0x53c02f87011ad2 0x2b63d4806d0f1a 0x4ac38b83850e95 0x17c04c81450232)))) (q (q (q (w 0x1e3403f847d029e 0x12745aa47d380da 0x1ea405687d31ad2 0x512056c95706ba) (w 0x40404983851cae 0x2b421d8b0f0e96 0x17c036878d029e 0x198c08a817b0f52)) (q (w 0x119c40a85c90eca 0x119c40a8e6302f6 0x17c05940ad82f6 0x3ac23e811100fe) (w 0x2ef446e443b829e 0xe1438b807f1736 0x51423181190236 0x10943e280990876))) (q (q (w 0x20542e487650cc6 0xe160a7817b08ce 0x5160a7843b0289 0x2c3c10a80830e01) (w 0x17bc0a28093012e 0xe146b4811d081e 0x198c21287c5029e 0x119c40a85c90eca)) (q (w 0x2b4204878d0802 0x1ea40bd84651016 0x51610d8350815b 0x1b1419b804312be) (w 0x20141c2c5c90eca 0x3ac22b87a908f6 0x119c40a84251022 0x26472b443b82f6))))))) (q (q (q (q (q (q (w 0x1f9223ec14b028e 0x33ec21c80831be2 0xcbc56b8805007a 0x1fbc35a87c508fa) (w 0x18c56e805f12ba 0x31ec3c68aa70226 0x1d9433180d50876 0x5ec23388150b92)) (q (w 0x1e3424c87a9015a 0x17243b2866318f6 0xf60bd8467102a 0x42c1cf80491a4d) (w 0x253c50b44998812 0x53c23e8403065e 0x36c3d4839f0c96 0x43440880010092))) (q (q (w 0x29241ce40db817a 0x12643c680db1a4e 0x10ec01e810d09b6 0x198c45a86e111b6) (w 0x17243b287590ec6 0x11944058425015a 0xf60bd8467102a 0x5ec2338b011029)) (q (w 0x5ec2338e30815b 0x1c5c1b48b5481b7 0x12bc0a7812f0232 0x1ea421dcb0f010a) (w 0x321a23ec03d0712 0x1443d4814f082e 0x2141d4847d071e 0x40421d447d807a)))) (q (q (q (w 0x109423e87a908c6 0x2d74085403d807a 0x2f2c3b184890dc2 0x102405680d50b92) (w 0x202c01e878d00da 0x5ec233881508ca 0x253c5498cf6807b 0x2d5406a8b00815b)) (q (w 0x30ba1cbc35d072e 0xd444a786150492 0x201419b895f146a 0x22d43b286c51022) (w 0xeec40a85c90eb2 0x1d6445a80ac8877 0xc6c67b40ad8b92 0x14342a7850488fb))) (q (q (w 0x13fa24cc539172e 0x159424c880d072e 0x2e1c3f78965102e 0x2d9423e8353043e) (w 0x224c3b286c50d3a 0x122426084bf0eb6 0x1d6445a8b4d0876 0x2b419c832f0b92)) (q (w 0x1ea41f983bb0806 0x1194405803d08aa 0x20440bd8467102a 0x2ef45ab83da815b) (w 0x205c0a780850aca 0x2b424487c50916 0xfcc06d8bcd0f1a 0x202c200803d0f52))))) (q (q (q (q (w 0x202c265817b08ca 0x133406d817b08ca 0x5ec232880b01b6 0x2b61b58b54807b) (w 0x119c61688971595 0xcdc62a40db884a 0x2cdc5638cfc82f7 0x22d4470439789d6)) (q (w 0x36469543f38d3e 0x11561ef88d88877 0x8a617e822904a5 0x2b92129c90b10fd) (w 0x1d1c133862502da 0x1941b887a313fa 0x114a24cc071073a 0x22043d18d3f049a))) (q (q (w 0x2e92229c5e1198a 0x5740ad83a907da 0x2fc42dc8a8b04e2 0x13fe175853d123a) (w 0xd8c20f8b530a81 0x223c27e887108a2 0x1dfc39589210e72 0x7c41ba84eb0efa)) (q (w 0x15041b18dee89fb 0x11444478047083e 0x13f455b887115e6 0x24843be872b06ea) (w 0x13ac3bf87391312 0x112c2d48d7a89fb 0x153e4a5888908a2 0x2061b4808107b5)))) (q (q (q (w 0xe8e24a83a30921 0x18ca217c42f12f5 0x124614682b905aa 0x704327825b05c5) (w 0x125607e8a6284b7 0x149429182e307ee 0x10a42de83070026 0x1242312c4ef051a)) (q (w 0xc24181862501c2 0xa3427784290b7a 0x8dc06e82bc8923 0x70410a818f0a0e) (w 0x124400c828d09de 0x8541598d708383 0xa34061825b05be 0x13bc0e084910032))) (q (q (w 0x141c11b82bc8c4b 0x125412d4633831e 0xfdc3128633042a 0x12440e085250a46) (w 0xa3427780130032 0x1fb40b081d88383 0x2e5c6c1801684b7 0xb8c18385bd084e)) (q (w 0xa3428f8a6300b2 0x13bc5c48bed042a 0x1d921fbc5791836 0x1bcc41b85c30c46) (w 0x7140ce81690326 0x142453983548923 0x160c22c8490892b 0x14940e2849519a2)))))) (q (q (q (q (q (w 0x306c27781c107ee 0x71424a8b210a0a 0x70427783f70a4a 0x64c24a43f79836) (w 0x148c29081c506ae 0xfdc60d81c109de 0x11644cb883687ef 0x14842c1819d00e2)) (q (w 0x1bcc1ab8505153e 0x5a40c481931642 0x124627781c1092a 0x1bca24ac0711875) (w 0x11643f484950846 0x160c2c3836f06ba 0x30f45f585090a46 0x1244007816102c6))) (q (q (w 0x308a0e0c4ef0382 0xfdc0e084238712 0x25e457241c189de 0x70629581c087ef) (w 0x12460c783270579 0x17c228fcb970a09 0x23343ac4623841a 0x12846bc46258bc2)) (q (w 0xa4c4964633892e 0x1ce649787908c9f 0x1d2e1d483ad0985 0x1f923e9c61d18b5) (w 0x122c3b3489785ea 0x1d9e66e84cb099a 0x201246ccd59122d 0x17043ac88b511f2)))) (q (q (q (w 0x17ea46ecc09102e 0xd3618d834d043e 0xf842ad83630731 0x339a485c5450d3a) (w 0x224c50789bf0782 0x17043b186e10eb6 0xf846a38628925b 0x107c21089171216)) (q (w 0x1d1447084510896 0x222434386890d06 0x934470490b916a 0x46c0a449579102) (w 0x126e251849a92f7 0x2c3a4cbc52f1385 0x3a454e49a781ce 0x1e5e29587969387))) (q (q (w 0x103a524c42b18c1 0x37e4256440f884e 0x2a760728e20895b 0x27d255bc54516e5) (w 0xf4c5ca49f5829e 0x2cde1b88d8e961f 0x56a5abc26b1bb1 0x35c5b3415b840a)) (q (w 0xefe1df8cf696cf 0xa720d5c0f10355 0x2d1437c429d80e2 0x2dce641881a8df3) (w 0x32dc180822f026d 0x1bde2a186f6845f 0x166c29182511251 0x2e5618d8bc2971b))))) (q (q (q (q (w 0x152c3458cb5074d 0x2f1c07980ef01ea 0xe9c2a185490402 0x33642ad42018a96) (w 0x1d3c3d1468b937e 0x86427d474f9a52 0x20ec166884a974b 0xdac07486ab129a)) (q (w 0xe1c3cb4bb98326 0x1e5e2778d85002e 0x31fa3edc7db1339 0x14dc637499d81be) (w 0x2fae1758c8a9787 0x169c161834d075d 0x2eba144c289050e 0x12ec3da42c38832))) (q (q (w 0x57c2068d66875f 0x218c235861902b2 0x1ed20acc83f0112 0x18640ac84e702a2) (w 0x224431846b0956 0x37743da4159907e 0x2ebc1d78158975f 0x11940ac43af8c36)) (q (w 0xc3c4994159875e 0x107c1b0869c875f 0x1e8c2268b190e9a 0xb3a1b0c8b51112) (w 0xa2619b82cb0512 0x8523a6c3e111c1 0xc643aa4b199ae6 0x16e41498b18975f)))) (q (q (q (w 0x308e04488029633 0x916122824d0a31 0x30be1cf8e030739 0x1ef2541c4b71505) (w 0x32244238c3b8976 0x1772508c8171422 0x36a2eec80308d6 0x30ec3f68c55894a)) (q (w 0x318657e810e9877 0x28443de84a518e9 0x30ec42382eb08d6 0x1db42ee82e91052) (w 0x2322eec803098e 0xcdc07a807119ae 0x287a508c5dd011b 0x359261dc5230ade))) (q (q (w 0x211a633c4970942 0xb041768a11123e 0x359263ac5dd039e 0x31646f389db024e) (w 0x49e263876d08d6 0x211a51aca350ce5 0x36a093ca11024e 0x264226ac4d509ae)) (q (w 0x284442384d518ea 0x345a093c1270fda 0x211c1ae89af1446 0x13ac2528acb088e) (w 0x2c142ec8865102e 0x20a42ee84c70eda 0x35442e846b024e 0x205c0b98b6c89ab)))))))) (q (q (q (q (q (q (q (w 0x177442e80710bb2 0x1354093882908d6 0x106425284e6824f 0x49c13587a102aa) (w 0x131c23585dd0eda 0x13564608c2e824f 0x394226bc2e71571 0x131c23581270eda)) (q (w 0x1d46f087bc824f 0x17760dd890089cf 0x196433187251635 0x24065318bb29183) (w 0xb7a4c8c2e70bb5 0x94c71149af851a 0xc7c17c86129423 0x284410d8759116a))) (q (q (w 0x243445e838501e2 0xcdc35a8ad70d8a 0x257c2e487650cc6 0xcdc3ac88b51102) (w 0xcdc54942f98b92 0x31d62588b7a9447 0x1eba61ac4eb1869 0x1c443d4c7782a2)) (q (w 0x43c4a1811490f7 0xc6c2ab85fe9287 0x1be43dc45ff84ce 0x15c42e08759116a) (w 0x302440b8811125a 0xdd4289841f0892 0xe3c52845138b52 0x29462a58af48f73)))) (q (q (q (w 0x1c9e1af872716e1 0x331a324c3710c91 0x2dc62988af58c3a 0x31f6402863906ed) (w 0xa1e189828718a5 0x31fe3d481511b45 0x22a2641c2791961 0x11ac30e8ddb1bce)) (q (w 0x22a630e846b18fe 0x202263fc03d1011 0x22a4405803d11ae 0x198c4c48e649917) (w 0xe4426787250e3a 0x21ea1c8c8a91016 0x322c20e844301aa 0xd741c888a91016))) (q (q (w 0x25721c8c03d1012 0x1c40308115142a 0x2454298880e9917 0x1b7c32c88890912) (w 0x202403881150cbe 0x122422380d5007a 0xd8248ac35d0722 0xe9c2a58c3f0bc2)) (q (w 0x328440683630c92 0x197c44486df122a 0x35407281150cb2 0x123421f8447083a) (w 0x1c41c884890916 0x73c1ae88091022 0x22a44058377007a 0x192631c88048723))))) (q (q (q (q (w 0x2cbc01e8c7d1011 0xe461c887ef122b 0xf9455b82fb1655 0xc4c19c80ef0e36) (w 0x26c45ec84cb11ae 0x178446485ff0c7a 0x21f44368b6487cb 0x224c44488b51106)) (q (w 0x1c9438d87190d8a 0x2b0c3c145ff8bc2 0x21f2561cb65122e 0x230e18d82671186) (w 0x2b0c440893d1105 0x17fc4c2869d0ffe 0xb0440883e50916 0x1784461889918fa))) (q (q (w 0x2cae1bb88a91016 0x2f66441893d12ad 0x1aec36188db1635 0x110462783c4987f) (w 0x18a4033811501aa 0x18461f828b0d06 0x2f6456183dd1182 0x2cac20e841f0842)) (q (w 0x20442f088991186 0xf448a87ef1012 0xf161bb88a91016 0x15040b6c16d11e9) (w 0x1f5c4c78405122e 0x204463ec44b083e 0x2204199888917b2 0x15bc601880f1882)))) (q (q (q (w 0x22d42f0880911c2 0x24543f783c5101a 0x22a44058377007a 0x23842b78c03100e) (w 0xddc1e2880d116a 0xf440488a91016 0x203c2bc8c029943 0x1c5c21380171a2e)) (q (w 0x7c4ce844106ce 0x35450a8489088e 0x18408981150996 0x328432c86d90e32) (w 0x1fbc1e2880d0722 0x2024454880b122a 0x24543f78071007a 0x9c0d881d68723))) (q (q (w 0x18e44a18bd90516 0x36b2000c0010ce2 0x367c00087ef1b6a 0xe9c34e8a17180e) (w 0x236c41584cd0806 0x1b14331867d1242 0x1dfc3c0848b091a 0x15bc47088c90f06)) (q (w 0x18e4402853117e2 0x20443e288090bc2 0x143c454880b06ee 0xe42013c39108ce) (w 0x23a40f941b188ce 0x248440c827b06c6 0x10243bf8a170f1a 0x220460a88990e52)))))) (q (q (q (q (q (w 0x2cdc2f0813b124e 0x36b40c680eb065e 0x20443e282e90376 0x14c41bb88a91016) (w 0xdc44c7413b9012 0x75e561818d8806 0x2f644618899083e 0xddc40885e11656)) (q (w 0xf1603888a91016 0x2024406813b0fde 0x119c1bb88090c92 0x9c2dc84e909de) (w 0xcbc46940278722 0x18e427e88051102 0xddc408803d1012 0x4ee4068027101e))) (q (q (w 0xf144028a050fdd 0x174472583770c72 0x4ee40683910276 0x84e20285550425) (w 0x3d44c6829d0e31 0x13ac59b84030996 0x19262718630878b 0x64431e84fd0df1)) (q (w 0x84c4088191878a 0xddc454880b09d6 0x21f44c08b42878b 0x178427e8e190aae) (w 0x204410983c50916 0x13ac454880b06ee 0x6c44048807101a 0x21f2109c027101e)))) (q (q (q (w 0x7c470c85411372 0x269c01f85e109fa 0x2044244848b088a 0x9c40783771016) (w 0x6c4404813b0b76 0xd8c1af835d1152 0x20440c8880d0426 0x201c454880b06ee)) (q (w 0x9c40781b11012 0x4ee406821306be 0x322c08a80291a2d 0x64603886590db2) (w 0x222447d833318f9 0x263c0f884030322 0x20443f7807117b2 0x646454880b06ee))) (q (q (w 0xdac0dc86a90e2d 0x26f458c8d7705be 0x6c617487c51b4a 0x62c3c6827b1349) (w 0x3e446387170812 0x202c0d880eb01fe 0x1ea417485371152 0x178437488050322)) (q (w 0x9c4078377100e 0xc6c53c40278276 0x9c725413b8626 0x38044b240278722) (w 0x2afc24586f90323 0x255c5ad84cb19ba 0x224c45a88db0516 0x1d6c3ac87630d8a))))) (q (q (q (q (w 0x6c62f085c50eca 0x6c2109c0271c5d 0x1fba0d8c8171022 0x227c171437793c6) (w 0x3ac1bb85330376 0x1d34197856f08a2 0x1b8444088e110d2 0x1d643b18889116a)) (q (w 0x20542e2806b102e 0x15bc4704377804e 0x22d40dd8533113e 0x1ac40b82130eb2) (w 0xcbc2058a4e8723 0x1124291856f0c22 0x27f21e2c1bb0a66 0x1d6c449880d10fa))) (q (q (w 0x84c3ac88b506ee 0x1ac40b85e10a1e 0x13f427783c489fb 0x1d6445a85e10f52) (w 0xe4403588170426 0xd8407587228723 0x20ac4fe8499042e 0xd8645a88890a1e)) (q (w 0xd821e2c08314e9 0x1d643f785e11022 0x1d8c37087650cfa 0xbcc03588170b8a) (w 0x20541bb83910f52 0x16ba1b0cc7f004e 0x144c4384377817e 0x20242638027102a)))) (q (q (q (w 0x252c1b0880f007a 0x84e10987591112 0x205401e8c090361 0x84c40541b1804e) (w 0x90c28c41b18362 0x252c12288ff047e 0x37b2109c5c90eb2 0x17e21b0c451154e)) (q (w 0xe4624684c90782 0x28224cc48b1189 0x132627785ef1ae6 0x20540d8803d11b9) (w 0x17bc1864027804e 0x6c61e18a02807b 0x2b72070c0e116d1 0x179c3d1430d8ca6))) (q (q (w 0x13bc2958bec89fb 0x14662328a848a27 0x155e54d8cbd057d 0x53c0a481291779) (w 0x22ac6294129812e 0x127421841499866 0x105c2b283da8863 0x1c5e2f089688dd3)) (q (w 0x385a391c0d71269 0x4340ed45878b0e 0x19f431d889d1222 0xcec07680f10d6a) (w 0x171c5488cbb0eca 0x26a4127433b834a 0xcf412385730352 0x93e1298948848f))))))) (q (q (q (q (q (q (w 0x3632129c6b509e9 0x50a19ec1cb1816 0x15b21fec14707fa 0x13417043d787ae) (w 0x122458344f5809e 0x6fc04a825e8f1b 0x259411182a6812b 0x3fc1fe47a9863a)) (q (w 0x2e45cd812b00ee 0x4ae20880991706 0x42621481091571 0x2b823e2cda10f61) (w 0x22441f47ef99ba 0x201e044883a900b 0x2412404c0891079 0x10f4282480b891a))) (q (q (w 0x187440e8bf10b06 0x20366028a8709de 0x110406a83f3054d 0x9fc1f9829e901f) (w 0x5a426484270b7a 0x160c2bc85070a3e 0x207418c8bf10ade 0x9c30b861d1052)) (q (w 0x1f2429684ef05d6 0x2a1a1f9ca8718b6 0x147a1f9c3f305da 0x12241598441084e) (w 0x160c2bc88c90a0e 0x20742f08bf10ade 0x14b427783f30c3a 0x185c4148c5b150e)))) (q (q (q (w 0x11ac40e43f398b6 0x20561f988b71023 0x3232408c81107e5 0x1324612802704fe) (w 0x18ec21981690312 0x1e0c28285070a3e 0x1f2447085790b06 0x2fc42b788151052)) (q (w 0xfcc29684ef1022 0x205e06c8bd68993 0x154c2f087eb11c1 0xa7a3f5c0271052) (w 0x1dfc31d89211b26 0xdbc40cc8e10f06 0x141c0b481e313ce 0x250401383190fd6))) (q (q (w 0x119c40d84c9180a 0x15bc40a882907e6 0x14b4277881117e2 0x1fae0a7822e8993) (w 0x1eac28384890f1e 0x160c40685fd071a 0x178426487f10632 0x1df444987830d8a)) (q (w 0x13bc5f8856f11c2 0x205441480270a5a 0x20361f985d11022 0x132440682ed1809) (w 0x2276233881a901b 0x20445f8856f1191 0x20a42f0852d09de 0x41d348a9902a))))) (q (q (q (q (w 0x4542018add0d3a 0x15e4480803f099a 0x19f449088db1056 0x1dfc3c086c50cc6) (w 0x206c03888e10f06 0x22a4245848d08ce 0x20a41f988230a1e 0x20445f8856f102a)) (q (w 0x13243f8852d09de 0x1a22000c80d0536 0x1d3c68080c91106 0x101449788b50d86) (w 0x196c32c86611182 0x32603881151c4e 0xfce4418d810b95 0x22d446d8cdd0e9d))) (q (q (w 0xfcc35d86c3187e 0x36406b862d0c62 0x119c42384e30192 0x316c40184c990d6) (w 0x704013850f1b76 0x13bc2968bf10ade 0x32421188468b97 0x11044ce80d51642)) (q (w 0x132428f8427093a 0x21ac2bc856f0a1e 0x172c2c185050a0e 0x9c29684ef17e2) (w 0x17722e5c8030382 0xba467085dd9632 0x14b45c4825b0b96 0x37ac2ee45cb89de)))) (q (q (q (w 0x2e2417487e70b12 0x2ffa2c4c4ef0a5a 0xcbc2eec1c512fe 0x9fc14a8d891642) (w 0x20360b481c1004e 0x30c06584390269 0xcbc39d8cbe8187 0x34cc1aa80c305ba)) (q (w 0x29bc01d85e1101a 0x174428285071996 0x2fc42c4856f0b06 0x704013852d09de) (w 0x10cc4f586a08197 0xf2c06187cf087a 0x16846658a6f1642 0x16242c385790a0e))) (q (q (w 0x14b42778bf10382 0x10be217801a8187 0x158c2b0821513ca 0x2fc42bc8b890186) (w 0x4d2061c52d09de 0x25a42a98ccb14de 0x2e5c61285df090a 0xcbc21e84390866)) (q (w 0x7145ff805905c6 0x162418c85790186 0x9c29684ef17e2 0x16f2061c0cb0382) (w 0x4410a85ef084e 0x2fdc6068d850ac6 0x16242bc8b890186 0x70429684ef17e2)))))) (q (q (q (q (q (w 0x2c40a787ae8187 0x108c54c80551032 0x2c840b483cb0836 0x141428385a114de) (w 0x8544f3856306de 0x30c14a829305a2 0x15bc26380cb180a 0x161c18c85791712)) (q (w 0x14b42778bf10b12 0x306a061c1c1004e 0x172c29680c308ce 0x13341ef8a2c8187) (w 0x224c46d8afb0bf6 0x1df43c0848b091a 0x178447088190c7a 0x110406a8dd48197))) (q (q (w 0x147c2138071093a 0xb4628381690fea 0x309422e84810be1 0x2a945908295085a) (w 0x85c06582d10846 0x5840b4803b040e 0x160c28285071abe 0xc640618ce118b6)) (q (w 0x9c27985790b96 0x13bc5f8856f0382 0x36d46d740c38a5a 0xb462f089d08197) (w 0x30e00088b70185 0x117a211c58919c1 0x169c5e3448185aa 0x161e0938852890b)))) (q (q (q (w 0x157c71d8df7055d 0x162629684ef0c2e 0x38542bc87eb0835 0x13bc70b85990a0e) (w 0x71406983548837 0x8546f982930612 0x4e42ee40d39712 0x1aa411781350e26)) (q (w 0x332c537841b0ba2 0x368406985630a0e 0x10f421c843306d6 0x13bc3d887d506ce) (w 0x11ac0e0852d0b12 0xc045d08dc681a7 0x1b141c68795029e 0xdc0178bc70eee))) (q (q (w 0x30342a98563196e 0x1ec40698bf7129a 0x11ac3fb83190bc2 0x161c27781c1004e) (w 0x23445e340378b12 0x17bc23c8c2481a7 0x26dc23f89f4826b 0x397c38941398bde)) (q (w 0x34441fa83f9023e 0x1b141c687950272 0x1484205877705aa 0x160c1498bc70a46) (w 0x8546cb85530ac2 0x1f542778b891abe 0x70401383190fee 0x109c2b7880e823f))))) (q (q (q (q (w 0x2ffc1c380170a46 0xd9c4ce8713038a 0x141428381690076 0x316c543811f0ac6) (w 0xc6427787b10bc2 0x9c29685890b0e 0x47e01b8b050382 0xa7c13f84350b79)) (q (w 0x2edc282850702d2 0x1ddc31d82070ac6 0x161c18c848912c6 0x34440a7812a8273) (w 0x15842c78293026a 0x4e46af82151b2e 0x1ddc362838d0f2a 0x1ec408f848912c6))) (q (q (w 0x2c143ea87f70632 0x16242c3803718b6 0x9c29684ef1712 0xde06180010382) (w 0x401b84231a09 0x1e2422b80ca8003 0xba416d82e10b72 0xde29a86ad0376)) (q (w 0x1922061c9cd08a1 0x111a065c0d901ae 0x40471a411f81ce 0x4e618d86888257) (w 0x18d2103c4850541 0x1ada117c173125e 0x43a16ac22f0912 0x1c943318aa715ba)))) (q (q (q (w 0x132c38c88891056 0x226424581d68817 0x106e2f0863d17b2 0x108e18c807111ea) (w 0xe9c065c0cb1285 0x337424584030867 0x196c38d84cb099a 0x2cdc50b443585aa)) (q (w 0x10e606b810d1b3e 0x118a22bc4b11595 0x20d223cc3830982 0xc013447f80e2) (w 0x4f40168076890b 0x34445d68087082e 0x2e146f980cf1c6a 0x9840ce8103193e))) (q (q (w 0x2b940ed87950f62 0xb5435e8675071a 0x73c0b987d500e2 0x273c3b68319084a) (w 0x4424846719be 0x972043c531103a 0xc641c6458981de 0x1b040e781570b0e)) (q (w 0x9ac03781df0cf2 0x2872037c84902e6 0x19ac14184e90876 0xdbc4728bc10a4a) (w 0x292c28789fb00ca 0x5cc03881db033a 0x444427858880cb 0x371c66685248b13))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c03f8b8314c6 0x35406b825d007e 0x1941ae83630b12 0x9840ce814f0d52) (w 0x2b940ed89b30f62 0x143c32d86750db6 0x20ec0b9884d103a 0x264495406580e2)) (q (w 0x2041808d1104f2 0x2e22c4c14f00fe 0x2a646438df30456 0x1c4c6d081c50126) (w 0x154c3d8814f0b12 0x11145e38429084e 0xd742d380d5199a 0x1da43c882a70912))) (q (q (w 0x194497889313fe 0x1e540b9829b0faa 0x161c18c853100de 0x20ec40e884902ae) (w 0x7160e78001010e 0xd7468880d517d1 0x104420b82a70912 0x71449789ff0ed2)) (q (w 0x55c2c3831900ca 0x21c41d806f0f2a 0x21240b981cf0a62 0x14c448e40658002) (w 0x2df46d0406f85d2 0x1bc6d680370f62 0xba40dd87d50a62 0x19640e80650fee)))) (q (q (q (w 0x1ec2037c7c51039 0x1bc5158a1912b2 0x9c173828d0faa 0x374a037c81d00ca) (w 0xb9c55c8aa301c6 0x194013806f051a 0x286409b4065903a 0x1965b8806480df)) (q (w 0x207c0b988230845 0x2472043c0650002 0xa6c043881b05da 0x2612043c1cf0a62) (w 0x122c56181c58bfe 0xf945ec88c31132 0x21c24288230bc2 0x8ae000881f00ca))) (q (q (w 0x230c5ec889903ad 0x194242841f00e2 0x1694000881f1046 0x36468941d78456) (w 0x21c0eb422b831a 0x393c4758766810f 0xc6470883390666 0x1ffc61f8cbe83af)) (q (w 0x35c318862d074e 0x178444c81d701b2 0xc6431e848b09c6 0x23845ad88c483af) (w 0x1dac3ba88b511b6 0x122c0eb81fd10fa 0x247440d863d1132 0x7f62f088230632))))) (q (q (q (q (w 0x2c6c26588990931 0x22d42f088e112ae 0xf963ba88db0ed6 0x814211c57b09fd) (w 0x7f401380e71ba2 0x17cc3e485310a1e 0x21c3f88001103e 0xf9443e41fd80ca)) (q (w 0x208c28781d783ae 0x9c0328001103e 0x21c3f881fd05d6 0x36e45ce43e58bc2) (w 0x22522c4c4250256 0x1eac2c48c2d0912 0x206c23384250bc2 0xbac013831907ca))) (q (q (w 0x19404387f103fa 0xbac03540878002 0x14c4653800102ae 0x2eaa0fec0871052) (w 0x7f444e43e580da 0x21e04388291c76 0x220c3b341fd9b76 0x16265f0807111ea)) (q (w 0x19e449788db0d82 0x12022d2c6750cf6 0x12060438065015e 0x80a2e5c46718b1) (w 0x1ebc3998df30cc6 0x13a4301855309f6 0x35d41028b891c3a 0x20f468384b1037a)))) (q (q (q (w 0x9c000806b0fea 0x21c0fe853108b2 0x18c42a8874e8407 0x36439588b511b6) (w 0x2db433a86730cf6 0x138c0b98b6715ca 0x389a2eec071031a 0x167c3a384010876)) (q (w 0x13a42ee82611a46 0x138c0c6856f17e2 0x21ac013850f0992 0x1c4000885d108e) (w 0x116410181fd1006 0x172c62c85311836 0x1622101c065010e 0x198c49786c30e4a))) (q (q (w 0x9722c4c65b0cc2 0x1c44b685cb9b82 0x3642c485a50bff 0x1c42d2cdd501ae) (w 0x1fd441e8d070632 0x7f403280010a1e 0x21c22c80270406 0x316423381e70a62)) (q (w 0x27f41b8890a8c6b 0x1c6c3be8d2e8c93 0x3641be862c8ce7 0xa9c37b8687122e) (w 0x19cc497889317c2 0x230c5ec88990916 0x178418c8d4b112a 0x7121bec02702e6)))))) (q (q (q (q (q (w 0x2f843c88ab70b5a 0x22642a28673125e 0x5cc1be88191186 0xc6444a848b17b2) (w 0x23820e2c0270bc2 0x1a7446283f3127a 0x340c1f9437d97b2 0x30fc4608e27017a)) (q (w 0x122c1be84031a9e 0x22542718857091a 0x17840138319038a 0x75c3fc41c580e2) (w 0x428781d78ffa 0x80c31a85e103fa 0x1940438459004e 0x428781c50a62))) (q (q (w 0x21c298845900ca 0x30b20fec6350406 0xe0c29342039b8e 0x25644f8437d8af2) (w 0x39c5458ab917ce 0x19d42ff4459851a 0x16922ffc1730cb6 0x169618c807102e6)) (q (w 0x389c708848b1c49 0x85c1dd80d5112a 0x31146f98b13175a 0x10940818481193e) (w 0x1f643d9891d08ce 0xc01383190b4a 0x21c29880010a1e 0x18d603285e103ce)))) (q (q (q (w 0x2eb435480e506ad 0x1e9c0818c9f08be 0x10942408e4706fa 0x18d43e0891d08ce) (w 0x18d604385310002 0x20f43fa85a50909 0x194000850f0c6a 0x2df458e45a583ce)) (q (w 0x1ebc07c80ff006e 0xba429887d11b5a 0xba448e80870376 0x16962d280870a62) (w 0x80c5ce80df0df5 0x10942408e4706fa 0x21c298891d08ce 0x7f430b88470002))) (q (q (w 0x139c53e44818b4a 0x36b438c8bcd0f42 0x306c17481bb0336 0x21c29884810892) (w 0x139e03281fd0c2e 0x139c60d800108b1 0x21c29884810892 0xccc21d89ca8b4b)) (q (w 0x2adc3a382830622 0x177413382631a46 0x13242b78bf109d2 0x143c2ed85a5004e) (w 0x21740c684e310d6 0x139c40180710002 0x7f430b84810a62 0xa0c55b44c980ca))))) (q (q (q (q (w 0x1c40c680c914d2 0x1da22d2c26304ce 0x17fc316835d1b02 0x169406a80d90886) (w 0x16dc27485dd04c6 0x98e0b98b6709c6 0x18b412e897907e5 0x2fc42b780c901b2)) (q (w 0x9c0b98b6704c6 0x138c26482e70ba2 0x21ac273880300e2 0x14c4000850f10ba) (w 0x12040fe8617010e 0x17840eb40c980ca 0xdc35d8cd283af 0x32424080870336))) (q (q (w 0x428781c503ae 0x194240829b0192 0x2a2c0c08422806f 0x194000845919aa) (w 0xa3460d81fd0c2e 0x9c298808705ce 0x62408449006e 0xde65f893d1101)) (q (w 0x36fa032c3190ead 0x32668e8087836e 0x15b20cdc4ab1ab9 0x160c28341c5846e) (w 0x1094233843e83af 0x98e1018b9c83fb 0x155a143c331050d 0x22d461d43318312)))) (q (q (q (w 0x258c4b5876b033a 0xcdc00044598bc2 0x74614081d08903 0xc640e8878311f1) (w 0x139e329862c8993 0x15b61c184c108b5 0x13222d2c4271c1d 0x267c5e344c9866e)) (q (w 0x17fe07a87ae8bbb 0x8b231ac0111161 0xfc4290422d9212 0x110422385b7084e) (w 0x160c61e800287e3 0x316460d85230892 0xd6c1ab80af0a62 0x2be5f587130de6))) (q (q (w 0x148e3fb888b1075 0xdac291826f17b5 0x1074212844706ba 0xdbc0578aeb01d2) (w 0x2be7158beb0002 0xc07a8c330899 0x9be2988bb281d3 0x41608aeb0b6e)) (q (w 0x9ba226c0af17d6 0xb04057844d06b6 0x2be7158beb0002 0x20ec0ab86390b0d) (w 0x22e2137c52d0002 0x3a43fa860101ea 0xb0420e842504de 0x3a6000852d17d6))))))) (q (q (q (q (q (q (w 0x2c07480e71739 0x7f2137c52d015e 0x109422d812b12e6 0xf5454c8c86889b) (w 0x111c1f885b706da 0x2c073814f173a 0xcdc3d88b570f2a 0x43fb883b01ea)) (q (w 0x19ce13780af17d6 0x3d4484865912b9 0x1ade31c88028d5b 0x2cdc60a85951561) (w 0x1ff4401878b050e 0x2d4356828781ea 0xaf40cb8227042e 0xeec0e180531432))) (q (q (w 0xdb41ea85251532 0x111c1f885bb0b6e 0x2f6c0ab80e7173a 0x545f580010ce6) (w 0x113413780af0016 0x75a029c0af0016 0x176c2ea84410566 0x2e5c3cb41c389de)) (q (w 0xacc4a643f18af2 0x109c1f842b3888e 0x9bc0298ab50386 0x2e5c1594053815e) (w 0x1c414341c3950e 0x89c10b80b50226 0x2d607a82bd032e 0x5405a8dbf1431)))) (q (q (q (w 0x16dc02d805100aa 0x5c1ea83cb0776 0x55c00585bb086e 0x2f6c60c870b0cc6) (w 0x109c0e1835d0a46 0xdbc0578389070e 0x45f5841d00a6 0x2c14573811f01d2)) (q (w 0x2f6c41d4053804e 0x854155813480ab 0x160c61e8bf30a3e 0x144c27785310af6) (w 0xc569880280b7 0x2fac0008337045a 0xf5c5c640038a62 0x148449483ed040a))) (q (q (w 0xec22140af8af2 0x16e42db82bd173a 0x344452a830f015e 0x129424480030b0e) (w 0x14c400082c117d6 0x10a45db8c248007 0x24a4389820d0522 0x2ee468885791a62)) (q (w 0x14c400082c10fee 0x15e402d40af89de 0x176c00180af1806 0x12945f5853118b2) (w 0x12c4073849d095e 0x3062001c02700a6 0x1ad449082cf1bfe 0xcdc50f87830efe))))) (q (q (q (q (w 0x1e0a029c00101ea 0xcdc50f805304a6 0x14e2f0800101ea 0xb2c14485ab1c0d) (w 0x1b1435a872b1126 0x287c42487830efa 0x178407a884d00a6 0x290a029c001066e)) (q (w 0x1c419b80530ade 0x4233883b0fee 0x14e001846b0a62 0x62405082ff1921) (w 0x13bc28983311902 0x28650c802680b7 0x2be001846b0faa 0x21c05780e71489))) (q (q (w 0x2d6013853105d6 0xea41f681c50b35 0x574138857b02b6 0x16e407382b9015e) (w 0x14c175805b016a 0x119c3ea80270be6 0x14e001846b0a62 0x55c2af8cff055d)) (q (w 0x161c659861705d6 0x119c41d802700a6 0x1f1a029c00308d6 0x257435b40af8ba2) (w 0x407a80b58cb2 0x1f1c5f785d31212 0x3a601380030002 0x3a42e689090001)))) (q (q (q (w 0x174461880b50006 0x407a802701d2 0x2bc61840b58006 0x81402d8422815f) (w 0x14d41758dd11836 0x14c22480af01ce 0x16e05a80270006 0x109c14783090079)) (q (w 0x15ec1f88a19042a 0x13bc2898c0319da 0xb0423387d117b6 0x14c00180270002) (w 0x108a01ec05b0a62 0xbac47182050416 0x16e029803d004e 0x16c05ac0e71ba1))) (q (q (w 0x16e01e802705d6 0x13bc0c481d71805 0x14d4013894100a6 0xf601e805b01d3) (w 0x13fa02dc0e7004d 0x16c2dc81671462 0x238c29a805317e2 0x3a6074802705d6)) (q (w 0xbac074857b0169 0x226c6c240b5804e 0x47e00b863481d3 0x28f408a4135885e) (w 0x3a43c380d5029e 0x309421381351b0a 0x4160834509de 0xbf4013828f016a)))))) (q (q (q (q (q (w 0x3a601e8305060e 0x3a402ac46700a9 0xd0c50f87830cc6 0xc013856f0af2) (w 0x2d400082c1098e 0x3a62f08053007a 0x9c0748c0300a9 0x14c05a84c70006)) (q (w 0xc233884680a7 0xc01380af00a6 0x19644ae880280a7 0x3d42c98cd7015e) (w 0xf419780b500a6 0xe00180270002 0xc5c57781d3035d 0xd3c188890d022a))) (q (q (w 0xf6140833712e2 0x14e0018c290001 0x3640bc830f1ba9 0x21c67c8d1d00d2) (w 0xbb40e78d75047a 0x143c2988cb30c2e 0x4001829b0582 0x3b407889710962)) (q (w 0x20f43e8828100a6 0xc14d806b0002 0x35d406482ec80a7 0xb042988cb30c2e) (w 0x12c4001829b0002 0x1f4419b834f061e 0x4001829b00d6 0x14e029888d0d76)))) (q (q (q (w 0x14c23588b71075 0x119c001829b00d6 0x21fc51087de80a7 0x15d4647405580d2) (w 0x15606c805480d7 0x33e2043c35f142d 0x146c07680d902e6 0xa0419b8c531396)) (q (w 0x14e0298e3a815f 0x1bec2c180c70a3d 0x265c6018ba31a42 0x316402987ed09de) (w 0xa6c00082c105da 0x119c29885db0006 0x31142b68106816b 0xb04006800b0406))) (q (q (w 0x31e21284670002 0x37c37d812b0f79 0x10942338053173a 0x177205ac0b5018e) (w 0x1a9431d872f0eee 0x2952064c319053e 0x272c06a8acb0912 0x414083190902)) (q (w 0x309a05ac003016a 0x2e7406a88f70ef2 0x42338425018e 0x161c2f080030632) (w 0x34841aa40e980a6 0x24740fe899d05da 0x11642448467018e 0xa6c16087d50632))))) (q (q (q (q (w 0x14c2c380010502 0x3a429684ef0006 0x31c23487d2818f 0x25a205ac0b501d2) (w 0x32fa063c5e1066e 0x178419b8a1f127a 0x20ec601856f01d3 0x14c05a884716e2)) (q (w 0x2ba083c0010006 0xcdc629824901e2 0xa0418c80e913a6 0x211c00080030a1e) (w 0x2d4083883d00a6 0x2be1308d2c80a7 0x407a85850005 0x36a42fd400180a6))) (q (q (w 0xbac0134003863a 0x1ecc25d883c80a7 0x10b407d845c816b 0x41e19b8d0a81d3) (w 0xb6a09ac8ad1381 0x365c517807f067a 0x2ae451880ff17f2 0xa3400087c11426)) (q (w 0x320c5cd415b829e 0x1e2c51e8df482bb 0x1e2c51e8af682cf 0x7162f486828387) (w 0x1bca0e9c3030be1 0x2e5c21f41d7985a 0x89e25781fc8407 0x9a116c6b51355)))) (q (q (q (w 0x2284013425396f2 0xa1e25f87a684df 0x22f40788a11004d 0x2b5c4af83851862) (w 0x1fc41788601121a 0x1da144c5bf0ffa 0x326a155c0b91736 0x20c49580b100a2)) (q (w 0x326c15540b18412 0x276437942b38412 0x1a5441242cb91de 0x9c24583a7118a) (w 0x25c4d68a191006 0x133420084030556 0x53c05287c10ffa 0x904130830f0f4e))) (q (q (w 0x6460c887fe814b 0xc3c3aa80a50fc9 0x143c3d3814f0596 0x1d6445a87650c76) (w 0x283c244816711b6 0x17243b186e106de 0x2961c480011002 0x24c02886ef0171)) (q (w 0xfb41fc82aa85d7 0x2ebc13082eb14c6 0x2b9c20e844a8557 0x1e9c0a782ab004e) (w 0x2943fa846d1846 0x1d6444484c70912 0x1d8c370816711b6 0xdbc00088010b92)))))))) (q (q (q (q (q (w 0xda43808322814b 0x29426542ab815a 0x20042e4876311b6 0xaac5aa40a58002) (w 0xaae0a78dc700fe 0x35e419783f512f5 0x984641808506a2 0x53c4d180b90166)) (q (w 0x29410487c100be 0x1b840b387650d8a 0x1fd440187a706de 0x236c26684011846) (w 0x2d52059c5c90ec6 0x4541ae82fd81aa 0x132c24480b3073a 0x198c1b78c230fea))) (q (q (w 0x1d8c46d86e10eca 0x2d4c1b240b38b92 0xe9c34b86310d92 0xa405e84cb0916) (w 0x45408984db0806 0x1d94331839d073e 0x236c37087591296 0x1d5217fc5c90ec6)) (q (w 0x53c05c82610df2 0x337424584010806 0xbfc02f84cb099a 0x236c0b387a70166) (w 0x1d643b188b50dc2 0x1fec1b787fd0b92 0xd4a052c0a50412 0x2ce3b3826d0626)))) (q (q (q (w 0x1e9c0a782eb0565 0x2cc23e835304c2 0x1a4c204878b0002 0x1ff424684030d3a) (w 0xdd42a740b38916 0xace48f802682cf 0x1fe2175c31900b5 0x202c0fe887d06ce)) (q (w 0x1e0c4b1860f0912 0x178400087fb0eee 0x35418c8e110666 0xbfe2338425189e) (w 0x18ec150827f1951 0x2fec708832f05fe 0x44b087f10206 0x200c3d383190752))) (q (q (w 0x119c2128c4f01aa 0x10940738c4e85ff 0xbfe17f8467004e 0xc0e00083490ff5) (w 0x1fc4173815b0f4d 0x9c5e6878b0606 0x1fc2181c7f500b6 0xc1607580f509ae)) (q (w 0x198c444882b06c1 0x1ff418187250e32 0xeec02d8305182a 0x1fd400087fb004e) (w 0x1142181c80305fe 0xac615430786ea 0x36443f8dd50cbe 0xe9c50b854b1b3e))))) (q (q (q (q (w 0xc2618c83bb0ffa 0xc2443984031a31 0x1fec4f08375060e 0x1fec1ba851d0002) (w 0x10e408943078002 0x3bc1844323821e 0x198c38c8b770646 0x1474183870b1112)) (q (w 0x1fec1dd87fd06ea 0x21cc10043078002 0xa9c24585ad0046 0x24bc4498a710542) (w 0xc6435d86bd1112 0xa0c12087428403 0x122c65f83530b5a 0x222436182a11b9e))) (q (q (w 0x1964330892f14e2 0xc0a184c3190cb6 0xbfc3fa8803060e 0xc0e46d8ad485ff) (w 0x33c62282871af1 0x41c0134287884a 0x4040818bfd0fe2 0x200c14380eb0f4e)) (q (w 0x2904013428785fe 0x534092814a860f 0xc242468a70824b 0x1ff402d83238cb6) (w 0xbac3fa80010ff6 0x34c6e7433181aa 0x8c40c40d3843e 0x245c405862d06f6)))) (q (q (w 0x8041a980d30ffe 0xccc19c848b091a 0x178402d80370c7a 0x43c08a80f301de) (w 0x1ff43fa82eb0662 0x8e06a80010ff6 0x200c0118467050d 0x34e2608d788047)) (q (w 0x2e840e1428788ee 0x3ec3798031006a 0x33c6328d3d01d6 0xbfc00087a7050e) (w 0x8c56586ab06ba 0x6b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,114859316620756203868667949),(2,6247244619348885847475056300572676),(3,71939794175233697900789892),(4,220453289377796),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(17,9298280501825806016552),(18,12102523333613684621382),(19,1474612),(26,9298280527665604337704),(27,8389115957),(28,7342691439533838475398),(30,63477127937410354541170385757027860486),(33,4464589481486764572694),(37,103374078441400680801665031),(41,136901614182452),(42,55528894382085),(43,153934379515921),(45,1220660),(48,153937466695687),(50,107605761703056884954996777),(53,436893149622157359),(55,66497598583874693809471628),(60,11275468937),(61,9335174023513095176360),(64,8707854109071897665669),(67,14610298743469843791941),(68,16979533911),(70,5838921769),(74,71938096854073946101915783),(80,103915527094324),(81,53331683213320),(82,896308692944429096),(86,1031445275376517253),(87,10921269684298993442824),(88,8486398587000874860689),(89,479170746795325495415745663191765584560168),(90,1026944425064693846),(97,436899747228860438),(98,5838921776),(99,68726724984887),(100,4612172462716038299684),(101,1842126185061326889),(102,1040457422635385037),(103,136904097587350),(104,53198639737299335484866695),(105,67405658192317795200655400),(109,1121518367771648162),(112,1135006621899997308),(116,999917878961758355),(131,68723168157718),(132,529902114440353506719121440902),(133,180326417072145),(143,981900731069595794),(145,4624934149143260406514033687306398),(146,8191210140077483270286),(147,138555177050236),(148,67103057689934427164237969),(149,8523368657784919023751),(154,4058747622506749141030),(156,15089999660526044921902),(157,4612185974616915279933),(158,67405289081771194986889352),(162,175926021693485),(164,391847256468676630),(171,139103523110999),(172,139103657795686),(173,5050775608558757680920154554376232),(174,62871005538427247334113413),(175,140754468692184),(179,15238334719805224304680),(182,562974695184465925),(183,13909308957866978517030),(189,175925551767569),(190,762659319474213650280250245124),(191,732948758531360015135107252228),(198,53332153065480),(200,122115527869590046893400124),(202,810742502202318980),(203,1026915284316102788),(204,1026919682362613892),(205,9445872500154570506385),(209,130872234174857119925706793),(213,56628540227591),(214,10846928735012546469894),(215,262474118076930293647676858374),(216,1711436586065436741),(222,9445872503453373620391),(224,127008962437301),(226,1783493079517741100),(227,819750800968704134),(228,1035927981531660455),(229,1035923583082487942),(230,123709152592020),(232,15975159623998408925225),(233,138555311210685),(234,1139547059999326328),(235,66498890018092737658667048),(236,139103724937380),(240,15975119085003753037832),(242,9224227824150620070047),(243,7181353014),(244,1044962115263848503),(245,7382687799),(247,1842030525804879918),(248,68726859554903),(254,136903963369668),(256,53337808887115173613058014622609735689),(257,8449599697538260811982),(259,114859316620748507757060116),(260,15436669071),(263,1333122118241820708),(265,66527366266927),(266,102266259734690),(275,136903627743428),(276,105016045478050),(277,17614238560737193540095435628664127494),(278,1950092727203307558),(279,126038634235050572542025769),(284,1067474069577007252),(290,1612345296145604655),(291,128461577598983638876569647),(295,14647975868945192624151),(297,115461875015732),(300,8818507533770757832839),(301,127008962273404),(302,6003845798770920023015486570676228),(305,1026939476390822036),(311,846777896961876020),(318,563006581961564201),(324,792375327224979701746386280488),(325,21475860539),(331,1139534964633067667),(332,837769598330101906),(334,15237474529527617470473),(340,436899745416683537),(341,7933027780639453225093),(342,2941225),(343,9445872513349582553256),(345,15101255732),(346,178676478173188),(347,31133455853812146300698664),(353,8301823051074750234764),(354,8412548563055132721192),(356,1396172513025081391),(357,544750442997915880654520762408),(358,56630687752233),(360,68726724927536),(361,53329065705489),(362,126038486251270416774897705),(363,125908847100037),(364,180325276221481),(375,15238051029314865651767),(378,10939768893),(380,8121040951),(381,262462330902642123870004674578),(382,120960709066773),(383,9298280522168046198824),(384,76170444013856571874508940),(385,235851754471441),(386,75262310749051456080642071),(387,1121500773102043188),(388,5699666615676275420161757401227284),(389,32038674262801896899411984),(390,89462429297534701574176774),(399,37480611392548597437677612),(401,5699666615676275420161756327485460),(410,1819512527802261548),(413,4464589504026753015849),(419,454892702174330902),(420,6912925751),(421,196819762864198),(422,14020966716627682312237),(426,887298196832829572),(427,896305396087570564),(428,950348591616016516),(429,124804368744580),(438,125358017388676),(443,15385134050509878108179),(446,1044962121573064870),(453,126458200178887),(454,175925887311889),(455,126457663250566),(456,14021110831815758454861),(459,59488632148538429675023304766473256964),(465,191323345518685),(467,1837526928123871308),(469,923326993851793540),(471,140754468577341),(472,932334193106534532),(474,544995484805759053),(475,986377388634980484),(476,119860593524899),(479,4575269962973801226318),(482,936843840987472014),(484,126941195970631135958433804),(486,108210298300759652438523911),(487,1044961022799651021),(498,53331682820113),(499,1022653937483565694363330273350),(500,1387141674538803220),(501,15680227902597896912910),(505,1819630178432098345),(507,176474837819428),(510,7637807818416556556438),(515,1585335794821341201),(517,3579082729297616748550),(519,137453853434015),(525,2535563674273743309077527222624264),(536,986391683225870484),(537,693278461854838530937993994281),(538,4381309991438843055628890155687977),(540,262472608100432061256400281609),(541,216057591799814),(551,139103120875679),(553,945823972857062648006071263276),(554,13209409044479287631951),(555,139104932782228),(557,136904097587398),(569,1823986987552620550),(570,15827855904980976943130),(572,8523364151436311257238),(573,8191322758108935544991),(575,7969961829217642086441),(577,37222724788103240020365959704943403144),(578,1026874047126208553),(584,9335083925129450070164),(586,66525151658025),(588,2535576055185477949893440275316782),(589,139103053660256),(591,139104060399804),(596,1720550987703746607),(598,9445872514449094074537),(601,9335115471767049961634),(612,68723168157737),(616,1139548160517742812),(617,123709488234655),(618,99135606872476204293734404),(620,32947139744644019507281964),(621,1585447395251560456),(625,712711),(627,122414659893141316846108678),(630,216060880781411),(632,15436906723),(634,855785096552194183),(638,1720576275129262158),(640,1049447026616762533),(649,127008962420909),(650,1612464595372122159),(652,1153045214363574432),(653,279256165802983460),(654,563003285842878534),(655,8707908163813708087502),(660,1040455772629491847),(671,1139534415548506271),(672,6936858939177927293849645162217476),(677,224855966539780),(678,1711498158918287413),(679,124832438024644398577795112),(680,13135667103081949831245),(683,70126147123818736689520804),(685,1639370194458083372),(686,1639378441399271468),(699,1648378493358686254),(703,9335183030162929942732),(704,131407076245678),(707,138555176222816),(708,84931650991381017283338276),(709,626467483461876804168921022609),(710,122105418761066291059302436),(712,162730472669201),(721,123160269267102),(722,14698610836),(727,1878068121400131634),(729,139103723774005),(741,49187115171286999790750614256080715780),(743,188023401308247),(748,1153058408301519029),(760,138555311210682),(763,4612231013362706186300),(767,117658347823127),(768,100066832932904),(774,15385084510913977376818),(784,213856219611140),(785,138555311210671),(786,25301065790),(787,8301953676907440758934),(788,218254266122244),(789,1751958533056086060),(790,222652312633348),(791,14811038588914363713847305),(792,224851335888900),(793,1013431426019033128),(795,27918082140),(796,8389320759),(797,3547445),(798,68725987049532),(801,3318031),(803,3481873),(804,37729270902408087987581926055506490272868634837036),(805,3252501),(807,860288146155643045),(808,3252503),(809,1333088032240345093),(810,4543789646985221830505886876049544),(811,1256562576193077324),(814,68725987049525),(816,3514649),(817,3547417),(820,3252517),(822,3726548580652896616489),(823,107602810147447198309589033),(824,3350823),(827,801728154913898643),(828,3481897),(830,3547433),(831,1769972931565568044),(832,14646976032994075500562),(833,1783483730447679532),(834,14499402080404399087634),(835,1819512527466643500),(836,1842030525603495980),(837,940944446718709452741915803701),(838,123709958054086),(840,121332028120386467543837097988),(844,1769972933713313868),(845,1806001730732277836),(846,1824016129241759820),(848,137454121574547),(849,1333121018595975206),(852,12282224787),(853,136903627669652),(855,549473243091058726),(856,463926290647785513),(858,3547447),(860,972895731106242695),(866,3547457),(867,8301827554674377588872),(869,180326685523973),(870,3285317),(871,3318085),(874,3252551),(878,231452566929416),(879,3481929),(880,3514697),(882,9445872497405791338684),(883,1801489334743490578),(884,9335043405928150999180),(885,13208332683068834127879),(886,3318109),(888,80273342496875),(889,756685010740740136),(890,1026900988382969956),(893,1134987379439861884),(894,963850593599782998),(895,819735405523927094),(896,986376289995882636),(898,23019364414),(899,1724939137335443543),(900,3514711),(902,1035908187637710950),(903,3911142140323983638604),(905,1008886589873487968),(907,68726725001276),(912,118761685811348),(913,2150190451166549790739900311707652),(915,114861087508186733451255816),(917,3416421),(918,3449189),(919,3481957),(922,5838921781),(923,66527634972710),(924,15385039454025036480553),(928,633896634412146261481529671855),(933,123160269340877),(934,210015110176847),(936,153941761490952),(937,1860053722890649650),(938,8120664112),(942,3121529),(943,139103322169492),(947,106390084289540685469958188),(948,15385039458423552778281),(951,1117012568181407864),(957,3948067158065498464297),(964,8560329705973257527465),(966,121504424468588),(968,11363649245956354228265),(974,123709488029855),(977,1720576276471529550),(980,14020912673427523215380),(982,86871217586308),(988,69521536649081426923864198),(991,13134545706772720951337),(993,139103590686901),(994,1008906931979452512),(995,17181941941),(997,544968543817842708),(998,544968543952085012),(1003,188023401275399),(1005,31133566367625808347209764),(1008,1333122117302255623),(1009,12349366324),(1010,8120680508),(1011,1153058409173934249),(1015,106390047396052540400025678),(1017,7220787912409933663545093641322532),(1023,222108462866476),(1026,1139537163924217958),(1027,1139533865389334624),(1028,1139536064412590180),(1033,15238055566999353483319),(1035,32039854985043496782700550),(1036,37782990538505032326094884),(1045,22951944211),(1046,1612356293946564646),(1047,139102650925077),(1048,37782842978067640652111918),(1049,1026932878448140429),(1051,1116972980930379896),(1052,27716411414),(1057,100066162040855),(1068,1139534412930908308),(1072,15237452008780970213426),(1076,210015110160455),(1078,14094852772111974023247),(1080,188023401275474),(1082,139105000063164),(1083,123706333732904),(1084,2892057),(1085,53332488298516),(1086,1711436586065633325),(1087,153935184723973),(1088,25636610110),(1089,21475221545),(1090,47833453608980),(1091,47833453608968),(1092,3383639),(1094,3383607),(1095,1603350193599430733),(1096,279253417023684628),(1097,3416445),(1098,563017030140919868),(1099,89618587263038),(1100,563017030409396301),(1103,1071984270166614182),(1105,5838635027),(1106,1720545486119034902),(1107,188570405363734),(1111,138003475005588),(1113,1396149973036736534),(1114,3383679),(1117,1612349146651205702),(1118,1396182408629723183),(1119,9445872500154771431545),(1120,154487893975119),(1121,563017030408970281),(1122,33551602663466231273193518),(1123,436896997980028950),(1124,67077592064092),(1125,25703489616),(1126,27716960318),(1127,21542944830),(1129,57430765657770606170251351),(1130,1139538264443338948),(1131,436899747228958790),(1132,7139717697535322627802981325979692),(1133,3514721),(1135,140754468692149),(1136,25636610158),(1139,1720563081526566934),(1142,1153060606586691772),(1144,210015110414398),(1145,69521204589670399349014662),(1146,562974695184695304),(1147,25636585527),(1148,25636610103),(1149,227056064061502),(1150,32039854985043496916934660),(1151,8120680496),(1153,130307430326404),(1155,4501501006575768625199),(1157,562200971036788626617051219028644070801452),(1158,21475287088),(1159,1860043276791988246),(1160,1387138925356941332),(1161,224853684822022),(1163,32039854985043497118449708),(1164,7932928714643804070023),(1165,103366442524819),(1166,136904768676024),(1168,3449175),(1169,13135468944695324999685),(1170,139103590686889),(1174,68727597539398),(1175,3416373),(1176,1153060607593390268),(1177,140754468577468),(1178,262474420308376188456381071364),(1179,13909844948905871671304),(1180,1153060607593242805),(1181,1153049063392125093),(1183,7382482992),(1184,1153058409375244457),(1186,1032519373351505834276999733268),(1187,3449209),(1188,218256749289476),(1189,3383655),(1191,25636331582),(1192,1139528366153908310),(1193,25636094003),(1194,1013432526134640680),(1195,25636610095),(1197,563017031751532604),(1198,18790817814),(1199,8120664119),(1200,32989040254996),(1201,208915598639164),(1202,208915598770236),(1203,208923115102268),(1204,563017030878871612),(1206,10920927384338228887560),(1207,162730942472230),(1208,170427993702438),(1210,27649359932),(1211,1337602078234935316),(1214,180333127974920),(1217,3137879),(1219,15237506057473788264470),(1220,3449161),(1221,34088082022438),(1222,436899746759098376),(1223,53331683229704),(1224,1121523865061089461),(1225,188022327394323),(1226,3449129),(1228,7674633752569565028488),(1229,1855551774141546556),(1230,14765719699),(1232,828762948898160788),(1233,139102919516319),(1237,1396149973036736550),(1238,139100905914530),(1239,828762948898177174),(1240,67076719607870),(1241,1333121018059104264),(1242,6789226077373397647508),(1245,8707908163813372534948),(1247,208915598770268),(1248,170427993727014),(1249,1044961019980849285),(1250,153933171556359),(1251,23689936956),(1252,53332488470588),(1253,279256165802983444),(1255,140754200363223),(1258,16778936483),(1259,24093081710),(1261,9445746394417134690464),(1262,8191210140077751713937),(1263,2695465),(1264,188023401275411),(1265,180325276237865),(1268,7342659925882862485639),(1270,139102583545977),(1271,27917623316),(1272,117658348609669),(1273,544992185599803414),(1274,67102135271651103913197713),(1275,153934379532305),(1276,1017933926738911410),(1278,1720442134710566956),(1279,15385147558008749203492),(1280,18791718932),(1283,1139540462862303411),(1284,846777897297813668),(1285,8523409190731657134287),(1286,4501501006573151379494),(1289,1121496924677243028),(1290,234199826416320516),(1291,1783483732595425356),(1292,103915996954786),(1293,118761349423125),(1295,210014909087799),(1297,8389599287),(1298,66525822763076),(1299,6493970066010637697160),(1300,31133566403654604560826376),(1301,1121499673590669445),(1302,32947139744651717431099436),(1304,828761849185280148),(1305,2695449),(1306,19931783206),(1307,227056064061478),(1308,1121499673590669476),(1309,125358352932996),(1310,11275468809),(1311,436899746758688776),(1315,279253416017051656),(1316,1013430327178879111),(1318,16980312211),(1320,1012719587125808659353477120004),(1321,9150553435095270719608),(1322,68725651243063),(1323,153935319212039),(1324,193520556613641),(1325,75264081708555524902273188),(1326,3449113),(1327,2629913),(1328,139104932864169),(1330,9445872506202152796308),(1331,123709958054038),(1333,140754468831420),(1334,9445795929614452318384),(1336,15385147558008749203476),(1337,1044961022799282309),(1339,69219342092158518741434516),(1340,4095641104608263618604),(1341,828762947890700311),(1343,153935184994309),(1344,23958028296),(1345,9445746396066468855967),(1348,71937838568131166416920721),(1349,828761849185288354),(1350,68727597662268),(1351,1035947775090065607),(1352,544969643463712806),(1353,8389599294),(1354,53331011706888),(1355,1153060609606852796),(1358,1031414484353220741),(1359,127008962560166),(1360,3121273),(1364,1031425481885761669),(1365,1076461478293684399),(1366,828762948898250902),(1367,1612349146651205670),(1369,8117414159882596286597),(1371,4095636594410358423596),(1372,828762948898046100),(1373,11363757328498919055401),(1374,123315045764145496264917068),(1376,67706413686994432560988223),(1378,139104932864184),(1379,13209129821303330324487),(1380,210014103363639),(1381,136903963369620),(1382,118209647992979),(1383,3173083187703512612868),(1384,43985028694024),(1386,193520556802065),(1387,170428463505427),(1388,99143944944950097314693188),(1389,69823657410009289765150852),(1390,234198726703366148),(1391,8187789372),(1392,4575269962973801201740),(1393,20871856190),(1394,162730942472228),(1395,120960776290485),(1396,139102718148789),(1398,9150589481488032718968),(1399,1720545485649223727),(1400,8120885303),(1401,1612349146651205719),(1402,16712007905),(1404,194067963502614),(1405,208924121587772),(1406,120960776290325),(1407,8412706204990915911840),(1408,8120336392),(1409,1139538264174731440),(1412,9150553421901131186296),(1413,210014908588079),(1414,25635987503),(1415,8560325190828690899118),(1416,9150431836806961201300),(1418,66527366406199),(1419,118210654806109),(1421,1860180166660776015),(1423,195720251220004),(1424,108312969494662),(1425,9298127387684947132540),(1426,1373656166504710220),(1427,1396146124343336982),(1428,688378080897308045903734677522),(1430,9194905620),(1431,136903694672041),(1432,28790497372),(1433,8120967260),(1434,1612345298024325127),(1435,53332153065494),(1436,93695846661227923003334678),(1437,544994935452770340),(1438,136903626825749),(1439,950360688592978068),(1440,8120352776),(1441,1603340847884836932),(1442,3129451),(1443,10331005444226247024648),(1444,25636069431),(1445,563016477431971876),(1446,3129403),(1447,208915598762037),(1448,8120352788),(1449,1612345298225651719),(1450,120960709066900),(1451,34087612104721),(1452,13909835904864723009606),(1453,1720568579890094159),(1454,120960708673605),(1455,1333121018260430853),(1456,21475229743),(1457,8120565807),(1458,115456326888307565126860844),(1459,47832312872979),(1461,544961945942671368),(1462,216195324518236168),(1463,3088713),(1465,11806880077555700301872),(1466,990910122031710216),(1467,23623114831),(1469,120960709066933),(1471,7932955736241568268447),(1472,188022595969046),(1474,1040449725315408017),(1475,1819512527466668073),(1477,121510397182038),(1479,981902380337037398),(1480,8412706192895818137760),(1481,34088887173140),(1482,175930249420817),(1483,125908712800453),(1484,76472675441733133778714769),(1485,7674638256168252850309),(1486,1026939476390346884),(1487,56628540227631),(1489,127008962699471),(1490,13134568224772871036973),(1491,1261055728110870548),(1492,51509735027116656698627264127892078596),(1493,53331682820104),(1496,262474420123940274566078980100),(1498,1387164214124453908),(1499,138555311235258),(1501,8117490733720645304465),(1502,7674633752569565028492),(1503,1612345298024800335),(1504,262474118076966323544475885574),(1505,136904567431383),(1506,1022421581300023446),(1507,1711436586065690677),(1508,138555311210687),(1509,66526963794000),(1510,23623114769),(1511,25637150811),(1512,1139547610023649464),(1513,1153060609606852828),(1514,216195324518252552),(1516,8388993065),(1518,563003285909954620),(1519,139104932790456),(1520,1387177408666705956),(1521,69521204589670402033369222),(1522,4612122918174616682518),(1523,68915560935102388437680260),(1524,120960977502356),(1529,129757876101284),(1530,139104932896952),(1532,6752265023136403062824),(1533,118761685827734),(1536,626466879183601101566517706911),(1542,75264081897717705106325636),(1543,16778977443),(1544,972895730301067399),(1545,1603340847884836900),(1546,563003285842878486),(1547,68727597809726),(1549,127558852722851),(1550,136904298873028),(1551,4021867642411983519822),(1552,14093857468346309992470),(1553,756672915240050728),(1555,1387141674270367764),(1556,170427993726998),(1558,120960776290437),(1559,12102523333613012975620),(1560,16980050101),(1562,544994935452770372),(1563,8523251547150365147271),(1564,68009715161149554038136982),(1566,129757943210147),(1567,176478126530639),(1568,210014909030479),(1569,1607818055877165076),(1570,972895731106570390),(1571,66526963793937),(1572,36875853429412795251048468),(1573,68727597793340),(1574,13209345994085242626116),(1575,118761350340756),(1576,237502900961340),(1577,279256165937201174),(1578,1121520017173307554),(1579,139103590449315),(1582,1031448024223162516),(1583,310776963134562310),(1584,1261128856440029206),(1585,8191327264457945768071),(1586,136904097587335),(1587,1135030815988236412),(1588,8560050449808729710601),(1589,8523395679382683246727),(1590,136904768757976),(1591,136904768757975),(1592,1139538264443338916),(1593,139104060448956),(1594,139102650925237),(1595,123709420740694),(1596,139104127328388),(1597,18790662161),(1602,1396146124611772457),(1604,170430141227061),(1607,60479649742910),(1609,923334691372802184),(1610,1153045214564819104),(1611,139102718148804),(1612,1004420928095150239),(1614,824256599484973119),(1615,986407080079646870),(1617,9298289553560718467258),(1618,1333091880732368901),(1621,1333121018059104261),(1622,9150242659781671460884),(1623,14094789720068594458692),(1628,14429741119),(1631,175930249560117),(1632,139103322169540),(1633,1711436586065559597),(1634,25636487259),(1635,140754200363233),(1636,887308094182588581),(1638,124809335308436),(1639,886453927976544622506294968326),(1642,136901480063140),(1645,6715272442052011155543),(1646,23623114829),(1647,139104932921560),(1649,188022327394359),(1650,138003474841748),(1652,16711950520),(1653,139104932520105),(1655,1002834798520928818214163882005),(1656,139104932921569),(1657,15054128489496455102542),(1658,120960373596293),(1661,67103315912816914985115793),(1667,8412679160296561352741),(1668,1134986279256858705),(1670,136903627415685),(1671,262460819745340580137078677510),(1672,1008926177124515936),(1673,32039854985043494433767428),(1674,1013430876867543236),(1675,1477237308465381417),(1677,1153060608667254963),(1678,1153060608063275196),(1679,4612231004563861577748),(1682,990907379897245829),(1686,10920927384338698674184),(1688,1071984270166999175),(1690,10920963408737201324040),(1691,139102919524548),(1692,1153051262549614759),(1693,59847953106111429574983815),(1697,1139536064882180192),(1698,1216014784571498502),(1700,391846156487016468),(1702,1139548710005153988),(1704,129757876101316),(1706,15238055567003514880087),(1707,619038332069011620116506788020),(1708,193522435891277),(1709,68727597293607),(1712,193520556802127),(1713,8560329648241446993975),(1714,1135026966690889852),(1715,1035947774888738918),(1717,562979092895531016),(1718,1697904892972613687),(1719,139103322169477),(1722,1153060607593136290),(1724,981897982156013608),(1726,7231862348606625349765),(1727,1387176309222187044),(1728,1819512527668027438),(1731,1603338098971279396),(1733,68727597416507),(1738,1031427681043259561),(1739,860288145685758111),(1741,1387164214124494893),(1742,1040432131384615062),(1743,26642366473),(1744,8264965591174996852832),(1747,1477231810236153864),(1749,9335065933273747808416),(1752,9445872502353862181033),(1753,9150409306713055330424),(1755,31133566489221897969254408),(1758,136349106503689),(1759,1044962122311000230),(1760,18790801415),(1761,9150598493085333971064),(1762,9335065932173363380383),(1764,1139536614974103716),(1765,14094443003379419758654),(1766,37480722140559335242121220),(1767,1441321209106374676),(1770,270245117116448776),(1771,31133566403653505653219348),(1775,60150848751903525773131908),(1776,9297983259302731743356),(1777,1121522215793655977),(1778,6752310067929776644246),(1779,1153045214162165920),(1785,574474000446782233771974582422),(1789,66527768838189),(1790,136904834859108),(1792,8121065517),(1794,6862963503626974257287),(1795,1603336999258103813),(1796,9187491980684071469263),(1797,18790645777),(1798,8449613206687204286623),(1800,34088887427092),(1801,1477237307189821447),(1804,14093861968099525885996),(1805,8744698052668633661508),(1807,549700692145365843807275499662),(1809,32038784961280735921094660),(1811,53331682992148),(1812,262470492037476325645896499244),(1814,8707854109071898083473),(1817,11363433067675876753413),(1819,53331682992150),(1820,633900261816956547207403921528),(1822,968375087236694163),(1823,1022421581367271574),(1824,139104932782249),(1825,139104932896936),(1826,139104932397143),(1828,591804858507077240831853338764),(1830,454892702778335252),(1831,762603104460526585018107199494),(1832,140754200338648),(1833,1819630178432155692),(1837,67101286662872519467475079),(1838,1139532215585407016),(1840,8120508436),(1844,14905446626656480796713),(1849,222652312657926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235a0e1c291004d 0xc14061428797ba 0x9c00087fb06ea 0xa4418c82868523) (w 0x8c401848906ea 0x43fd80350fea 0xb9c1a487f085d7 0xcc601380010ff6)) (q (w 0x2cc09f814100b9 0x286416481310596 0x56c4cc87f10392 0x43fd87c1029e) (w 0x1c6419887a70802 0x222405f86c50d6a 0x17c6cf8a3d0e16 0x221c2288885142e))) (q (q (w 0xdd459b848d118e 0x9c1828c150522 0x2ce00087fb0ffa 0x2fe6a48439110d) (w 0x8ac09fc3090229 0x123405f80ef09c6 0xc641ba851d050e 0xfac44485408283)) (q (w 0x2ddc04787190e3e 0x190450b82410806 0x1b46cf8cbf06a6 0x504034810d0402) (w 0x138c24680bf01de 0x23e1ba851d050e 0xc6400087fb0ffa 0x373c71482a08393)))) (q (q (q (w 0x8061a783530482 0x8ae2f1848b1129 0x200c17581c90165 0x2ce01a87f50046) (w 0x726061837f0815 0xa143c8fb12e9 0x24bc44988710b5a 0xe35d86bd1112)) (q (w 0x10444fa8b9b17f1 0x9a43c5814f0132 0x85c001835304c2 0x1ff41ee869d0ffe) (w 0x1784246848b0f82 0xe00087fb050e 0x2fc51e80eb13b9 0xc6bc811d0282))) (q (q (w 0x1ff4143832f0c02 0xdd4246848b0f4e 0xe3fa80010ff6 0x1fc451e82e702b5) (w 0x1fec1ba8639110e 0x9c18287f50002 0x1e9c17f8003017f 0x8c01a87f50166)) (q (w 0xc6405f40039006 0xd43fa87a70006 0x2952001c8030046 0xc32e40b38632) (w 0xc140e440bf9006 0x43fd80bf004e 0xc01180350fea 0x8e51580268007))))) (q (q (q (q (w 0x393a037c0e700dd 0x21aa05fc65b125e 0x8646bf40e78112 0xc5c7008353178e) (w 0x56e19280268283 0xa620c0c181004d 0xaec01341c98536 0xa6615c80268523)) (q (w 0x9a15cc2e7004d 0xafc01342bb857a 0x38e0718026857b 0x9a06ec0dd004d) (w 0x61c01342b18562 0xafe1728026830f 0x9a146c28d004d 0xc84013428f851e))) (q (q (w 0x6260c480268597 0x9a0c7c18f004d 0xa6c17941938326 0xb9e14d82ec85cb) (w 0x6620cac29b0329 0xa6c19641998536 0xbb6194802685d7 0x9a179c327004d)) (q (w 0x282401342ff9282 0xc2651c8026860b 0x9a190c9b5004d 0x28c401343259426) (w 0xca655c8026864f 0x9a196caad004d 0x2b34013433195d2 0xd0e5bd8026867b)))) (q (q (q (w 0x9a1a2cb11004d 0x2a2c013435f95fe 0xb16162802686c3 0x1ea1c2caa9004d) (w 0x2684013407b8536 0xe2666a8026870f 0x9a1ebc7c3004d 0x1f1c01343eb91be)) (q (w 0xfd614d8cc887e3 0x9a1fccd25004d 0x3674013440b90b2 0x10be48d80268847) (w 0x9a21bcd95004d 0xa6c6ab44399862 0x11365c880268887 0x9a22cc939004d))) (q (q (w 0x270c013445d968e 0x11de58b802688d3 0x303223ec5d9004d 0xa6c18044818536) (w 0xc065f380268537 0x9a0e0c1c1004d 0x26bc01344918922 0x13fe63a802689af)) (q (w 0x9a291cb3f004d 0x155c013452d9322 0x38607080268a63 0x9a084c109004d) (w 0x2b9c01345138a26 0x9e03780268a6b 0x1be3a68869073d 0x150607f80f90df9)))))) (q (q (q (q (q (w 0x353454b45578f5e 0x364719456d8a6e 0xa3c16582ba8af3 0x119421282028b07) (w 0x4e618981388407 0x81e4978893040d 0x2e922c2c1511929 0x122c5164593843e)) (q (w 0x17f42fd8c41091a 0x31e466045958bc2 0x285a2e6cc731ade 0x174606c862919ba) (w 0x1ef4423879d1051 0x9ba2ecc8530ba7 0x176e14682bf05da 0x2e2a2eec16b1a69))) (q (q (w 0x277c61746018632 0x1b3c31683790fc2 0x16341fb460f80e2 0x36406b860f07e6) (w 0x16521fbc0711baa 0x1aec35e88b51126 0x2f1c1e3855a8b1b 0x1d9a2adc3190bfa)) (q (w 0x1d142ad877511b6 0x1634441828b0d12 0xc642f083f702d6 0x2d4c15687e087ef) (w 0x257443f80d7159e 0x1c40b985891baa 0x210413e831907ee 0x156e5ad891684fb)))) (q (q (q (w 0x16260d283371419 0x926124824d1521 0x19da126c36b07f1 0x17fc40d458d8386) (w 0x109c08f45959086 0x1644f4411f8852 0x158c0c7850c80b3 0x197c33c87e0884f)) (q (w 0x239a065c0cb0c62 0x38622ffc8b51112 0x224c4b283c71bf6 0x22d42f0895b0eb6) (w 0x1fc2307c5c50eb2 0x1d640e0852b1026 0x2ce46b646358b8a 0x1ad407a8337143e))) (q (q (w 0x19063ac88b50eca 0x183c18d8d0f0a2d 0x1f5c22585a9083e 0x1ff419c833306ea) (w 0x19043ac894b1112 0x220461185e10b8a 0x308c2e28759116a 0xc6431a844c8b53)) (q (w 0x16a43fd8c23061e 0x1d6c4498190889b 0x17143b286c5069e 0x183e6f38d788323) (w 0x3ac232842518c1 0x103426987a68c6b 0x190431986348c83 0x18ce2e487650cc6))))) (q (q (q (q (w 0x10043d3815309bd 0xd741ce8399147a 0x11841b784a5087e 0x1d8c3708465084a) (w 0x11864aa86330b92 0x192226fca830c1d 0x312c19983c71c02 0x9042f085a9151a)) (q (w 0x1b843ac88b50ffa 0x1fd461185c50ec6 0x22d4324460f88c2 0x183c3aa46338bc2) (w 0x17143ac88b51102 0x113423087f51846 0x11843fa8877094a 0x132c2d48498889b))) (q (q (w 0x255c47087fd10d2 0x224c1c88759116a 0x17143b188db0eb6 0x308c2f0844d0fee) (w 0x16a458d88c488c3 0x22d44ab88e10ffa 0x1d6c44983910eb2 0x17842e2876311b6)) (q (w 0x1184225841f1846 0x1fdc2e287591112 0x1143184461889a 0x16a60c782ba8933) (w 0x156a307cba9035d 0x1234245821f0516 0x258c5e384a90eaa 0x1d9436285e10632)))) (q (q (q (w 0x1d8c46d8759116a 0x122c26546358b8a 0x34e25f80d28c83 0x11343fb87fd0c69) (w 0x19ce2578bba8c93 0x64410a823d0271 0xe9c34e811b0462 0x12242468131026e)) (q (w 0x17143b188db0c82 0xce458588fe8cef 0x2f2c66183c1122e 0xa2c3208677137e) (w 0x1d8c36288b511b6 0x17842e287650eb2 0x16fc1a287c10ffa 0x192402d844d0fee))) (q (q (w 0x1a7233bcd7907ba 0x258c0c8848d0916 0x35e41ee8677061e 0xf7622687f70ffa) (w 0x1b8405b810b0f15 0x1d5404d876304c2 0x1bcc013830f0b92 0xda41ea83cb06be)) (q (w 0x12bc1a1835d06ce 0x1fdc21287c107ba 0x1fd4324833d089a 0x2dbc085402788c2) (w 0xd0c1ae83d58b92 0x11843fa844d0fee 0xd0c2448c468687 0x1924013814f0f16))))))) (q (q (q (q (q (q (w 0x1e2a013c44d0fee 0xd0e22687f707aa 0xaac37981011cb5 0x2fa41ae8343029e) (w 0xecc24e84bf023a 0x11843fa833d004e 0x2a843d3864900b6 0x34c23d8288804f)) (q (w 0x1b1435a86630f4e 0xda42e280a50eca 0x1fdc21280e5088a 0x9c40184b1089a) (w 0x12ca1a1c4610fea 0x2dc5de856504f2 0x34c26680850802 0x1bcc04980a508f6))) (q (q (w 0x236c3d386a9029e 0x12c421287c10ec6 0x1fd401388030686 0x171422687f708c2) (w 0x1ad43318288814b 0x200c2e287650d8a 0x236c5e64027804e 0x2943c582898ec6)) (q (w 0x171422687f7004e 0x3ec72e81d6804f 0x116c22f84c10202 0x9c4008467084a) (w 0x13e41428dcc814b 0x1ca41508bb51246 0xcbc02c40fb8d3e 0x22d447b86130fe2)))) (q (q (q (w 0xc3c15885df01f6 0x2f7c68d860b0c06 0xf4c3fc84eb0c2e 0xfc06a835d172e) (w 0xe3c1dd8c4f087e 0x12fc26080d31cba 0x17cc23384250ff6 0x9c4008001014a)) (q (w 0x29425880da814b 0x1e9c01388010f82 0x1fdc3e08c54814b 0x2940138801006a) (w 0x29401a87f712aa 0x382a01ac0271002 0xd7406a839b1466 0x47c1ba843f0882))) (q (q (w 0x1004209878b147a 0x382427084dd02a6 0xd43fa80010ff6 0x9c400861d08d6) (w 0xa052c7a7094a 0x1fd405287f71c8a 0x2960138801006a 0x39741f783fb0b2d)) (q (w 0x29429b855f055e 0x55c01388010c2e 0x137a01ac0350fea 0x2943d384bd02a2) (w 0xd400187f708d6 0x3942052c0271002 0x187405240d388d6 0x200401a80030fee))))) (q (q (q (q (w 0x185c1574003804e 0xd60a287e4804f 0x296585823f1059 0x11e4d580471165) (w 0x3ee30d82ed0c15 0x359a080c4a71261 0xfc20a2c76f0002 0x1c2422841d78c36)) (q (w 0x3d41ba8c890d66 0xabe53085b310c6 0x75c1578a611089 0x23342f48ba8855f) (w 0x361c0bc833715ae 0x366c3ac875b0e56 0xa0416488410c76 0x5e62e387650d6a))) (q (q (w 0x2b5c3168d810fc9 0xd8c19b83439082 0x1ad41e682c902f2 0x252c14084eb0eca) (w 0x20240eb85c70eb2 0x186c3034179855e 0x6bc1248a1f0bbe 0x12ac19b89c1008e)) (q (w 0x22d435a830f0622 0x1d9431d8d9b0eb2 0x6be42082810b8e 0xcdc11f80470685) (w 0x1f2c06c89c116e6 0x73c1608179035e 0x1d9435a86c50502 0x75c15788090b8e)))) (q (q (q (w 0x15fa0bcc2af0112 0x128c372860711da 0x2b1417383f0835f 0xb040ab88450c32) (w 0x34b421c41d782f2 0x15942ce424980e2 0xcdc30a8b8f0ade 0x54c20c88bf1b8a)) (q (w 0x98413587930c36 0x19f445a87af0492 0x170c3b287590946 0x16fc17880031012) (w 0x55c160817903ae 0x3544b0424982f2 0x29fc31683f2855f 0x1d403988368687))) (q (q (w 0x39415543698006 0x1d342b883e68557 0x37921d9c8b51112 0x17f21e6c105037e) (w 0x10dc00143dd9436 0xe64010849887cf 0x3c431040218742 0x16c4302439981da)) (q (w 0x157c29b86170a0e 0xfee2df81d68743 0x73c1fd84a3004d 0xc492817887f7) (w 0x10640cd417987f6 0x19d4696826b0f26 0xae40d7830f045e 0x1c4562846b0946)))))) (q (q (q (q (q (w 0xc6788537107a 0x185c0bc881b19d6 0x1f841568b3482f3 0x20fc27582c1159e) (w 0x35c06c883d0002 0x73c68380711baa 0x5e441d8537090a 0x6be0248ace8337)) (q (w 0x341c3ed819b1035 0x5e441d8485039e 0x441f8537107a 0x196c5d887388337) (w 0xd1c5ea895d04ce 0x21046ea80d90336 0x341c41e8001107e 0x1c40e78537090a))) (q (q (w 0x25b20cdc1791076 0x45453f82ad8e46 0x13ec39986630cfa 0xc4418b860b0aa6) (w 0x1c4258819b061e 0x20f424284eb1a0e 0x441f88410a6e 0x73c0bc883b0c2e)) (q (w 0x19f415681148337 0x154c27d87330cc6 0x185c420807114d6 0x5cc000883f09d6) (w 0xab61878311062e 0xe842b6893b07e9 0x25121a3c6170002 0x36453f865b0c02)))) (q (q (q (w 0xc3c1a3883d055a 0xab630b81cf0336 0xd1e06c80671ba9 0x198c33e87e10685) (w 0x154c53243a18d8a 0x1ccc3df8c1306ba 0x1ec41e8d070742 0x210406a80d70962)) (q (w 0x185c0e78001107e 0xab40388dd480f7 0x26ec013407b80f6 0x1ec0b48d070abe) (w 0x66c0e786170baa 0x9c7218484804f 0x9e0bc883b039e 0x36c203dc61707e1))) (q (q (w 0xbfa0bccbd3095a 0x1d4a0cdc53d0c2e 0x252435d8177038a 0x5de629834f0a36) (w 0x2742be825f065e 0x10a41ac811f036a 0x8f41388443083a 0x13c43e88841041a)) (q (w 0x154000883f09d6 0x33ac40d8281107a 0xc48185650336 0x12c430b8603004e) (w 0x185c4a88606813b 0xcdc0bb41c58962 0x340e485bd083a 0x714106823d013a))))) (q (q (q (q (w 0x20fc27584f11082 0xa0441e80550002 0xc0cd8ceb1036 0x253c373409d804e) (w 0x1aec00488b50ea6 0xcdc629834f01da 0x13ac02a809d0bbe 0x441f81ab107a)) (q (w 0x33ac40d819b0502 0x2242004c0270006 0x1a0c316894901ae 0x35d419b823d1b02) (w 0x2402a8311062e 0xa040d58179107a 0x1f4442084b10336 0x206c000883f0c2e))) (q (q (w 0x26013800319d6 0x3543d78c0119c9 0x2f4c00185eb1cc2 0x2442284a3124a) (w 0x2d82013cc770c36 0xe9c0c881391616 0x178420386410d3a 0x1d6445a87650d8a)) (q (w 0x2762e2876311b6 0xa620bbc1fb0005 0x62400141798b72 0x6466f180028313) (w 0x1d6445a874d16b1 0x17f450d82a48337 0x224c1ee8c26838b 0x25dc69641c9925e)))) (q (q (q (w 0x7dc00141fb82e6 0x130425f8d10854b 0xbfe57188b2855b 0xd821eec001107d) (w 0x9e411d43f5851a 0x12ac2b380fa87f7 0xb0c0428dc281f7 0x50a094c129012e)) (q (w 0xdc40cd42c38126 0x1ebc5e887b08337 0x2fd40018157090a 0x48a1b8c2b919d6) (w 0x3ec1f5840b08b2 0x186c17684ab07ae 0x15f425940fb81aa 0x2b9420082610b36))) (q (q (w 0xd745cb850105b2 0xd140b484b109fe 0xc3d282ed093e 0x1d9433e855f01aa) (w 0x1ebc2e487630dc2 0x121424887bb0112 0xa3406a80fb0f62 0xdc43dd80030112)) (q (w 0xdc43dd80031cc2 0xa5c10a40fb8f7a 0xc1421b818109e2 0x10b4196842305da) (w 0x24642ed87ad01fa 0x2243d780fb057e 0x1ef43d283710f76 0x186c08040fb851a)))))))) (q (q (q (q (q (q (q (w 0x48e044881a8203 0xee214bc53911a9 0x7a21a2c4b50972 0xdc63ee81e98a56) (w 0x1bd40d182f10601 0x198c5d380d506e2 0x441b85c70eca 0x59400182cd0fba)) (q (w 0x68e37e82c106aa 0x30f42a982f512c9 0x171c3ad889306aa 0x31c437d8bc3106e) (w 0x1a32180cb2106b6 0xd9c1a2849506de 0xc0429c800306ba 0xc065e1883706aa))) (q (q (w 0x28ec1aa84d30f49 0x33ac3e443018602 0x2240ab81d70fd2 0x68c29e859683af) (w 0x82c000861d0b02 0x1f721a2c30106aa 0x1bf437f8b1505de 0x20dc2e087590346)) (q (w 0xf2c1d486ff068a 0x1bf40eb86fb07a6 0x68e1b383550602 0x2d3448583750c65) (w 0x21f462584a9116a 0x1d9436285e105ea 0x1d6445a875b1126 0xbbe2e087630dc2)))) (q (q (q (w 0x345c17a82d50db5 0x2cbc386847d0006 0x1fa4000861d08d6 0xd7437881a305de) (w 0x75c37d86f50776 0xd5418086fd06ce 0x1c341ba84948347 0x14e429588370006)) (q (w 0xdb20ebc35d0a6e 0x187406941a38346 0x259a177c1a301a7 0x75c3ad8c3d1126) (w 0x22437d85c505ea 0xbbc3f441d786aa 0xd5418086fd03ae 0x1efc24241a38346))) (q (q (w 0x1cfc5a6862a83af 0xf041da42ef8aba 0x1b14378851505de 0x1d6445a894b0eca) (w 0x1d6c3958d870446 0xd743868c350b8a 0xc060d187130dea 0x18444a78b0b1189)) (q (w 0x32bc1dd8cb911fe 0x143c607836d0bbe 0x22d41ae86f10602 0x17143b186e10eb2) (w 0xd540d187130dfa 0xc634839c8603 0x1d8c00e84950dc2 0x14942e483d506de))))) (q (q (q (q (w 0x58c590835d06b6 0xd160d1871306aa 0x1d6c31d872b00c9 0xc2e384850eca) (w 0x1bd41ae83450a66 0xdc60d187130602 0x9b4347822b0d31 0x1b1428a82f50eaa)) (q (w 0x17043ac894b0eca 0x361c11183550de2 0x1d6c3958b430aaa 0x13ac3ac894b189a) (w 0x1d8c370835d0216 0x1c4c37a870d0b82 0x1d6c39581d70346 0xc041b8870d0b82))) (q (q (w 0x1bd40d1871306ba 0xc64157844083af 0x1bfc48e8053176e 0x119c1088b2f0a7a) (w 0x17cc1aa842513aa 0xa142398b86855f 0xbd40e2866d054e 0x18ec3b987e117c2)) (q (w 0x5cc399872f0cfa 0xabc00184850f7e 0x68c389835d0de2 0x438684670dea) (w 0x1fa421289d50bbe 0x7161aa86fd03ae 0x1c42ce8675015d 0xac400185810ed2)))) (q (q (q (w 0x23b429e83a9061e 0xdb451d8903173a 0x1fb430b8bdf19be 0x1bd4105835d038a) (w 0x1fa42338001084a 0x2be37e835503ae 0x7165ad864116c9 0x87c12085550bc2)) (q (w 0x1efc15c87e283af 0xb3436d87c90e56 0xd74000870d1a2e 0x90605786f506aa) (w 0xcbc07582e305e1 0x19444b895d0fc6 0x18ec331816302ca 0x17143ad872b0eca))) (q (q (w 0x1bec1208837039e 0xd541ae81cf02ae 0x17da032c0af0dea 0xbd444b875503ae) (w 0x1d643b188b511b6 0x1bc404486fb0b82 0x1c4c37a835506ba 0x336a0ebc0af0346)) (q (w 0x2c8402f81f705d2 0xc29e80af02c6 0x1fa4000870d00ca 0x2f320fbc35503ae) (w 0x1b7c00e82418e3e 0xdd4587839d04f6 0x14f4105835d06da 0x438680650006)))))) (q (q (q (q (q (w 0x7dc1aa81d70fd2 0x19605781a30e26 0x1f9c174858f14b5 0x154c06340af8f92) (w 0x1bec1aa82f50a0e 0x2c84032853718e2 0xd540b180af06b6 0xd6c03285370a0e)) (q (w 0x1bc41fb40af9642 0x1c3427981a30e26 0x14dc63886fb0002 0xc0328b2106b6) (w 0x328c4ea40af815e 0x31e0008211084a 0x1f8c1a482b90f91 0x1bf4000870d015e))) (q (q (w 0xd6c5908c71018e 0x2be1aa80650a6e 0x20dc032852b0689 0x384c31840c7815e) (w 0xaec06b80d91b3e 0x122c18783a7142e 0x31044df8965091a 0x5942a980d50bc2)) (q (w 0x1d6445a875b1126 0x1c342e087630dc2 0x1c4c0578837018e 0xd7459083550346) (w 0x327444b41d78de2 0x5944ae80eb05e2 0x20dc001835502c6 0x5945908291015e)))) (q (q (q (w 0x178c34541f786aa 0x18c43a283a70916 0x10140fb80d701b2 0x125416c837306f2) (w 0x75c61e85390006 0x1bc406a80c70e1a 0x224c3b2866306ba 0x17043b186e10eb6)) (q (w 0x2bc41b81a30e26 0x31e1aa806509e6 0x14e413d8b2d03e9 0x740b18e610006) (w 0xd54590835d0216 0x20dc0d1871300ca 0x1d8c37080c7015e 0x31e05788370b82))) (q (q (w 0x1e941788c9908f5 0x35405e83430522 0xdbc1bc8e6112ba 0x1d943628663092a) (w 0x1c3400184250b8e 0x1fb412d8dc913da 0xd741ad86f1018e 0xd541b381651642)) (q (w 0x196057883700ca 0x2d540fe80d51959 0x2be00180650962 0x19462b81570df9) (w 0x3302057c6fb015e 0x380417740c780ca 0x5962e28759116a 0x15440b28a5909f1))))) (q (q (q (q (w 0x1c340b2c4eb0a2a 0x17c13d81f50a66 0x5847058b01003a 0x1d9433186c502c6) (w 0x1d644a5875b0e56 0x1c4c2e2876311b6 0x1bd405786f1018e 0x20bc37d806518ae)) (q (w 0x1fa2063c6fb00ca 0x2bc37d80c71c82 0x33ac66d870c818f 0x1bf44f687e90002) (w 0x2be37d80af018e 0xedc044807b0edd 0x1bec05783ab0762 0x55e2408156818f))) (q (q (w 0x31c0ab8ceb19b5 0xd6c044876f028a 0xeac1db83b100ca 0x325a063c6fb015e) (w 0x19427f415788ce 0x58e06386fd0df6 0x1c3406b83a10ec9 0x35440b48e610b8e)) (q (w 0xa5c2af850b0006 0x68e032835b0de2 0x75e06a84b10889 0x1cac3b286c502c9) (w 0x236c3ac894b0eb6 0x1bfa0b2c5c90ec6 0x359c01e85330f12 0x2d44001804102ca)))) (q (q (q (w 0x198c45a8e611602 0x1d943ac86c50d6a 0x1bc40d186f50b92 0xeac1db835706b6) (w 0x33043898157106e 0x58c0eb80c70dfa 0x1bec05783590762 0x2e7c6c0403d80ca)) (q (w 0x2be2608c628083 0xab2063c1030a81 0xea406641578976 0x576007815c819b) (w 0x11da0b1c54309b1 0x15cc483416580ca 0x7de2a288c48347 0x522105c5431459))) (q (q (w 0x90c0524149866e 0x81e18c8206814b 0xeca108c5e10951 0x1094084425b86f6) (w 0xa5e2758ac68213 0xa156c3a508a5 0x9d400142af8a7a 0x9de13b800284eb)) (q (w 0xa0c1c1830005 0x14ec00141818302 0xbbe29c80028563 0xa17ac52f0005) (w 0xba400143018a66 0x9ee13d800285d3 0xa138c2710005 0x1cc001407580ea))))))) (q (q (q (q (q (q (w 0x61e0c3800280e7 0xa15fc2bf0005 0x6d400141b38366 0x6de0db8002836b) (w 0xa0ddc1bb0005 0x62c0014185830a 0x78e0f180028317 0xa0f6c1ed0005)) (q (w 0x14c00141b98372 0x7ce0f9800280a7 0xa0fcc1f90005 0x73c0e3400383ea) (w 0x72e0e781ca838f 0x6520cbc1cf032d 0x73c0cc4195839e 0x1e60e780788333))) (q (q (w 0x1da0fac1cf05e1 0x73c1724077839e 0x73e0e782e685cb 0x10a173c3190645) (w 0x17744b240438436 0x62428442f1863a 0x14241198194863b 0x6ec29242338a0a)) (q (w 0xd1617785088647 0x20dc15781e30bad 0xdc60b083f486ab 0x285c06a8d9f027d) (w 0x12242468571088a 0xc645b3863d1032 0xdd428e8371027f 0x1c4c31c86ff0366)))) (q (q (q (w 0x247437e83550c3a 0x19401e86f103c6 0xedc0a2835902d2 0xabc0b083ab0762) (w 0x147409f4145906e 0x188c2de413f86ea 0x1bfc09f828d06e2 0x247438686fd0c72)) (q (w 0x1943788001055e 0x5a401e85f306b6 0x1c4c0b083b706b2 0x78e177831c827f) (w 0x1bfa18ec5370465 0xabc48e82e90166 0x1940fe8489007a 0x5cc0388d6a86ab))) (q (q (w 0x3541aa831d0dea 0xd6c032803d0d56 0x17143ae863486ab 0x20dc01e86f106e3) (w 0x1e743d6437b86aa 0x111c06a87cd0dfe 0x11940328a8d0912 0xd5441b837b0e26)) (q (w 0x347a1bdc03d0632 0x179462443ab8632 0x264c3658bb1126a 0x36dc27586db0e06) (w 0x8bc0fd826706ea 0x14dc15786f500e2 0x3074386841d0baa 0x1bf437880010c3a))))) (q (q (q (q (w 0x35401e831906f6 0x7ee03284a5088e 0x58c72787d713f9 0x16b4141821110da) (w 0xa9c11185f5078e 0x81c44488b50542 0x1d6c3ac86c50c76 0x8be1d585c50eca)) (q (w 0x111c06a81fb106e 0x1943788319094a 0x7ee1bd86fd007a 0xf43788319045d) (w 0x11ac41b837b0dfa 0x2e54729422f83f6 0xece3ff86248757 0x1bd457282ef0a09))) (q (q (w 0xecc43e8223043e 0x25942a983c719de 0x224c44485e112c6 0x1d943ad87590cfa) (w 0x1bc411783190b8a 0x131c01e835b00ca 0x1bf40fd846b106e 0x155406441fb86f6)) (q (w 0x36dc0c683a71762 0xdd4038851d11ea 0x5cc1a38b670196 0x32618e86f50632) (w 0x1bf41ad80650de2 0xf40fd871306f6 0x1532065c0010e1a 0x9ec2a7859b0ed6)))) (q (q (q (w 0x15bc1d3801d0ce2 0x7c420084030812 0xd1437a84eb056e 0xd2431e848d027e) (w 0xabc1ba851d0bc2 0xd6c03286f10196 0xf40fd87130632 0xdec37e80010e1a)) (q (w 0xba431c86fe803b 0x741bd86fd007a 0x1bc4000870d0192 0xdec37e835b00ca) (w 0x7601e81fb0e26 0x1bc400e8371106d 0x760fd8713007a 0x32600083490e19))) (q (q (w 0x83418481cb0289 0x2f242f881d305b6 0x1f8c1ac83b70b7a 0x32437f828d0572) (w 0x401e85f306b6 0x1aaa064c01d106e 0x32437e806500b6 0xc2a064c01d106e)) (q (w 0x7415940cb9616 0x740b28b32827f 0x4fe09f87130192 0xd6c1918c1b06ad) (w 0x1bfa0a2c301027e 0x1bf418081451026 0x338a0a2c0c9027e 0x29420b2c3751112)))))) (q (q (q (q (q (w 0x173c34d83a70c9a 0x59414e839f177e 0xdd44f0888f0d96 0x1d94331801d0de2) (w 0x252c444875b0e56 0x1c3427587630dc2 0xf42e38759028a 0x516064813f0dfa)) (q (w 0x21f45e084e70d0d 0x44c07788830516 0x1b1437880611cc2 0x224c3b2867d0cc6) (w 0x4fc37e85c70eb6 0x1c401e85e10192 0x344a0b2c50f028a 0x278412d85cf1c0e))) (q (q (w 0x59438684eb0dd6 0x1cac37880710e4e 0x252c444875b1126 0x1bf401e85c70eb2) (w 0x1bd40a280c9027e 0x3d419b88a4828b 0x1d6435a88b5028a 0x4fc37e85c70eca)) (q (w 0x317c08941458192 0x345c03880611cc2 0x1d9433181c10e1a 0x78c2e387630dc2) (w 0x1941ad801d028a 0x596064813f0dfa 0x5841ac878d0889 0x354429585530a12)))) (q (q (q (w 0xb345d3870d01aa 0x1d9433181650dfe 0x1bf40a281e30b8e 0xd6c00e80c9027e) (w 0x732032c03d00ca 0x554363413f8852 0xa0a2c07f04f6 0x9ec0b0c1bb0602)) (q (w 0x74e35486fa839b 0x2ec05b809300ea 0x3403b41fb82a6 0xb408d812e801b) (w 0x54c250800d007a 0x1fb404b82150126 0x4842f78486801b 0x47c6b28497096e))) (q (q (w 0x25c3f68215001a 0x8dc040400d8132 0xa341fc82bb023e 0x24d4025825c807b) (w 0x5cc2d682850506 0xc3c42e87910d46 0x211c435823b0a16 0x18ec4448239042e)) (q (w 0x171c3b287590cfa 0xc40168ccd007a 0x17c160801f005e 0x7ec00681d30176) (w 0x24c093886f0176 0x319c0a980b70132 0x360a980b70132 0x1a84016c1b902c9))))) (q (q (q (q (w 0xf61748e3f05c2 0x22ea025c2ef0b35 0x9c410a40818ae2 0x109467a40b784ee) (w 0x49e1d481d50243 0x1e7a0b2c4251a29 0x1a9c3308e0b010a 0x74e06a8319054e)) (q (w 0x105425083671c59 0x69c01584d483ab 0x26544f0896f03be 0x345c03883751242) (w 0x15840ea402b9312 0x32401f809083ab 0x16c0458643027e 0x21bc5ca83190d0e))) (q (q (w 0xc3c17b824b0202 0x9ac433838d06a2 0x1f405480ab07c6 0x1914209856107b6) (w 0x1e7c135802b0d7e 0x218c279807103aa 0x12841b38165108a 0x74c437402b88d6)) (q (w 0x33340b4818909a2 0xf6c28f850d0b62 0xea4209856105de 0x11ac2508367075a) (w 0xae1d680cd0056 0xa8a045c5230889 0x442048c0d7050a 0x2fea022c0450092)))) (q (q (q (w 0x62c539410197c6 0x1c8209fc2f509de 0xd9c113416586d6 0x3044064415782ae) (w 0x343419241d39bbe 0x73c15741d581c6 0xf320efccdf17be 0xf4c2628d751a36)) (q (w 0x325c622836d07a2 0x1094005810518ca 0x185c0af8cdf0a6e 0x293407280c88017) (w 0x1094080415f88ae 0x23cc0288bfa8203 0x72a0fdc001084a 0x3f471e82dd04aa))) (q (q (w 0x193c0fc41cb852a 0x852111c2e105be 0x381406442278366 0x51c0a581190236) (w 0x8be0c48386828f 0x8de0dd830103f1 0x58a11cc31507d1 0x1cc068423b878e)) (q (w 0xb6c11481f281a3 0xce42b988f08497 0x9761f68a6c84ab 0x13c10a818102ed) (w 0x12bc5aa404f836a 0x6dc6df4283972e 0x386c2cf42958602 0x9c429384e90b32))))))))) (q (q (q (q (q (q (q (q (w 0xc040db857b052a 0x65601d8194853b 0x1e84215806d126d 0x100420984191aca) (w 0x219416688288547 0x13e02781f285ef 0x6c00b801100c9 0x5e52487b88023)) (q (w 0x276c28c8de70021 0x12f4008401b88ca 0x158c5f943159506 0x614283431d830a) (w 0x60c01641858ad6 0x604182402d8446 0x6e408284d68447 0xbcc1114305857e))) (q (q (w 0x7bc1d34223857e 0xc96238886085e7 0x421a2c15910c9 0x9c12443578132) (w 0x198c1278b508493 0x2ea127c5c50eca 0x9d60a7808304ea 0xd6647f8e690fc9)) (q (w 0xaea1adcb35159d 0x16a21b3c0e31566 0xa3c4fc415b82b6 0x434333817e86f7) (w 0x17e20bfc6530732 0x1d52112c95b044a 0x7421c3c2670636 0x1b431743998632)))) (q (q (q (w 0x4bc08c801c875b 0x12bc042807300ea 0x34200ec27b1926 0xaac0088065010a) (w 0x624177800281a3 0x3460a780d08007 0x64007801500c9 0x5626987bc801f)) (q (w 0x2b200cc18b1539 0x61c591412f81ca 0xa3407083290522 0x39820c5c305057e) (w 0xd620f0c07103c2 0x99c076862d066a 0x198c0f0895d14ae 0x171c3b2863b0af2))) (q (q (w 0x2c423d41e18502 0xcd65cb8b548163 0x53c64983570171 0x2e420880108173) (w 0x79a1abc27b1926 0xd662a48545143e 0xece13f8c9d12a5 0x2641e284c11c3d)) (q (w 0x3c0a781030822 0x7440238e22876b 0x74635a8c85066e 0x58a1dbc11b07f9) (w 0x89a1dccabb0f22 0xb7417082170526 0x1b1431d8dce844f 0xd5e0a78356879b))))) (q (q (q (q (w 0x4543c783d180be 0x1b0c10043d39c16 0x80632d8661125e 0x24fc3c1823f0459) (w 0x8b619b85750c2a 0x382c08a83d10f3d 0x100c2b88c8e87a3 0x3dc52e89c487b7)) (q (w 0xd3c5c982850d7e 0x16c40c240f79396 0x216c2af86090966 0x3da0c2c00f135a) (w 0x3de0f383db0cae 0x16c42be83cf0021 0x1a421e7c5a10b32 0xf4418b83e381b2))) (q (q (w 0x1eec1a78351179a 0x3b4362866311b6 0x2e7c17f87830f02 0xcdc23785e7129e) (w 0x136a1f4c2810356 0xb2456b8d9b075a 0x18ec37088db06a2 0x1ccc39886c50d6a)) (q (w 0x118a1f6c2811686 0xfd66de8ad101d6 0x15f40258411151e 0x1eec4d18aed0ede) (w 0xbbc2af818504e2 0xf0c1e383ed10b6 0xfa457083bf0776 0x219c2f9886307b6)))) (q (q (q (w 0x12e2448337084a 0x1c5426681ef138d 0x2b842498403045a 0x8fc1f1422d866e) (w 0xd441e88bcd062e 0x198c46d87bb069e 0x1e0407680f10d8a 0x253c17f86af0f06)) (q (w 0xcdc140846f0bce 0x2e141c183f485ff 0x1eec4d18aed0ede 0x8b41dd83c3080a) (w 0x219c2f9804b05fe 0x204012404b884a 0x85c6f9402586e6 0xd3c3dd87ff0206))) (q (q (w 0x1aa17fc00f10ce 0xbfc18b81ef0ffe 0x9443183010376 0x1c74362894b1312) (w 0x133436687250e32 0x100c38887150dda 0x964338ae10926 0x2f3418b83110615)) (q (w 0x1b1446d834f06a2 0x1ae4a787830f02 0x1aa413d83b501a1 0x36f42048b7481a3) (w 0x3443dd41ef8f3e 0x90217fc46f03de 0x3443cf810b0dbe 0x941e187bb1346)))))) (q (q (q (q (q (w 0x17cc025882705fe 0x10ec36940258912 0xabc4e7404b8702 0x9601286170483) (w 0xbfe03981b91a75 0x23f2185c2af19bd 0x258408383db01b2 0x7ba1c1c319066e)) (q (w 0xf0e3dd84bf01a2 0x13ac1f1cdc10a2d 0x82c4a58a5d0c52 0x35c35d86bf142e) (w 0xf6c4b4821701b2 0xcbc6cb80f7197e 0x3c1c185e10632 0x97401f838e87d3))) (q (q (w 0x35c50b85530c52 0x3dc1ed896901b2 0x9761c185e10632 0x22d438f8b950ab5) (w 0x1b8c36c86df0d8a 0xce45aa835d0736 0x36f4204825d0666 0x46c0a780b70f3e)) (q (w 0xfa40a6814b024a 0xf0c231836f0412 0x218c1c188270206 0x178421288670892) (w 0xda0a5c00f0f76 0xbf45d5414d866e 0x10041e584171b7a 0x82657685690b42)))) (q (q (q (w 0x2d5212ec6dd0d7d 0x3940c181610062 0x9dc1048c6b0192 0x6ec35481031be6) (w 0x52c180814d104e 0x187c00787bb084a 0x122c24684c70912 0x141a0a5c02510de)) (q (w 0x2fc40f420985ea 0xd545cb83d3007e 0x1eac06f84c1097e 0x38444b0833903ce) (w 0x247417480d50892 0x7243be40bf855e 0x30b405f41c991ee 0x36c0fe84671596))) (q (q (w 0x2fe0078319084a 0x3c19782270ffd 0x52c24480be844f 0x12fc1dd8010817f) (w 0x1ef40358ae10982 0xa0419b8b9f07b6 0x36c48e82e91052 0x4432886b0912)) (q (w 0xa4c16e406b801e 0xbd60078d97042a 0x52c05f82af00d5 0x3343b74025804a) (w 0x2b442d406b9746 0xfc6e080c90d46 0x45406a80d7159e 0x265452e8a7f12ba))))) (q (q (q (q (w 0x1d9a05fc0710892 0xa2c1a9888304ce 0x1aa405f86bf0e3a 0xc640a687bb104e) (w 0x310c3df40c990ce 0x82c10340cd82e6 0x100c32d816b02e6 0x1c471381151baa)) (q (w 0x32418c8acb01aa 0x1224012848d0916 0x52e2608e0c8193 0x1aa426680bf0e39) (w 0x8b457088270806 0x122401280c910ce 0x2ef45cc422d8f76 0x53c042841701aa))) (q (q (w 0x216c0b981ef1baa 0x3c4d1807100d6 0x19cc21e86e885fb 0x2fea1c1c14f010a) (w 0x4cc21f812b0072 0x53c04283830ce6 0x2c2417e830f03de 0x10943dd8aed024e)) (q (w 0x94064886f10c6 0xe0a01cc00f0912 0xaac17e8adb061e 0x268c0f78b850022) (w 0x218c01c87bb001e 0x32443780250912 0x1b1433183428073 0x12cc0cc83fa824f)))) (q (q (q (w 0x1ba45de814b135a 0xaac0428565082e 0x1eec2608aed029e 0x324437848903de) (w 0x1da095c00f004a 0x15f405c83ff00a2 0x2b4139809f0822 0x3c4d18b99066a)) (q (w 0x49445a8bce80a3 0x2c2403286590126 0x35407280df022a 0x5cc514882680ef) (w 0xd74102885b19f6 0x3c5aa8b9900a2 0x389c202822c80a3 0x7bc02880d500ee))) (q (q (w 0x1eec038886f0912 0x9406480390256 0x40c00581008073 0x1df42ef88f71042) (w 0x240c4a285a30c06 0x35429b8dfd06da 0x119c5658c2d139e 0x185c21280db03fa)) (q (w 0x1412028c00f0002 0x2f4c2d88c71032a 0x14443240778abe 0x32401284c70912) (w 0xd0a028c0390002 0x22d41d940939b82 0x1efc08286b90e52 0xd741aa88291bae))))))) (q (q (q (q (q (q (w 0x119c616899d0d62 0x27ba04fc42503fa 0x2cf404f8617128a 0x94064803900a2) (w 0x2c0af40258912 0x7f40a587bc8017 0x3c244885d01b6 0x3c233800a80a3)) (q (w 0x2c23381de8017 0x32401c84c700a2 0x14dc03b4025804a 0x4b42e640398c2e) (w 0x146424875f0036 0xdb406a83af0199 0x119c5658c2d06ba 0x81401c842503fa))) (q (q (w 0x14400786171aea 0x185c6ba82050072 0x5644254051801e 0x185c028824080ef) (w 0x1ec2028c00100ee 0x14204fc8490296 0x2d2028c0250912 0x27e224809f1786)) (q (w 0x19e40aa85910f31 0x212c352861d0036 0x27c0b980cd054e 0x7f4565835d01aa) (w 0x3c18c800101b6 0x20742f081c8813f 0x119c48e8c6f05d2 0x27c1578319084a)))) (q (q (q (w 0x9424480510b0e 0x15c52f838c80a3 0x400981ca80af 0x12fc0588cfa8027) (w 0x27e007814f0856 0x173430d812d0035 0x5c3b7401b8ebe 0x1eec2698413081a)) (q (w 0x9442884650a1e 0x30b456d401780a2 0x5c43187bb0976 0x214423284250912) (w 0x5e0078051004a 0x5442c28dab0021 0x192012c61b0976 0x2c0ef405180e6))) (q (q (w 0x2c620483e4815b 0x2d65e9855f079d 0x3263df80711501 0x3361b98379102d) (w 0x310205ac5eb0169 0x2a5206dc4031196 0x80a06fc79f1b7a 0x42080c4b50972)) (q (w 0x28fa092c4af093a 0x4ae3cf8dbd0812 0x358411f840505e5 0x253c1a7890d099e) (w 0x22d436187251382 0x19643308663111a 0xcdc4e4412d866e 0x2bbc078860e8267))))) (q (q (q (q (w 0x22d44868c291382 0x1c9438c86c50d6a 0x4cc18b83110996 0x268c1e880d901ae) (w 0x1eec09680b310de 0x21441408867002e 0x3464d180d082ab 0x3440acc65d10dd)) (q (w 0x4ae00b812b0f76 0x262463d81af0735 0x1024392871d0cc6 0x3443cf8dbd15aa) (w 0x12c45ae88270892 0x36406b87bb02b2 0x214400b812b01aa 0x21ea095c155104e))) (q (q (w 0x5560958851002e 0x295c1a18b310d85 0x132a0afc867025a 0x209c35480bf0e3a) (w 0x2fe00b84b102be 0x5620afc2830021 0x35c3dd8017017e 0x2fe095885102aa)) (q (w 0x4ae1da8c9f0021 0x26b20aac00f0429 0x3c0504159801e 0x65600783b08143) (w 0x365a0ccc00f06c1 0x3c6f941c9801e 0x80e0078d748397 0x2e6210ac00f13e9)))) (q (q (q (w 0x3c2c5422d801e 0x8a600782288483 0x74a0a3c00f028d 0x3c05b41d3801e) (w 0x13e007804e816f 0x2fa007c00f0495 0x2cc413424b8036 0x2fc00b87bb0f3a)) (q (w 0x77205fc24b10de 0x5920d0c1a1014a 0x29c431b41dd81ca 0x2be05781948497) (w 0x1ed2074c14b01d2 0x65642588210f3a 0x3142141c79d0f65 0xaae19b83190732))) (q (q (w 0x197c5d886790d45 0x45472683630436 0x5cc0648dd516da 0x2cc43240c980e2) (w 0x18b402042f39042 0x45407680690266 0x21ac19b812d1122 0x92a020c2810356)) (q (w 0x2e5a020c0410632 0x5942d287bd01d2 0x10406a86ab0166 0x197441440e988ce) (w 0x3a600082f301d2 0x2ce2c380b31039 0x247418582e901d2 0x3a629b8bc308ce)))))) (q (q (q (q (q (w 0x1ef2096c65d10c9 0x5946278b230256 0x1094684887b01aa 0x337c212847f0cba) (w 0x24740e7853708ce 0x33a095c0e90a6e 0x4ac3d8810302ae 0x14dc5e1891d039e)) (q (w 0x9e410a40e981d2 0x4d204fc4bf013e 0x18b46c085730352 0x10402a80d70266) (w 0x20a443582810356 0x197400082f310ba 0x247418582e90083 0x15607482af08ce))) (q (q (w 0xc2c63782e90165 0x1541578467123a 0x119c26380ac80ab 0xed43de40ad817e) (w 0x342443d80d504c6 0x5c020865d08fe 0x2b405f8467084a 0x5c05f805501d2)) (q (w 0x6c00580be8083 0x2e05f846703be 0x73c056cce91039 0x4ae14188488167) (w 0x2f840488e071269 0x5cc27586a31366 0x1cb40ca80b30256 0x1dc40f3867d0c76)))) (q (q (q (w 0xc644b182ab0eee 0x1124038800b0b0e 0x3a405f8001002e 0x10400b80bf00aa) (w 0x208426488648017 0x10608d8154802f 0x352202ac02b18b9 0x138c59b83a71226)) (q (w 0x2fe27782088167 0x20dc1fe80950081 0x2641e28b9b1b66 0x103471c40418822) (w 0x21e45e640e98752 0x255c0fb412b98f6 0x196446088b50bfe 0x7b45e28c708267))) (q (q (w 0x26c12f82e104b2 0x36cc03283410366 0x13cc17782d7030a 0x34da09ac4b1149a) (w 0x2e405d8c931066 0xadc0a7840106d2 0x4d442d84eb01be 0x209c526884506ea)) (q (w 0x17b419f81e48173 0x2e413880b702b2 0x21bc4228349104e 0x1a4173887e8173) (w 0xe9c059854b1226 0x18f406d84e3091a 0xd5a05dc3190bc2 0x147405d413586d2))))) (q (q (q (q (w 0x11b443380b90177 0x2114431837510a2 0x1d9a05cc7bb0016 0x3ac38c81cb042e) (w 0x12340dd80b31aaa 0xce419988270456 0x219c31c863d006e 0x16cc43783190602)) (q (w 0x2ca0abc00b108a 0x209c07a8be5091a 0xc64115884510ce 0x55c3dd41598016) (w 0x21ea05cc8510172 0x10141df83a71226 0x173c093870a82af 0x221c4c780ef02ae))) (q (q (w 0x1c40c6837509c6 0x21bc2d98863024f 0x2144005884510ce 0x10d41fb41658172) (w 0x11b4428831910ce 0x2e40b2800b108a 0x30dc032418590c6 0x122419782d71b66)) (q (w 0x1aa418c863d006e 0x10d442d82e502b2 0x2114236831910ce 0x214405c8165030a) (w 0x1dba05cc7bb0016 0x2bca0accdc3089e 0x177c2b7885b13ae 0x104c268859d05de)))) (q (q (q (w 0x9c40ac85651606 0x186c251820301d2 0x21bc2d988630172 0x5963dd800b108a) (w 0x346c01588d310b5 0xd040ac85651bce 0x186c251815101d2 0xb3441382030f76)) (q (w 0x186c431816505ca 0x211443785b30946 0x41a015c0b90016 0x8d417540e981ea) (w 0x103c38084310bde 0x5661a08c38820f 0x35435481070269 0x258c60f85fa820f))) (q (q (w 0x393c11d41358bc2 0x29c410386c31b9e 0x45432d8661125e 0xf846a241658632) (w 0x191c47080a90156 0x9a435d86c1116a 0xccc19c86870756 0x370a054c5e115be)) (q (w 0x2a43cf8107003a 0x1a1c10b829b00fa 0x10ec316863f094a 0x59406a80d901ae) (w 0x138c56f83390666 0x54418c85f310ce 0x18e441385e10172 0x1f600588450056)))))))) (q (q (q (q (q (q (w 0x3e46d983690289 0x1f603e87ba8153 0x238468b83a50aed 0x26241b289ff091e) (w 0x230c0b58559116a 0xb4435d86bd0d7e 0x1c545c383f30ffe 0x244c31687470da2)) (q (w 0x59406c80d70876 0x138c56f83390666 0x219c055c5e10632 0x2e4263800b108a) (w 0x85203ec07d0056 0xd5c13a80a9096e 0x211431c87bb104e 0x1c402f802b0016))) (q (q (w 0x2e403e8dbd0832 0x1f60dd81ca8057 0x33ca054c3190401 0x222439289131702) (w 0x196433188c106fe 0x27da05cc113110e 0x232207cc38d14be 0x12c41204107956e)) (q (w 0x6161a08654828b 0x1920d4c4b10459 0x5c41a341198232 0x26004884682e3) (w 0x132a0e5c8891701 0x3fc03241df8fde 0x1234202898c83cb 0x2d3c4c3876a83db)))) (q (q (q (w 0x280411342018a8a 0x122c34e80f70152 0x36c0a68319091a 0x178418c88950bc2) (w 0x102412e83aa8153 0x1fc380835681ef 0x3dc3c9814f00ea 0x244c6cf803f0dfa)) (q (w 0x33434e83a7142e 0x1aa418c848d0916 0x3542f080db0f5e 0x206c17480a901ae) (w 0x441f8009029a 0x225400588410056 0x2c00485e10632 0x2bd441d40a98056))) (q (q (w 0x2c01582af0152 0x413e883e8153 0x2c01580090152 0x81e6f3831481ef) (w 0x1ebc20c815309ca 0xb5435e838d0f26 0x11ac6638537107a 0x187405480090632)) (q (w 0x2c01580f71076 0x3de17485d68153 0x5dc0c2802d05e9 0x1d4028402d84f6) (w 0x81c270402d805a 0x1cd40544051894a 0x1b41ab87a0830b 0x373c1d6420780be))))) (q (q (q (q (w 0x196434f8351022a 0x462104c8fb0d76 0x120c0a1807500e6 0x53c04b8209065e) (w 0x228c07585950f1e 0xdd400588850162 0x207401580011042 0x466138823d0152)) (q (w 0x1aec394859306a5 0x2f4a104c4eb146e 0x1ffc104881f016a 0x19ac6c081ad050e) (w 0x36406b843b0c5a 0x80c11e82710232 0x208415784e30962 0x2a401588230002))) (q (q (w 0x2a205ac1851052 0x208c0008821011e 0x207405a83190056 0xabc663408f830a) (w 0x3dc047802b016b 0x20a2047c02b055e 0x3a441040f78e6a 0x23c30b80f70002)) (q (w 0x2ea08cc02b0152 0x208c40e80bb86ea 0x185c30e80f701d2 0x46401580a9011e) (w 0x53c354802c81d3 0x2c407587a10f7a 0x11bc1df402d910a 0x2e406188c7040e)))) (q (q (q (w 0x2c61ba886b166e 0x174458689830b9d 0x1aec38c8d8106a2 0x89c47d83db050e) (w 0x35c06c862d01d6 0x2c43de40b989c6 0x21ac1ba802d0172 0x4005858710ca)) (q (w 0x23c30e8617055e 0xac07482e90152 0x16d400f803c805b 0x3bc11382dd0c5a) (w 0x123419780b301d6 0x18f401b822b09c6 0xba4000885f1096 0x22d470c40b18632))) (q (q (w 0xa840aa869f042e 0xb8413f82930366 0x2e644280eb05ba 0xd4c5e3821f0195) (w 0x80436288930f02 0x4ac38587030e12 0xdd42f0831908a2 0x5da061c0370666)) (q (w 0x2dc0aa81830062 0xa4c0d9803d088a 0xb7417085b50b76 0x2e406a80c301d6) (w 0xdc244848d065e 0xba4157863d0a3a 0x2c41ba85e10632 0x23c30e80e9005a)))))) (q (q (w 0x2122018c0a90056 0x1e5443e8da10032 0x1b434182271126 0x18a4316870300be) (w 0x114444383390666 0x36406b828709c6 0x21341ba85e1110a 0x59200cc3190f62)) (w 0xce419982271ce6 0x1bc319050e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,8449401510561984184360),(2,6247244619348885847475056300572676),(3,71939794175233697900789892),(4,136903559970902),(5,14429388853),(6,41875245939286879331379080837299535996),(7,574461306762619314506298589224),(8,14631420108),(9,9187446923794593243177),(10,1135030815585599612),(11,9298194941126312894505),(12,37222116298468553459438414337583415318),(13,16980386007),(14,61963351929507046603792424),(16,15090913876957219430418),(17,1121499673590276148),(18,9335065932174102028447),(19,1139536614907363414),(21,16643981365),(22,68177774420008),(24,65977207660584),(26,175929981124653),(27,2051917669882963940618591725373541676698714118),(28,76473745600619275146928169),(32,337599656717374817488560943040491947171960),(33,36573917032342874652811286),(34,153936392781831),(35,1396149973036736519),(37,30830781591473529152512006),(39,574460400068223070638363279400),(40,1153045214161797279),(41,136901613223976),(42,1031448023484498040),(43,32988100460561),(44,896320791733747847),(45,1220660),(48,153937466695687),(50,9798992004),(53,9150625517982573060216),(55,1720555385951739912),(57,79723788034088),(58,79723788017704),(59,139103656788064),(60,9664798761),(61,16980582452),(62,70126220757663846426132520),(64,1612345298226110534),(67,14610298743469843791941),(68,16979533911),(69,8117450199125244149812),(70,5838921769),(71,140745541853224),(72,169328347742227),(73,96724396223262311636590610),(74,71938096854073946101915783),(78,4612231012262926204945),(79,69521315270119998199349393),(80,12685000756),(81,53331683213320),(82,1720571877149515823),(84,8053768245),(85,37782843005094184674992136),(86,1121497474499608630),(87,7969961827572535935108),(88,616561846162089133145596534824),(89,262472608100432061256870305814),(90,140754200305704),(91,12483698728),(93,4612163456619248279605),(95,1062976521021718568),(98,5838921776),(99,824246153117728854),(100,3911173669916938412052),(101,945823066162499755558559875088),(102,32040334654432609967710229),(103,136904097587350),(104,9335020875832903213096),(105,16711983329),(109,67077122302031),(110,10000425012),(111,1116971880478941254),(112,1134989028707237940),(113,10000310324),(115,68177841971287),(116,100063611625512),(124,32988100476945),(125,100615918157876),(128,1031448024693047511),(131,302088200773115684469558591532),(132,63777626210736417241350196),(133,180326417072145),(143,14161658060),(144,120960709140613),(145,1139528365683712054),(146,1810638),(147,37480611581721224612847657),(148,41210631926533700978670774012666323064),(150,9298194897145512558645),(151,125908847091845),(153,695760084773819361339483193366),(154,114852565026842542084833340),(156,1842040974185308206),(157,4612185974616915279933),(158,67405289081771194986889352),(159,127008962027560),(160,114859760166774358537576493),(162,9335092933426941165713),(163,549702807765541161658716553336),(164,47832782790678),(165,1031446924644360351),(166,8389058613),(170,12483674284),(171,2515281263460907537610217307316230),(172,68009715129624356646543510),(173,1031422182813761588),(174,7674683292164526555269),(175,1031444175865364628),(176,8523220017553651859496),(177,4021840609816753848364),(179,15238334719805224304680),(182,562974695184465925),(183,13909308957866978517030),(184,32988905938949),(188,1022420481855356980),(189,175925551767569),(190,762659319474213650280250245124),(191,732890728431811546300861833237),(192,95118829191208),(195,90718635196456),(196,125905154768936),(197,9298127387683134537768),(198,53332153065480),(199,125905692565556),(200,1121522215793655848),(201,125905155432500),(202,1035946118641090614),(203,1026915284114505769),(204,101167016558644),(205,13909835904867273203791),(208,115465624975075979928346632),(209,549495786166476847),(212,1139506373907873937),(213,56628540227591),(215,3173159765939943784452),(216,1711436586065436741),(217,100617059360808),(218,96218475716648),(219,127005338427432),(220,100616522227752),(221,127005875298344),(222,9445872503453373620391),(224,127008962437172),(225,12013690932),(226,7748752016166028355607417730744364),(227,819750800901324841),(228,105015642783903),(229,227055258755094),(230,8523220010955307024424),(231,101717039816745),(232,130870130930754353902010372),(233,534855083523314640797819764856),(234,1121514516997251124),(235,139102315380757),(236,139103724937380),(238,125908578656389),(239,12987066332525944848462),(240,544993832719523881),(241,1031448572635545640),(242,824246153117843588),(243,7181353014),(244,1040457416124850231),(245,7382687799),(246,563003284903215112),(247,9150575970685123756129),(248,68726859554903),(249,8560118009300832780328),(250,136351858475049),(251,4095636601008770613294),(252,8560118009300832550952),(253,9187451444435040256137),(254,136903963369668),(257,140754468700334),(261,4021840617514677665836),(263,1333122118241820708),(264,1720550987905073199),(265,66527366266927),(266,8191178622027521245329),(273,1139511322648936488),(274,14020088513051010760749),(275,122108297007137874055258152),(276,12819341489),(279,8449437548705657290792),(281,70126147164355527891656745),(283,8523224525002375233576),(284,1387177408666705940),(290,1612345296145604655),(291,128461577598983638876569647),(292,1139534415144861751),(294,1031445275040849972),(295,1787995576210989076),(297,115461875015732),(298,210015110357039),(301,1860055372493676623),(311,846777896961876020),(312,11879702568),(315,11879686184),(317,11879456808),(323,56630687809596),(324,25300836369),(325,21475860539),(326,12282388532),(327,12550823988),(328,828760198978109492),(330,127008761045032),(331,1612442605139566599),(332,846777896961998900),(334,9445773393467258994728),(337,933482960249847199410048057468),(338,8560118003803140194344),(340,436899745416683537),(342,115457027936653155274039340),(343,16712015912),(344,136904835899432),(345,15101255732),(346,178676478173188),(347,31133455853812146300698664),(348,136901614297140),(349,846774597487591476),(350,846777896022474804),(351,101717106917416),(353,57429880105955486069825671),(354,8412548518521824772136),(356,1396172513025081391),(357,12685107252),(358,56630687752233),(361,53329065705489),(364,180325276221481),(370,136351857418281),(372,136901614297128),(374,16980090932),(375,15638241320),(376,114858873898860501151326216),(378,6789226073525979439254),(379,9298194941127789568041),(380,8121040951),(381,262462330902642123870004674578),(383,59848580295409935699730472),(384,15638257704),(385,235851754471441),(386,968374534258720808),(387,1121500773102043188),(388,1121499673590530100),(390,89462429297534701574176774),(398,127008962355240),(399,37480611392548597437677612),(400,6789226065278165745716),(401,8560329705973257527336),(402,1860040528415645746),(403,828760199582089268),(404,828762946817654836),(406,828762948495392820),(408,139102718148660),(413,4464589504026753015849),(414,118208171499572),(417,96724396223262311636418566),(418,126458937704550),(420,6912925751),(421,196819762864198),(422,14020966716627682312237),(428,25636462678),(429,886396201584136531232405209092),(431,8412706204990915739700),(435,8117414167029421744180),(438,125358017388676),(440,563016480989126709),(443,15385134050509878108179),(445,1017933926738911284),(446,1044962121573064870),(450,1031425481684066356),(451,68727597277225),(452,136901479923764),(453,126458200178887),(454,175925887311889),(456,14021110831815758454861),(459,59488632148538429675023304766473256964),(464,130870131146927136015941650),(465,191323345518685),(467,1837526928123871308),(470,1807988108998335414281),(474,968387731620356241),(475,7637807833260030681238),(476,51177813408813617934255669873480155177),(482,936843840987472014),(484,126941195970631135958433804),(486,238047824551956),(489,84632850973182726573981716),(490,66526963597329),(491,139103590686772),(493,56631359037502),(494,136903559790678),(497,13209129821303128768519),(499,1031427681042202664),(501,140754468692020),(504,17181941812),(505,1819630178432098345),(508,990907379896852532),(525,2535563674273743309077527222624264),(531,1044961020786090036),(535,103366442246196),(536,986391683225870484),(537,693278461854838530937993994281),(540,16980049972),(541,216057591799814),(554,13209409044479287631951),(558,10331005444224769753096),(564,1044961019980455988),(570,15827855904980976943130),(572,8523364151436311257238),(573,8191322758108935544991),(575,7969961829217642086441),(578,1026874047126208553),(584,9335083923479846879284),(586,66525151658025),(589,139103053660256),(617,123709488234655),(621,1585447395251560456),(625,712711),(630,216060880781411),(634,855785096552194183),(638,1720576275129262158),(639,139102650925108),(649,127008962355252),(654,563003285842878534),(660,1040455772629491847),(662,1121523865061089332),(664,70126147123818736689381428),(666,120960776290356),(671,1139534415548506271),(677,224855966539780),(683,963870935705747542),(700,1387137825644027909),(705,102815344263220),(707,138555176222816),(708,549499634591391785),(710,716154814057308212),(712,162730472669201),(727,1878068121400131634),(741,49187115171286999790750614256080715780),(742,139103322169532),(743,188023401308247),(745,1135030809477693494),(748,1134975282261442614),(774,15385084510913977376818),(786,25301065790),(787,8301953676907440758934),(788,218254266122244),(790,222652312633348),(793,562200971036788626617604670893749793308716),(796,8389320759),(797,3547445),(798,68725987049532),(805,3252501),(808,3252503),(816,3514649),(817,3547417),(820,3252517),(823,107602810147447198309589033),(824,3350823),(825,923341288442593425),(830,3547433),(831,1769972931565568044),(832,14646976032994075500562),(833,1783483730447679532),(834,14499402080404399087634),(835,1819512527466643500),(836,1842030525603495980),(846,1824016129241759820),(849,1333121018595975206),(852,12282224787),(858,3547447),(866,3547457),(871,3318085),(874,3252551),(880,3514697),(885,13208332683068834127879),(896,986376289995882636),(898,23019364414),(899,1724939137335443543),(903,3911142140323983638604),(907,68726725001276),(917,3416421),(922,5838921781),(923,66527634972710),(928,633896634412146261481529671855),(933,123160269340877),(936,153941761490952),(937,1860053722890649650),(938,8120664112),(943,139103322169492),(947,106390084289540685469958188),(957,3948067158065498464297),(977,1720576276471529550),(980,14020912673427523215380),(994,1008906931979452512),(1010,8120680508),(1015,106390047396052540400025678),(1017,7220787912409933663545093641322532),(1023,222108462866476),(1026,1139537163924217958),(1027,1139533865389334624),(1028,1139536064412590180),(1033,15238055566999353483319),(1045,22951944211),(1048,37782842978067640652111918),(1051,1116972980930379896),(1052,27716411414),(1082,139105000063164),(1086,1711436586065633325),(1088,25636610110),(1089,21475221545),(1091,47833453608968),(1092,3383639),(1097,3416445),(1100,563017030409396301),(1103,1071984270166614182),(1107,188570405363734),(1111,138003475005588),(1114,3383679),(1118,1396182408629723183),(1121,563017030408970281),(1127,21542944830),(1129,57430765657770606170251351),(1132,7139717697535322627802981325979692),(1133,3514721),(1136,25636610158),(1147,25636585527),(1148,25636610103),(1149,227056064061502),(1151,8120680496),(1153,130307430326404),(1158,21475287088),(1159,1860043276791988246),(1160,1387138925356941332),(1161,224853684822022),(1163,32039854985043497118449708),(1166,136904768676024),(1174,68727597539398),(1177,140754468577468),(1178,262474420308376188456381071364),(1187,3449209),(1189,3383655),(1191,25636331582),(1195,25636610095),(1198,18790817814),(1199,8120664119),(1202,208915598770236),(1208,170427993702438),(1214,180333127974920),(1221,34088082022438),(1226,3449129),(1229,1855551774141546556),(1233,139102919516319),(1240,67076719607870),(1241,1333121018059104264),(1247,208915598770268),(1264,188023401275411),(1265,180325276237865),(1272,117658348609669),(1273,544992185599803414),(1278,1720442134710566956),(1283,1139540462862303411),(1285,8523409190731657134287),(1290,234199826416320516),(1291,1783483732595425356),(1297,8389599287),(1298,66525822763076),(1299,6493970066010637697160),(1306,19931783206),(1309,125358352932996),(1315,279253416017051656),(1321,9150553435095270719608),(1326,3449113),(1331,123709958054038),(1333,140754468831420),(1339,69219342092158518741434516),(1340,4095641104608263618604),(1341,828762947890700311),(1343,153935184994309),(1348,71937838568131166416920721),(1350,68727597662268),(1353,8389599294),(1359,127008962560166),(1365,1076461478293684399),(1367,1612349146651205670),(1371,4095636594410358423596),(1374,123315045764145496264917068),(1376,67706413686994432560988223),(1378,139104932864184),(1380,210014103363639),(1383,3173083187703512612868),(1387,170428463505427),(1388,99143944944950097314693188),(1390,234198726703366148),(1391,8187789372),(1394,162730942472228),(1399,1720545485649223727),(1400,8120885303),(1401,1612349146651205719),(1404,194067963502614),(1405,208924121587772),(1406,120960776290325),(1408,8120336392),(1413,210014908588079),(1418,66527366406199),(1421,1860180166660776015),(1423,195720251220004),(1426,1373656166504710220),(1427,1396146124343336982),(1428,688378080897308045903734677522),(1435,53332153065494),(1437,544994935452770340),(1440,8120352776),(1441,1603340847884836932),(1442,3129451),(1444,25636069431),(1445,563016477431971876),(1446,3129403),(1447,208915598762037),(1448,8120352788),(1450,120960709066900),(1451,34087612104721),(1453,1720568579890094159),(1455,1333121018260430853),(1457,8120565807),(1459,47832312872979),(1461,544961945942671368),(1467,23623114831),(1471,7932955736241568268447),(1472,188022595969046),(1474,1040449725315408017),(1483,125908712800453),(1489,127008962699471),(1502,7674633752569565028492),(1504,262474118076966323544475885574),(1507,1711436586065690677),(1510,23623114769),(1516,8388993065),(1524,120960977502356),(1533,118761685827734),(1546,563003285842878486),(1547,68727597809726),(1552,14093857468346309992470),(1555,1387141674270367764),(1556,170427993726998),(1559,12102523333613012975620),(1564,68009715161149554038136982),(1567,176478126530639),(1570,972895731106570390),(1590,136904768757976),(1592,1139538264443338916),(1597,18790662161),(1615,986407080079646870),(1618,1333091880732368901),(1621,1333121018059104261),(1632,139103322169540),(1634,25636487259),(1638,124809335308436),(1639,886453927976544622506294968326),(1646,23623114829),(1652,16711950520),(1655,1002834798520928818214163882005),(1668,1134986279256858705),(1671,262460819745340580137078677510),(1675,1477237308465381417),(1678,1153060608063275196),(1686,10920927384338698674184),(1688,1071984270166999175),(1692,1153051262549614759),(1697,1139536064882180192),(1704,129757876101316),(1706,15238055567003514880087),(1708,193522435891277),(1709,68727597293607),(1713,8560329648241446993975),(1718,1697904892972613687),(1726,7231862348606625349765),(1728,1819512527668027438),(1733,68727597416507),(1743,26642366473),(1744,8264965591174996852832),(1747,1477231810236153864),(1753,9150409306713055330424),(1755,31133566489221897969254408),(1758,136349106503689),(1759,1044962122311000230),(1761,9150598493085333971064),(1765,14094443003379419758654),(1776,9297983259302731743356),(1792,8121065517),(1795,1603336999258103813),(1797,18790645777),(1804,14093861968099525885996),(1809,32038784961280735921094660),(1819,53331682992150),(1828,591804858507077240831853338764),(1831,762603104460526585018107199494),(1840,8120508436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3643168227050d 0x3ac07780f3006e 0x2c4018884d0032 0xba4054808f0c3a) (w 0xb418c802b01d2 0xb623580508033 0x208c018c0bb024d 0x5a01bc7351042)) (q (w 0x2a400c803700ee 0x2b200bc02b0002 0x401b8017059a 0xac0548019039e) (w 0x19640e58156802f 0x138c59b895d1c6e 0x57404a8064806f 0x47400883ef0afa))) (q (q (w 0x25c10a81430e96 0xb4c3cc814f04e6 0x724354885502e6 0x81410687b50072) (w 0x12c401b820301d6 0x5c00585f30c2e 0x2a400c885f098e 0xfca005c02b0002)) (q (w 0x3bc1d3862d187e 0x122c0b880b30a96 0x21940968319091a 0x217c00c84e30016) (w 0x2e054802b0002 0x1ed400bc1510059 0x4005884b0c3a 0xcac01c400b8056)))) (q (q (q (w 0xac30b84b114d6 0x2d1201bc0190abe 0xe62a285470e0e 0x5c3d940318062) (w 0xc401b8849007b 0x185c05480190016 0x20404340378056 0x1cf43148d170b9e)) (q (w 0x69c06c86e30e16 0x36dc0648b670742 0x64038803702e6 0xde00580a906ea) (w 0x14601880710155 0x158c0418e490b31 0x161a036c20504f2 0xc4015803700a2))) (q (q (w 0xde05480190016 0x21343bd80d310ad 0x641ba8031006e 0x2e00580a90056) (w 0x5a00cc1530059 0xcbc38240178c3a 0x18b46c0895e8057 0x1141cf402d8356)) (q (w 0x1b843b2866300c6 0x109423d40318ec6 0x126024804a806f 0x122025c3710015) (w 0xd7424a82d907be 0x2d0406a84b116aa 0x171c3b186e11cc2 0x2c403808900e2))))) (q (q (q (q (w 0x2b6401086d68093 0x14640288648043 0x1254075836f17f5 0x330406a835d0222) (w 0x1de03884650ebe 0x1ad461480ed03a1 0x18c03480048103 0x1631d8663022a)) (q (w 0x21e53384a50201 0x207a047c2b5185d 0x23a04ac821017e 0x91460b408f821a) (w 0x24b43d48a79122e 0x252c444825b0b9e 0x2a6005823906ea 0x214a055c2f90015))) (q (q (w 0x2b63b188db179a 0x2c64d1801d0021 0x198c3d589a307a5 0x2e1405840b38eca) (w 0xf543c787ab029e 0x3542588b5506ba 0x206c41488210166 0x2c2e480ab103a)) (q (w 0x5425d82a28157 0x10942e68a0b0f7a 0x5600585c908ca 0xd3a058c249108d) (w 0xd1400a8337061e 0x2c2e487650d8a 0x9200ac0ab0162 0x6c41440259346)))) (q (q (q (w 0x5605580151036 0x1ed40688bcd0f31 0x1d8c46d884b10ca 0x1e12055c00b0b92) (w 0x5840e6827700fa 0x3ac567809102d2 0x2d4402f806300d2 0x18ec3318e0b022a)) (q (w 0xb0400585c90eca 0x6bc1ce40b38602 0x13f450b40b98226 0x101405c8d9f0e92) (w 0x75c1ae8b770042 0x198c05980d901ae 0x1b843ac88b50eca 0xb042e4876311b6))) (q (q (w 0x2b046e540218016 0x4450386090242 0x1f44d1832b0ace 0x12c401087b10206) (w 0x2c2e48759116a 0xc040dd837d084a 0x1c0400840218156 0x53c06a8083003a)) (q (w 0x1ef4059810300fa 0xdf401080ad0f42 0x172405583010376 0x1e4a00ec00b002a) (w 0x111c0a2835d07aa 0x1ebc05984b101aa 0x20ec02888470016 0x542df801d08da)))))) (q (q (q (q (q (w 0x6c2ec401d8016 0x5400e82c1098e 0x75c0188e4e802b 0x34741ae8401061e) (w 0xa5414e859f0b6e 0x80c11e82710af6 0x9c30d883d0956 0xd141808015108e)) (q (w 0x17243b2863b003a 0x1d6445a83590016 0x355200ac00b0b92 0x14439a88290376) (w 0x2c2e287590892 0x112402883010112 0x208200ac00b002a 0x217c005801503c2))) (q (q (w 0x35c1b280b88037 0x29fc26d801d8d9e 0x1b1403883f31cc2 0x236c37087650cc6) (w 0x217c00585c70ec6 0x244049402189e6 0x2154018c6a302e6 0x1b1400d82c10042)) (q (w 0x1d9431d867d0cc6 0x217c00580150b8e 0x6c1a2884a8037 0x6741b78a9e8037) (w 0x5a41ae81db092a 0x1c42af81d91aa2 0x862e387650cfa 0x19ba049c1e10015)))) (q (q (q (w 0x207a055c5430a8e 0x198c36280930062 0x2ac3b2863b0cfa 0x2c2e3875b0e56) (w 0x29fc2e54031802a 0x19f4351866300e2 0x1d9431d81730122 0x74048c00b0b8e)) (q (w 0xfcc7308a7f09b6 0x1d9433186c500e2 0x2ac3b188db0dc2 0x171c3ad872b0042) (w 0xc402482c10016 0x6c00580150042 0x1d943318076803b 0x1eba010c00b0b8e))) (q (q (w 0x9842bd87931512 0x34b410181bd0b22 0x20f440d84a302e6 0x186c01080270162) (w 0x19f4038801b003a 0x2c00a85c70eca 0xfc01b81c68037 0x15ec3de83810296)) (q (w 0x285c54f85210daa 0x11bc1b783df080a 0xd745cb849505b2 0x14ac092812f0466) (w 0x1d8c3708ba309de 0x214c432886b0b8e 0x2c00a801b108e 0x21ac0f08828803b))))) (q (q (q (q (w 0x242010c0150016 0x7442e80210582 0x20200ec01b002a 0x18ec41482810af2) (w 0xb042e9402190d6 0x1d9400d801d0042 0x6e00580150b8e 0x18473080d70685)) (q (w 0x171c3b286630d8a 0x6c00a80e70016 0x6e0a680158016 0x207200ec7490f45) (w 0x2c00d81e706e2 0x79c1b84021802a 0x2892018c00b0582 0x168427b836f0802))) (q (q (w 0x9dc5a5832302c6 0x1f413f85b9042e 0x154c1e3810316fe 0x2f1c546832f0f62) (w 0xc6431283390666 0x20ec18081bb0c3e 0x16fc01080311096 0x224c00a85e10be6)) (q (w 0xc600585c50eb6 0x17845858d5b16d5 0x2c2e28759116a 0xf1c13f83b8806f) (w 0xb94546832f05ba 0xc643128333178e 0x17842df87b10206 0x1d6c44987650c76)))) (q (q (q (w 0x2c03880370b8a 0x12c41d80150096 0xc401082c103ce 0x31ec3c74021802a) (w 0x134c533841901d6 0x1d9433187ab0976 0x6c40d800b0b8a 0x367c3a8401b8042)) (q (w 0x1a0c13f828505c6 0x18ec33187a90542 0x17143ad88930eca 0xcbc1998afd0016) (w 0x109423281bb0c4a 0x84416084c7032a 0x1d943628759116a 0xc6454684890b8a))) (q (q (w 0xc616081e70016 0x367c72780450739 0x1a0c0b1828509ee 0x198c3d482a1054e) (w 0x8443b186e10c76 0x1d6445a87650d8a 0x224c2f08bc7078e 0xc6454685c50eb6)) (q (w 0x31c03e403f8016 0x116180831d027e 0x1c5424783a513f9 0x11441e887d0d12) (w 0x20fc3d786250666 0x2a3410883c70062 0xb040f38319178e 0x1b1400a85e10036))))))) (q (q (q (q (q (q (w 0x22d43ad88930eca 0x131c00585c50eb2 0x2440b140218042 0x189454683c70666) (w 0x6c1608319178e 0x8403882f1006e 0x1d9433e80150bc2 0x2c2e2875b1126)) (q (w 0x862a288e08037 0xc631d8239007d 0xfc67781410ffd 0x18ec36286250666) (w 0x2d3c3ac88890eca 0x2f1c18c8a8d078e 0x17143ad88930bc2 0x6c5a7804b0016))) (q (q (w 0x2c2e2875b1126 0x93c3414015802a 0x244461382210622 0x1ad43b08281048e) (w 0x22d41ac894b0c76 0x2c2e087650eb2 0x2abc30688fe8037 0x1a3c0be826d09d6)) (q (w 0x1a0c33f8d0f0cd2 0x2945b140378016 0xda022c00b007f 0x2b3c18882850182) (w 0xd6431d875b000a 0x198c087801b1c16 0x1a40318765079a 0x252c45a80451602)))) (q (q (q (w 0x5400585c10eb2 0x364140802c800b 0x252c45a804501ae 0x6e00585c10eb2) (w 0x2e41cb86cf06c9 0xeb419987ff09b6 0x1d9433187550fca 0x3643b188db0dc2)) (q (w 0x6c4a5804501ae 0x17043ac88b506b2 0xa5c617402d8016 0x1b3c3168d9f06f2) (w 0xc446c080378d06 0x1b843b28663005a 0x35c06c83590ec6 0x1d644a588b5008a))) (q (q (w 0x1332016c00b0b82 0x10ec3358ccf072a 0x236c3ac894b00c6 0x11600585c10ec6) (w 0x16ac022835b0225 0xc5c3aa8219053e 0x18ec331801b005a 0x35c06c83590eca)) (q (w 0x17043ac894b116a 0x388c1a7401b8016 0xa041238337008e 0x30ba016c0d701b2) (w 0x116367862d06f2 0xccc3ff83ad072e 0x1b141a783530672 0x1d644a587650cc6))))) (q (q (q (q (w 0x11e2e087630dc2 0x12606b80d90016 0x1d9433180370d0d 0x1d8c37087591296) (w 0x252c01f80378b82 0x2c2e08759116a 0xd64024803f8622 0x2c2e08759116a)) (q (w 0x332024c0d701b2 0xe4c1ca83c908ea 0x44c1d18ccf022e 0x2b3c38a866b0cca) (w 0x1d8c489843b0c52 0x252c3b28663128e 0x36400585c10eb2 0xde41f1404b81ae))) (q (q (w 0x169c2d585ad0096 0x380410c821d053e 0xd64016866306a6 0x18ec3ac894b116a) (w 0xc5c0ff87610d6a 0x2c2e087650d8a 0x54002801b0092 0x17040188764800b)) (q (w 0xa2c01b401b8016 0x22d412a87650d8a 0x35c06c85c10eb2 0x18ec0a0800b0036) (w 0x1d6c44987650d8a 0x1d6445a8359000a 0x1600a800b0b82 0x1fba00dc08910a5)))) (q (q (q (w 0x20a2016c4cb16ee 0x189c17f40318246 0x2140e48de100ca 0x1064006808300fe) (w 0x1ef43d086a904f6 0xb400d80310112 0x18ec33180a91c16 0x236c3ad88930eca)) (q (w 0x2c542e784490ec6 0x252c1ba834b1112 0x3600585c10eb2 0xde005803f008d) (w 0x2cec2d6808f13e5 0x38041a98219053e 0x18ec3628037062e 0x27843b186e10eca))) (q (q (w 0xdd41a580d91112 0x2c2e087591296 0x1600a8005001a 0x2c0d287370675) (w 0x14730800a801b 0x1a1c3518044806f 0x1b843b2867d126a 0x1c400585c10ec6)) (q (w 0x1f9201fc0d701b2 0x11600583110666 0xfc0b5826715c9 0x340d081e7008a) (w 0x22d44a587650cfa 0x1c400585c10eb2 0x360028015006e 0xef433185cf0865)))))) (q (q (q (q (q (w 0x278c22a87651a2e 0xd2c44487630dc2 0x17043ac894b06ea 0x54002800d0016) (w 0x2e0728064800b 0x84419983c70c65 0x22d45498965151a 0x562468abc801b)) (q (w 0xde0d885551685 0x1b843ac88b500dd 0xedc0aa403f8ec6 0x26420883c50392) (w 0x10c43398010808b 0x7241618064808f 0x474380808300fe 0x333453b40498d52))) (q (q (w 0x1242618b97042a 0x173c53c4049824a 0xbb443a404b95e6 0x14444be4063800a) (w 0x25c40f183ad1592 0x9fc2dc8aef063e 0xaec486803515ae 0x1b1435a88b50dc2)) (q (w 0x1d943ac8763061e 0xcdc43585c10fca 0xdea01ac0050312 0x2e5c0aa8069800a) (w 0x144c5d1829503c6 0xd2037c00509de 0x211c037886500b6 0x14a44324035800a)))) (q (q (q (w 0x1940aa814f008e 0x64c14787a1041e 0x5e40bd8169031e 0x1b1433e82bd0532) (w 0x1f943b2830f067a 0x39840fa85c701aa 0xb0419b87bd006a 0xd600288470b7e)) (q (w 0x7041da809f02bd 0x1e8403bc0050206 0x398414480d501f6 0xd4414818b0b92) (w 0x52201ac005108e 0x3d406283370086 0x236c2e7802c8087 0x17043ac87631112))) (q (q (w 0x704224805110d6 0x112443580430062 0x211a016c005006a 0x1401688530566) (w 0x2c546b18050805b 0xb419b844905de 0xb40f482f6806b 0x29ea01ac0350582)) (q (w 0x3841a78b510372 0xf9c117830f01aa 0x17243b286c5057e 0xb422480350062) (w 0xa4047407d800a 0x345c73083750226 0x1b843b2866300e2 0x1f403fc5c90ec6))))) (q (q (q (q (w 0xd401881c100a2 0x14279802d0892 0x31c42d88062805b 0x140c4855f05de) (w 0xa03ec02d006b 0x1413881b500e6 0xcc42dd82ba8007 0x1ce002805b05da)) (q (w 0x192040c1f50871 0x52c23d8059067a 0xa340e4842506d6 0x124427f8059800a) (w 0x20e07d8005051a 0x35404180050101 0xb403e85bf1cc2 0xb040404083800a))) (q (q (w 0x12c445780628103 0x1f473080d500c7 0x20c236802d0abe 0x20ea03ec4c70b7e) (w 0x224041807d004e 0x14c0c84027805a 0xf640fe402d800a 0x31140a5813d0022)) (q (w 0x3ac64f80cf03f6 0x100468482610f7a 0x1c423f898b148e 0x119c01681a5084a) (w 0x21bc2c3800110ca 0x74a03ec337004e 0xa3415c81d50026 0x119c016807d1052)))) (q (q (q (w 0x1f6002802710de 0xfc2041c4670059 0xd403e408f800a 0xd4040807c806b) (w 0x1643dd4035800a 0x1f402d84ff02b6 0x9c01a8827051a 0x119c1984035800a)) (q (w 0x1403e8425006a 0x1402d8062806b 0x131c236855f00c7 0x1f6013886f006a) (w 0x21bc03e83d710a1 0x382013c005004e 0xf9c117800f0372 0xac40298189051a))) (q (q (w 0xd24432400f800a 0x3c414800100fb 0x3e01380350012 0xbd4040c43d084d) (w 0x3ac19683290123 0xdd403888870f7a 0xae400785370a5a 0xd400483491052)) (q (w 0x14013800110ca 0xd6002807a801f 0x1632007c00f004e 0x1d46be4027800a) (w 0x554001806506d6 0xcf42c1814f00da 0x14177818900b6 0x70c06e82908007)))))))) (q (q (q (q (q (q (q (w 0x1d642082f880db 0x3a03dc639001d 0xa405140939446 0x36f42048e0b142a) (w 0x3c43dd80030f3e 0xa6002809300de 0x44c6de80030f75 0xa6049806f0052)) (q (w 0x253c145834d11b1 0x22d4361872504aa 0x196433086631126 0xcdc43380290cb6) (w 0x1bc43185e101b6 0x20c2014c093001e 0x9544a7834f1ab2 0x198c45a86c30e4a))) (q (q (w 0x178406d86590cc2 0x17cc30f80288133 0xacc0498851001e 0x1ec0028093108a) (w 0x1b6002806c8053 0x305c6c5803f156d 0x5fc0d2819f058e 0xe1c0388e611682)) (q (w 0x142e187650cfa 0xfe014800f09e6 0x24e38781b11b4d 0x82c1e081b105b1) (w 0x27e2f089bf044a 0x5fa051c0050619 0x2645238115146a 0x1419b8071034a)))) (q (q (q (w 0x20dc281806c8133 0x15ec6df8d311a72 0x11a40348be902aa 0x144c295806b024a) (w 0x26443184ef1746 0x3c2f984f30c3e 0xacc428805b10ce 0xa416081f5007e)) (q (w 0x1ec01f8845000a 0x19c40b381f68053 0x255c01080150916 0x23841c884cb16ee) (w 0x1d6445a875b1126 0xfe2f0876311b6 0x173c496828b122d 0x22243b286c504b6))) (q (q (w 0xdd410985c50eb2 0x1e3c037800280d3 0x187c5ad87ab013a 0x178440e88230be6) (w 0x236c3ac88b51036 0x3c01485c50ec6 0xfe01f85c48007 0xa4001881d001e)) (q (w 0x220c14587668007 0x1d943628823070e 0xc2e2876311b6 0xe014800f103a) (w 0xc00282b31035 0xc6c09a406b8052 0x1d6c44985cf00d2 0x1be2e287591112))))) (q (q (q (q (w 0x15ec187889f0575 0x154c0aa8965036e 0x13cc4108095063a 0x62402d8583001e) (w 0x208c037800505de 0x3c2e2875b1126 0x3c2e284c70336 0x1ac00284a500b6)) (q (w 0x27a037c0030052 0x1b843ad88930126 0x178403885c50ec6 0x13b434283248127) (w 0x1e8c4fe8747044a 0x24c2e7882b169a 0x208c27985e10336 0x22243ad8893098e))) (q (q (w 0x3c2e28759116a 0x1bc00284a500b6 0xe014806b0006 0x7cc152822909e9) (w 0x1ae00281b9057e 0x1415f805b045d 0x192c3288b2880df 0xa2c5a08683017a)) (q (w 0x79c73083871106 0x1c42e487650d8a 0x1bc0078095800a 0x19204fc0290006) (w 0x21c0ee80fd020a 0x1e402e408788ca 0x6fc04d838b008e 0x4c408d815502b2)))) (q (q (q (w 0x3fc0a884a500b6 0xa2c5e0405d800a 0x2b740518ca5047e 0x1fc077800510be) (w 0x398403083870226 0x1d9433e86630d8a 0x13cc0e080710b86 0xc014806f013e)) (q (w 0x1aa001c005001e 0x1b41c2883705de 0xa340c482bf07ce 0x140018029104e) (w 0x1e7c12982a880df 0xc3c3dd807700b2 0x2144212806f0576 0x209c146815b010e))) (q (q (w 0x1402d80290006 0x1224181867a80f3 0x1643cf8b550b22 0x1e40b487bb00ee) (w 0x1bc146805b02b6 0xa4413808710a2 0xc42280050006 0x114139804080b3)) (q (w 0x56c01380490392 0x15bc075814f00b6 0xa340f8888701be 0x1eec00784c70892) (w 0x209c0e0886306ea 0x1bc03880590052 0x20da013c0050006 0x1294146805d06ce)))))) (q (q (q (q (q (w 0x10600281510d52 0x30e40a3811f0499 0x16c02a8151094a 0x10744874045800a) (w 0x44c1b583f90cb2 0x28402280eb1b66 0x1540e48dc30082 0xa3402d815b094a)) (q (w 0x1bc03881c110c6 0xa441380590892 0x14001802710a2 0x492001c0030f76) (w 0x109429a833d015e 0x15142c44027800a 0x1ed2014c5e10132 0x1ec2020c029004e))) (q (q (w 0x1eaa020c041004e 0x42798041004e 0xc23381dd0106 0x9e00282b3001e) (w 0x20ea016c02d0005 0x13cc29b802918da 0xc000883f001e 0x106013881b005a)) (q (w 0x3c2f0833715bd 0x14c1588531061e 0xc020881b0312 0x20ec0148005004e) (w 0x206c41f804108d6 0x400784f3004e 0x9c402740278006 0x19400280a10596)))) (q (q (q (w 0xb4036853108d2 0xc0c480530562 0x1ec0134029800a 0x2b7c0b687fe805b) (w 0x1a741d3854b0272 0x14740f688870ae6 0xdd403881f101b6 0x5c40e40418bc2)) (q (w 0x208441187ab0082 0xa4013800f0002 0x192013c003005a 0x6241f3806d00d6) (w 0xc15c828d070a 0x155c1944029800a 0x102016c00500b6 0x2474014802d0072))) (q (q (w 0xae414683850a6e 0x140078003004e 0x38dc20281328073 0x1ed2022cc1512ba) (w 0x3ac19683290122 0x3c0168039008a 0x247414683850002 0x14dc014852d0572)) (q (w 0x3e00280270006 0xc1c19480810391 0x33a429687b11b42 0xae414683850a6e) (w 0x1400780270006 0x3e00282908007 0xaea013c0050531 0x1415e4029800a))))) (q (q (q (q (w 0xe6002805a805b 0x38a022c00501b9 0x141464049800a 0x156002828e809f) (w 0xc2202cc00505d9 0x14183405b800a 0x1ae002832080bb 0x8a036c0050141)) (q (w 0x141934023800a 0x1de002832c80df 0x1a0203cc0050661 0x141af407b800a) (w 0x20600282fa80ff 0x2b72041c005063d 0x1450a4087800a 0x26600284848123))) (q (q (w 0xb1204dc0050331 0x14137409f800a 0x29600283888143 0xca2054c00507d5) (w 0x1422e40ab800a 0x2be00282b2815b 0x10ba058c00504a5 0x1427f40b3800a)) (q (w 0x2fe00281088177 0x10e2060c0050a69 0x1415c40c3800a 0x14e00280528193) (w 0x61a066c00501f5 0x1415f40cf800a 0x34e002818081a3 0x22a06bc0050445)))) (q (q (q (w 0x14182408b800a 0x37600281d481b3 0xa2002c00506cd 0x161c43740df82d2) (w 0x38e1ee884481c3 0x3963d587b705f1 0x2d2404140e98f76 0x22d41ac82f88107)) (q (w 0x1d9a076c5c50eb2 0x27406588ff0672 0x1784145887d16b6 0x1d6c44987650d8a) (w 0x1d8c46d8759116a 0x42c3c7409d8b8a 0x2ec03f835d029e 0xc21284b100b2))) (q (q (w 0x1d8c370809d1052 0x3b440f88230b8a 0x26c205dc0030132 0xf6c0d18689002a) (w 0x53c02340cb8bc2 0x994075879f08f2 0x1ad446d8767164e 0x218c44087830f02)) (q (w 0xa2c10d830f0196 0x219c212890d069e 0xc19b885b0072 0x11e2f08337119e) (w 0x12c403f814f03dd 0x164001886f084a 0x2ec413804710de 0x1d4422404781d2))))))) (q (q (q (q (q (q (w 0x20a023c0471036 0x1ad445e8759116a 0x213447f834f0436 0x17143b286c5066e) (w 0x17143ac88b511f2 0x11e023881d10a2 0x1d605980a100c9 0x2643d9809d0199)) (q (w 0x20e00182c103ce 0xb2005c0450015 0xd3c069830f0072 0xb7436282f5065e) (w 0x1714068876500ee 0x13c04181030132 0x33c007402d8006 0x114055400f8092))) (q (q (w 0x3640078a5300ca 0x13c016809901a2 0x1d2016c003008e 0x72417081b900b2) (w 0x126068804f01ae 0x31c024809d108d 0x264068800f0f5e 0x13c0168845107a)) (q (w 0xc02382c103ce 0x11407e80aa805b 0x34406c800f00ca 0x6a43ca4045809e) (w 0x5a40cb8591040a 0xc06a830f0052 0x5a402c80288093 0xd3c560819d03b6)))) (q (q (q (w 0x354362804f0092 0x1c42e287650cfa 0x126a024c7b11cc2 0xa5c5aa819508f2) (w 0x7c05c8acf06ba 0x198c21282c10092 0x1b843ac894b0eca 0x3ac06a85c50ec6)) (q (w 0x39840388b41017a 0xc3d8883b1092 0x7c04a85d8803f 0xb4428883b008a) (w 0x44a00fc0470582 0x19642668351014e 0xcdc41c8af90d76 0x1160698154805b))) (q (q (w 0x247201dc03b032d 0x7c023c2af00a6 0x9fc16487668093 0xc6c35a88db004e) (w 0x1e0c3c0830f0626 0x210402988f915be 0xcdc07180090bc2 0x2600f80390b7e)) (q (w 0x34c06381c900b9 0xb6a011c05b0046 0x8c03681b30682 0x2440d804f0f5e) (w 0x2600f80530092 0x2e16f81b90015 0x11c41d402380d6 0x264004c009003e))))) (q (q (q (q (w 0x74a024c003008f 0x1e0c47b405b81ba 0xcdc0d282cf0d6a 0x324009805a80cb) (w 0x3ac032881d009e 0x4942c38c450bc2 0x109423380c100f2 0x4024884b0b7e)) (q (w 0x20ea004c009003e 0x260018009008e 0x2c92009c0e70085 0x9b466e8b8107c2) (w 0x90c57c88a7099a 0xcdc0a4802d0436 0x3d443380c503d6 0xb8200fc00915e2))) (q (q (w 0xb606881b30682 0x3c0668de10045 0xc4068804f0112 0x34406140438892) (w 0x7c021886f104e 0xfc00440438012 0x1d0201fc043003e 0x11b422389031476)) (q (w 0x9c4187863d0912 0x3c01c809b004e 0x34402780090892 0x187c01f88270006) (w 0x7e00f80430be6 0x400480c300f9 0x33201fc01f00a6 0x234c027809b0682)))) (q (q (q (w 0x21744148865009e 0x30c00180530002 0x7c01f800900a6 0x10e31c8008807f) (w 0xac16d4047807e 0x26c07581b308a2 0x207c02780ab06ea 0xae001803910aa)) (q (w 0x166c0b385531335 0x54200856f0ce2 0x13ac06d82b703e2 0x18f42f088231042) (w 0x2c42a980068093 0xd040268717017e 0x2aac16d81f9065e 0x18f402480ab0366))) (q (q (w 0x26c0138271061e 0xc0158039001e 0x7c428e813a800f 0x208405b83750092) (w 0x2264003804f00aa 0xabc02980010056 0xfc00f80090bc2 0x159c01d4007808e)) (q (w 0x12c40318073088e 0x30c437401f8006 0x4e160801303ea 0x112c288816f0101) (w 0x107c4a78cc5064a 0x13ac3ac88b51112 0x2adc65586288057 0x179c662802b003a)))))) (q (q (q (q (q (w 0x2d3458d84cb03be 0x236c44180611056 0x198c33e8889116a 0x1d943ac87630d8a) (w 0x21bc42e886b0b8a 0x11b400f401d8006 0x24224801d0072 0x4e00380090026)) (q (w 0x22d44ab83870389 0x1d8c46d83910eb2 0x17143ad88930bc2 0x17143ac88b50042) (w 0x4e400a8106803b 0x10420d818d0626 0x216c4618bd900e2 0x242f0801d10ce))) (q (q (w 0x4e00980070006 0x196200ac08d0011 0x234c056832f11f6 0x13c0648071019a) (w 0x442e88651052 0x2400a80350006 0x208200ac013000e 0x7631c88230082)) (q (w 0x289c3cd80410f31 0xcbc16d825104ae 0x27c4019802f01f2 0xc3c0cb80eb15be) (w 0x26c013806f0156 0x13c0648039014a 0x1c0048449003a 0x542f080130002)))) (q (q (q (w 0x202442e40078006 0x2142009c00310b6 0x214c004801b006a 0x2bc40044015800e) (w 0x3c6d080228037 0x1c02787b101a2 0x16bc20f87f2803b 0x18b403d817516be)) (q (w 0xddc5a8401f8e56 0x96c00f80ef0842 0x18433e875909d6 0x220c34186870cc6) (w 0x17843ad889310fa 0x1b14145884d1092 0x2400385c50eca 0x3bc4ae40218006))) (q (q (w 0x28c03381148047 0x845e080230c5a 0x7444180610d0e 0x21f400d881d0516) (w 0x1b14331867d1126 0x21242e287650eb6 0x1c00a85e1109a 0x5200dc0030012)) (q (w 0x2c055401d8086 0x1c00787c5009e 0x2202005c0c9009e 0x22d4075805d065e) (w 0x241ba888908a2 0x2600380011096 0x2432c80ad0f61 0x2074064800b00e2))))) (q (q (q (q (w 0x5400d8851003a 0x350c0124007800e 0x1c3d98003098e 0xc42e8003107a) (w 0x14c166881e8013 0x456288550192 0x217400484490026 0x1a004c003000e)) (q (w 0x2bc41e400b815e 0x18e4009c003000e 0x79401640158012 0x13c007809b0d52) (w 0xc40f809f001f 0x66c15680928037 0x6c1c38069001a 0x1ecc00a84a50072))) (q (q (w 0x1b140038857098e 0x22d43ad88930eca 0x17143b186e10eb2 0x2600180090026) (w 0x216c003861d0079 0x1eba004c0030012 0x2a449980110a7e 0x1c30d84ab00b2)) (q (w 0x8da008c00b108e 0x2d0447f805f04c2 0xb6c19782df01d6 0x4e02780d10376) (w 0x1ebc04a80d1001d 0x2c076881b0022 0x5c00587ae8023 0x1c0058011108a)))) (q (q (q (w 0x14418088128017 0x30841678d6d0a22 0x112401880f5066e 0x1d6445a87650d6a) (w 0x56578800a8023 0x2c01b85cf1c31 0x6e00485e110fa 0x46c01482950089)) (q (w 0x1fc09885bb0b6e 0x6c0068821061e 0x1c01c8151094a 0x1cac3b286c50016) (w 0x1b843ac88b51112 0x224c2f0887d0ec6 0x208c00485c50eb6 0x4400dc0150006))) (q (q (w 0x344072800b0b8a 0x4400780cc803b 0x1d4a008c00b0b8a 0x1a0c20f882b00f6) (w 0xdc12a825b122e 0x4c14587b509d6 0x1d9436280e50f6e 0x1d6445a88890e56)) (q (w 0x224c2f0887d002a 0x2400585c50eb6 0x4c007801b0027 0x23a008c01d0022) (w 0x18e443740138c36 0x209c003800b0026 0x38200dc01101a2 0x18e400384c70026))))))))) (q (q (q (q (q (w 0x1eea009c00b0022 0x6c0098827001e 0x381c043400f8022 0x1cac2758e6113c2) (w 0x1843ac88890eb6 0x242e187650cc6 0x2d345e040118016 0x2d044d980ef0146)) (q (w 0x22d433e8e6100e2 0x18416080e70eb2 0x1d9436288830cc6 0x4400580090b86) (w 0x4457880308023 0x7a008c00b0892 0x19f4275825b1056 0x1d64444875b0eca))) (q (q (w 0x2c2f080090b86 0x2c02009c6870d06 0x6e31480670146 0x1d644a588890095) (w 0x1cac44985e1006e 0x2400585c30eb6 0x2f04011801a803b 0x198c030867d0d06)) (q (w 0x37a00dc5c30eca 0x6c57d8b1f061e 0x1d6c449872b0072 0x220c145801d0b86) (w 0x17cc3b286c5009e 0x1d6c44985e110fa 0x5400580090b86 0x9545a680128037)))) (q (q (q (w 0x1d6445a894b0dd6 0x1d6c44985e110fa 0x208c00580090b86 0x16ec03f4013802a) (w 0x341878027003b 0x1c0a884a50072 0x1b843b286c50eb2 0x224c2f0887d0ec6)) (q (w 0x2400585c30eb6 0x7d400980031046 0x4400a801b01ca 0x8c40cb400d801e) (w 0xe409b80050052 0x343dd40058006 0x1b400e809a8023 0x65c04540138006))) (q (q (w 0x2ef40ae808506da 0x4c102820d012e 0xe45ab879f0832 0x440018151094a) (w 0x3c003833703ea 0x2c006882701ea 0x31ec03080908007 0x1afc4ca8a5d16be)) (q (w 0x4e135838d00ae 0x4c3cf84190251 0x14187806d0682 0x240278151094a) (w 0x1c008800f0016 0x2d2001c003001a 0x1600380030c3a 0x2d5c3cc80190f69))))) (q (w 0x407a8337059a 0x1eaa000c0070c3a 0xc0058001002e 0x33a2000c005000e) (w 0x400180070192 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h47 h52 h58 h59 h63 h64 h78 h96 h100 h106 h120 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4031,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1057 21),Z2011,Z3187⟩,⟨Z286,(R u57 Z1239 57),(R u101 Z2316 101),Z3519⟩,⟨Z556,(R u85 Z1481 85),Z2583,Z3716⟩,⟨Z920,(R Z1791 u33 33),(R Z2858 u127 127),Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4058,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),(R u57 Z2080 57),Z3317⟩,⟨(R Z349 u69 69),(R (R Z1311 u28 28) u58 58),(R u106 Z2366 106),Z3564⟩,⟨Z660,(R u78 Z1532 78),(R Z2641 u123 123),Z3762⟩,⟨Z943,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 Z2911 120),Z3916⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4127,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),(R (R u106 Z2166 106) u122 122),Z3385⟩,⟨(R u1 Z421 1),Z1341,Z2426,Z3617⟩,⟨Z765,Z1596,Z2700,Z3813⟩,⟨Z980,(R u37 Z1908 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4149,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1182,(R Z2221 u123 123),Z3437⟩,⟨(R u106 Z495 106),(R Z1392 u123 123),Z2484,Z3658⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1725 36),(R u120 Z2791 120),Z3862⟩,⟨Z1016,(R u37 Z1961 37),(R u63 (R u57 Z3106 57) 63),Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4040,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1064 85),(R u36 Z2029 36),(R Z3209 u122 122)⟩,⟨(R u78 Z290 78),(R u57 Z1251 57),Z2329,Z3525⟩,⟨(R Z560 u76 76),(R u85 Z1490 85),(R Z2591 u122 122),Z3722⟩,⟨Z924,Z1811,(R u120 Z2894 120),Z3899⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4063,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),(R u121 (R u106 Z2100 106) 121),Z3322⟩,⟨(R Z374 u16 16),Z1315,(R u78 Z2370 78),Z3570⟩,⟨(R u78 Z705 78),(R u78 Z1545 78),(R Z2646 u123 123),Z3775⟩,⟨Z954,(R u101 Z1889 101),(R u57 Z2926 57),(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4133,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),Z2170,Z3412⟩,⟨(R u65 Z441 65),(R (R Z1363 u28 28) u59 59),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3632⟩,⟨Z774,(R (R Z1604 u96 96) u127 127),(R u37 (R u21 Z2720 21) 37),Z3821⟩,⟨Z984,Z1931,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3986⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4157,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u32 Z1196 32),Z2255,Z3491⟩,⟨(R u106 Z505 106),Z1429,Z2488,Z3665⟩,⟨Z883,(R u106 Z1756 106),(R u120 Z2795 120),Z3868⟩,⟨Z1022,(R u37 Z1974 37),(R u63 (R u57 Z3118 57) 63),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1069 85),(R u120 Z2047 120),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R (R Z326 u5 5) u15 15),(R u121 Z1271 121),(R (R Z2352 u14 14) u42 42),Z3547⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u32 Z1501 32),Z2613,Z3746⟩,⟨Z928,(R u36 Z1819 36),(R u120 Z2901 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4090,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R u106 Z2144 106),Z3327⟩,⟨Z400,Z1326,(R u106 (R u78 Z2374 78) 106),Z3577⟩,⟨(R u78 Z720 78),(R u32 Z1554 32),(R u120 Z2678 120),Z3782⟩,⟨Z962,(R u101 Z1894 101),(R u121 Z2939 121),(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3425⟩,⟨(R u65 Z449 65),Z1369,Z2465,Z3641⟩,⟨(R u78 Z807 78),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨Z990,(R u101 Z1936 101),Z3097,Z3998⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u120 Z1215 120),(R u37 Z2281 37),Z3506⟩,⟨(R u12 Z520 12),(R (R Z1445 u76 76) u96 96),Z2537,Z3674⟩,⟨Z897,(R u36 Z1770 36),(R u63 Z2823 63),Z3876⟩,⟨Z1033,(R u101 Z1987 101),(R Z3155 u127 127),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1077 21),(R u120 Z2057 120),Z3302⟩,⟨Z335,Z1282,(R u78 Z2359 78),Z3555⟩,⟨(R u78 Z645 78),(R u32 Z1513 32),(R (R Z2619 u52 52) u59 59),Z3758⟩,⟨Z933,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 Z2907 120),Z3911⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R u106 Z2154 106),Z3337⟩,⟨Z404,(R Z1337 u122 122),Z2413,Z3613⟩,⟨Z753,(R u63 (R u32 Z1562 32) 63),(R u120 Z2686 120),Z3787⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121),(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4143,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),Z2214,Z3432⟩,⟨(R u12 Z473 12),Z1384,Z2478,Z3652⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),Z2773,Z3858⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1940 101),(R (R Z3101 u122 122) u123 123),Z4002⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u120 Z1224 120),(R u101 Z2307 101),Z3512⟩,⟨Z550,(R u21 Z1456 21),(R (R Z2562 u52 52) u58 58),Z3691⟩,⟨Z903,(R u36 Z1775 36),(R u120 Z2838 120),Z3880⟩,⟨Z1040,(R u101 Z1997 101),(R (R Z3179 u58 58) u64 64),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4032,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2016 36),(R Z3205 u122 122)⟩,⟨(R u78 Z287 78),(R u57 Z1242 57),(R u101 Z2317 101),Z3521⟩,⟨Z557,(R u85 Z1482 85),Z2586,Z3718⟩,⟨Z921,Z1808,(R u120 Z2887 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4059,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),(R (R Z2086 u33 33) u42 42),Z3318⟩,⟨(R Z352 u69 69),(R (R Z1312 u28 28) u58 58),(R u106 Z2367 106),Z3566⟩,⟨(R Z670 u69 69),(R u78 Z1536 78),(R Z2642 u123 123),Z3763⟩,⟨Z944,(R u37 Z1875 37),(R u57 Z2923 57),(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4128,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1133 21),(R (R u106 Z2167 106) u122 122),Z3388⟩,⟨(R u65 Z434 65),Z1352,(R Z2429 u127 127),Z3618⟩,⟨Z771,(R (R Z1601 u96 96) u127 127),(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨Z981,(R u37 Z1910 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3983⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4151,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u32 Z1187 32),(R Z2222 u123 123),Z3439⟩,⟨(R u78 Z502 78),(R Z1393 u123 123),Z2485,Z3660⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1728 36),(R u120 Z2792 120),Z3863⟩,⟨Z1017,(R u37 Z1962 37),(R u57 Z3111 57),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1065 85),(R Z2035 u56 56),(R Z3210 u122 122)⟩,⟨(R u78 Z291 78),Z1256,Z2332,Z3540⟩,⟨(R Z561 u76 76),(R u85 Z1493 85),(R Z2592 u122 122),Z3724⟩,⟨Z925,(R Z1812 u100 100),(R u120 Z2897 120),Z3900⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),(R u121 Z2102 121),Z3323⟩,⟨(R Z379 u16 16),Z1316,(R u78 Z2371 78),Z3572⟩,⟨(R u78 Z706 78),(R u78 Z1546 78),(R u120 Z2674 120),Z3776⟩,⟨Z956,(R u101 Z1890 101),(R u57 Z2927 57),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4134,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1143 21),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3415⟩,⟨(R u65 Z443 65),(R (R Z1364 u28 28) u59 59),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3635⟩,⟨Z775,(R u32 Z1608 32),(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨Z985,(R u101 Z1932 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3990⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4158,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u32 Z1199 32),(R u106 Z2261 106),Z3500⟩,⟨Z512,Z1435,(R u57 Z2490 57),Z3666⟩,⟨Z894,(R u106 Z1758 106),Z2797,Z3873⟩,⟨Z1026,(R Z1983 u47 47),(R u121 Z3137 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R u120 Z2051 120),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨Z331,(R u121 Z1274 121),(R (R Z2354 u14 14) u42 42),Z3550⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u32 Z1504 32),(R (R Z2615 u52 52) u59 59),Z3747⟩,⟨Z929,(R u36 Z1822 36),(R u120 Z2903 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4093,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R u106 Z2145 106),Z3328⟩,⟨Z401,Z1328,(R u78 Z2375 78),Z3578⟩,⟨(R u78 Z721 78),(R u63 (R u32 Z1557 32) 63),(R u120 Z2680 120),Z3783⟩,⟨Z967,(R u101 Z1895 101),(R u121 Z2940 121),(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),Z2201,Z3427⟩,⟨Z455,Z1372,Z2469,Z3644⟩,⟨Z812,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2753,Z3833⟩,⟨Z995,(R u101 Z1937 101),Z3098,Z3999⟩⟩,⟨⟨Z173,(R u120 Z1218 120),(R u37 Z2284 37),Z3508⟩,⟨(R u12 Z521 12),(R (R Z1446 u76 76) u96 96),Z2541,Z3680⟩,⟨Z898,(R u36 Z1771 36),(R u63 Z2824 63),Z3877⟩,⟨Z1037,(R u101 Z1988 101),Z3158,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),(R Z2059 u100 100),(R u120 Z3304 120)⟩,⟨Z343,Z1288,(R u106 Z2361 106),Z3557⟩,⟨(R u78 Z647 78),(R u32 Z1515 32),Z2630,Z3759⟩,⟨Z934,(R (R u36 Z1840 36) u44 44),(R u120 Z2908 120),Z3912⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4124,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1128,(R u106 Z2156 106),Z3339⟩,⟨Z405,(R Z1338 u122 122),Z2415,Z3614⟩,⟨Z757,(R u63 Z1566 63),Z2688,Z3789⟩,⟨Z971,Z1905,(R u121 Z2944 121),(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4145,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R Z2217 u123 123),Z3433⟩,⟨(R (R Z484 u14 14) u42 42),(R Z1389 u123 123),Z2481,Z3653⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),(R Z2776 u56 56),Z3859⟩,⟨(R (R Z1013 u28 28) u52 52),Z1957,(R (R Z3102 u122 122) u123 123),Z4003⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u120 Z1227 120),(R u101 Z2310 101),Z3514⟩,⟨Z551,(R u21 Z1458 21),(R (R Z2563 u52 52) u58 58),Z3694⟩,⟨Z904,Z1782,(R u120 Z2839 120),Z3881⟩,⟨Z1041,(R u101 Z1998 101),(R (R Z3180 u58 58) u64 64),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4034,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1060 85),(R u36 Z2022 36),(R Z3206 u122 122)⟩,⟨(R u78 Z288 78),(R u57 Z1245 57),(R u101 Z2322 101),Z3522⟩,⟨Z558,(R u85 Z1487 85),(R Z2588 u122 122),Z3719⟩,⟨Z922,Z1809,(R u120 Z2888 120),(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4060,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),(R u121 (R u106 Z2093 106) 121),Z3319⟩,⟨Z353,(R Z1313 u58 58),(R u106 (R u78 Z2368 78) 106),Z3568⟩,⟨(R u78 Z698 78),(R u78 Z1543 78),(R Z2644 u123 123),Z3764⟩,⟨Z945,(R u37 Z1879 37),(R u57 Z2924 57),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),(R (R u106 Z2168 106) u122 122),Z3394⟩,⟨(R u65 Z437 65),Z1355,(R Z2432 u127 127),Z3619⟩,⟨Z772,(R (R Z1602 u96 96) u127 127),(R u37 (R u21 Z2716 21) 37),Z3817⟩,⟨Z982,(R u37 Z1911 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4152,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u32 Z1190 32),(R u106 Z2250 106),Z3445⟩,⟨(R u106 (R u78 Z503 78) 106),Z1422,Z2486,Z3661⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1737 u33 33) u42 42),(R u120 Z2793 120),Z3864⟩,⟨Z1019,(R u37 Z1970 37),(R u57 Z3112 57),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u120 Z2045 120),(R u63 Z3226 63)⟩,⟨(R u78 Z293 78),(R u121 Z1265 121),Z2343,Z3545⟩,⟨(R u12 Z567 12),Z1496,(R Z2593 u122 122),Z3739⟩,⟨Z926,(R Z1813 u100 100),(R u120 Z2898 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4086,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),(R u121 Z2106 121),Z3325⟩,⟨Z388,Z1319,(R u106 Z2372 106),Z3574⟩,⟨(R u78 Z709 78),(R Z1548 u96 96),Z2675,Z3778⟩,⟨Z957,(R u101 Z1891 101),(R u57 Z2928 57),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4135,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3417⟩,⟨(R u65 Z446 65),(R (R Z1365 u28 28) u59 59),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3637⟩,⟨Z776,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3824⟩,⟨Z988,(R u101 Z1933 101),Z3095,Z3992⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4159,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R Z1205 u56 56),(R (R Z2274 u76 76) u100 100),Z3501⟩,⟨(R u12 Z515 12),(R (R Z1441 u76 76) u96 96),(R Z2511 u33 33),Z3668⟩,⟨Z895,(R Z1761 u100 100),Z2804,Z3874⟩,⟨Z1029,(R u101 Z1985 101),(R u121 Z3138 121),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4047,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2052,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨Z332,(R u121 Z1277 121),(R (R Z2355 u14 14) u42 42),Z3551⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1507,(R (R Z2616 u52 52) u59 59),Z3749⟩,⟨Z930,(R u36 Z1825 36),(R u120 Z2904 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4094,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),(R u106 Z2148 106),Z3331⟩,⟨Z402,Z1331,Z2409,Z3579⟩,⟨(R u78 Z722 78),(R u32 Z1558 32),Z2682,Z3784⟩,⟨Z968,(R u101 Z1896 101),(R u121 Z2941 121),(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),Z2203,Z3428⟩,⟨Z459,Z1375,Z2471,Z3645⟩,⟨(R u78 Z818 78),(R u101 (R u65 Z1692 65) 101),Z2770,Z3835⟩,⟨Z1001,(R u101 Z1938 101),(R (R Z3099 u122 122) u123 123),Z4000⟩⟩,⟨⟨Z179,Z1220,(R Z2299 u47 47),Z3509⟩,⟨(R u12 Z522 12),Z1447,Z2551,Z3684⟩,⟨Z899,(R u36 Z1773 36),(R u63 Z2826 63),Z3878⟩,⟨Z1038,(R u101 Z1995 101),Z3166,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4056,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1079 21),Z2064,(R u120 Z3307 120)⟩,⟨Z345,Z1305,(R u106 (R u78 Z2362 78) 106),Z3560⟩,⟨(R u78 Z648 78),Z1518,Z2636,Z3760⟩,⟨Z936,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 Z2909 120),Z3913⟩⟩,⟨⟨⟨Z87,Z4125,Z87,Z87⟩,Z1129,(R u106 Z2158 106),Z3341⟩,⟨(R u1 Z408 1),(R Z1339 u122 122),Z2417,Z3615⟩,⟨Z759,(R u63 Z1571 63),(R u120 Z2691 120),Z3792⟩,⟨Z972,(R u37 Z1906 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3979 u15 15)⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,(R u85 Z1171 85),(R Z2219 u123 123),Z3434⟩,⟨(R u78 Z491 78),(R Z1390 u123 123),Z2482,Z3654⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,(R Z2777 u56 56),Z3860⟩,⟨(R (R Z1014 u28 28) u52 52),Z1958,(R Z3104 u122 122),Z4004⟩⟩,⟨⟨Z247,(R Z1229 u96 96),(R u101 Z2311 101),Z3515⟩,⟨Z554,(R u85 Z1475 85),(R (R Z2565 u52 52) u58 58),Z3697⟩,⟨Z906,Z1783,(R u120 Z2842 120),Z3882⟩,⟨(R u21 Z1044 21),(R u101 Z1999 101),(R (R Z3181 u58 58) u64 64),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4037,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1062 85),Z2026,(R Z3207 u122 122)⟩,⟨Z289,(R u57 Z1248 57),Z2325,Z3524⟩,⟨(R Z559 u76 76),(R u85 Z1488 85),(R Z2589 u122 122),Z3721⟩,⟨Z923,Z1810,(R u120 Z2889 120),Z3898⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4062,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R u121 (R u106 Z2096 106) 121),Z3321⟩,⟨Z372,(R (R Z1314 u28 28) u58 58),Z2369,Z3569⟩,⟨(R u78 Z701 78),Z1544,(R Z2645 u123 123),Z3767⟩,⟨Z946,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2925 57),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1141 21),(R (R u106 Z2169 106) u122 122),Z3395⟩,⟨(R u65 Z440 65),Z1358,Z2435,Z3620⟩,⟨Z773,(R (R Z1603 u96 96) u127 127),(R u37 (R u21 Z2719 21) 37),Z3820⟩,⟨Z983,(R u37 Z1913 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3985⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4156,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u32 Z1193 32),(R u106 Z2252 106),Z3488⟩,⟨(R u106 (R u78 Z504 78) 106),Z1424,Z2487,Z3663⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1755 106),(R u120 Z2794 120),Z3866⟩,⟨Z1020,(R u37 Z1971 37),(R u63 (R u57 Z3117 57) 63),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4043,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),Z2046,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨(R (R Z321 u5 5) u15 15),(R u121 Z1268 121),(R (R Z2351 u14 14) u42 42),Z3546⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1500,Z2594,Z3742⟩,⟨Z927,(R Z1814 u100 100),(R u120 Z2900 120),Z3902⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4088,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),(R u121 Z2109 121),Z3326⟩,⟨Z393,Z1325,(R u106 (R u78 Z2373 78) 106),Z3575⟩,⟨(R u78 Z719 78),Z1553,Z2677,Z3780⟩,⟨Z959,(R u101 Z1892 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4136,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1154,(R (R Z2194 u44 44) u59 59),Z3420⟩,⟨(R u65 Z447 65),(R (R Z1366 u28 28) u59 59),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3639⟩,⟨(R u78 Z805 78),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2745 85) 101),Z3825⟩,⟨Z989,(R u101 Z1934 101),Z3096,Z3997⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4165,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1214,Z2276,Z3505⟩,⟨(R u12 Z516 12),(R (R Z1443 u76 76) u96 96),(R u121 Z2516 121),Z3670⟩,⟨Z896,Z1765,Z2806,Z3875⟩,⟨Z1032,(R u101 Z1986 101),(R u121 Z3150 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4048,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u120 Z2053 120),(R u120 Z3301 120)⟩,⟨Z334,(R u121 Z1280 121),(R u106 Z2356 106),Z3553⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u32 Z1511 32),(R (R Z2618 u52 52) u59 59),Z3756⟩,⟨Z932,(R u36 Z1831 36),(R u120 Z2906 120),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4098,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u106 Z2152 106),Z3333⟩,⟨Z403,(R Z1336 u122 122),Z2412,Z3598⟩,⟨(R u78 Z723 78),(R u63 (R u32 Z1560 32) 63),(R u120 Z2684 120),Z3786⟩,⟨Z969,(R u101 Z1898 101),(R u121 Z2942 121),(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),Z2205,Z3430⟩,⟨(R u12 Z462 12),Z1378,Z2477,Z3651⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),Z2771,Z3854⟩,⟨(R Z1010 u28 28),(R u101 Z1939 101),(R (R Z3100 u122 122) u123 123),Z4001⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u120 Z1221 120),(R u101 Z2304 101),Z3510⟩,⟨(R Z538 u15 15),(R u21 Z1449 21),Z2560,Z3690⟩,⟨Z901,(R u36 Z1774 36),(R Z2829 u56 56),Z3879⟩,⟨Z1039,(R u101 Z1996 101),Z3178,Z4025⟩⟩⟩,⟨⟨⟨⟨Z35,Z4057,Z35,Z35⟩,(R u21 Z1080 21),(R u57 Z2076 57),(R (R Z3313 u96 96) u127 127)⟩,⟨Z346,(R (R Z1310 u28 28) u58 58),(R u78 Z2365 78),Z3563⟩,⟨Z656,(R Z1525 u14 14),Z2639,Z3761⟩,⟨Z941,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 Z2910 120),Z3915⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u21 Z1130 21),(R (R u106 Z2164 106) u122 122),Z3384⟩,⟨(R u1 Z414 1),(R Z1340 u122 122),Z2421,Z3616⟩,⟨Z763,Z1591,(R Z2697 u100 100),Z3810⟩,⟨Z979,(R u37 Z1907 37),Z3052,Z3981⟩⟩,⟨⟨⟨Z141,Z4148,Z141,Z141⟩,Z1180,(R Z2220 u123 123),Z3436⟩,⟨(R u106 (R u78 Z492 78) 106),(R Z1391 u123 123),Z2483,Z3656⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1724 36),(R u120 Z2790 120),Z3861⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1959 37),Z3105,Z4005⟩⟩,⟨⟨(R u78 Z284 78),Z1235,(R u101 Z2313 101),Z3517⟩,⟨Z555,(R u85 Z1478 85),(R (R Z2567 u52 52) u58 58),Z3703⟩,⟨Z908,Z1785,Z2851,Z3883⟩,⟨(R u21 Z1046 21),Z2009,(R (R Z3184 u58 58) u64 64),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
