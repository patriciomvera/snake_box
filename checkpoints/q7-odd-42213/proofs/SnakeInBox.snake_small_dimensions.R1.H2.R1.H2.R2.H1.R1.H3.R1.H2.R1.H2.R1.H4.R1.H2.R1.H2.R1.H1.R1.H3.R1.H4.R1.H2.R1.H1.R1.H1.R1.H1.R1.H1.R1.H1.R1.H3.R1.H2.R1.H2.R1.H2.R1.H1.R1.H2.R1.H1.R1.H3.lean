import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2696086 : Store4 := (node (node (node (node (node (lf 57349) (lf 103366241058964) (lf 909415) (lf 16912728188)) (node (lf 7674638256168252850312) (lf 6912925767) (lf 17249009888) (lf 136353804124246)) (node (lf 123705863954577) (lf 6510223377) (lf 3375425) (lf 123705863954577)) (node (lf 1925293) (lf 1843297) (lf 3457383) (lf 1925293))) (node (node (lf 11074084997) (lf 1531963) (lf 1007715) (lf 1925155)) (node (lf 5838921751) (lf 180325276221448) (lf 3277079) (lf 138553901154406)) (node (lf 55528894275589) (lf 1540282755446358086) (lf 3490121) (lf 55528894275589)) (node (lf 12684992677) (lf 1876069) (lf 3252619) (lf 12684992677))) (node (node (lf 13355786375) (lf 16980091067) (lf 3080313) (lf 138549740404776)) (node (lf 12550660251) (lf 7315628109) (lf 3375401) (lf 12550660251)) (node (lf 56628003282983) (lf 14967087323) (lf 3408215) (lf 56628003282983)) (node (lf 12819226791) (lf 1612349146651181094) (lf 3539325) (lf 12819226791))) (node (node (lf 92368171745412) (lf 1613893) (lf 1711436586065559612) (lf 12214689846)) (node (lf 87421577519247) (lf 7449731087) (lf 3391797) (lf 87421577519247)) (node (lf 1333088032240467976) (lf 1135030266232520908) (lf 3440993) (lf 1333088032240467976)) (node (lf 3691421747) (lf 1958123) (lf 125353990062096) (lf 3691421747)))) (node (node (node (lf 1335429) (lf 170427993702422) (lf 909359) (lf 12080930868)) (node (lf 10134659219) (lf 12027736550504854511622) (lf 3227907) (lf 15033262176)) (node (lf 319523) (lf 114912791199888) (lf 3506497) (lf 319523)) (node (lf 1532067) (lf 1585320401457348640) (lf 3309933) (lf 1532067))) (node (node (lf 13221798021) (lf 12819341499) (lf 811059) (lf 16644333688)) (node (lf 100615985488019) (lf 1925325) (lf 3473689) (lf 16913358972)) (node (lf 99517413531813) (lf 999917878962077846) (lf 3244363) (lf 99517413531813)) (node (lf 15906218125) (lf 1603340847750594596) (lf 3449251) (lf 15906218125))) (node (node (lf 1122313) (lf 16980091053) (lf 17249018089) (lf 123157382692916)) (node (lf 10403094669) (lf 15906480325) (lf 3522857) (lf 10403094669)) (node (lf 56628540137479) (lf 8389369947) (lf 3539287) (lf 56628540137479)) (node (lf 1450033) (lf 136904835916005) (lf 3441023) (lf 1450033))) (node (node (lf 11611021453) (lf 827461) (lf 140754468831452) (lf 14362894422)) (node (lf 122608365592719) (lf 14027448463) (lf 3522869) (lf 122608365592719)) (node (lf 101716705222823) (lf 6510338135) (lf 3539297) (lf 101716705222823)) (node (lf 3691405331) (lf 7315693613) (lf 1294371) (lf 3691405331)))) (node (node (node (lf 1597575) (lf 12819292327) (lf 7449976913) (lf 1597603)) (node (lf 12147925139) (lf 5436399685) (lf 3326211) (lf 126459138850916)) (node (lf 1368227) (lf 5839151123) (lf 3227975) (lf 1368227)) (node (lf 4094042157) (lf 123709890961569) (lf 3408241) (lf 4094042157))) (node (node (lf 2617319431) (lf 4094124085) (lf 2040023) (lf 13087604776)) (node (lf 118209782210711) (lf 1794243) (lf 3178789) (lf 118209782210711)) (node (lf 125906229469349) (lf 16644833497) (lf 3359055) (lf 125906229469349)) (node (lf 7449485359) (lf 129757943210148) (lf 3187075) (lf 7449485359))) (node (node (lf 2751537157) (lf 4094042145) (lf 8389615707) (lf 15772057652)) (node (lf 14832279693) (lf 1695823) (lf 3260715) (lf 14832279693)) (node (lf 100617059377319) (lf 8389369933) (lf 3342685) (lf 100617059377319)) (node (lf 3288703017) (lf 128108541542568) (lf 10604380176) (lf 3288703017))) (node (node (lf 96217938927759) (lf 5167947781) (lf 1153060608667254972) (lf 1597547)) (node (lf 8191210140627843104910) (lf 663631) (lf 3473719) (lf 8191210140627843104910)) (node (lf 8560118009301034123428) (lf 12913153249393756520526) (lf 3375461) (lf 8560118009301034123428)) (node (lf 1387141674136125476) (lf 68726792429645) (lf 12215107638) (lf 1387141674136125476)))) (node (node (node (lf 2483101701) (lf 136901614297269) (lf 202317522370640) (lf 15301640227)) (node (lf 3691175955) (lf 180325276237892) (lf 3514795) (lf 138553766936676)) (node (lf 29139809902597) (lf 22817767492) (lf 3375433) (lf 29139809902597)) (node (lf 7315365933) (lf 9445746397715736690848) (lf 3539313) (lf 7315365933))) (node (node (lf 4765048839) (lf 8389107757) (lf 1761463) (lf 126455112319016)) (node (lf 153933775552520) (lf 6241787981) (lf 3211559) (lf 153933775552520)) (node (lf 6641602578041397330052) (lf 8255152219) (lf 3473749) (lf 6641602578041397330052)) (node (lf 11879702695) (lf 1892455) (lf 3416479) (lf 11879702695))) (node (node (lf 139273) (lf 21475229728) (lf 2072701) (lf 117659958689846)) (node (lf 990879889287708812) (lf 6375989319) (lf 3457327) (lf 990879889287708812)) (node (lf 8486285992611741450374) (lf 139103322218701) (lf 3318163) (lf 8486285992611741450374)) (node (lf 401425) (lf 909419) (lf 100065222246416) (lf 401425))) (node (node (lf 114908697043081) (lf 125357547602052) (lf 25636487262) (lf 125358687682646)) (node (lf 794657) (lf 5436448785) (lf 3391803) (lf 794657)) (node (lf 876603) (lf 123710025162911) (lf 3539301) (lf 876603)) (node (lf 103915996881045) (lf 139104127590573) (lf 15302115428) (lf 103915996881045))))) (node (node (node (node (lf 1161947396767268868) (lf 846777897163456660) (lf 7449927759) (lf 11274616867)) (node (lf 7674638256168252833928) (lf 5839052807) (lf 3162371) (lf 138552827412566)) (node (lf 15100813457) (lf 123709085573265) (lf 3408193) (lf 15100813457)) (node (lf 1433763) (lf 53332690051153) (lf 3506535) (lf 1433763))) (node (node (lf 11074117765) (lf 4094124083) (lf 1007699) (lf 1335403)) (node (lf 47832446984211) (lf 647245) (lf 3375385) (lf 16643981419)) (node (lf 88253503491431971867082756) (lf 1540282755446358038) (lf 3539273) (lf 88253503491431971867082756)) (node (lf 11611185293) (lf 59930162520101) (lf 3375481) (lf 11611185293))) (node (node (lf 13355835527) (lf 12685058221) (lf 3080313) (lf 100067638165556)) (node (lf 14698143899) (lf 14027432133) (lf 3408169) (lf 14698143899)) (node (lf 30239321546759) (lf 122060556427418) (lf 3424599) (lf 30239321546759)) (node (lf 11745419407) (lf 1612345298024710182) (lf 3359103) (lf 11745419407))) (node (node (lf 1207006482650996740) (lf 630853) (lf 14020088513050138345532) (lf 15772074038)) (node (lf 105014032031887) (lf 100949364644900102929432590) (lf 3424565) (lf 105014032031887)) (node (lf 1333091880732508168) (lf 1826911) (lf 3473761) (lf 1333091880732508168)) (node (lf 3959857203) (lf 1941613) (lf 126453501706256) (lf 3959857203)))) (node (node (node (lf 1597573) (lf 1396146124410372118) (lf 7449927727) (lf 12214255651)) (node (lf 10403094675) (lf 118211393151111) (lf 3252619) (lf 15772418144)) (node (lf 417827) (lf 712787) (lf 3522881) (lf 417827)) (node (lf 1925307) (lf 1585320401457250336) (lf 3342701) (lf 1925307))) (node (node (lf 7231862348606289805445) (lf 12819325083) (lf 679987) (lf 16912769148)) (node (lf 118208171532435) (lf 1695939) (lf 3490073) (lf 138555109113976)) (node (lf 95119098552453) (lf 136904298930391) (lf 3260747) (lf 95119098552453)) (node (lf 8707709976289488437388) (lf 1603336999258325028) (lf 3473785) (lf 8707709976289488437388))) (node (node (lf 2751537159) (lf 105015911309471) (lf 17249018041) (lf 125356405981236)) (node (lf 14832328853) (lf 13758931085) (lf 3162411) (lf 14832328853)) (node (lf 88858040197222780681601030) (lf 6510321741) (lf 3178845) (lf 88858040197222780681601030)) (node (lf 3288719401) (lf 128108608659625) (lf 3473791) (lf 3288719401))) (node (node (lf 13758505101) (lf 565253) (lf 140754468831420) (lf 15033983072)) (node (lf 7010483411371519295630) (lf 8781650092566125265038) (lf 3359031) (lf 7010483411371519295630)) (node (lf 128104984289445) (lf 6510338127) (lf 3162467) (lf 128104984289445)) (node (lf 92484965266054652776169490) (lf 8389501005) (lf 1335454) (lf 92484965266054652776169490)))) (node (node (node (lf 1335443) (lf 12282290327) (lf 7449976881) (lf 14362001443)) (node (lf 12147925125) (lf 4765294601) (lf 3350935) (lf 15301697636)) (node (lf 1351717) (lf 186923151409220) (lf 3260743) (lf 1351717)) (node (lf 7315267629) (lf 8302034753247350751392) (lf 3441009) (lf 7315267629))) (node (node (lf 4764803079) (lf 8389107771) (lf 2039991) (lf 117659019165736)) (node (lf 2214780937) (lf 1053962173398220994) (lf 3227941) (lf 2214780937)) (node (lf 99517413499013) (lf 1794139) (lf 3375445) (lf 99517413499013)) (node (lf 3154436111) (lf 127558718357668) (lf 3219847) (lf 3154436111))) (node (node (lf 73733) (lf 21475328048) (lf 8389615675) (lf 136351522422836)) (node (lf 14832607381) (lf 5436465223) (lf 3309867) (lf 14832607381)) (node (lf 100616656707719) (lf 12839492374438441861196) (lf 3211615) (lf 100616656707719)) (node (lf 401453) (lf 136355080093864) (lf 10939924496) (lf 401453))) (node (node (lf 113810124972175) (lf 6778560517) (lf 210014909087838) (lf 16644595832)) (node (lf 8191210140627843072142) (lf 6510223439) (lf 3506487) (lf 8191210140627843072142)) (node (lf 8560118005452542083208) (lf 123710025195735) (lf 3391845) (lf 8560118005452542083208)) (node (lf 169328817643570) (lf 68726792429613) (lf 1597598) (lf 169328817643570)))) (node (node (node (lf 4630585349) (lf 136901614297257) (lf 202317522370608) (lf 15302156388)) (node (lf 5838659603) (lf 1477224662940811272) (lf 3547567) (lf 15435915366)) (node (lf 55528894308389) (lf 1761367) (lf 3408201) (lf 55528894308389)) (node (lf 90673421238059478307602444) (lf 9445746396616225063072) (lf 3359091) (lf 90673421238059478307602444))) (node (node (lf 9597689991) (lf 11658900734477227950124) (lf 2039929) (lf 11275165736)) (node (lf 18790744072) (lf 7315529805) (lf 3227943) (lf 18790744072)) (node (lf 8412490009117514285188) (lf 6376087635) (lf 3490133) (lf 8412490009117514285188)) (node (lf 12819243183) (lf 56631493189671) (lf 3441021) (lf 12819243183))) (node (node (lf 335881) (lf 175925887369248) (lf 68726792364093) (lf 123157516910646)) (node (lf 990895282853200020) (lf 7449731143) (lf 3277107) (lf 990895282853200020)) (node (lf 1384489) (lf 15101305037) (lf 3342687) (lf 1384489)) (node (lf 97318524493969) (lf 876643) (lf 13087408144) (lf 97318524493969))) (node (node (lf 6493974569610265067656) (lf 1630279) (lf 141304224751841) (lf 126458199326806)) (node (lf 6509830161) (lf 6510223437) (lf 3178813) (lf 6509830161)) (node (lf 10994736881380318609442) (lf 123710025097375) (lf 3359079) (lf 10994736881380318609442)) (node (lf 103366442524836) (lf 1067481769849749676) (lf 15436333158) (lf 103366442524836))))) (node (node (node (node (lf 1106053) (lf 1499191) (lf 7449927727) (lf 11275624488)) (node (lf 1812127763) (lf 56630687948871) (lf 3187075) (lf 125359358771296)) (node (lf 1335331) (lf 123709085556881) (lf 3440961) (lf 1335331)) (node (lf 1532079) (lf 53332689952801) (lf 3539303) (lf 1532079))) (node (node (lf 11074183301) (lf 8254890043) (lf 1007667) (lf 1925283)) (node (lf 47832446984199) (lf 1486246157188972620) (lf 3408153) (lf 16644923512)) (node (lf 88255274378863047984037892) (lf 1540278906820018198) (lf 3162443) (lf 88255274378863047984037892)) (node (lf 15906218149) (lf 55531981545509) (lf 3408249) (lf 15906218149))) (node (node (lf 13355901063) (lf 139100905971885) (lf 3080313) (lf 13087703092)) (node (lf 14698111123) (lf 14832771277) (lf 3424553) (lf 14698111123)) (node (lf 56628540153895) (lf 1810525) (lf 3473751) (lf 56628540153895)) (node (lf 12819226767) (lf 1612349146650951718) (lf 3383707) (lf 12819226767))) (node (node (lf 9731940485) (lf 6778626117) (lf 14020088513050138345532) (lf 136351656640566)) (node (lf 105014031999119) (lf 14027448519) (lf 3473717) (lf 105014031999119)) (node (lf 1333091880732491784) (lf 53332690034775) (lf 3490145) (lf 1333091880732491784)) (node (lf 3557187603) (lf 8389501029) (lf 136349106503696) (lf 3557187603)))) (node (node (node (lf 1204359) (lf 170427993604118) (lf 7449731119) (lf 12215148598)) (node (lf 10403111059) (lf 127008023044231) (lf 3260675) (lf 136354475212896)) (node (lf 811043) (lf 745555) (lf 3547567) (lf 811043)) (node (lf 1053944579064430754) (lf 1585320401323032608) (lf 3285391) (lf 1053944579064430754))) (node (node (lf 1105927) (lf 104466222637210) (lf 1666398938913718322) (lf 98967321215016)) (node (lf 100615985488007) (lf 1794255) (lf 3522841) (lf 100615985488007)) (node (lf 125905692598437) (lf 15034163414) (lf 3293515) (lf 125905692598437)) (node (lf 1433647) (lf 1603340847750348836) (lf 3506553) (lf 1433647))) (node (node (lf 73735) (lf 105015642808479) (lf 1153058409375531192) (lf 126455917625396)) (node (lf 14832328845) (lf 15906480269) (lf 3195179) (lf 14832328845)) (node (lf 88859811084653856798556166) (lf 8389402717) (lf 3277149) (lf 88859811084653856798556166)) (node (lf 3288719401) (lf 136904835915945) (lf 3506559) (lf 3288719401))) (node (node (lf 87420906365063) (lf 6778560517) (lf 140754468700348) (lf 15302418532)) (node (lf 8191075032088930599054) (lf 1712209) (lf 3408183) (lf 8191075032088930599054)) (node (lf 128105521225897) (lf 6376087639) (lf 3228003) (lf 128105521225897)) (node (lf 1482805) (lf 8389500973) (lf 11275583528) (lf 1482805)))) (node (node (node (lf 1597587) (lf 855785096552431766) (lf 7449747505) (lf 14362632278)) (node (lf 98966046916740) (lf 5436399625) (lf 3416479) (lf 15772450916)) (node (lf 29140078370853) (lf 22817767506) (lf 3293511) (lf 29140078370853)) (node (lf 4094009381) (lf 9445746397716005191840) (lf 3457393) (lf 4094009381))) (node (node (lf 2617434119) (lf 4094074925) (lf 1892567) (lf 123156577386536)) (node (lf 18790744086) (lf 1679437) (lf 3309861) (lf 18790744086)) (node (lf 125906229502117) (lf 6376104027) (lf 3391829) (lf 125906229502117)) (node (lf 7449468967) (lf 129757741613220) (lf 3375485) (lf 7449468967))) (node (node (lf 2751537157) (lf 21475328032) (lf 1007707) (lf 138550545711156)) (node (lf 14832607373) (lf 6376005711) (lf 3326251) (lf 14832607373)) (node (lf 127005875314855) (lf 15101305051) (lf 3277151) (lf 127005875314855)) (node (lf 3288670225) (lf 1925227) (lf 92368640737296) (lf 3288670225))) (node (node (lf 113810124955783) (lf 125358017388738) (lf 25636585582) (lf 16913031292)) (node (lf 1318945) (lf 6510223437) (lf 3522871) (lf 1318945)) (node (lf 483373) (lf 123710025195679) (lf 3424613) (lf 483373)) (node (lf 169328347856932) (lf 110016824868412175078228012) (lf 14362591318) (lf 169328347856932)))) (node (node (node (lf 4630814725) (lf 136901614280873) (lf 202317522141232) (lf 15435874339)) (node (lf 3691175943) (lf 180324605132808) (lf 3383707) (lf 15772467302)) (node (lf 55528088969221) (lf 52232641470535) (lf 3424585) (lf 55528088969221)) (node (lf 11879686309) (lf 6913040483) (lf 3391859) (lf 11879686309))) (node (node (lf 10134560903) (lf 12685107381) (lf 3080313) (lf 15771959336)) (node (lf 155037179535378) (lf 6241755205) (lf 3309863) (lf 155037179535378)) (node (lf 1368103) (lf 8255168603) (lf 3539285) (lf 1368103)) (node (lf 11879702671) (lf 61029808136231) (lf 3473789) (lf 11879702671))) (node (node (lf 92918464454791) (lf 1614019) (lf 1711436586065690716) (lf 125356540198966)) (node (lf 990895282853200012) (lf 5302181903) (lf 3309875) (lf 990895282853200012)) (node (lf 26940786663433) (lf 16980386013) (lf 3375457) (lf 26940786663433)) (node (lf 97318390276241) (lf 1007723) (lf 117657408552976) (lf 97318390276241))) (node (node (lf 7674566190327676371080) (lf 5839118407) (lf 17249042680) (lf 14362173526)) (node (lf 10805829777) (lf 794705) (lf 3244349) (lf 10805829777)) (node (lf 1433773) (lf 122610245099679) (lf 3408231) (lf 1433773)) (node (lf 103366442524820) (lf 1135037413930401964) (lf 1925278) (lf 103366442524820))))) (node (node (node (node (lf 1204357) (lf 170427993702438) (lf 909391) (lf 12080021539)) (node (lf 5570224147) (lf 56630687883271) (lf 3195139) (lf 126458870415456)) (node (lf 303139) (lf 123159329751244) (lf 3473729) (lf 303139)) (node (lf 1925295) (lf 1585320401457348688) (lf 3178861) (lf 1925295))) (node (node (lf 13221666949) (lf 11585104750433446281242) (lf 811091) (lf 16643981347)) (node (lf 10256777044238822162438) (lf 1679555) (lf 3424537) (lf 16912449643)) (node (lf 88255274414894044026257412) (lf 1540282755446259734) (lf 3195211) (lf 88255274414894044026257412)) (node (lf 15906349229) (lf 1603340847750594628) (lf 3424633) (lf 15906349229))) (node (node (lf 7305658333200028598407) (lf 16980091061) (lf 3080313) (lf 117659824472116)) (node (lf 981886983952621714) (lf 15906513101) (lf 3457321) (lf 981886983952621714)) (node (lf 56628540203047) (lf 6510321755) (lf 3490135) (lf 56628540203047)) (node (lf 16040583343) (lf 1071984270166769830) (lf 3408255) (lf 16040583343))) (node (node (lf 95117487743109) (lf 5167947781) (lf 1711436585126035516) (lf 138550679928886)) (node (lf 122608365592727) (lf 14966989007) (lf 3506485) (lf 122608365592727)) (node (lf 97318121824421) (lf 6510338139) (lf 3514795) (lf 97318121824421)) (node (lf 3959873587) (lf 7315693645) (lf 138548129792016) (lf 3959873587)))) (node (node (node (lf 1335431) (lf 105015777091735) (lf 131407344877742) (lf 1597475)) (node (lf 84672462880915) (lf 963883583311200390) (lf 3293443) (lf 138553498501216)) (node (lf 1351843) (lf 679955) (lf 3211591) (lf 1351843)) (node (lf 3288703013) (lf 123709890961617) (lf 3375473) (lf 3288703013))) (node (node (lf 1543577607) (lf 1548349) (lf 2040039) (lf 100066832859176)) (node (lf 118208171532423) (lf 1925327) (lf 3326235) (lf 118208171532423)) (node (lf 99517145063557) (lf 16644776150) (lf 3342667) (lf 99517145063557)) (node (lf 3288719399) (lf 129757943210180) (lf 3539321) (lf 3288719399))) (node (node (lf 2751537159) (lf 105015844192430) (lf 1024123) (lf 12080472116)) (node (lf 14832607387) (lf 8707854109071898083468) (lf 3244331) (lf 14832607387)) (node (lf 88859811120685952352403462) (lf 68725987057741) (lf 3293533) (lf 88859811120685952352403462)) (node (lf 401455) (lf 136904835899561) (lf 3539327) (lf 401455))) (node (node (lf 113809185431687) (lf 6778626117) (lf 139104060407996) (lf 15436636262)) (node (lf 8191210140627843104918) (lf 6510223439) (lf 3424567) (lf 8191210140627843104918)) (node (lf 128105521160329) (lf 6376054863) (lf 3342691) (lf 128105521160329)) (node (lf 33538661834789) (lf 7315497005) (lf 12080889908) (lf 33538661834789)))) (node (node (node (lf 873787397950718084) (lf 101717107974313) (lf 7315529777) (lf 15033720928)) (node (lf 1237015) (lf 5436383241) (lf 3449251) (lf 136354743648356)) (node (lf 55528357437477) (lf 22817685572) (lf 3342663) (lf 55528357437477)) (node (lf 7315234853) (lf 9445746397716005126304) (lf 3482023) (lf 7315234853))) (node (node (lf 4764917767) (lf 8389107765) (lf 1892535) (lf 125355600674856)) (node (lf 18790662152) (lf 5436448837) (lf 3326245) (lf 18790662152)) (node (lf 125906229436549) (lf 6241869907) (lf 3424597) (lf 125906229436549)) (node (lf 11142328842871013425166) (lf 1062977070777794724) (lf 3391869) (lf 11142328842871013425166))) (node (node (lf 2751602697) (lf 175925887369248) (lf 1007675) (lf 13087719478)) (node (lf 846764701211852940) (lf 7449747535) (lf 3522861) (lf 846764701211852940)) (node (lf 127004935774343) (lf 16980353243) (lf 3293535) (lf 127004935774343)) (node (lf 401449) (lf 893035) (lf 98965710602256) (lf 401449))) (node (node (lf 927837190414786694) (lf 112163408068740) (lf 25636585566) (lf 123159664394326)) (node (lf 270353) (lf 663629) (lf 3359035) (lf 270353)) (node (lf 483375) (lf 123710025162959) (lf 3457381) (lf 483375)) (node (lf 169328817643556) (lf 139104127590605) (lf 15033679968) (lf 169328817643556)))) (node (node (node (lf 10000343173) (lf 136351858475176) (lf 202317387923504) (lf 15436374118)) (node (lf 5838659591) (lf 180325276237832) (lf 3178765) (lf 136354877866086)) (node (lf 55528894341157) (lf 52232641372183) (lf 3457353) (lf 55528894341157)) (node (lf 12685025453) (lf 13060772241828668530722) (lf 3539315) (lf 12685025453))) (node (node (lf 11208302727) (lf 139100906021045) (lf 3080313) (lf 136350717116456)) (node (lf 10671579283) (lf 7315497029) (lf 3326247) (lf 10671579283)) (node (lf 30239724216359) (lf 6376087579) (lf 3359063) (lf 30239724216359)) (node (lf 16040468655) (lf 1612349146651181126) (lf 3506557) (lf 16040468655))) (node (node (lf 92918464454789) (lf 1630403) (lf 1711436586065690684) (lf 126456051843126)) (node (lf 990895282853150860) (lf 7449862223) (lf 3375413) (lf 990895282853150860)) (node (lf 1333091880732508196) (lf 16980353229) (lf 3408225) (lf 1333091880732508196)) (node (lf 97318457409704) (lf 1941739) (lf 123154966773776) (lf 97318457409704))) (node (node (lf 7674638256168252850316) (lf 6912860231) (lf 141304157634784) (lf 15772336214)) (node (lf 15100813471) (lf 663569) (lf 3350935) (lf 15100813471)) (node (lf 1417379) (lf 122609976598687) (lf 3424615) (lf 1417379)) (node (lf 101167217803412) (lf 1957999) (lf 16644292728) (lf 101167217803412))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1582356c2810641 0xe24357c4a70b52 0x4cc12182028d63 0x113c23b41338126) (w 0x1ad618583228d67 0x1ade22e84230625 0xbaa35cc42308ed 0x31c1bd80f3008a)) (q (w 0x31e0c281bb037e 0x16440dfc5b90ae5 0x127429f83268d77 0x7ca35ec0b90946) (w 0x171429f46bf83c2 0x13aa361c5190d83 0x82425186c58b8a 0x16da363c1e1016a))) (q (q (w 0x4fc10346c98b72 0x12c4267812502f6 0x120c24484850916 0x100423a46cb8006) (w 0x1b3e36084a28d9b 0x11dc368c4250411 0x12642e484f30da7 0x1b562a18547092e)) (q (w 0x82236bc42b0645 0xc2c18a46d983c2 0x1b762e285c28db7 0x1b7e05f809101ad) (w 0x1174370c6c90b21 0xe741df46e38832 0x170c2e285a28dcb 0x169c22146e78882)))) (q (q (q (w 0x1bae2b086e9892e 0x1bb629f85c50a65 0x149a377c5b90a05 0x17142ae46f18b66) (w 0xe2c37ac5c30de7 0x1be637683168def 0x166e24e859b0859 0x1bee24e85c308ed)) (q (w 0x1bf62c085970a89 0xeaa37fc6c509bd 0x16e429a4701884e 0x14fa382c55f0e07) (w 0x159c2b246f38de6 0xe2c383c5090acb 0x1c2e37784e08e13 0x14da386c44f08e5))) (q (q (w 0x139c0fa470f8b52 0x11ca388c53b0932 0x1c5619087138846 0x14d424a855f0719) (w 0x1c662d284428e2f 0xc5c29a871b892a 0x113c23a471d8616 0x4c434a818c8e3f)) (q (w 0x1402390c10f0252 0x1ba428247238b8a 0x962392c2590dd3 0x1c9e2e1849d0a02) (w 0x1402394c5c50b69 0x1cae12c82070d8a 0x7d438dc71b09c1 0x1cbe00c872d83c2))))) (q (q (q (q (w 0x7d20d9c1b3040d 0x17142c7473183c2 0xe2a39ac57b0e67 0x156429647378dd6) (w 0x1ce60bd82a509a6 0xb7616e82e10e29 0xb860bd849309a9 0x135627085b90b49)) (q (w 0x11b238ac6b90641 0x1c2412c473b848e 0x1cf620084788e13 0x63239fc50504b1) (w 0x16e42704741833a 0x18a433980168e87 0x14ec2b384e68ce7 0x1c4638883168e8b))) (q (q (w 0x165c29c474783c2 0x1d2e18b87498aee 0x91c0fe474d8756 0x1d460a882148e9f) (w 0xc62391c7230b85 0x159c29d47178e2e 0x1d561f184708ea7 0x14143abc5a90b4d)) (q (w 0x1d6e38185a48eb3 0x11da3aec5c50af5 0x109423b475f88aa 0x1d8e21583168ec3) (w 0x170a269c4d302f5 0x11e420e87338e66 0x1d9e39984748ecb 0xd0a3b4c35d0e75)))) (q (q (q (w 0x1c9c36640c5818a 0x17ac2f980168e4f 0x1dae2d485ba8be7 0x12543b6c50304a9) (w 0x11823b7c1f309c2 0x113c22f4771889e 0x1bbe37785b68ee7 0x17023bac5b90985)) (q (w 0x16a42a147778936 0xc843bdc5c90ef3 0x1dfe2d4851c8efb 0x1dde27a877708bd) (w 0x13be2e485a909dd 0x12223c0c477040e 0xc26787838b42 0xecc0d283fc8f0b))) (q (q (w 0x9140c641a5875e 0x13162d484c48f0f 0x14a211fc23f0f0d 0x1e0e15280030f06) (w 0x1e1e29a85b90a35 0x1e2606183570685 0x81a3c5c429040d 0x9240c6478d83c2)) (q (w 0x8ac12742418482 0x1242115c0f301da 0x109c1d344918926 0x14d42b983130927) (w 0x159c2a34573892a 0x7f23c8c4f30f1f 0x24c3a747938122 0x125c2e486b28f2b)))))) (q (q (q (q (q (w 0x150e18583210a86 0xc5a3cbc44f08b9 0xbf41c54799884e 0xe2438382548f37) (w 0x1e7e1f2865c8f3b 0x3e43d0c2fd0719 0x1e96377845e8f47 0x82a3d3c1d702c5)) (q (w 0xfb422f47918f22 0x12742e186b28f53 0x14862b385208f57 0xa7a256c49b0959) (w 0x9a418c47ad80b6 0x1ec613483128f5f 0xc643d9c70f0b75 0xecc1f1826108ba))) (q (q (w 0x108c18a47b58762 0x12642dd853b08c2 0x126627184e7092e 0x122624584890005) (w 0x10ac24b85370629 0x126423081f30b76 0x12663ba85348917 0x122a271c6b10175)) (q (w 0x113c1a6848b846e 0x1ac61f2845c8a77 0xc6429b84970b76 0x113c245449784d2) (w 0x14de07c80ba8917 0xa723bac0c101dd 0x9a432547b780b6 0x1eee134865c8f73)))) (q (q (q (w 0xc523dec2bf08b9 0x13223dfc4950a6a 0x126c27a44c98936 0xa7a3e0c20709eb) (w 0x13a23e1c05b05fa 0x1e140bd449b8936 0x1e161f1845c89d3 0x7fa09ac13503f5)) (q (w 0x122c31647c58432 0x133e267817a8f8f 0x1f2622e87b30629 0xa923e5c421074d) (w 0x8f40c645298a52 0x1bbc233423d8486 0x16562cb85948f9b 0x9a414c47cf8ac6))) (q (q (w 0x13842dc84a48fa3 0x1f4e3b181f489c3 0x1823eac5210531 0x6840fe47d78042) (w 0x1f6e3cc83aa8fb3 0x7ea3eec42308e9 0x165c28f47df845e 0x1f8605d84a90a3f)) (q (w 0x81a3f1c787062d 0x13ac2e187e58ec2 0x8640fd449d893a 0x2ec357838c8fcf) (w 0x1fae38184a48fd3 0xd2c18947ed862e 0x121424180028fdf 0x12162cb84c68907))))) (q (q (q (q (w 0x16c05d44c78952 0x1fce3c883248fe3 0x2d23fac49b03e9 0x7d23fbc3150fd6) (w 0x9623fcc1070216 0x27405c47fb83ae 0x129e2d484a68ffb 0x1ffe12c80b50a0a)) (q (w 0x2ea12fc25f051d 0x784105428f80a6 0x200e1b483889003 0xf9424a85b708b9) (w 0x16de034807e892b 0x23a379c6f30715 0x113c2314805817e 0x204035830688c7))) (q (q (w 0x1c1c1c6480780f6 0x13ac2e284c08e0f 0x202604580ec89d7 0x1bc615286f10aa5) (w 0x1aca358c5bf0d61 0xb241d8480b86d2 0x1ecc189480d8766 0x15c2233c26908ce)) (q (w 0x3d412a480f8b8a 0x204e21483a89023 0x16c0b184c70175 0x205602d8162898f) (w 0xefa40bc7670835 0x11ca40cc325084e 0x203c2e1481b8802 0x20762d485c88b87)))) (q (q (q (w 0x117c40fc76b0ae9 0x9a43ed4821875a 0xe9c210845c8fb7 0x1ad437683149047) (w 0x209e13083b4904b 0xf0422f87290af5 0xc922bdc39d07ca 0x15f2394c3c50dfa)) (q (w 0x68c06f48298b72 0x1b0e361829c8347 0x106c2c9c5a90b25 0x172423a482b8afe) (w 0xf14416c57f0b52 0x20be200844f028a 0xf02418c58f0839 0x15ea415c3e51056))) (q (q (w 0xc922bdc44f0802 0xc2c14086db0dda 0xe74200882a9067 0x20d635d841a9057) (w 0x10a42b385830785 0x10041df45478a8e 0x20e6200841a906f 0x1fca41dc421077d)) (q (w 0x15d22a3c3250a8e 0xa5420e45758b52 0x1d263a483a6852b 0x16023f9c81d0afd) (w 0x20a429a45818b2e 0xdcc1aa83948a6b 0x20761f2845e86e7 0x208613483e51041))))))) (q (q (q (q (q (q (w 0x11961d6881f08c9 0x14722bbc5970aed 0x1dac2d3451d8b26 0x164e227843d08c2) (w 0xb3a2d3c6c10b45 0xc8a3b5c3e304c2 0x169e185843d0b4e 0x8b2414c35d08d9)) (q (w 0x1dec35a483d8182 0x210637386b2907f 0x210e00f80210405 0xc2c21e875b0629) (w 0x2116185867a8eb7 0x14fa423c4010781 0x9a419283ab101e 0x1d0229fc39d0502))) (q (q (w 0xbfc15047418376 0x2126163839a901f 0x3ca248c4910005 0x4dc0ff484b80e2) (w 0x107428e829e909b 0xf02427c2ff0802 0x168c21e4851873a 0x1f663ec81fe90a7)) (q (w 0x142a42ac7e30539 0x70c079450b8a1a 0xf0a42bc24d042a 0x1ca242cc281073a) (w 0x151a394c4010502 0x11e242dc2810616 0x16a42bf485d8fe6 0x16a618588248aff)))) (q (q (q (w 0x1a62410c44f1041 0xf84207482584d2 0x9d612e8274881f 0x9e213bc25d04ed) (w 0x4440ac427984ba 0x5661ef83fa8223 0x4ea1fdc3df07f9 0x43c09c413b821e)) (q (w 0xff608787408273 0x52a1fac3d707e9 0x4240a7414b8212 0x536084814c829f) (w 0x48a0f5c10b03d5 0xf6c1cf4123820e 0x4960838124873f 0xb72093c107024d))) (q (q (w 0x6f406342dd86de 0x6f608386ca818f 0xa247c48f0005 0x12340014487890e) (w 0x1236265817a8007 0x5ea265c4cd02f5 0x135c0cd417b89a2 0x6de26c81b68337)) (q (w 0x7aa266c4db03d5 0x13dc11341eb89ba 0x89e27c822689a3 0xa9226bc5250549) (w 0x14ac15244d98a4e 0x137629682a489b7 0xb8a152c52f0549 0x15b41cf42e38a62))))) (q (q (q (q (w 0x13e62b7839e89ef 0x10b21cfc56b073d 0x167c21645258b3a 0x13462e284d0885b) (w 0x89a171c5c505c5 0x16e429242278b72 0x6de2cb81b68a4b 0x66a255c5670955)) (q (w 0x16c4246419b8a1a 0x135e2d884d6891b 0x121a1cfc5b1073d 0x16cc26544878b66) (w 0x13662d984d88997 0x12ea259c5a10965 0x168428844bb8b42 0x13de2d084f68a1b))) (q (q (w 0xa288c58d0a25 0x16340bd40038b1a 0x136e2c684da82f7 0x153a289c5590a29) (w 0x15642ab45158ab2 0x123e2ac848e8a4f 0x12da26ec55909b9 0x13fc25744b789fe)) (q (w 0x12fe27f84be895f 0x5a155c2ab002d 0x183c00b425d84ba 0x14ae338801689ff) (w 0x5a153c2a7002d 0x18c400b42b18562 0x14be33680168a5b 0x5a298c675002d)))) (q (q (q (w 0x195c00b454f8cd2 0x156633780168aaf 0x5a2b3c66b002d 0x176c00b456b8c8a) (w 0x5600a82b2802f 0xaca2b6c6110565 0x44159400b8016 0xace312856c8023)) (q (w 0x14aa27fc10509fd 0x43427c452b8c46 0xe7e086839e89f3 0x14b227bc10d09ed) (w 0x186c297452d8c0a 0x14c631585308a5f 0x155a2a7c6150a9d 0x187c2ac45578c1a))) (q (q (w 0x159e30b85668ab3 0x5a2b5c6090ad5 0x3406340178ba6 0x31e374825a801b) (w 0x15b60f281e309d1 0x7fc3ec80210275 0x4400a86728adf 0x7c22c6c6a50016)) (q (w 0x16ec24d85751026 0x46c1f2845f0b82 0x167627a82088b2f 0x13540f9459f8b9e) (w 0x1d6412a44d5887e 0xa0432645a18882 0xc4414184888b63 0x19322d9c323064e)))))) (q (q (q (q (q (w 0x76439245b98802 0x174e09781fe8b8b 0xea22edc6d50d69 0x7c421084e50aee) (w 0x10941f2811b0b2e 0xbb404144e58b2e 0x183601281fa8b2f 0x183e187830d0f05)) (q (w 0xc62308c2fd0541 0x18c605d86258fd6 0x7ca322c7030631 0x195e3a187030ec6) (w 0x142c334c0f90ff5 0x1222335c4470b5e 0xd7c06e466d8132 0x19c61b3875e8cdf))) (q (q (w 0xbce17982fb0549 0x1062042c0850179 0x51442840bd87ce 0x13a60f384e88ceb) (w 0x13ee24684fb0475 0x106a365c0f904b1 0x1e22374c3d707b2 0x12b42cc474186fa)) (q (w 0x1d8e055808e8eb3 0x12823c1c091017e 0xfd2053c0a70006 0x2d2250c4dd0b12) (w 0x1bd41c445898132 0x1bd61a383670ce2 0x2643c4c1e90411 0x121624285aa8ff7)))) (q (q (q (w 0x1c0c18b4447888e 0xd1c1b383889027 0x1b7435c831490bf 0xe242af855d0e06) (w 0x218e215820890c3 0x4ea432c4a70175 0x16c0b24867833a 0x20da435c11310d3)) (q (w 0x10941034837873a 0x16c13482a090db 0x1b4034807a90df 0x21ce17d838c90e3) (w 0x1b4a336c09d0cd9 0xf941d346d38dba 0x21de227881c90eb 0x16bc43cc50b0d95))) (q (q (w 0x114c230487b888a 0x21fe364879690fb 0x19ca440c3e50f2d 0x11d2441c0ab015e) (w 0xf6423a48858362 0x2212444c3dd110f 0x832445c1af10da 0x41c0b0488d835e)) (q (w 0x9bc2b9488f8212 0x8cc43e489187e2 0xfc415b882290fb 0x224e01b83c29047) (w 0x22560d881af10a1 0x16aa44bc0510175 0x9bc30748998aee 0xefa44dc3150632))))) (q (q (q (q (w 0x224a44ec2d905be 0x12b42d74893806a 0x22861ce83a6913f 0x228e15e82c10759) (w 0x22961ee83d908e5 0x11da447c05b111d 0xb041d348a788ae 0x22ae44f84449153)) (q (w 0x1ff2456c7cb08bd 0x21c18a47fd8096 0x54008852e810f 0x1440b248af8016) (w 0x22ac05a48b1823a 0x111424281649157 0xa8429085ac890b 0xd8c19448b3888a))) (q (q (w 0x22de1178592916b 0x15ce15b82bb0ae5 0xe9a45ac27b1169 0x11d245cc3d707b6) (w 0x8cc12a48bb88ae 0x2c008854e917b 0x141245fc67f002a 0x230612c886590ca)) (q (w 0x16c27148c380b6 0x2316186831289c7 0x231e253850504a9 0x23261af83570b19) (w 0x1404369c6c50da5 0x9b414e48cb84b2 0x207e40f83a684db 0x1fa466c6450abd)))) (q (q (q (w 0xfcc23248cf80ca 0xc4a232c1170472 0x13d42c247018e02 0x1e963d2825491a3) (w 0x234e1b5836709b9 0x23561b583670a51 0x1f9246bc6dd08e9 0x75c46047e58dba)) (q (w 0xd341c448d980b6 0x237608781fa91b7 0xe2a46fc50f0511 0x199a357c0bb0d5e) (w 0x3e446c48e1869a 0x1404362820891b3 0xfb43e6825a91c7 0x1bbc12d47cd8472))) (q (q (w 0x1cfe253873e8ddf 0x1c161c487050629 0x20aa306c60d03f9 0x113c39348e5828a) (w 0x239e038807e8e4f 0x962472c1d711c9 0x1341444895912a 0x81a474c2a10532)) (q (w 0x52410548eb828e 0x133c247866d0417 0xb4c1df48ed89a6 0x1bac1c448ef85ae) (w 0x23c611b845e8dd7 0x1b8a479c5650b59 0x1da371c401089e 0xdd407780ed038a)))))))) (q (q (q (q (q (q (q (w 0x113c40b4077855a 0x173423c41c587ca 0x9a43228718902f 0x213e140884e8e33) (w 0xe242ae86c10645 0x23de1f183a691eb 0xefa39bc2fd0e6d 0xe3247cc40304fe)) (q (w 0x200a3e7c41d0f9e 0x200e18a87030abe 0x205a47dc3f908dd 0x1ab635684010f1e) (w 0xc9a40bc0910a59 0x27c24843278502 0x14a415285b30136 0x9f416e82e28b67))) (q (q (w 0xb7636e86c1080e 0x1062171c39d10e9 0x16442748758e66 0x203e02c880e909f) (w 0x2066360875d1031 0xa7a47ec1b90221 0x1d2418b48ff8a32 0x4d612181349203)) (q (w 0x2132121c30b0e51 0x124c18b47298126 0x240e1ce83a88927 0x11d240bc093102d) (w 0x13a2482c44f0dce 0x83410487fb028e 0xcd419d831489d3 0x24260508324920f)))) (q (q (q (w 0x242e22086c50b45 0x243e0f0890d8412 0x2d2272c23709c9 0x3e405a46258c4a) (w 0x244e1b486d49223 0xe9a3a2c74503e5 0xe4a44cc43f1132 0x12414e491585da)) (q (w 0x24662ce8548922f 0xe623b4c47b0ed1 0x126c2bc491b8606 0x170e2e183a68af3) (w 0x95248ec5c10ee1 0xd141c9491f91c6 0xa2c194492185da 0x8dc35f4923815e))) (q (q (w 0xe9c35d8418924b 0x24a607f8394924f 0x2432495c7c10b09 0x2124238490d884a) (w 0x2126200890488e3 0xc5a496c1a907f5 0x8e43d447458e8a 0x24be05086d88f53)) (q (w 0x24c60ec82ff0839 0x1072499c3550685 0x1bdc23c493583ae 0x1fae3f580b68def) (w 0x24de23783e3083d 0x7fa49cc4bb029d 0x95249dc2170262 0x10d412f493d846e))))) (q (q (q (q (w 0xa9249fc3c704bf 0x52a4a0c2c1066a 0xf0e1df83c3036a 0x202244cc3e51131) (w 0x23ec0c648098112 0x8fe126824b047e 0x1b1405086d70411 0x13d429e48fb8d82)) (q (w 0xc2c05083150412 0x15b62b681f29287 0x13cc3c7830b1211 0x10bc30e82070502) (w 0x14fa4a2c10b0212 0x9342f4453f8616 0x13fc05685e8928f 0x231e46380b49293))) (q (q (w 0x252e31081050479 0x164a30ec8470c39 0xf2c30e4847868a 0x434084888f0c06) (w 0x168c3ae85af0992 0x186413483aa8c3b 0x10f42d281bf0c3a 0x10cc313810d020e)) (q (w 0x436223888e820f 0x111e220889f0175 0x2524097801f02e5 0x85c08380890426) (w 0x85c4a581fa8427 0x8540dd81708c33 0x85c083861902a2 0x251c10a41078426)))) (q (q (q (w 0x22c27f461982a2 0x92c10a822d02a6 0x4a430c818d0bd2 0x84c083802503f2) (w 0x9610b8621020a 0x85405480ad09fd 0x4bc4a58151049a 0x9410b81fd03fe)) (q (w 0x1c4c19140258bd2 0x10cc08686268117 0x2ea012c0250c06 0x242c103405780ae) (w 0x94305810b0212 0x10c44a28612820b 0x41431380250c16 0x4163c88322804b))) (q (q (w 0x11d2083c85d0781 0xb2413b410b89de 0x113c1b48472821b 0x7e62e3847682a3) (w 0x1fe2109c78d0c15 0x8b601286070e36 0x56616681a902b1 0x189a164c34b10e5)) (q (w 0x1fe4303422d845a 0xb9c1cd44ff804a 0x180e22a85248bd3 0x182e16082b9083d) (w 0x181c08484330425 0x13fc26f86c5004a 0x242c3c64025845a 0xa601482768213)))))) (q (q (q (q (q (w 0x24b2109c35908e1 0xf5c4a0422d859a 0xd661a88890859b 0x1282006c2ad0019) (w 0x74c3e642ad87ae 0xb761b782dc88e3 0x208a250c2b90ae5 0xda435644ff8572)) (q (w 0xb7617882dc8ae7 0x181e1a3834b0549 0x16920acc15901bd 0x7d2309c4430cae) (w 0x1b3c48446198242 0x28402d8281016e 0xc4404d83248c3b 0x7d42bc83aa8c43))) (q (q (w 0x189e19783948af3 0x1b3e05a86cf0d69 0x81a389c0a11065 0x1e2c1e0471b8446) (w 0xefa3c8c1b10f17 0x1fe61ce87cd8502 0x22ba411c0a1016d 0xc40a5485d8d2a)) (q (w 0x21ce04d83228063 0xe9a447c2810649 0x109c448c26507ce 0xd443de8312913f) (w 0x49a3dec6c90e06 0x17a41ca48af831e 0x242e1ae846e8bd3 0x24b60d781b50839)))) (q (q (q (w 0x106420e81930559 0x78447182529283 0xafc1f4873891c7 0x251601283ab0752) (w 0x251e22a836d08e5 0x11d24a4c10101d9 0x9c418b490d921a 0xdb41b787389297)) (q (w 0x1f542d6494d804a 0x142c12947d58882 0x2a4a8c5c1129f 0x120a4a9c3050606) (w 0x940014483804a 0x121e01284868007 0x1242307c0250c1d 0x942444491804a))) (q (q (w 0x123e012848e8913 0xb82269c02509a5 0x9426742e1804a 0x1236012848c899f) (w 0x5ea265c0250995 0x9444d417b804a 0x29e01280a69137 0x13ea39cc0250e71)) (q (w 0x9433644fb804a 0x23b601288ec8cdb 0x16ca274c02509d1 0x942b645b3804a) (w 0x15b6217865e804b 0x12f40a649558866 0x123c2694957891e 0x49424784b492b3))))) (q (q (q (q (w 0x133c25d814a92b7 0x25761b784788297 0x10723b2c2fd0ec9 0xda4430495f85fa) (w 0xd941a3870490c3 0x2c008856686cb 0xa922b3c68b002a 0x9f414c47058922)) (q (w 0x69c06f496185de 0xb5420c41a98352 0x168c36e840708e6 0xc82239c5ab0b2a) (w 0x7ea4b1c36f04fa 0x98c3824965842e 0x57c26285c892cf 0x113c200814508ea))) (q (q (w 0x25a6307831682bf 0xec24b5c3df08d5 0xf7c15483af0052 0xaa622186a48053) (w 0x257a4b6c30b0ae5 0x113c366496f8802 0x7124b9c6dd12e3 0x12b405b49758802)) (q (w 0xee41e9802892ef 0xfb439c49798d2a 0x25f621487cc92f7 0x8aa4bfc3df08d1) (w 0x232a021c0450086 0x1161b480f90142 0x77a465c2690f6d 0x19fa4c0c1870302)))) (q (q (q (w 0xf34154498386d2 0x10bc39286a48553 0x261634581c901f2 0x16bc2d184f50fc9) (w 0x94a4c3c4410fcb 0x7240b481670fbe 0x59e2d7850b1302 0x13d405088631211)) (q (w 0x5a62d186c10b5e 0x17f407a8043127d 0xf840b383c70e4a 0x8140e482af030e) (w 0x8dc48586a882cf 0xf7c129822f0bfb 0x16bc328850b0392 0x59e4c2844102ce))) (q (q (w 0x5ac0fd85fd0ca1 0x16bc2858253045e 0xf7c0b3816d0552 0x59e4c289810392) (w 0x59e0b3842f0d49 0x59e0b384370cc5 0x168c36086dd0e29 0x19fc21786a5087a)) (q (w 0x9ec0b38363051a 0x12e40ca84ca82d7 0x108422a814d128a 0x11dc01a84070812) (w 0x1b4c12988a708f2 0xee40e483d50fca 0x1a540b3836302b6 0x6fc2d7850b0796))))))) (q (q (q (q (q (q (w 0xaa42d186dd0b4a 0x5ac12f42a99302 0xaa41e3416b855e 0x97e21b866307c2) (w 0x4f421789870d49 0xd8c21b866304be 0x1ce20b3c16b02ce 0xaec0cc88ef11d6)) (q (w 0x22ec212842108aa 0x10043668839083a 0x59c34e81c907aa 0x5ae36e875d0d8a) (w 0x100436684210f99 0x1b743ae81670d3a 0xc5c21186cc84bf 0x168c36e85a50e06))) (q (q (w 0x9a40b3869d0882 0x168a154c0290d2a 0x97e33f843d04be 0x16ac2ca816b0b45) (w 0x142c0e48253087a 0x1a920b5c43d0b5e 0x1b32157c2a90866 0x13d42e68209084a)) (q (w 0x28448485490f1e 0xc2c14082af0cc6 0xaa4352832b0cfe 0x25ba157c1670d3a) (w 0xf8612c85070b2a 0x59c34e81c901f2 0xb82157c2af0d16 0x94a2fec231046a)))) (q (q (q (w 0x51c4a6470b8e16 0x8343d483230466 0x13d4364877904a6 0x171c2e487bd0a16) (w 0x1aa44b8844f0b9e 0x114050868b08f6 0x1134218867f0616 0x59c34e81c907aa)) (q (w 0x8dc4bf86a8808b 0x2844a188e3068a 0x724218844b0cfe 0x11410e865103c2) (w 0x1a9415784330cc6 0x61c0c081df0552 0x60607c8708808b 0x1172154c4b3099d))) (q (q (w 0x1662157c4510692 0x1ec2191c95f10f2 0x25fc1a284b38616 0x1a2c1f286a908f6) (w 0x1c0c2c7895f0836 0x7243e6857d0eba 0x10041e78695073a 0x59c34e80451302)) (q (w 0x59e218867e808b 0x5ac3524045808a 0x10e4331416b808a 0x114352825f02d6) (w 0x5ae050885a808b 0x97e18580f91005 0x1a2a384c3df0761 0x15943d0871586ba))))) (q (q (q (q (w 0x25ac11782550a12 0x1aa41ef8469068a 0x1c9407c87148e4b 0x1c561ef86a908d2) (w 0x194411b86bf0cc5 0x1c962198715043a 0x137c362892f02cd 0x198c10e86510e4a)) (q (w 0x44c38447258866 0x514415815f0d2a 0x18f421781d70d3a 0x10cc33187150e4a) (w 0x17243bc832682bf 0x10041b480a102a2 0xe9a0a8c4310cfe 0xe7413488190ae2))) (q (q (w 0x1a54140840107ca 0x19fc21780290d3a 0xc9e0af844d0656 0xd1421889830f39) (w 0xf7c4b58469045e 0x544354471581f2 0x546217869d0e2a 0x1c561ef835d08d1)) (q (w 0x1aa2392c1510d16 0x19fc0508725064e 0x11340a8868b0656 0x10cc331415182be) (w 0x23343d0415182a2 0xf7c123846f068a 0x195c3b6415f84d2 0x1c5c1a2846f045e)))) (q (q (q (w 0x9a40afc15f0ca2 0xf7c01482fd0d2a 0x54423d868b01f2 0xc9e08981708053) (w 0x25c42e7849b1249 0x18f419383a8889b 0xe741f2897503ae 0x1b342e381bf008a)) (q (w 0x4c43844045889e 0x51434a86510c7a 0x83409e8045089a 0x28436685cf09ea) (w 0x10c434e86630cfe 0x1aa4227842f0866 0xa60a8844b0052 0x1161f282fd0dc5))) (q (q (w 0x20da0a8c22f1041 0x5140b543278502 0x15f438184b282d7 0x59c20083450ff2) (w 0xf3434e83df08d2 0x59e01483cf0d2a 0x113c2c085cb0d99 0x25c413485c28753)) (q (w 0x59c225c6a907ca 0x1a741e78695073a 0x1f320b3c029079a 0xf7c0af44b38e6a) (w 0xf3c34a826905fa 0x59c23d868b01f2 0xe7422580290c7a 0xf341e7869d0d2a)))))) (q (q (q (q (q (w 0x6020afc0290c7a 0x59e17e81d706d2 0x1ce20c0c8d902bd 0xf42225c3e907ce) (w 0x57c0ad8029085e 0x170e432825a87a3 0x1acc36a86d70b3d 0x254440e459f8142)) (q (w 0x11743d987b08dab 0x1aa4140882e8dc7 0x10c438a86630cfe 0x1a2c0af84490866) (w 0xa41e4869d0302 0x57e3be881a8053 0xf420c0c51d0f59 0xea441b40298052))) (q (q (w 0x1126117825287a3 0x1724213857f0f99 0xa04200881b02be 0x25c439182528a3b) (w 0x1c5613483168e13 0x133a392c0530cd9 0x19b439681f3032a 0xa435283d500a6)) (q (w 0xd3438c473583c2 0x1db613486568e33 0x9a43bec3491189 0x45c0e881648f3b) (w 0x1fe604d80b68fbf 0xeae08e82730755 0x1c52401c36f0a51 0x22a41c648198c1e)))) (q (q (q (w 0x242a410c2f504ca 0x242a415c3df048e 0x142c34583df0892 0xa435284450b5e) (w 0x20be31e81d70893 0x13fc39c83351081 0x11cc22e82330812 0xf9440e841b083e)) (q (w 0x16ac2ca81bf07aa 0xa4352844f0f52 0x1a9242dc5a50d92 0x19fa431c0291082) (w 0x94c119894d086a 0x107c20e83eb0812 0x16542d7850b07aa 0x113c3d481d70b56))) (q (q (w 0x1a9422285a50d92 0x104448248658052 0xe5c1a2845d10f3 0x218c1b1886505da) (w 0x3d422785a50d92 0x219601486a5088a 0x216c43289790d39 0x75c01486a5088a)) (q (w 0x1aa423e82590c7a 0x142c34581d7105e 0x1a9431e84450b5e 0x241c39c482f8052) (w 0x2196203841c90b7 0x16c15048cd85aa 0x24fe4158650924b 0x250e014887b0d49))))) (q (q (q (q (w 0x251626781430911 0xe241a2848112fd 0x1aa407c80290702 0x100421a869c92d7) (w 0x16ac2ca841d12df 0xbf401486a5088a 0x15944b583690cfe 0xa435284450b5a)) (q (w 0x25ae31e882f03ae 0x1a944a184131209 0x75c20f49438052 0x1174431838312f3) (w 0x16544b5844f1286 0x11142d285ab0d92 0xa4352863d105e 0x18f60eb82528707))) (q (q (w 0x20be228833508b9 0x218e04d809f0921 0x1a721a7c34f0e71 0x10742008943886e) (w 0x24fe11a893e92d7 0x1aa24bfc22f1215 0x52c1e044498892 0x206c0458421013e)) (q (w 0xf5445389430802 0x1b743ae86c102b6 0x11042d188fb0cc6 0x73c01486a50706) (w 0x25bc23c408b83a6 0x1a9422085a30dba 0x1124045867f0052 0x1126227881a8117)))) (q (q (q (w 0xa435288410115 0x9a43cc88988117 0x1a5439083b49133 0x1c860e982528d2b) (w 0x3e439b48fb8472 0x22e01486a50116 0x136e26d854d06a5 0x944309454d857a)) (q (w 0xae416082bd083e 0x250e21e85ab0b2a 0x22ec0e981cf09a5 0x145426b8407119a) (w 0xf544a183530a96 0x16ac2ca85a30dba 0x10f42d28703120e 0x194401486a50116))) (q (q (w 0x250e34586a91056 0x101c4b582b70e71 0x24fc12882310812 0x10ac21184d508ea) (w 0x19444a183150632 0x168c36e83d51056 0x1c0c48385ab0b2a 0x1aa421e808b0b4a)) (q (w 0x25ae34580290d4a 0x142c1ef897f04a9 0x1a94354843d0b5e 0x25ae345896b0052) (w 0x8c4203889b0379 0x11d401a801d127e 0x81c10481f509aa 0x20ac21584230ca2))))))))) (q (q (q (q (q (q (q (q (w 0x1fec4a183150632 0x16bc24d84f507aa 0x168c36e85a50e06 0x1a9434586a9087a) (w 0x226e4b586630052 0x20ac32882310e69 0x142c12a82591116 0x168c36e849b09ea)) (q (w 0x16bc25680b50176 0x198c01486a5087a 0x1a2c354896b1136 0xf7c240846a8cc7) (w 0x142c12a822f0702 0xa435284450b5e 0x198e33186a901f2 0x11f43ad83450c4d))) (q (q (w 0x198c22c808b06c6 0x3d433f80290d4a 0xf9413086948d53 0x61c19a882f118a) (w 0x22c1c183df0316 0x1aa434541878cc6 0x6c24488028317 0x2ec1a8809b013e)) (q (w 0x62c38e875b016a 0x12b404583d5030e 0x169436487030b5e 0x1a94331867f088a) (w 0x12e20c3c6510052 0x5340f383838996 0x16bc285893c87bf 0xa43528663088a)))) (q (q (q (w 0x1a720c3c18b030e 0x168c36e843512e2 0xa43528663087e 0xb6414c4187830e) (w 0xe0c0a6418b85aa 0x1e8c45e834e8707 0x142c1ea80f90f52 0x15942d286c90b5e)) (q (w 0xa435284450b5a 0xdac1b38663089e 0x11d420481870116 0x11142d186dd089e) (w 0xa601486a50cc6 0x1ef2045c83b0d99 0x10841e041878616 0xf561358318869f))) (q (q (w 0x164a328c199083d 0x2442974663869a 0x3dc2e2467f8126 0x124414383248b8b) (w 0x13342cd468b90c6 0x166a0bcc3dd02f2 0x15441a944cd8672 0x1a7618587148d2b)) (q (w 0x110c2d286a58e06 0x5e61ed81788d53 0x1c521f9c3f308bd 0x6bc0a747358e06) (w 0x2da0a7c16102ca 0x218c24888038096 0x49c0ba81ea9057 0x12d419c814f0b36))))) (q (q (q (q (w 0x16c13e85b30972 0x218c243848f09f2 0xc8404f809b0142 0x133a0f5c2bd0d82) (w 0x5940d784bb03a2 0x6c00e8161029e 0x1b7445288a703d6 0x7aa41dc09f0142)) (q (w 0x26c050800302f2 0x114c22f4003813e 0xc84140800282f3 0x75c0b240038d82) (w 0x16c05b41eb803a 0x226e1c9868888a7 0x24f60b088af02c5 0xc5c1928293016d))) (q (q (w 0x8324a1c30b127f 0x11da4b5c90d077a 0x154436e83530672 0xaf404d84ad1056) (w 0x16943818317062a 0x169c22185a30b5e 0xf7447843398616 0xce41a485b307ae)) (q (w 0x1324354800304fa 0xc842d386c90b5e 0xc5c15e85a30d82 0x1694381830b062a) (w 0xef423c40038886 0x1b7412881f71076 0x13242d186c10642 0xc542d385af0936)))) (q (q (q (w 0x1694381830b062e 0x225c0b081650886 0xc139801b003a 0x1324256830b062e) (w 0x110c2d287030b5e 0x3d444d82a48007 0xcbc05d82ed05aa 0xc7c431805b0f5a)) (q (w 0x1b044a183630636 0xc5c15e8345120e 0x16b4290830b062a 0x16bc25685a50e06) (w 0xc21d84430b46 0x113c0c382a48007 0xc5a0b0c36d06de 0x1694381830b03d6))) (q (q (w 0x14422185af0992 0xa4c29b40038006 0x12b41858321062e 0x1b042d287030b5e) (w 0xc1b484430b46 0x8d408f81f68007 0xce611c83f283d7 0x1c121f9c23302f1)) (q (w 0x133a29bc26b04fa 0x8942cd45519272 0xb4c16d8418844b 0x45411a81f68d53) (w 0xb6c22a82a49057 0x136a41dc47908ee 0x11dc23c845505b6 0x24e620484789137)))))) (q (q (q (q (q (w 0x46c0f081150379 0x25fe036804692df 0xd4c2a5827d09ad 0xb041fa454b857a) (w 0xd441a485289303 0x98c14185369307 0x261607f86268a6f 0x233419a860b09b5)) (q (w 0x7be0f7859a8c17 0x6323c4c0a30f11 0xa4120418d8052 0x8f6014823c8483) (w 0xff20d2c0290349 0xa400543fd8052 0x4601480108017 0x8fa00ac0290029))) (q (q (w 0xa44a9423f8052 0x254e15c82988053 0x49a112c1e70449 0xa0c1924127832e) (w 0x12440b04987814a 0x262e005856a9313 0x22e24c6c0ad0429 0x5ec2aa498f84d2)) (q (w 0x54008855882f7 0x1bb444749918016 0x54008898a8ddb 0x264e08781fe9317) (w 0x14b24cac5950835 0xf0a4cbc00b002a 0x19401549999126 0x267601983249337)))) (q (q (q (w 0x134a4cfc3cb0765 0x267a4d0c231046a 0x1c403d499f8262 0x1a4060818c9347) (w 0x269612080df01b6 0x6324d3c13112c9 0x2592125c24d0496 0x10dc34349a98252)) (q (w 0x8d408f81f09357 0x265e0088996935b 0x256e00e823512b5 0x26324d7c2730e09) (w 0x92c3a8498d82a6 0x26ce0da814c9363 0x9c418981d30c15 0x136424384cb02c2))) (q (q (w 0xe40a684b9097e 0x8341de81b503ce 0xc2c192890d0412 0x9c6135896682c3) (w 0x13644a5c94b090d 0xef40da814d0972 0x11e43f2845505b6 0x1c0c00184770146)) (q (w 0xc8401b86dd0b4a 0x10f42d186c10616 0x12b449f47e58b4e 0x168c36087030b5e) (w 0x24fe21e85a50616 0xc2c4b3c271062d 0xdb421e85a50e06 0x24fc04f809b06de))))) (q (q (q (q (w 0x1c0c0018160927f 0x168c36e86c10b4a 0xdb41b485ab0b2a 0x16bc27a878906de) (w 0x11d2001c0a1087a 0x9343a841618812 0x180e27c86028ea3 0x262e1ba837b1315)) (q (w 0x7c2001c0030fc9 0x104c12941f1832e 0x8dc3f2c45f08ea 0x1dd40c649b5889e) (w 0x221412947758496 0x26e6204841a936f 0x226a4ddc93f1081 0x1b0419086dd057a))) (q (q (w 0x24fc185843d0b46 0x226e38e89bb0702 0xa044d583470b65 0x9ac185832112c6) (w 0x10f42d186c1057a 0x16ce49f871d1136 0x226c32d83470a6d 0x169c360809b0642)) (q (w 0x1c742d984430b46 0x169e3ad893f0616 0x11e20cac1950249 0x180a2d9c78d1366) (w 0x9ac13482710922 0x1c761b782708c07 0x221a001c0030b4d 0xf7421e85a30dba)))) (q (q (q (w 0x1f1431440038006 0x19ca2d3c10f0c12 0x21623adc0ad0152 0x194a42cc88f0dfa) (w 0x17e2443c0030866 0x24ec0fe811302a2 0x5462ff85ef0f8a 0x16c437286fd111d)) (q (w 0x26c411e46fd8c9a 0x174c3ad81fd0fb2 0x1d3c35585a702a2 0x169e1a6886082a3) (w 0xc0a847d981f2 0x21863ad85fe82a3 0x934125823d1351 0x54c43082150bfe))) (q (q (w 0x54404880930ce6 0x54621980030c52 0x10044b887f30789 0xda41a685a8878b) (w 0x5460a888868fe7 0x1cf2414c47b1051 0x20da41fc369107e 0x85c32945358a6a)) (q (w 0x54600181510436 0x13b2370c6e11039 0x226e18588879026 0x24ee0fd81130e99) (w 0xf941ca834508cd 0x1164185822f08fa 0x1fae3f5831688cf 0x82421484671275))))))) (q (q (q (q (q (q (w 0x2842cf83631136 0xc2c18d8269065e 0x199400185ff01fe 0x2843f944678006) (w 0x1994233868d0fe7 0x1632233c00302a2 0x24ea49fc303060a 0x14f427a82090852)) (q (w 0x91c1858269062e 0x163249dc0030d56 0x9bc26d496386f6 0x1994050893a9353) (w 0x244c35a493b8006 0x26ce05089b186d2 0x1bb618586ed0f61 0x119e0a884671275))) (q (q (w 0x167c2ff83631309 0x24ee22c831b08fa 0x12ac4c2c78f1285 0x26ee27684f30e06) (w 0x4c449d80d303fd 0x1a5c09881fb0cca 0x19943f980030d1a 0x1fce001846702a2)) (q (w 0x23fa438c05d10e1 0x7ea47fc2dd04fa 0x1a5c49dc131048e 0x26f600186ab0006) (w 0x26f24dfc1bb01e5 0x223a233c4670fe6 0xa6428c86c10142 0xc5a3f9c30b0502)))) (q (q (q (w 0x197c3dd82810a6a 0x142c2cc45358616 0x16762ce85c0937b 0xc5c29986c11211) (w 0xc2c13489c18502 0x1e3c2e689709387 0x28444d8208938b 0x221e4438208938f)) (q (w 0x22b24e4c13d02e5 0x16fc29c857707ca 0xc2c13483170ea6 0x199c4e186a0915b) (w 0x8bc2178151115a 0x13a24e1c46703f6 0x9ac01682530326 0x1b2418b845f0cfe))) (q (q (w 0x150428584f50e06 0x113c050888f0a92 0xc2c32e86990d22 0x7ec0ff89c3045e) (w 0x13a62338151085e 0x199c3cf874b0759 0x271a1d6c2690616 0x9a41d6874d0852)) (q (w 0x13a408981510616 0x223c3bd86cc875b 0x14c204895689d3 0x1b7405b898708ea) (w 0x14f429984ad0d82 0x25dc2a4467f8142 0x9c4484804d0e97 0x1fec33f83170a6e))))) (q (q (q (q (w 0x26ec1b7836d041a 0x2840ad830b0b3e 0x2714447477b889e 0x1a64050830b0ef6) (w 0xeb60a883ad0cba 0x14d64aa83b90a69 0x82410684250cfd 0x14f427a80a10ff6)) (q (w 0xc2c18b815b0cff 0x9a418589c104d2 0x14d623381510a6a 0x1a14217883f0d21) (w 0x14d432e80a10ed2 0xeb62338151075a 0xecc1d880270219 0x4c4086c1ff004f))) (q (q (w 0x119c1d68535879e 0xa1c0a48546875b 0x119e4688850850f 0x1fda2a3c1dd10e1) (w 0x51c1e0477b869a 0xfac4bd4405880a 0x1fde04885568f3f 0x19342d886c3111d)) (q (w 0x216408989c88d87 0x5241fc30b0a7e 0x150242cc35506b6 0x223c14380531312) (w 0x284185864d0d86 0x10bc2cf889b0f12 0x194c0a8864310e3 0x1fea44dc3ad0006)))) (q (q (q (w 0xa1c2a4827109ea 0xa1e050830b111e 0x19324aac9bb0f11 0x226c1438977885e) (w 0x19542cf836f06da 0xc32981510c86 0x1d24189489b875a 0x1d4c21086b08e93)) (q (w 0x1ac61f283130e92 0xe9a4bdc9bd04b1 0xe7437e82990822 0x1934185864b0f72) (w 0x262c1cb464b8b62 0x11a408185ef07ee 0x1641a282ed0bae 0x11ec36183130532))) (q (q (w 0x1c0c05080030ca6 0x24242a2851f0a82 0x9c2234c30b0b62 0x251c14b82f10ff2) (w 0x90c20081490832 0x28413083af07c6 0x173432583cf08d2 0x12b40df851f0b2a)) (q (w 0x15242a085450f1e 0x19342d880a11212 0x544321830b085e 0xc1d686531136) (w 0x19244d986428487 0x90e0a883ad0486 0x9a437689210fe5 0xeb6050831b065e)))))) (q (q (q (q (q (w 0x11a6185867f062d 0xd8c13480ff075a 0x1a5c34685ff0bb6 0x544332815b0142) (w 0xeb60018243043a 0xb5e20f82d70835 0x199405089b10759 0x5440018243043a)) (q (w 0x11f449485fe875b 0x1a3418d832f08b2 0x8741b183450006 0xc10e86650b3e) (w 0x76439f80b88c97 0xf2c3da40b980b2 0x20cc104869f084a 0xc09880a11376))) (q (q (w 0xc10e8665043a 0x3e43bd464b8c96 0x1994050830b0c96 0x11a2325c003043a) (w 0xdbc27484db057a 0x109419a80a10616 0x2840ad89bb0412 0x802361c0a10bb6)) (q (w 0x91c34f83cb004e 0x1b0c09880a11066 0x182a361c0030d56 0x26c436146ed84a2) (w 0x199405083ad0c96 0xc1218151043a 0xeb605085da8487 0x192e00188710ca5)))) (q (q (q (w 0x12b405b804d0e39 0x192c29b89090a92 0x1fec2cf80a10616 0x192e1a480a11376) (w 0x82421284e908d1 0x26ec234c0a10616 0x192c1b7854d0142 0x190c05085db066a)) (q (w 0x13a6121815b02a2 0x11a2325c51f053d 0x11a618c853d09ea 0xc2c143867f0629) (w 0x176c1b6836f09d2 0x56c0a886430142 0x190c0ad84690486 0xa1e274824302a2))) (q (q (w 0x24a205cc0f70171 0x13a623d846986ba 0x190c05089b1050d 0x20fa0a8c1510486) (w 0xa0434c8825122e 0xc2c44785450a3e 0xa1e10e85348487 0x82229ac2690e91)) (q (w 0x151427a858112fa 0x223a2a2c88f0a92 0x1526134830b0df2 0x150a33fc1e1110d) (w 0x19fa13ec36f04fa 0x26dc01245438616 0x126c0fb81eb0242 0xc5c28185c70a7a))))) (q (q (q (q (w 0x73c4dc40258eda 0x19fe02680b683d7 0x1db401284a5013e 0x113c361c30b04d2) (w 0x24ba37cc151046e 0x54237ec6bf0dfe 0x209418b46ff8d86 0x10940f984e70ea6)) (q (w 0x1be40a8830b0dfe 0x5541ff83c68dff 0x90c13d86a108ea 0x1b0436e830b064a) (w 0xc5c3508533079a 0x55618588250a92 0xc5c3a681ef0a65 0x12240f584ce83df))) (q (q (w 0x16540fa86190746 0x14f429c84290936 0xc5c0f7809b013e 0x1be4185882502aa) (w 0x1bfc118823508fa 0x102414a415582a2 0x1ce405b8325039e 0x12b436082dd0b2a)) (q (w 0x14f4299853907ce 0xc2c41283171202 0xa92121c4550842 0xf9c16e829590c6) (w 0x15e448085330242 0x90c1858825062e 0x554212842108aa 0x1be437f82350462)))) (q (q (q (w 0x1bb418a415582a2 0x1d0c38185950d7e 0x1b1c2ed84ed09e2 0x90e33380a1125e) (w 0xe040a8830b02aa 0x86c12141558df2 0x54418586f902aa 0x23c20aac47d0702)) (q (w 0x170423a82530826 0x1d0c24d86dd0a06 0x19740f081f309be 0x113c0a882370866) (w 0x2844dd892e8437 0x55410d86988487 0x223c27b415588fa 0xdb4292878f0a52))) (q (q (w 0x13b4279826306de 0xc2c10485430bb6 0x7ca10dc44f03c2 0xd2413843a38936) (w 0x14f42e083170ee2 0x294051827d0746 0x78411b830b0436 0x1d4c4a1421b8742)) (q (w 0x137c27386c10956 0xc5c3d988f084fb 0xecc1d8826107c6 0xece46b84de8747) (w 0x9f40fb81130745 0x9f622782370616 0x139c16e875312cd 0xe8c08981f709be)))))))) (q (q (q (q (q (q (q (w 0xd2413e809b013e 0x54411b830b0916 0x55413ec3cf089e 0x90c333415588fa) (w 0x11f40aa82438866 0xe8e23f815582a2 0x14ec0aa86f90d09 0x10cc1d143c782a2)) (q (w 0x199c05086c68747 0x1a3c07c81510746 0xf1e0aa83c7079b 0x55432d821b02a1) (w 0x54210dc3a3078e 0x5541e6821b0a76 0xd441a4873882ab 0xe8e1d283168437))) (q (q (w 0x170a1d2c2690d61 0xf1e07b805903b2 0xdd42c683050bca 0xcbc1cd83950bd2) (w 0x122c2ff834501fe 0x54411b80030636 0xc35581550d1a 0xc35581510a76)) (q (w 0x19721e6c43302ab 0x55437c86fd04fa 0x9f61e68151046e 0xc2c3a284250d85) (w 0x54413e8242879b 0xea4193415582aa 0x9f61a683a48487 0xa721d2c7e30c21)))) (q (q (q (w 0x13d428f81bd0032 0x14f429c82350462 0x7843a383170e8a 0x11fe0ec8258837b) (w 0x153418a44f781f6 0x150e3818525862e 0xdbc0aa84590616 0x9c40de454986da)) (q (w 0x8243c48987063e 0xdb42a484ed0a82 0x5440f0830b06de 0x172c2ca892c837b) (w 0x12e43c685b312ae 0x246435a44b9890e 0x8d4092454983c2 0xc522d9c1f303ea))) (q (q (w 0x170e38183171352 0xc92137c26f135d 0x1e3c18b83150a96 0x82427684f30e06) (w 0x112a192c1e10616 0x94420f841d0812 0xbb43e8831f016a 0x16541ae80ff0726)) (q (w 0x14f429c84ad0a3e 0x9a41e683170462 0xd8c185831b065e 0x17fc1b6836f02a2) (w 0x921e6c00302aa 0x9bc214842503de 0xf9c0f5402583ca 0x124424482a5099e))))) (q (q (q (q (w 0x8d4118849b0c32 0x9bc18b87450a7a 0x15044ce80b683df 0x1a32137c09f094a) (w 0x1a7a1e6c003079a 0x152e44784f3886e 0x19942a585430a81 0xdbc22c830b037a)) (q (w 0xc1e6815506da 0xd7407f8914837b 0xc5c29c851f0532 0xc2c18d8271065e) (w 0x256c0fa43cd82aa 0xd8c1e6454b83e6 0x1a342ff836d06de 0xc0de831f0136))) (q (q (w 0xbdc0298294837b 0x14e428f8299053a 0x26c1858271062e 0x6f42a1826e852b) (w 0x1164185836f06da 0x25720dec36902aa 0x15021e6c54d080e 0x1ac618586b50e6a)) (q (w 0x942e1859103dd 0x9cc4318694804b 0x7be1858317062a 0x7bc29986dd12b9) (w 0x27c01284070546 0x55422c86b10136 0x14ca012c30b02a2 0x9422a869d0df6)))) (q (q (q (w 0x17341e68316804b 0x16a42a0878f0e06 0x1a7a0f7c30b0d6a 0x14cc36e84370e7a) (w 0x56c185854b062e 0x26c0de802502a2 0xc0508665013e 0x1534142869e804b)) (q (w 0xc8418b8315086e 0x137c27386c10ea6 0x150c2e342a38616 0x1a7c0af881b050a) (w 0xa8c0128425086e 0xc2c0f780a10cca 0xc0de815508b2 0x10dc28e869e804b))) (q (q (w 0x1de44a180a10cca 0x171c2e484ad0e06 0x9422a875f0b9e 0x1b3a012c1bd0006) (w 0x157c3cd41bd81f2 0xbcc37941ef8e06 0x6c14988630642 0x1b0429b83208527)) (q (w 0xc2c14980bb0946 0x13bc25c42938136 0x181c179840712ba 0x12440a8815b068e) (w 0xbce1b683248547 0xc5a192c22f01bd 0xc2c1b281ef0526 0x6f61b481bd01f2)))))) (q (q (q (q (q (w 0x2842a44025804a 0xa4e20089aa83df 0x204a1e6c31f0529 0x10cc01244ef8a9a) (w 0x153605082f28a87 0x12e415187bf09d9 0x181c1c342a384d6 0x147c2af849112c2)) (q (w 0xe9429c87030032 0x29418583170e8e 0xe9617e85490146 0x150225cc2f709b5) (w 0xc2c447883309de 0x10a41ce85b289df 0x123c25a84bd0786 0x1d7428f829d00a6))) (q (q (w 0x14f429985390936 0x26c04f8271062e 0x13e21e1c28109de 0x15340f744bd8922) (w 0x197c21780248a93 0xdbc1b683c30a86 0x11640a8815b0616 0x150c2b643c382aa)) (q (w 0x9418583c30d5a 0x15240a841bd837a 0x5560de815508b2 0xe9405280a30545) (w 0xda417e85731362 0x5440ad830b02aa 0x4644b74155837a 0x46c1348710837b)))) (q (q (q (w 0x13d411281bc8547 0x46425e853d0a66 0x14f424d81f303ea 0x1b7439e41bd83c2) (w 0xe96219865e844b 0xa8e15184290e99 0xa8a1e1c74b0d69 0x223a151c11b04d2)) (q (w 0x16c1e144bd8e96 0x50c082454386d2 0x102439c40a5814a 0x1cc40ca86be820b) (w 0x152641e818c832b 0xc5a2a6c8351205 0x126613988b10932 0x11bc1fc824b0a91))) (q (q (w 0x27c02583c28a93 0xaee15d82ac8097 0x1aba2b6c9350836 0x11b22d4c0f900b6) (w 0x20ac2b645b38482 0x14f429c849b0b2a 0xdbc1b6852503ae 0x1a1c20086ad0adb)) (q (w 0x11640b38689085e 0xa522e1c30b0546 0x1a561b68295813e 0x1a760eb894f0a79) (w 0xf6c37484b30d35 0x7bc1d244b387b2 0x2da1d2c30b0d5a 0x1c0c256826f079a))))) (q (q (q (q (w 0xdb418585250a7a 0x16c1d2836f04df 0x75c259838108b2 0x13ba1d2c5c3085e) (w 0x1ab41b7836d052a 0x10bc31c82810ae6 0xe9431d84590616 0x26c13887ec852b)) (q (w 0x12c1b280bb05de 0x16c07c85a90a86 0x94a025c30b06d2 0x101c418409b937a) (w 0x268216ec2f105ba 0xbdc41d4365839e 0x21bc3db831f10c6 0xc2c02d84990fd6))) (q (q (w 0x24d21d2c26903ae 0xd741cb82ed0302 0x17bc42785d70202 0x19342d886ad06c6) (w 0x192423d842f0b72 0xa5431681d702ce 0x1c2c0fb41678616 0x1164185856c8303)) (q (w 0xd1c0828764852b 0xb741b4825f0696 0x2492082c231046a 0x253428f826305ee) (w 0xa5429284090a72 0x8d416e845906da 0xc2c15181050462 0x11540fc425f83ae)))) (q (q (q (w 0x6f418b85250c06 0x78405285db0146 0x11641dc84370cca 0xc2c151810505ba) (w 0x194c31f825f03ae 0x1a7a051c1670d46 0xc2c12f80a30d5a 0x59c31f86530d46)) (q (w 0x12e351804a8147 0x7ca027c04f02c5 0x2652052c1e10e16 0x94c08a8507055a) (w 0xc5c13181d70302 0x1004356836d0d3a 0x29433284370d3e 0xc2c15182dd0146))) (q (q (w 0x18fc0eb865308b2 0xf5c3cf40a382ce 0x6061eb844a820b 0x23fa0dec1470f21) (w 0x1ba430541f985e2 0xa56123879284bf 0x1522151c0fd0a8d 0x16c41142ad8482)) (q (w 0x173c21487c0879b 0x41e200873d020e 0x1b7428f88a50749 0x21542998539063e) (w 0xc2c13487150fd6 0x1a5425e43a580b6 0x10bc32f82810d5a 0xc2c219866103f2))))))) (q (q (q (q (q (q (w 0x10bc34d444b80b6 0x242418b85370933 0x1c0c36286c10f12 0xf0c25284a306da) (w 0x112c05083cd0c3a 0x18ba1e1c30b00b6 0x26cc1e183cd8866 0x112c3b486348897)) (q (w 0x5420b3c1670786 0xf6c21643c38c9e 0x24bc17984f507ba 0x26c418581e103de) (w 0x5520f7c3c30142 0x1c5429c85771172 0x2ea179c30b04d2 0x19821e1c0f700b2))) (q (q (w 0x11640f781550866 0x1a4c0aa41ef82ce 0x59c0f7828705e6 0x7be1ba896282cf) (w 0x59c35180250145 0x59c025868c8147 0xa1e012863e8097 0x12e0b386a30096)) (q (w 0x18fa179c7f10c7d 0x7b43518151074a 0x106a1d2c1670146 0x212c3ba43db8332) (w 0x75c39f43dd8496 0x1a8c012863f05e6 0x1ab4279402582ce 0xbce0b386650616)))) (q (q (q (w 0x8fc156807101e1 0xc0c182858d0186 0xd7417983630726 0x3d407b85ff0bca) (w 0xe9434b832f004a 0x199405186290636 0x961d6804b02ce 0x1164012805b04dd)) (q (w 0xb7402583810d46 0x1a8c143816703ae 0x115439c402582ce 0x28e0a281068097) (w 0x3ec180870709ed 0x41e181839681f7 0x91c1ae81591215 0x59e4df822a82b3))) (q (q (w 0xb8211fc34f0d99 0x9da137c1d3039e 0xc01242878586 0xb7611881f2804b) (w 0x962179c0970db1 0x1f2180c25506ca 0xa606180e10052 0x1cc07940e181b2)) (q (w 0x6ec0c6436586f6 0xbfc32584a8874b 0xa217fc3c300b2 0xc02014c06501fe) (w 0x1744bf43ad891e 0x8bc1288936885b 0x12ce050890e8897 0x8d40fb818f04b5))))) (q (q (q (q (w 0x8d40e980a484b7 0x31e0ec80c6814b 0x27c02682830d79 0xa0e0628014813f) (w 0x1e8a25ec0a10be1 0x2692277c43d11e6 0x1b403e453781fa 0x151e1f188268a87)) (q (w 0x1ab20e5c1cb04b1 0x182228ec51d0846 0xf6420c454991ba 0xc741df456d87ae) (w 0x894429431d884e 0x2844b58168844b 0x168c36e85af09ea 0x9b6029826c82d3))) (q (q (w 0x1112188c31110e5 0x78c16e416982d2 0x8d40f8883885bb 0x234410441f183a6) (w 0x1ce218ec42b063a 0xbf42b6426584ca 0x15e4215874c8adb 0x19822b9c11b04d2)) (q (w 0x1c322d4c67d0872 0x4fc4a245b18dce 0x12ac3a989848b87 0x176e08086268baf) (w 0x17422f7c1c7049d 0x9432345d181ee 0x182e0df88a08c07 0x17fa30ec2691141)))) (q (q (q (w 0xde41cb464b86f2 0x1a761bb891a8d2b 0x11e2356c37908d1 0xc62358c36b080e) (w 0x15a425680bb0036 0x253235ac55f0e06 0x184235ec2390466 0xfbc15f88ed00a6)) (q (w 0xd9c17e84191282 0xbc00d860e857f 0x2d405d8319062a 0x1b0e373888a87df) (w 0x1962367c44f0da9 0x162c1fa46d5804a 0xbec05e43f585c2 0xbee0eb8708817b))) (q (q (w 0x26642c1852104d9 0x15cc213871484db 0x162e15e89528b07 0x1dca373c6f106e1) (w 0x1ba621e85a50d92 0x1bb6477827f0531 0xc52378c3f70769 0x8dc2a446f3861e)) (q (w 0x43c40646f9845e 0x1bf64bd895e8df7 0x1bee1d886fb07f5 0x1fdc05a87250175) (w 0x2684304820112ca 0x3c00484dd0a52 0xd2c1178623021e 0x75c0e7860506d6)))))) (q (q (q (q (q (w 0xcd428584ad0d96 0x111439b84ef0b5e 0x153a26ec0f90b42 0x2400983690862) (w 0x181626e8629001e 0x1b74217873d0ab1 0x4c302838b0aba 0x3e417e800f0012)) (q (w 0x19ca26ec4dd0c52 0x5fc37d4605887a 0xfac35b46fb821e 0x21fc2d246b784c6) (w 0x1f9c30446ff888a 0x1826087822f046e 0x86429688e50aad 0x4c2178559043a))) (q (q (w 0x106a383c00f0012 0xf94200844f0dc2 0x16ec2ba861c8dc3 0x1c1c37c844f103a) (w 0x24009842f0ab2 0x15d631583e5001e 0x16d40a586dd1175 0x20740d781d30072)) (q (w 0x11342bd86e10dca 0x188c1d48401089e 0x139411b842f0ab2 0x15ac00780090026) (w 0x24009862b0aea 0xb0c0414575801e 0x20a2bdc2770596 0xed41fd822d058e)))) (q (q (q (w 0x5a116c1030af6 0x77c030822d078e 0x186c0c186fb079e 0x43c26e86170aea) (w 0x3c004801302fe 0x155c0a284c68af7 0x5c07b857b0c12 0x10bc2ac810f045a)) (q (w 0x77c26e86170c56 0x75c030817f0306 0x186c37d83cf0a5a 0x3c00480130aea) (w 0xcac35685ea80c3 0x185c23d80250a9e 0x24007806109ba 0x5b411640618026))) (q (q (w 0x21da0b6c21f02de 0x19cc22285a50d92 0x3c009800900c2 0xed4143839682df) (w 0x17ac1f1837901fe 0x113c3b8845f068a 0x2422c810f08fa 0x1694364816f0c36)) (q (w 0x19cc26e8617088a 0x3c009800900c2 0x5b41e1801682df 0x15e07b805682db) (w 0x2334170855b06e1 0x113c4208161120e 0x1c0c18d84dd0c46 0x16542d186dd0b4a))))) (q (q (q (q (w 0x18433984450b56 0x8cc00780130012 0x259429681d70472 0x11142d784ad02da) (w 0x43c0bf86fb0a92 0x11640f684dd0c2e 0x4c00480610ce6 0x5b60b7822f001e)) (q (w 0x11142d287031131 0x4c00480610ce6 0x24009852f001e 0x14920b6c16d001e) (w 0x1064211833d05aa 0xf8c20086cd0e7a 0x188c21a846f0ab2 0x1b742d2870306ba))) (q (q (w 0x11042d585950b46 0x19cc26e86170c56 0x3c004801300c2 0x5b60b6862b048e) (w 0x18520b7c44f0fc9 0x184339816d0006 0x5b600780130012 0x1b2428586dd1369)) (q (w 0x11042d785a30b4a 0x15ac012862b02ff 0x24030867302da 0xe9a0efc00f0026) (w 0xc94309422d8eaa 0x9de13082770596 0x19cc0b6817f0ad5 0x3c009800900c2)))) (q (q (q (w 0xb2e44e8524850f 0x1cf42108423067a 0x153a192c5590d9a 0x4c00481df0872) (w 0x1bc415943a7801e 0x3fc04a836504ee 0x25c00b835d0e82 0x155c12786d90b8a)) (q (w 0x6240c1810f074e 0x16bc27a84dd0c2e 0x15ac0ef854f087e 0x19cc143862b02da) (w 0x3c009800900c2 0x1ae40c584da821f 0x1c5418c830d113e 0x188c087852f04d2))) (q (q (w 0x16940df870309ba 0x16b429085a30dba 0x1843398287087e 0x17cc00780130012) (w 0x2600780130012 0xc92009c0b107b9 0x1c0c3ae86dd086a 0x19cc22085a50b46)) (w 0x11641c0852b0862 0xc3 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,991319),(4,163),(5,119860593524869),(6,557135889458790364289495687303),(8,119860593524871),(9,549710363957796167558135799953),(10,119860593524883),(11,657604719426961424),(18,2072663),(19,127558718095509),(20,68007944116079295816859781),(24,10846928735012546469897),(33,67102725612504056029503623),(34,563006585048932444),(37,37178380014216029816602668),(39,1333091880732508167),(43,18790817809),(48,9335065929420490457220),(59,557139212270719285252192338054),(66,155037179535383),(67,186923150925843),(69,1720571877619720262),(77,24763662384),(79,51682885238791),(81,56631157514281),(82,3691421741),(83,3173083187703512612868),(92,180241),(94,1657385142790660173),(98,122060556427411),(99,66524480274449),(112,37388999907752435237147534172206727301),(125,6510313489),(130,4612176960270029504558),(131,77379554490089513927573649),(132,66524144902182),(133,20871856238),(134,1044961019980849316),(136,1035923583082487942),(145,10773132750418941878276),(146,10773348923201055662084),(147,10773389486384832880644),(153,101167217877125),(154,125906430894253),(156,810742502202318980),(157,1026915284316102788),(165,262460819745340580137078677510),(166,10847144907794660253702),(167,732949363068065805943653335046),(168,92915846799412),(170,11342266455),(172,9335079445719279730836),(175,4501469476429635403846),(176,25636585519),(179,67102098400679855119319182),(180,66527366406199),(181,56630687752233),(183,1720583986340667452),(188,1711436585125773371),(189,1580821747216007212),(191,8389599285),(192,4021845121114304888878),(195,1878069772278227021),(197,180326282944580),(198,102266259734690),(202,93098061459255695694430212),(205,130870204740245898366582796),(209,8117414164280978440340),(210,1135034664815788228),(212,1067474069577007252),(217,1396146124410445839),(219,15680227885003563122702),(222,13209264929289064030255),(223,3416421),(226,68726859538480),(229,175925014896672),(245,24696946735),(247,9150598493085333971064),(248,13578190803563866112045),(252,5839118344),(261,11437445226701466550279),(265,77380587521266241387331744),(269,37782842991578438326140972),(274,8121016414),(275,15385134029617613914138),(277,67102098387169056237207694),(278,881490688558689488571284078660),(286,103915996954786),(287,1720571877619720230),(288,139100905914530),(289,68726389776471),(293,860288145685758111),(301,1441321209106374688),(302,887298196832829572),(303,13577362137386958168112),(306,262473817026211139640973705260),(310,5963283469650676715366618245554181),(311,224857241894961),(312,3911115110478472429574),(314,15302492357),(316,15302434948),(318,68726255525970),(321,999920077381402771),(327,18790744069),(329,123157584142432),(330,139100570427539),(337,779215654939140231),(338,1837526928123871308),(339,923326993851793540),(340,1319612968828518444),(341,932334193106534532),(342,76473007690303589288525983),(343,208915598770267),(344,986377388634980484),(349,37480722248671019294900268),(351,18481798375108871956450238646725603914048728328479238311493650),(356,193520556679200),(357,59489849137681396957854288591679340626),(358,1837528577726980174),(363,202317387915312),(366,20670013493),(368,1842030525603495980),(369,1603350193733673028),(377,170434436194357),(381,68726389440553),(383,573457),(384,1819630178432098336),(392,188022797295635),(398,33249260496571285398544406),(401,7382769712),(403,196819494412375),(412,1711436586065633325),(423,1612356293946564646),(428,229256563826765),(434,68009715161141307633746065),(441,9445746396066469306528),(449,262474118076930293647676858374),(463,213861857525859),(465,1531279405287620645),(466,860289795288826018),(468,24093106279),(469,1603336999258103813),(470,96717976517622334046126084),(473,20737638510),(481,2293777),(482,68726389522470),(483,491537),(486,136900472389672),(488,68726389776454),(490,22817767429),(493,1657385140105904173),(494,549700692145365843807275499665),(495,2150187974379703077300932383662086),(496,56631358783520),(503,102769025321356900470194208),(505,208915598770235),(506,307042076882518952194490089516),(509,138554371571884),(510,105015844151461),(514,1612345298024587311),(519,16040902830),(534,59848063818106017361830023),(547,8120434696),(548,210015110357086),(549,13577943169907602989089),(550,68726389399605),(553,18790817814),(561,1711436585126035516),(562,37783433323425291303231529),(563,1400679964164792358),(564,9445872500154973225119),(568,68725651120160),(569,207266130001999),(575,21475098641),(577,213856219611140),(578,544961945942654984),(579,216055242866692),(580,218254266122244),(581,8389361717),(582,1751958533056086060),(583,222652312633348),(584,224851335888900),(585,1603468391569203268),(586,1878069772278341724),(587,68727664844892),(588,16710983782),(589,3547445),(590,227055459819558),(592,229254953050189),(595,3449113),(597,3514649),(598,3547417),(599,3350811),(601,66526292402229),(603,3350821),(604,37480611550193828399554638),(605,3252519),(606,100066162040855),(607,3350823),(610,3449129),(612,3547433),(613,1769972931565568044),(614,15237452008780970213426),(615,1783483730447679532),(616,15237560077027937501210),(617,1819512527466643500),(618,66524480446514),(619,1751958535203831884),(620,1769972933713313868),(621,37480611550193828399530060),(624,2531609),(625,436900847075794976),(626,68726255165481),(628,9335174021314206433439),(629,2548009),(631,8120967260),(633,136351723749478),(634,3547447),(635,21475631121),(636,224307217989731),(637,37480611392548597437677612),(639,14021128846212858519629),(645,3547457),(646,3252551),(648,3285319),(649,3318087),(650,3318109),(654,6912983127),(655,3481929),(656,3514697),(658,102763269937208102918701134),(659,3318111),(660,1783483732595425356),(661,80273342496875),(662,756685010740740136),(663,1026900988382969956),(664,1134987379439861884),(666,486444291670638674),(667,76472675441733133778714769),(669,8389402677),(671,463926292795129878),(673,62870046294216368882516103),(674,4058747614811979702294),(675,125905088127045),(677,762601289891174015509872132102),(678,4058770141607484588068),(679,963850593599782998),(680,262474118076966323544475885574),(683,819735405523927094),(684,1035908187637710950),(690,3514721),(691,1008926177124515936),(693,810728206269186100),(694,24696938593),(695,8412544059460069523593),(697,55531914305577),(699,3481957),(700,3726683693039764258852),(703,3449191),(704,3481959),(705,186923755151401),(708,153935319138323),(709,180326148710470),(710,1117012568181407864),(713,68727597662268),(714,3481969),(715,6493974569610130817105),(717,1860053722890649650),(718,209460656488470),(719,68725785681975),(720,8120664096),(723,68725987008544),(724,7181353014),(728,68727597809758),(729,1153060607593136290),(731,7674638263316085088398),(732,126455917699124),(737,262460819782225059435908317188),(738,991249),(744,10604380193),(745,828761848581095557),(747,28790415382),(749,633900261816965561004399517841),(756,9445746396616225054880),(759,131404458836150),(766,1842030525804879918),(769,139102583685172),(770,1693489809132142724),(771,1837526928593756238),(773,1878060425154437188),(774,103366442524805),(775,3911083585281550499844),(776,180326417072136),(777,66525017374773),(780,1387164214124494853),(782,195720318345317),(784,188022327394323),(786,50582098542614),(787,77380403053828803833544864),(792,50582098542600),(798,21475328041),(802,27985150020),(805,1117016417613045880),(808,1657368647431487533),(811,229252738285621),(817,68727597703228),(820,21475631145),(821,8120967209),(822,218256749289476),(823,9334975842585475760268),(824,25636380763),(825,1116972980930379896),(826,13208364209366676987945),(831,18790662151),(837,123625283092460846325055492),(842,77379554481079565960872095),(846,77379554463065167384281233),(850,27985223767),(852,202317387915335),(855,436900846270414856),(856,25636380751),(857,25636610142),(858,194069976580101),(859,1711554783766872141),(860,25636356179),(861,3023205),(862,37782843000590586591289390),(863,169328817659957),(864,3383639),(865,1396182408629723183),(866,3383607),(867,30240126795798),(868,3416445),(869,21475631152),(870,25636585575),(871,68726255222832),(872,170432557146134),(873,227055459819542),(874,139102583701558),(875,1540282755446104086),(876,170427993726998),(877,22817767511),(878,3383679),(879,6936791011218947203212),(881,4612235516962333753426),(883,32040076422541273759072332),(884,68727597793340),(885,544988887534764064),(886,13209345994085242626116),(887,209460992016416),(889,22817767443),(890,6510305312),(891,495449291633590304),(894,60479649480736),(895,68727597793372),(896,13135613059886018494500),(897,3416405),(898,32039854985043494433767428),(902,210015110414430),(903,3449173),(905,56631023558711),(906,22817841234),(907,436899746759082016),(908,68727597736033),(909,1396149423549374502),(911,25636610158),(912,21475328045),(913,3137857),(915,68726389342240),(916,125906430894213),(917,247725470517608480),(918,66524144902180),(919,544965795038437381),(920,169328482099236),(921,3137905),(923,66526963810336),(924,32039854985043497118449708),(925,140754468700341),(926,25636429918),(928,139102919516319),(935,139100570427540),(936,6789226074075533926550),(937,3514709),(939,3449209),(940,3023129),(941,9150409306713055330424),(942,3383655),(944,25636356147),(945,968361341395042451),(947,24764170350),(948,139104932864181),(949,8117504253864033755205),(951,32988906012704),(952,208915598639164),(955,1400688211777126460),(958,186925366075460),(959,3449161),(960,549490835277103142),(961,118209647992979),(962,1711498158918287452),(963,2793801),(965,13209264933140576002086),(966,170427993727014),(969,103366442524819),(970,139100570427525),(971,208915598770268),(972,22817824836),(974,186925366157403),(976,193520556802080),(977,23623114844),(978,563017030878855200),(979,162730472685576),(980,208915598884909),(981,27716984926),(982,180325276237865),(983,22817841244),(984,186923755470930),(987,180324605132841),(989,125356539945014),(990,1878069772278186061),(993,180326417088553),(994,1121496924677243028),(995,810740300292784168),(996,563017030879117394),(997,1603349094557589572),(998,1612349146651181143),(999,4058720595962860273696),(1001,1531393202660483108),(1002,66525822763076),(1003,92370050818182),(1004,8389402711),(1005,195735887585316),(1006,25636487251),(1007,1333121018059104264),(1008,22079078408),(1012,436899746758787080),(1015,1531277205123473476),(1018,238047824592932),(1021,20804198419),(1022,1261038134985228295),(1023,3221487638),(1024,1396146124611698710),(1025,153934379532295),(1026,87421241950355),(1027,67707446749699107198189704),(1028,8191075032088595030158),(1029,210015110307927),(1031,22012264465),(1032,21476155452),(1034,162730942472230),(1035,815243901531111464),(1036,102762605831893554693193732),(1039,1715930838434857028),(1040,107607384908447333017559072),(1044,139104932864188),(1046,24093081710),(1047,1711436585126060123),(1051,196819494412358),(1052,202317388111920),(1054,104466222637215),(1056,8389599326),(1057,846777897163235461),(1058,126458199326803),(1059,121504424468540),(1060,8389599335),(1062,1031425481885515909),(1063,56630687694865),(1064,1612349146651205670),(1067,67102172214685994126139542),(1068,123709890871443),(1069,841831266753511071165618438188),(1070,1026940575633997924),(1071,193520556793888),(1072,1116993323036344440),(1074,202315508867120),(1075,1026918033095172228),(1076,162730942472228),(1077,162738794266665),(1078,170432557146150),(1079,180326685605929),(1082,210563859578960),(1083,208915598712892),(1084,68727597801553),(1085,8120967216),(1086,208915598639163),(1088,208915598712924),(1089,9150553421901131186296),(1090,210014908588079),(1092,3129451),(1093,1720545485649223727),(1094,1396146124343336982),(1095,1540287703248683030),(1096,195719848542285),(1097,1612345298024325127),(1098,13209309965288424726560),(1099,153934379614213),(1103,195719848419405),(1105,1603336998922854436),(1107,25636356155),(1108,13134536697925876686916),(1109,8120434710),(1110,68726255444028),(1111,10773348927599706152964),(1112,1333121018260430853),(1113,66525822746632),(1114,972895727079120967),(1115,103912238424156),(1116,195720251220036),(1117,25636487227),(1118,175930249535520),(1119,981902380337037398),(1120,3221487624),(1121,3221561376),(1122,186923151482948),(1123,4026794006),(1124,1139547059999326328),(1125,180326685524009),(1126,202316515500080),(1127,7674638256168252850309),(1129,1824016129711661132),(1130,1783483733065326668),(1132,794665),(1133,1585335794821480480),(1135,14462706768234515324934),(1136,1135007168165814326),(1137,270246217769156630),(1139,62870636662092569238446220),(1140,99143944944950097314693188),(1141,1396172513025081391),(1142,51509735027116656698627264127892078596),(1144,1711436586065690677),(1146,29319919527919614859411478),(1147,1603411766250586180),(1148,196819494387791),(1149,21475860525),(1150,1035925232349929606),(1153,1603340847884836900),(1154,8389599342),(1155,22817792091),(1156,1540278906820018231),(1157,139104060448956),(1158,1720441585491435542),(1160,18791276566),(1161,1544788004340949014),(1166,237502900961340),(1167,270246217567698966),(1169,8191327264457945768071),(1171,4058770140507771895876),(1173,197366028582950),(1174,202315508604967),(1175,170430141227061),(1176,24696963089),(1177,123709958086810),(1178,202317522141225),(1180,25636356143),(1181,1139536612155629737),(1182,732948758531360015135107252228),(1183,9150598490336890331256),(1184,911161349673182041492402323532),(1188,68010268423848631332905102),(1189,14500672110894157807622),(1190,32040039493016630860300332),(1192,25568968752),(1194,47832446976019),(1195,30829305680793252013326340),(1196,32038674249289996760563716),(1199,202317522280496),(1203,102762605782356157949689862),(1204,102762605728309663215173636),(1206,6913007703),(1208,25636610151),(1209,27716984935),(1210,68726389776432),(1211,136901278089268),(1212,202317387923497),(1215,59847953106111429574983815),(1216,13429788191944442880044),(1217,1783494179029753934),(1222,7010591510957722427527),(1223,23891632229),(1224,1035947774888738918),(1225,101167217795220),(1227,981897982156013608),(1229,7231862348606625349765),(1231,1040457421158785193),(1233,53199193144132843315757192),(1235,1031427681043259561),(1237,123157584068704),(1238,1387164214124494893),(1240,53332152868886),(1241,6510272567),(1242,1720583986340667445),(1245,20871569430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696086,get4 s2696086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b744b884350ab1 0x184298843d0b46 0x159a030c4310ce6 0xaac158806101f2) (w 0x1182030c009054e 0x10c4302410f8692 0x1ce441082be82db 0xefc29382d906e2)) (q (w 0x1094210833d09a6 0x1cf44b886cd1176 0x73c21a85590802 0x165412c87fb03a6) (w 0x1d7436e85210aca 0x16ac28584f5037e 0x16bc2d285a30b5a 0x18418d852b02da))) (q (q (w 0x5b61a886b680c3 0x18603084390aad 0x16920c1c10508b9 0x1120c4c44f092a) (w 0x14ac0a84045869a 0xa9c1558061117e 0x77e0f680090562 0x14b4219816b0aad)) (q (w 0x22fc217855903be 0xac415582a700c2 0x14ac0aa41df8012 0xa9c1558061117e) (w 0xed2127c0090562 0x68a09cc13907f6 0x40c0d483b50342 0x122c17f8345002e)))) (q (q (q (w 0x15ac140825d012a 0x18445f80250a62 0x2415582b1054e 0x14b4272885d0272) (w 0x15ac12e8567049e 0x22fc012853103be 0xac415382ab00c2 0x25b445f41398012)) (q (w 0xac415382ab00c2 0x14b209cc1390012 0x14c429584e502aa 0xaac03088bf004a) (w 0x15ac00482b1054e 0xf240d241a183be 0x4e42ac81a110ba 0x18445f802504ba))) (q (q (w 0x2415882a70556 0x18400188be8273 0x2415882a70556 0x1f32030c1390ce6) (w 0x101c38641398802 0x108429a41a1919a 0x1c020d1c45d0846 0x1ea0d2c703037e)) (q (w 0x1bf20d4c08305d2 0x23406b41df83ae 0x109c116408d8112 0x6fc32b8317045e) (w 0xbc425c422d8e06 0x6440c781f6849f 0x9de416867484bb 0x9da143c4070435))))) (q (q (q (q (w 0x161427a814510da 0x10c432342778cea 0x1ce41318312854f 0x1b7436688bb0846) (w 0x73c2af855d0e06 0x1bd43e7838d03a6 0xbf420086f706d6 0x13d42bf878a8567)) (q (w 0xba60ec884e857f 0xfa441c818f1205 0xbfe02982a0831f 0xb0e1ad82c3072d) (w 0x1722192c1e70b85 0xafe23a85cf057e 0x207a1d3c2fd0831 0x54431643b5884e))) (q (q (w 0xf2606080d682a3 0x11142d186dd1015 0x14c026848887f7 0x1226001864688bb) (w 0x22a24ac5b91209 0x22e200875d0dba 0x11d2105c8930415 0x98c3f744c78da2)) (q (w 0x1396144829c89bb 0xe1a009c0fd0025 0x1ce21c3c36b05de 0x63c20280bd1176) (w 0x164205ec401073a 0x6fc17144058c16 0xbac06085ee85c7 0x2502295c0ed01e6)))) (q (q (q (w 0xbf44b886b1017a 0x19c4326864f0b72 0x1004202841a817b 0x9a41f28492880b) (w 0xeca298c1bf0e06 0x67c1d243b3889e 0x1cbc05d419f8452 0xae049802a874b)) (q (w 0x14d606183751291 0x18ca2a4c0030be9 0x24c03045578f4e 0x16c3d345678122) (w 0x122624486528ad7 0xf7a2bac0250d01 0xcc106820902ba 0x13d4459858b063e))) (q (q (w 0x10fc2d685210b5e 0x19320aec2b9057a 0xbdc373431f886a 0x57420f43df919a) (w 0x1af408282f70f2e 0x10243d4816f0466 0x113c23b82df06da 0x1b242d7850b0c9e)) (q (w 0x190c2d585950b4a 0x191c21e85a30dba 0x117a0aec6030caa 0x117e11c82530326) (w 0xd922bdc0c101e1 0xf5c1fa43658202 0xf7607e83dc87eb 0x1820d2c2690349)))))) (q (q (q (q (q (w 0x30c05f800b8016 0x17ae01286788b17 0x14c02685890921 0x28447a44918176) (w 0x91c06f458981f2 0x1f5c10045f386ba 0x88c10446058ace 0x18260b586868447)) (q (w 0x2642028c051016d 0x1d042fd460b860a 0x188e21c865e8c2f 0x18ae01286170cf5) (w 0xb3a305c3030c15 0xc4c348826107ee 0x115420384db0f62 0x1a6c23b84790d72))) (q (q (w 0x17ea316c2b508b2 0x182c1c9867586f2 0x19ec081835d0c56 0x1ac316462b804a) (w 0x22ec1fa84188c5b 0x101c13481cf03a6 0x1ab60c582f1119a 0x1ab435bc9070dcd)) (q (w 0x1b7429085950c5a 0x168c2d685ab0e06 0xe0434d84450b4a 0x1a7c15a835d08b2) (w 0x9433d862b0656 0xbac0e3840e856b 0x71e057828b01e6 0x37c04b819f01e5)))) (q (q (q (w 0x1f4024801f016e 0x2522207c065119e 0x1564055862d817e 0x17ec03981c7081e) (w 0xddc22185af095a 0x187c30582b51322 0xcac34f810306ba 0x185c012867b0c56)) (q (w 0x17ea15ac0250cf6 0x9433d440f81fe 0x103c33a83948ab3 0x1564195847b06ba) (w 0xad42e285e2881f 0x3c215ac40f0d3e 0x202405f80d7033e 0x19043538154881f))) (q (q (w 0xc742a241558d06 0x13d42e584c6863b 0x5522a2c5850b02 0x76446041558862) (w 0x11fa02cc05901ee 0x10bc35041d981ee 0x9da0aac15502d6 0x10c434142778802)) (q (w 0x100415f415582aa 0x13ac106447f828a 0x10cc33344eb902a 0x10a43fa415582aa) (w 0x46c2c185730a7a 0x1c0c0df87da8237 0x174a2b9c8690986 0x30c4994583842e))))) (q (q (q (q (w 0x3b41a083608b0b 0xc355436181ba 0xc3c13845d382aa 0x9c618c8315061a) (w 0x1d4c26c85bf055d 0x183c14487150a1e 0xbdc1788035077a 0x106c05b88b10f6e)) (q (w 0x146c2c8841f102a 0xf940eb84a50986 0x19f402d82690a62 0x182c3b486828c17) (w 0xcb408d8647065e 0xae418684da865b 0x1edc18c871505a6 0x84c45f461790de))) (q (q (w 0xc3412742138bd2 0x1c0c29086168bd3 0x1a0421e85a50b5a 0x1b429a821308f6) (w 0xd7412381590ace 0x3d404b85dd0bea 0xcb405d80b700ae 0x19dc02d82690cfa)) (q (w 0xe8408d864711b2 0x15e3058683095a 0xc3416982f909b5 0x147c38a886f0f6e) (w 0x18c425284a90e06 0xe0402d82690176 0x183a109c67d01ee 0xc6408e82d30572)))) (q (q (q (w 0x15cc43787b70e2a 0x15c0eb85230a7a 0x40c0ac8567005a 0x46c32382130bba) (w 0x1a0c13483a10cfa 0x15e30588d90cee 0x46e119895102f1 0x1b8a0acc1890885)) (q (w 0x25da0bcc3f106a2 0x193c0a8864302d6 0x86c0c141518866 0x5460a882a68307) (w 0x1e842b484ad1221 0x74437783388313 0x124415241d18472 0x133c0e786ca8427))) (q (q (w 0x11c435a81890cda 0x1b2443e85690a16 0x62607c87a10abe 0x11da153c70304e1) (w 0x122215cc455066a 0x168a17cc1510872 0x74242432d92e6 0x664129401b8036)) (q (w 0x82401a82708673 0x193c18a842b040e 0x169438185af09ea 0x11042d68565070e) (w 0x194c17c86430c92 0xee405e420782a2 0xd2c18f82f90c86 0x1b743ae85a5037e))))))) (q (q (q (q (q (q (w 0x10f42d585950b46 0x19240a88653040e 0x5441fd8652817b 0x2f432386030caa) (w 0x27433f40bd8c92 0x180c21a85b8840f 0x10d4301431f8caa 0xb2c32643878caa)) (q (w 0x11e42108455070e 0x193c18f87dd08ea 0x169438180bd0702 0x110c2d186dd0eba) (w 0x194a05ec1510ca6 0xb2e05e8151092a 0xee4482843502b9 0x194c17c80bd0596))) (q (q (w 0x26447640bd82a2 0x115c0f3822682a3 0x89e220869682bb 0xb2e1ba837b10b9) (w 0xbe61bf837d10b9 0x244c1b486d7123d 0x1e4175431f81f2 0xc0c006808080f3)) (q (w 0x1060208078801b 0x1a641a6830b0b11 0x10cc1134079804a 0x3e446d85610eae) (w 0x1a641b180790cba 0x1a1417c8679004a 0x20f203cc06b0596 0x63429780c501aa)))) (q (q (q (w 0x1cc038806d10ba 0x19403580690c36 0x26c434240c580f2 0xf432e8679001a) (w 0x217429780ad015e 0x30c05f818d012e 0x314078857b01e6 0x1ac03480fd0c36)) (q (w 0x19e2006c07900ca 0x11c34280af1366 0x10404082e50606 0x6342f781c10376) (w 0x10630d824b0cba 0xffc23a85d70b99 0x1a14227830305d6 0x19e401289b30d32))) (q (q (w 0x10c1158097015e 0x92c32e8041030a 0x1e41a140418c36 0x26cc34283550186) (w 0x1a4006824b0cba 0x10e035885d0c36 0x16fc0f3845f0305 0x26ec2eb82090a12)) (q (w 0x2bc0218678808f 0x10442e80c301da 0x3403c806b01fa 0x6d4023404180d2) (w 0x8342eb85cd08ea 0x167c1b6836f1376 0x19e40128699089e 0x2fc07680970156))))) (q (q (q (q (w 0x3f434980410a5e 0x92c32e807900ca 0x10630d8069001a 0x14bc04780d10685) (w 0x1cc03680e310ba 0x1e4006804101ca 0x1a62006c06b00ca 0x2164020c6850a76)) (q (w 0xa0c04880bd06ae 0x10e074807310ba 0x6340d38279059d 0x216418280dd0452) (w 0x1e629d80bc808f 0x1e434c82410cdd 0x24402180470d0a 0x2fc00680fd0c36))) (q (q (w 0x19e2021c07100e6 0x16d43b186dd1016 0x216434c86850ee2 0x3641178241068a) (w 0x1cc038804301ae 0x2fc00680fd0c36 0xb14173885c8087 0x3640cf834100fe)) (q (w 0xd82023c61b01ae 0x3416582f90bd6 0x1a62047c0fd01da 0xd6c1af868500f2) (w 0x3b402380d3011e 0x1aba03cc0fd001a 0xc14165408f81f2 0x124176808f0d0a)))) (q (q (q (w 0x3740cf807b00fe 0xd8c023809100f2 0x3f430d804301da 0x2162021c0bf001a) (w 0xc7c34240478606 0x19e4117807f008e 0x234207865d01b2 0x39c05480890156)) (q (w 0x186c021809701ca 0x10e05f800d01fa 0x3c2023c22f063d 0x1a1442c807306f6) (w 0x197406c8679008e 0x25c05480890156 0x10c05f800d01fa 0x216429d8684808f))) (q (q (w 0x1a6411e80bd00e6 0x2fc07580710482 0xc5a03cc61b01fa 0x16d429988f10ed6) (w 0xc14185844f0f56 0x1a141bc82cb0cf2 0x2f434c80790a76 0xd8c038823d0482)) (q (w 0x186c02380ef01d6 0x10c05f800d01fa 0x21641af8040808f 0xd0405e807310ba) (w 0x37436f80ef01d6 0x2fc0218047011a 0x2f2020c00d01fa 0xff424580438402)))))) (q (q (q (q (q (w 0x3b40cf80cb0182 0xd1430d803d01e6 0xc0c03f807d0596 0xd541ad885d00e6) (w 0x33c302404781fe 0x103c297805f01e2 0x1f430d82cb00fe 0x217403980ff0606)) (q (w 0x1e6006835506b6 0x2f403c819f0401 0x14bc00f80210916 0x1f41ae8699068a) (w 0x34181807f081e 0xb2c1aa885d00e6 0x11c30d80ff06b6 0x7e1ae8699001a))) (q (q (w 0x1a0a023c1e90649 0xd3418a40798ba6 0x2260a2810880f7 0x6da046c3750b09) (w 0x6cc2058147037a 0xfc01e8214811f 0x2ae001867a807b 0x19da062c0250be9)) (q (w 0xc33c40d1804a 0x3563c3831881a7 0xe6a071c8d30601 0x22c403140e5860a) (w 0x170407b84c90336 0x8e43d481d1022e 0x102426b8739093e 0x113c0e2811b080e)))) (q (q (q (w 0xd241a883e503ae 0xb82031c0250ba6 0x9a41da40e78472 0xf941a681a304fa) (w 0x1064210876681d3 0x11c10640ef924e 0xa2414d40f38412 0x60e2278496822f)) (q (w 0x170a0c2c04100c1 0x144079419b9162 0x68e05085f481e7 0x66e40a82330335) (w 0x136a005c0110015 0xd5400541a7913e 0x19e20d9c35b10b2 0x54005405780ae))) (q (q (w 0x5608180e48017 0x541b9869d0015 0x1aa414c40e58206 0x6de2c8851b05e2) (w 0xc220c4c34d0311 0x142c580d900ca 0x6f620386f68377 0x1b9a0e0c2c90e09)) (q (w 0xb7c373420188aa 0x1ff444b8958844f 0x12b445e81cb0ff6 0x1502114c50b09ea) (w 0x8f405e422b8d4a 0x263c46a8388847b 0xbd42bb855f08ba 0x1c5c29c87030132))))) (q (q (q (q (w 0x9a43d786250c62 0x416203810484f3 0x186213ec2bd11d1 0xa0e02980bb09c2) (w 0x133c177840d0ded 0x263a144c8d50a52 0x19b4144856d0d76 0x1b1c13c82830696)) (q (w 0x1dbc11a82310dea 0x1dba13cc1e101f2 0x42c36c42838462 0x104c3bb410b889e) (w 0x8dc471892f0216 0x2f2085c44f0142 0x86c440421d843a 0x47c2a642898d92))) (q (q (w 0x1e3208fc1d307d2 0xd6c00a429b88ce 0xb2e28e8632858b 0xb3e13981210af1) (w 0x18ca172c60d0179 0xe8c0fa42e78006 0x16bc24d8429084e 0x131a175c5a50e06)) (q (w 0x16bc2d184f50dba 0x3e41a682b285f3 0xc2621786390c76 0x19020b3c06d02cd) (w 0x221420e43098612 0x65c41c431f8812 0x4a609480bc864b 0x2f20fdc1fb0179)))) (q (q (q (w 0x4cc05e41ff83fe 0x7f60fe80bc8267 0x2f210cc2190179 0x7b404a42038406) (w 0x24e04980bc812b 0x2f2048c0910179 0x85c05e412f825e 0x4c609880bc842f)) (q (w 0x2f209bc1370179 0x91405e4247848e 0xd063a780bc848b 0x1f1a1a1c73b0179) (w 0x1e5405e41ed83da 0xdce3e280bc86c3 0x2f21bec8430179 0x1e0c05e4387909a))) (q (q (w 0xe6e2b780bc8713 0x2f21d1c8170179 0x1ca405e4135826a 0xfa64cf80bc876b) (w 0x2f21f8c7930179 0x264c05e43fb934e 0x43608680bc87fb 0x2f21ffc93b0179)) (q (w 0xac05e4295852a 0x102e2b380bc8057 0x2f2206c5f30179 0x27440140bd8b06) (w 0x11d411386b2881f 0x1b740d04227889e 0x6862d585950b46 0x104e05680a90a9d)))))))) (q (q (q (q (q (q (q (w 0x1caa213c7e10c21 0x23b222ec147039e 0x13b42e387fb1176 0xb3c33b835d045a) (w 0x78433e827904d2 0x47c14d8147073a 0x47e22686830802 0xdc4293814709a5)) (q (w 0x22ec39e81f1067a 0x1b742ca88f908ea 0x168c2d5849b0eba 0x1a0422181090b5e) (w 0x7c620081e10cfa 0x1d743a988f90a49 0x8bc35f84df09ce 0x1084211845508da))) (q (q (w 0xc5c2f482a0845b 0x152c47680190632 0x1dfc3fd873105ba 0x52427a849b0e06) (w 0x173c2e385c9028a 0x6b411686cd057e 0x47c052835d0b66 0x10040f086150cfa)) (q (w 0x6b633b844d0d06 0x4241dd808b0b45 0x7c634081f10886 0x19dc0f8847b0359) (w 0x109a0d6c44d0d06 0x23b439c805304ce 0x1b1436e87fb1176 0x1bdc1b3836b03c2)))) (q (q (q (w 0xb320f8c40105fa 0x9543d184190bfa 0x7c4280855d0b1e 0x1bf437b81d306d6) (w 0xbf420080f908ba 0x70c04041f183c2 0x6e611e81030372 0x123a073c23301cd)) (q (w 0x49a027c5c3009e 0x49e1f283ed0552 0x1a8434f81590d21 0x70e05f806082b3) (w 0x174a116c0f90719 0x1ec27d4267804a 0x82444682230856 0x129425187030d8a))) (q (q (w 0x231c48887ff0322 0x12a03dc0f90cfa 0xbdc36e86cd1176 0x15c40e781d305e2) (w 0x9a430e8405124e 0xd3a025c401073a 0xd3a111c4251256 0x100427882bf0b02)) (q (w 0x51415f42798f1a 0x6d60da81088537 0x68e25e81a30cb1 0x175417681010725) (w 0xb3617e86f68553 0x18cc167c4310c7d 0x17243ab851d087a 0xcac16543bb8892))))) (q (q (q (q (w 0x52e01c814a8597 0x106a166c0f90599 0xb3219cc1d30672 0xb2c07243ed8802) (w 0x18fc0ec85d508f6 0x173c2858633044a 0xeec13386410e7a 0x3941f6863481cb)) (q (w 0x89605785ec81cb 0x259a165c4370c71 0x1fec22a8035080e 0x127436984790d72) (w 0x16bc27a863b08ee 0x168c36e85a50e06 0x18e4217863f087a 0x39607282cb0c5e))) (q (q (w 0x37e032809301bd 0x1f4a165c2f10831 0xebc1d882610226 0xeee28788e88763) (w 0x181c159c0f90565 0x257a170c63b05c2 0xb840e981990136 0x74c365409b8802)) (q (w 0x11d421184dd0e72 0x163c28587030dba 0x26c20c85990b22 0xbf431c84010c76) (w 0x6661b3836b0137 0x107420c81930995 0x1b9c1b882f70aa6 0x1654200831b0c76)))) (q (q (q (w 0x11d20c9c43d0b56 0x1b7407282e1867a 0x100431f843d0b46 0x64a1f6c4350c72) (w 0x3940cc840105c2 0x18fc21e85a30dba 0xeba0c9c4350c72 0xbc4130841907c6)) (q (w 0x14842ca81930316 0xf4c21e85ad0b56 0x18e420080e50c7e 0x8bc4084193886a) (w 0x190423d846d072a 0x1b742cc850b12e2 0x64a0ccc32b0b1e 0x10f416741938862))) (q (q (w 0x100445d85c90eae 0x73c19142e18c72 0x24b41a743238802 0xc8c31c431f863e) (w 0x1d74200831e875f 0x16ac2ca85a30dba 0xbdc1f686e6863f 0x18fc21e831f05aa)) (q (w 0xebc31c831b0c76 0x39421a82e10326 0x24c4154841c85ab 0xb541958199039e) (w 0x18e420083630bda 0xb840c983af0c6a 0xa7a0c9c0e5086a 0x6bc1a740318062)))))) (q (q (q (q (q (w 0x64c1734199910a 0x284200831c835f 0x10cc317842f0c72 0x64c31981af0c7e) (w 0x1d6449840e581ca 0x2bc03a852a8327 0x6be1c7839106ee 0x14b409b88b70085)) (q (w 0x17b41c481af0746 0x7b41ad8355132e 0x3941a2835d0c82 0x6be31f80030c66) (w 0x18ec1d1802d04e1 0x18cc21c81ae8553 0x17b20d7c63f0006 0x10c09b852d0712))) (q (q (w 0x6bc1458137916e 0x1c0c15480030c66 0x7b431f843d0b4a 0xd6c1aa899705a2) (w 0x3941a2835d0c82 0xd140f68136835f 0xca209bc63f01ca 0x6bc09b828b044a)) (q (w 0x10f42d287030552 0x18fc001863306ee 0xd6c1aa899705a2 0xd141ae864103da) (w 0x1c4c1e6413781ca 0x4dc21786390c66 0xa9a0d7c0e5068a 0x25c415f85c70292)))) (q (q (q (w 0x18bc31d844f0802 0x6bc21c842f0c72 0xd743208345026e 0xd6c1aa899705a2) (w 0xd436c413781ca 0xd1427741af8f1a 0x1164184863f01ca 0x26a0f6c1370c6a)) (q (w 0x10041b388bb0646 0x18fc21786390e7a 0x158436e8757087a 0x265c168822d0aba) (w 0x7b4320835706be 0x18d417e80e5068a 0xadc1f7409b826e 0x10d431c40e58632))) (q (q (w 0x241c0d38316826f 0x1c0c24941a78632 0x4da0f6c5a5037e 0x9a446283350e7a) (w 0x168c36e85a50e06 0x4de04d8637088a 0x73c49c887b0dcd 0x1b740f683e70302)) (q (w 0xeea112c4450b46 0x7b41f3841109b2 0x89422b88bb0d9a 0x168c36e831b0c76) (w 0x18dc22285ad0a42 0xbf412741ed8136 0x101c0c58478844b 0x1b74134813703da))))) (q (q (q (q (w 0x11142d685210b46 0x12a09bc09b0c6e 0x4dc16741ed87ca 0x108447b846e826f) (w 0x12fc136868a845b 0xdb41b78179054a 0xc844478621089e 0x18ec140822b1212)) (q (w 0x18e41ce830b04ce 0x18cc001863f085e 0x26e04d8637026e 0x2062083c37b020d) (w 0x48432288b91152 0x6fc381826905d6 0x13c26941218b4a 0xd8c23480c4809f))) (q (q (w 0x9a41ae822d08ee 0x168c36e85a5037e 0x17ac2ba832f0886 0x101c0d341379052) (w 0xd74116847508ee 0x6fc38184590702 0x10f42d186dd0b4a 0x17ac134867d0aea)) (q (w 0x91c09b847b004a 0x156423d811e826f 0x17ac0128575085e 0x1bb4090411f826e) (w 0x148424d82690e62 0x16bc27a820b0b5a 0x168c3ae81e1073a 0x47c06981370886)))) (q (q (q (w 0x11bc1f181ea8243 0xd743c681af0706 0x165427a822f0462 0x16bc24d89ad0b56) (w 0x135433e81e10886 0x34c0f0815b0242 0x47c2598137023e 0x15c04d411f826e)) (q (w 0x1472012c025023e 0x47e0508401063a 0x8f41f882e50ce5 0x85c4c686290ea2) (w 0x1d6c04980bc8243 0x17433940bd8242 0x8fa090c09b00be 0x4de200875d0dba))) (q (q (w 0xf041df81cf0295 0x82e1fd809a834f 0x120a087c451021d 0x12c41048099013a) (w 0xc32c4195832a 0x8fe09b84c08457 0x9642ab80b30a89 0xa6c28084c1069e)) (q (w 0x19ec0eb8401026e 0x77a127c15b085e 0x93a0efc40101f2 0x10cc32c824f828a) (w 0x9b6217867b0136 0x10bc33d867d0565 0xd0c1ae83450cee 0xa6e43a84748517))))))) (q (q (q (q (q (q (w 0x1ec153c4330cb1 0x1ee145847b0cee 0x4f413d842d0815 0x76442888370bba) (w 0x173c2e4850b0afe 0x8741ff413d8802 0x3bc0e9826484f7 0x11740c082fd0dfa)) (q (w 0x19c445d86b1084a 0x100433e813d08ea 0xd04217867b01f2 0x25c0d1827b0cf2) (w 0x874153820500f6 0xa2c23d867704da 0x19ec33e81f080f7 0x3be153807b085e))) (q (q (w 0x19ec07781ad054d 0x12e203dc07b085e 0x112c18682d705fa 0x195c18c831704a2) (w 0x1c0c1f1867d08b2 0x10f42d585950b4a 0x11da077c07b0d02 0xb5c39c8455120e)) (q (w 0x7ac1288231046a 0x74c42d8760827b 0x10940f1847304a6 0x19f40f5813d03e6) (w 0x1c0c2d7849b0a16 0x16542d186dd0b4a 0x1ec340843d0b56 0x3be07783e304c6)))) (q (q (q (w 0x26a098c1310135 0x17f412a413d82e6 0x10bc33d41738396 0x177400185e48303) (w 0x180421c80c48347 0x6b621c8548818b 0x8401180e10345 0x2a4001854f01ee)) (q (w 0x8621d80f5015a 0x215c070c3631081 0x211c01041cb81ea 0x1e4117823d0396) (w 0xd040fe81ff07fa 0x104a010c439035a 0xc2a741cb8006 0x324182854283a7))) (q (q (w 0xfc1b280eb0022 0xfe036808d0422 0x26c064c00300ad 0x85412582a3026a) (w 0x3c07b81a3007e 0x24c04881cb03a6 0x10ec07a84390042 0xa406b400f835a)) (q (w 0x19da010c06506fa 0x10e407c80298006 0x10cc346400f801e 0x6ea06bc00f01f2) (w 0x233c18183050366 0x1f2075c0710126 0x24c1c380650736 0x2343ad893f017a))))) (q (q (q (q (w 0x6b612680710866 0x8f403080930041 0x6b400480a9015a 0x8421985fe8043) (w 0x8600780f501ae 0xdcc2f081130a7d 0x5c2f18093070e 0x2b4054842f0bba)) (q (w 0x3dc2e885e50162 0x5e00780970042 0x3c07b84330bc9 0x4cc1f886728043) (w 0x18a4126824b047a 0x201407586728153 0x85405e811111fa 0x2a620580a9086e))) (q (q (w 0xf401f81b903f9 0x219c0fd403f842a 0x8f409a82a30b6e 0x24fc01f824d0496) (w 0x2a4002806d0a6a 0x8421985ff0c52 0x3d400780d7002e 0x3e0648574800b)) (q (w 0x5f4156809b0872 0xd740028219042e 0x22fc1fb846e802f 0xd941ee83750006) (w 0x92c1ae81a30aea 0x26c00780ad048e 0x36c01181c2801f 0x91c205840d0086)))) (q (q (q (w 0x10e4007402186ba 0x85c07a80170042 0x2407b80050432 0x4c03480d8801f) (w 0x30c15880770126 0xde41c480b106aa 0x2fc04880da802f 0x3c410780ec8043)) (q (w 0x8c03680168047 0x86406183750c4e 0xc1434a832e802f 0x6cc00b800b002a) (w 0x10a00ac0090432 0xcbc03f8013033a 0xe6406780cd0196 0x1cc08383030046))) (q (q (w 0x2407a801506f6 0x1410c800f08fa 0x5621b85e28027 0x5e3d68935077a) (w 0x5c17680e1072d 0x11f407a81b30ad6 0x16b429085af0992 0x179c21f85ab0b2a)) (q (w 0x179410b809b001e 0x1410c80f70026 0xd1443c8796802f 0x8e07a82ed072e) (w 0x8c49a84010029 0x1b242ca801706f6 0x179c21f85a50b56 0x3c23e80130bca)))))) (q (q (q (q (q (w 0x1410b809b0432 0x91c235400f81ee 0x4c482868e8027 0x1a3424083e30526) (w 0x1407c800f0432 0x4c41c89aa8027 0x75c21f85ab0b2a 0x3c34682170136)) (q (w 0x3e07c80050432 0x1b7421b89710bf5 0x3c2ff843f0b46 0x3c06280050432) (w 0x3e4071838a800b 0x15942d7850b05fa 0xd2c330843d0b5a 0x53c01c893c801f))) (q (q (w 0x22bc04d805b0f86 0x1eec134826b07d2 0x12fc28688e904c2 0x181c294865f096e) (w 0xe9c20f84070802 0xd2c00182fd0cc2 0x199423783e3068e 0x16540078247068a)) (q (w 0x16b42d584c90a42 0x13bc470843d0b5e 0xdfc491400f8cca 0x5605884128027) (w 0x10200bc5a704cd 0x4040834007800e 0xfe0c382668073 0x412020c1b10331)))) (q (q (q (w 0xf5c09340778812 0x1d603a81c68127 0x26a054c1dd0135 0x4a404d40ad8256) (w 0x30e1e7809a817b 0x26a062c3cb0135 0x17c04d40c983b6 0x17602e809a80bf)) (q (w 0x26a065c12f0135 0x55c04d40cd842e 0x35e096809a819f 0x26a06cc1530135) (w 0x5c404d40db843a 0x3860ad813a8137 0xf4a075c15b043d 0x1c2f040ed82b6))) (q (q (w 0x17c04140078bf2 0x1a8a033c0670152 0x100c16540f18932 0x41e06488e6820b) (w 0x44606c88610429 0xee041803b00fd 0x7d203fc2350e41 0xdc05b412783ca)) (q (w 0x22d404540378066 0x58a094c6dd0e7a 0x99a095c1d7047e 0x4c40ff412d8486) (w 0x4ce00e8730825f 0x6aa09ac14504f1 0x35e06b80690152 0x196a05ec0bd03f5))))) (q (q (q (q (w 0x2f2007c43b001e 0xa9205ec0cd048a 0x644328413b84de 0xc3411282a0829f) (w 0x1cb418c83170032 0x1c0c2d7849b0266 0x110c2d685210b4a 0x54e3fd83ac8267)) (q (w 0x102c03080cb0085 0x1f20abc389015e 0x54203ec06500be 0xcdc266415184b6) (w 0x5c615a86a082b7 0x204035806f0015 0xc0c005403b8076 0xee01d806f860a))) (q (q (w 0xc62040c3f901ad 0xf8c06bc3b704c2 0x14a41f5846282fb 0xc1a0c3c983021e) (w 0x20c0d481ab058e 0x2a4041419980d2 0x25fa034c0fd00d2 0xa34067805d015e)) (q (w 0x10640e485968107 0x2642e140af8836 0xaba067c81508a6 0x1b24381877d0a8e) (w 0x6b620581fc8357 0x24d20cec19d0b6d 0x16c178829f05b6 0x23ac0a889108363)))) (q (q (q (w 0x1820a8c0f903c2 0x54202ec05d00be 0x3e41d286bf0462 0x546336880080bf) (w 0x6e61d382c101c5 0x11e20e1c29712d1 0x5cc15241b5836a 0x5ce1b382f5070a)) (q (w 0xb320e3c1e30505 0x6f20e5c36b080e 0x4ec1f041bd86d6 0x1bf20e9c5a90cbe) (w 0x76e09d87390812 0x7762b687331111 0x294332842f03a5 0x3e40e581c703b6))) (q (q (w 0xd2c1a3831b03ba 0x64c1e140a58872 0x56e0ad83528327 0x71e36282f30251) (w 0x1992040c2490101 0x1a7a09ac1350872 0x10c409ac135086a 0x220c31680608397)) (q (w 0x1cc03a807d80fa 0x19c0c640758206 0x37405f80c1012a 0x1ac08382410a6e) (w 0x1d0449f80750016 0x17fc033c0090206 0x10040c985e50c96 0x1a340e583450d3e))))))))) (q (q (q (q (q (q (q (q (w 0x1f203ac431014a 0x63203ec0ff06f2 0x2fc060805d00d2 0x904005806b01ba) (w 0x24fc03e807100e6 0x243a080ff0106 0x2c02c85e48017 0x72c03a85ff0017)) (q (w 0x10c4052868d068a 0x1794046893e80b3 0xde407f8397078e 0x8dc052868d068a) (w 0x10c402c847d0d56 0x268a02cc4310bfe 0x100414d40698192 0x1ce13582fe80d7))) (q (q (w 0xa1a03ac27f06e1 0x2740a9407d8812 0x10ac2a5408d8db2 0x1ebc05d802f010e) (w 0x1c0c38b80b5062a 0x15a42af84ad0936 0x3e402c82fd0f46 0xbbc0b9402f8d1a)) (q (w 0x12b42848569071a 0x16c27180bb0956 0x1a3402c80f90d46 0x354039402f805e) (w 0x240c6408784d6 0x2960048240812b 0xaaa05fc0090479 0x2412540c18012)))) (q (q (q (w 0x26004819e8193 0x19c20081930bc9 0xd741bc800b0d3e 0x1aaa005c5ff005e) (w 0x4d402c800b0916 0x2941e480948017 0x2b40cc402f80d2 0x1a401780a50152)) (q (w 0x10c4005402f80ca 0x50402081628017 0x16600980c08083 0x57a033c1830d21) (w 0x1a02052c28506de 0x2b600580a984ce 0x17942ed82c503dd 0x14ec19783c70d1a))) (q (q (w 0x17fc22c847d068a 0x306056800b046e 0x734050813f09d5 0x2b4060848a81ab) (w 0x3062ce8876815b 0x26d206ec0d90429 0x41e28385bd0b96 0x4d612987230e3d)) (q (w 0x123a0a9c07b0d05 0x1b041808311051e 0x15a42ae850b095a 0x3e41b4809f0716) (w 0x99c0a9409f85fa 0x5ce00580ad02bf 0x10bc005844d0cf5 0xa9a0c6c173015a))))) (q (q (q (q (w 0x2e0c680ad0016 0x10bc219810b0cbd 0x10a42c081388217 0x8dc1d981f3020e) (w 0x5cc056810b0802 0x105c018400b8016 0x12ec1e28257039e 0xe0c0a84031830e)) (q (w 0x168400540ad899e 0x222c0d78382820f 0x142c3c6888904b2 0x168c36e85af09ea) (w 0x8c407c800b0882 0x41e07c8107046a 0x6d4496833d07bd 0x8c41c181610d86))) (q (q (w 0x1e340d7807f03e6 0x7840838689125e 0x16bc24d84f50a16 0x16ac2ca85a30dba) (w 0x17a03fc00b0882 0x12b427a850b0ada 0x16ac2ca85af0936 0xf6a02fc00b0882)) (q (w 0xcc40e341078322 0x10ec02f81690cee 0x2c03f84410b46 0x13401b829e80bf) (w 0x16b429085af095a 0xdac289827c806f 0x27c39b830101c6 0x16bc28582fd09de)))) (q (q (q (w 0x2c22085ad0a42 0x16ac2ca856d01f2 0x1cda03fc00b0882 0x142c20084ef0372) (w 0x10f42d585950b5e 0x16542b680f90016 0x1fc005843d0b56 0x17c21b865a80ff)) (q (w 0x27e03f868700fe 0x34405883310251 0x17dc21e85a30876 0xcb434740b18016) (w 0x27c005843d0162 0x17e02f807f0cb6 0x1a1a03fc00b0cd6 0x1fc34780d1086a))) (q (q (w 0x22421c865a813f 0x17c34780d1013e 0x2c0bf800b00fe 0x1fe21a862280bf) (w 0x70a044c3a50119 0x222046c2f105ee 0x16bc25684f50a16 0x56a044c00b087a)) (q (w 0x12c425a839f0a2a 0xc5c38a82bd024a 0x794093830f0de6 0x168c0398037014e) (w 0x169438185af0936 0x2c21e85ad0a42 0x134029808c806f 0x22ac05d825b006e)))))) (q (q (q (q (q (w 0x16bc24d84ad0a16 0x2c21e85a50e06 0xbc440c40378112 0x4241758891125a) (w 0x81c11a80ad032a 0x13d40f086bf0266 0x16940df8703095a 0x126c16e85ab0b2a)) (q (w 0x136005843d0b5e 0xc64128825f0d71 0x14e0058613062e 0xec2026c04d00fd) (w 0x3bc13480d3018a 0x1a0c1ae803700a6 0x17c1c0804d0cf6 0x169438185af0936))) (q (q (w 0x16ac2ca85a30dba 0x24e201bc00b087a 0x33c138855104be 0xe0422982dd006a) (w 0x1694381849b095a 0x6c42d186dd1112 0x16b429085ab0b2a 0x21a408c8115102a)) (q (w 0x10f42d781d70992 0x1b7444480370016 0x2c02f843d0b46 0xde0bf800a806b) (w 0x80439e4035806a 0xc7c0b082f105ee 0x7da026c5a30dba 0x1d2029c25d064a)))) (q (q (q (w 0x1b7423a808b08aa 0x52c1e040758802 0x149c03a4089877e 0x1b7445d847909a6) (w 0x10f402684010b46 0x14a026c00b0702 0x16bc24d804d020e 0x2c21e85ab0b2a)) (q (w 0x222401a805f0802 0x2c21e85a30dba 0x1a1a005c03704ce 0xd24113403582e2) (w 0xb44008403786a2 0xd141af835704e2 0xb7c35b4011805a 0xbe404b8128809b))) (q (q (w 0xf2029c4010b46 0x33404d813d0012 0x1e5a004c00b01b2 0x514111403d82fa) (w 0x39202fc40108fe 0xd0a046c38d06d6 0x10040a640978016 0x22ec38d88d50976)) (q (w 0xd341a584fb114e 0x1baa04dc00b0322 0x1b0c04e809b011a 0x222412c88ab04aa) (w 0x12b427a850b01f2 0x1b742d287030b5e 0x11042d685650b46 0x11042d7850b0cd2))))) (q (q (q (q (w 0xe04007c00f011b 0x27e20782708137 0x84a017c02f00c1 0x1e1406b40a790be) (w 0x1aaa056c7030d92 0x12041a2834d012e 0x225c0e040b18702 0x129c2b287fb0d62)) (q (w 0x142401686c50dba 0x1bd40d685010a0a 0x3e40eb80eb04b2 0x2c04d86650d46) (w 0x2ee04d85fe805b 0x1a4403806500b1 0x8840e4809500e2 0x9540a7823b04b2))) (q (q (w 0x19b404080fd09fa 0x1fa405a85e50092 0xbf41c0833101f6 0x99c34083890d56) (w 0x12b428580f90d6a 0x1e8c2b185950ad2 0x199405d80b10016 0x91c01640498136)) (q (w 0x2c04d80490d56 0xb43518188805b 0x80a016c09b0cca 0x1c3c04f4049804e) (w 0x118448e85bb095a 0x159416480a680b3 0x3e42828509094e 0x126005804880d3)))) (q (q (q (w 0x122038c145026d 0x2c09880db0186 0x11fc212872a8093 0x432040c14503ae) (w 0xb409880db0186 0x3e404080958016 0x624218815e8103 0xb4040843b01e2)) (q (w 0x197c0ef80948103 0xb6040802d085e 0x10a040c00b03f5 0x2c09140438016) (w 0x26e0058246812b 0x2fa04fc00b06c1 0x2c1c440a78016 0x2d600583b48163))) (q (q (w 0xa5205dc00b0219 0x2c01540bf8016 0x24600580908057 0x37a067c00b0815) (w 0x2c04940d18016 0x34e00580da8127 0x32a06bc00b0261 0x2c01040cb8016)) (q (w 0x1600580048043 0x82a066c00b0199 0x2c09740d98016 0x37e005815681b7) (w 0x6b205ec00b0179 0xdc01e400b8016 0x1c0c36486dd07b2 0x11042d285a3120a))))))) (q (q (q (q (q (q (w 0x1b2422f4037805a 0x173c2e3850b0452 0xd241a8844f044e 0x2b61a480ac807b) (w 0x10e04d80d70085 0x38e04d83f71215 0x115419c88cd0575 0x14042c789350836)) (q (w 0x1c420080a308fe 0x9c017407183ae 0x3f4062808300ba 0x17dc2ef86870162) (w 0x110419885c500a6 0xbe06b802d0876 0xbc346809b0091 0x44005402f805a))) (q (q (w 0x169438180970136 0x1a3424080eb087a 0xe840388687085e 0xb4347802f0d12) (w 0x14c06286868017 0x110406b831b006e 0x10ec198800b005a 0x44218868c8023)) (q (w 0x44c0d54011805a 0x1b740eb8227090a 0x1a2402d831b0b46 0x169438186c902da) (w 0x2c01680110882 0x10bc23f8686805f 0x113c008802f0d1a 0xa4005c02d0016)))) (q (q (q (w 0x35c05d4011805a 0x1a34017c0d30186 0x1822008c02d0022 0x44001868d085e) (w 0x2e016800b0cee 0x161c20c89810625 0x1ce424682f704c6 0x108c22a827f028e)) (q (w 0xce4366808b026e 0x169438185af0a16 0x100445d85ab0b2a 0x222421f85a30dba) (w 0x168c36e83a11092 0x252c2a94011888a 0xefc16c86e706e2 0x274210842308aa))) (q (q (w 0x243423a87fb0e7a 0x169438185af09ea 0x11142d186dd0eba 0x13435940498802) (w 0xb401a871f02da 0x169436487030636 0x1a6c22285a30dba 0xb44292404d8022)) (q (w 0x1a8c3a080e30b1a 0x1aac36684550846 0x10c4016869f0bfe 0x5ea029c04d0016) (w 0x1d42ca808f0672 0x14e428584f50eba 0x1094029853d0a66 0xb445d86cd0e7a))))) (q (q (q (q (w 0x1a7c20086a30636 0xea029c04d0862 0x37c02e806102ce 0x26c3a080b101a2) (w 0xee080837906ba 0x76403ac5e50bfe 0x14c2e7850b0117 0x2c218804d0d56)) (q (w 0x12bc042820880a7 0xa940f3823302ba 0x151c14c40858e72 0x1dfc178827f020a) (w 0x23e2e585950b92 0x23c042834904e1 0x1b242ca833902da 0x52428584f50e06))) (q (q (w 0x173c2e385cb028e 0x100435186cd057e 0x13434f8053089e 0x13621a843101ae) (w 0x134016805f0069 0x17e0aa86aa80a7 0x23e17884071269 0x1b1409f886d02c1)) (q (w 0x10d402940a38dba 0x37e178886480a7 0x45a05bc099016d 0x13c00080550036) (w 0x1dc19d859b03d2 0x8c28b84f912f2 0x23ec12c823301ce 0x1b2429085950c7a)))) (q (q (q (w 0x10241b1850b0992 0x16b42d581a107b2 0x21042d785a50b46 0x10ec221890508fa) (w 0x1164005831b0742 0x113c026847f03ae 0x5b435b400180a6 0x139200dc7030d92)) (q (w 0x39c00e81430a2e 0x23ec0b28815009e 0x140c261851b0c7a 0x1c7c35984070036) (w 0x1b1436e80a30ff6 0x16c227847f03ae 0x170c10d83d48037 0x2dc40a80df027e))) (q (q (w 0x1304299858f11f6 0x75c00d85010946 0xcfc359401b80b6 0x1b1436e84d1010a) (w 0xfac2808503080e 0x8cc08d863d026a 0x6c0ba817703ce 0x4078831b005a)) (q (w 0x75c029844f08fe 0x57c2ba4001809a 0x604340401b80f2 0x1360508954803b) (w 0x9c01b804300f1 0x400880ab018a 0x6ca008c00301ae 0xe641ca81a30606)))))) (q (q (q (q (q (w 0x11f405c80ff06c6 0x1e4050832f0b3e 0x9e34085ff0aea 0x46000800b0022) (w 0x4406180d30175 0x43c042401181ae 0x1b1436487bd0f52 0x4d428085030812)) (q (w 0xde0eb844f0c7a 0x44c31e822f0101 0x3ac2d784850a16 0x4340844503ae) (w 0x9a021c01100b6 0x400580430006 0x10ec127801c8017 0x1e403885588087))) (q (q (w 0x44005842f0742 0xbdc043404f8002 0x8cc11c85c306a2 0xdc02684eb0d7a) (w 0x28406a81d70b3e 0x1a6c422805b03f2 0x10bc021804f02d6 0x600080110016)) (q (w 0x1764424803b0ccd 0x16ac2ca84011262 0x10c433285f10886 0x1fc000802d0cb6) (w 0x1154056400b8002 0x44c0cb873907ea 0x24d4242883905ee 0xe840eb88bb011e)))) (q (q (q (w 0x10ec07684010cc2 0x16ac2ca85a50772 0x168c3ae86dd0082 0x11042d784c900b6) (w 0x199a008c0010016 0x21f4049403789d2 0xbb41c9834507aa 0x59449a88390282)) (q (w 0x1c0c3648595102a 0x173c2e385cb0992 0x10041bc805b12e2 0xcac01b80ff03ae) (w 0xde400580110cca 0xb4000865b0be2 0x1992005c00100fe 0x4005822b005e))) (q (q (w 0x50401f894c8023 0x4ac2e382390466 0x147422786cd05f6 0x197c00d866100b6) (w 0x441158665085e 0x6000800b0cb2 0x1406c822f0b41 0x10e4000400b8002)) (q (w 0x44005801a8023 0x1a0400b868c8017 0x2d40488060802f 0x2400080cd01b6) (w 0x8bc33180288013 0x2c008800101b2 0x440008005002e 0x17d41b185da802f))))) (q (q (q (q (w 0x164c2ee85b1068a 0x2ac23e80c70802 0x36411784370006 0x11640088001000a) (w 0x442005c0170016 0x2d405380cf049a 0x36406680db0bfe 0x22005c00b0002)) (q (w 0x36406b800b0186 0x1446140098002 0x240eb80090002 0x260eb87268003) (w 0x89a005c2510335 0x46381879d06b2 0x1554250851111d1 0x11d416f837109b6))) (q (q (w 0xd1415c822d08ee 0x5e18c8269037e 0x9a4008868f0136 0x3c342865b0092) (w 0x1c0c36e85211112 0x11042d285a30b5a 0x170c3c0400f8002 0x21f408e842b061e)) (q (w 0x1c0c36481a50626 0x113c13486b30b8e 0x6a403280608037 0x3f404b88c90026) (w 0x13dc0e485e50242 0x17fc03480b104b2 0xbf424086ab037a 0x1a5c351833101d2)))) (q (q (q (w 0x434680f90cca 0x10e4007868d11b2 0x2fc04f8060801f 0xa638c80788027) (w 0x3c340808d0ced 0x32400a80dc805b 0x33405e809f0026 0xb432c88d90052)) (q (w 0x1a0433c86770bea 0xeaa007c001001e 0x17e2009c2730f32 0x11433c40158002) (w 0x10ec2188153003a 0x552014c00f0002 0x1a14344868703da 0x4007842f0052))) (q (q (w 0xa4218807a8053 0x1f64133800f801e 0x4b43434029801e 0x3c001868d085e) (w 0x3e00080290d0a 0xa607b81d504b1 0xf4114853d0631 0x113c007838103a2)) (q (w 0x21bc169860e805b 0x1dfc0098715053a 0x171c2e48703037e 0xe041a48351044e) (w 0x4e134805b001e 0x2c00d818b00b1 0x191423284c30a36 0x113c04e80990026)))))))) (q (q (q (q (q (q (w 0x3ca005c269005a 0x13d425686c908be 0x4e2e785c70a16 0x82402887df008d) (w 0x13b425284c3041a 0xe0400580130022 0x16c351844f001e 0x121c0a288de8017)) (q (w 0x2a2008c8b102c6 0x9436a40138636 0x9200dc1550002 0xa4417140258002) (w 0xf444b8806b0b8e 0x178401d85f8805b 0x400786990b8a 0x266c1618274805f))) (q (q (w 0x20c06780610196 0xde405886a100ba 0x179c08186010092 0x764007838108fa) (w 0x12401a40378002 0xe042d186dd1112 0x8bc00b4035801e 0x16b429085a50e06)) (q (w 0xe042d186dd1112 0x83200bc269001e 0xa8401980b312ae 0x16b429080730faa) (w 0x10fc2d784f50ff6 0x1f2c23a403384d2 0x73c0198415082e 0x9a400b85a104a6)))) (q (q (q (w 0x142c01b80350772 0x22242d281bf0b5e 0xbc21f85a30dba 0x176401d85f0802f) (w 0x5c33387bb101e 0x3c21f85ad0a42 0x21ac04040178002 0x142c264863d045e)) (q (w 0xbe0eb84450b5e 0x1bc070806d0339 0x3443a0808100c2 0x3ac01740218042) (w 0x22c02f4017802e 0x1d2017c017001e 0x14143bf8269101e 0x3c02f8697005e))) (q (q (w 0x82017c001002e 0x179411780f506ba 0xa431e82590bfe 0x8600081d7001e) (w 0x37c0a180111195 0x13142ca87fb102a 0x141428386c50efe 0x3ac02d80210a02)) (q (w 0x199402f802f03ae 0x4600080170d2e 0x9840c280cb0055 0x23a4041800d00ba) (w 0x5642fc85e1000e 0x20bc15c83e50822 0x39c28b855b06e2 0x1b2436e852102de))))) (q (q (q (q (w 0xf6420484070a16 0x16bc2d285a30b5a 0x210421f89050b8a 0x116400783811092) (w 0xa2200bc0010022 0x169420482330472 0x10fc48286e908e6 0x1bc00f83968043)) (q (w 0xf9419985f90bc2 0x8c2ad897906e2 0x18f412c80e701ea 0x102428586c90b2a) (w 0x16942d5836307b2 0x24142e281a10b5e 0x5c0eb84431082 0x116423e800f0702))) (q (q (w 0x6ea00bc0010022 0xe5c0678061060a 0xde404180b10072 0x60c34f83450bfe) (w 0x7642f281030096 0xf94351845908fa 0x7e000800f0d2e 0x1ea444083f300f9)) (q (w 0x140c36e86c90e3e 0x8e1f2844f0a02 0x1994011800b003d 0x4400b86970d46) (w 0x22ec044400b8002 0x10041ce8895031e 0x1b743ae85a5037e 0x10fc2d585950b46)))) (q (q (q (w 0x10c421c800a8023 0x3c01286828017 0x94422340178016 0x12c420f80950032) (w 0x165424684ff1146 0x8e439c81bf0d92 0x101c2d285ab0466 0x10fc37483350812)) (q (w 0x1a0442089050dfe 0x19e400b83e50cfa 0x19ea00cc0010016 0xf9400c842f005a) (w 0x2c33c8017089e 0x9400740178002 0x23ec11982888033 0x18f400c86830342))) (q (q (w 0x16942d1850b0146 0x9dc00e843f0b5e 0x19e432c801703ae 0x5e000800b0cfa) (w 0x142c00884370cf5 0x54c340843f0b5e 0x814005867d0cf2 0x460008017000a)) (q (w 0xf94227867d0041 0x400586790022 0x8cc11c81a68033 0xe741d487a512ea) (w 0xf9400c801d0802 0x19f433c8011089e 0x5c00282050016 0x400580570002)))))) (q (q (q (q (w 0x2a008c2670017 0x90c00540038006 0x3c0138664802f 0x66001800b0636) (w 0x2c18d801b001d 0x10bc08f86908037 0x71200ec0010016 0x8cc35e813b0812)) (q (w 0xdbc001801701e2 0x7e005859f06da 0x1b3c06081e70275 0x5e41b7836d003e) (w 0x5c07888450b3e 0x2c18d80a1003a 0x76227842f0006 0x7432e82430cbd))) (q (q (w 0x6400d842f0016 0x4c00540198002 0xc9c27940138006 0x6400585310afa) (w 0x400980030d2e 0x5e00b80108027 0x4c21780150bf6 0xc422d86da802b)) (q (w 0x163c006805d015e 0x14042da85190a66 0x25cc07f80070bc2 0x29434982e90502) (w 0x8140078401002e 0xc2c0088015089e 0x40058019000a 0x7ac07388ac800f)))) (q (q (w 0xd240db8591054a 0xf94134853102f2 0x1c078869100ce 0x44227842f0006) (w 0x400580130616 0x140088009000f 0x18c3e440058032 0x3c434883e5108a)) (w 0xc005831b000a 0x442278013085e 0x1000e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  intro h10 h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h56 h58 h59 h63 h64 h78 h96 h100 h106 h120 h122 h123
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696086 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1339 u89 89) u122 122),(R u63 (R u56 Z2811 56) 63),(R Z3979 u15 15)⟩,⟨Z404,(R u36 Z1773 36),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4130⟩,⟨Z812,(R u56 Z2031 56),Z3614,Z812⟩,⟨(R u85 Z1064 85),Z2435,Z3789,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z64 65),Z1447,(R u57 Z2923 57),Z4006⟩,⟨(R u12 Z522 12),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3427,Z4152⟩,⟨Z903,(R (R Z2191 u44 44) u59 59),Z3658,Z903⟩,⟨(R u85 Z1107 85),Z2541,Z3854,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u78 Z1536 78),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4032⟩,⟨(R u78 Z647 78),(R u37 Z1913 37),Z3508,(R u78 Z647 78)⟩,⟨Z943,(R u101 Z2304 101),Z3718,Z943⟩,⟨(R u85 Z1166 85),(R (R Z2616 u52 52) u59 59),Z3879,(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1712,(R (R Z3181 u58 58) u64 64),Z4059⟩,⟨Z761,(R u37 Z1974 37),Z3564,Z761⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2376 u106 106),Z3760,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u57 Z1239 57),(R u101 (R u85 Z2742 85) 101),Z3910,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 (R u56 Z2815 56) 63),Z3984⟩,⟨(R u65 Z434 65),(R Z1791 u33 33),Z3321,Z4135⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2060 u100 100) u120 120),Z3618,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1069 85),(R (R Z2458 u44 44) u64 64),Z3816,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1475 85),(R u57 Z2927 57),Z4012⟩,⟨Z550,(R u101 Z1892 101),Z3436,Z4159⟩,⟨Z920,(R Z2218 u105 105),Z3665,Z920⟩,⟨(R u85 Z1112 85),(R (R Z2563 u52 52) u58 58),Z3861,(R u85 Z1112 85)⟩⟩,⟨⟨Z141,(R u78 Z1546 78),(R u123 Z3083 123),Z4041⟩,⟨(R u78 Z702 78),(R u101 Z1937 101),Z3515,(R u78 Z702 78)⟩,⟨Z956,(R u42 Z2335 42),Z3724,Z956⟩,⟨Z1182,Z2675,Z3883,Z1182⟩⟩,⟨⟨(R u78 Z287 78),(R u42 (R u36 Z1726 36) 42),(R (R Z3205 u122 122) u125 125),Z4084⟩,⟨Z770,(R u101 Z1988 101),Z3570,Z770⟩,⟨Z1020,(R u63 Z2388 63),Z3764,Z1020⟩,⟨(R u57 Z1251 57),(R u56 Z2766 56),(R Z3961 u15 15),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u123 Z1385 123),(R u56 Z2862 56),Z3992⟩,⟨(R u78 Z491 78),(R u36 Z1819 36),Z3327,Z4141⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2080 57),Z3645,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1078 21),Z2474,Z3827,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1501 32),(R u123 (R u121 Z3028 121) 123),Z4021⟩,⟨Z557,(R u101 Z1898 101),Z3488,Z557⟩,⟨Z924,(R (R (R Z2275 u76 76) u100 100) u106 106),Z3680,Z924⟩,⟨(R u21 Z1133 21),(R (R Z2589 u113 113) u122 122),Z3866,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1620 32),(R u57 Z3111 57),Z4045⟩,⟨(R u78 Z715 78),Z1958,Z3522,(R u78 Z715 78)⟩,⟨Z967,(R u42 Z2346 42),Z3749,Z967⟩,⟨(R u32 Z1193 32),(R (R Z2696 u100 100) u120 120),(R Z3897 u15 15),(R u32 Z1193 32)⟩⟩,⟨⟨Z334,(R u42 Z1730 42),(R Z3210 u122 122),Z4093⟩,⟨Z774,(R u56 (R u36 Z2017 36) 56),Z3577,Z774⟩,⟨Z1037,(R Z2404 u15 15),Z3775,Z1037⟩,⟨(R (R Z1310 u28 28) u58 58),Z2770,(R Z3965 u15 15),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1424,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4001⟩,⟨(R u12 Z515 12),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3337,Z4146⟩,⟨Z897,(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),Z3652,Z897⟩,⟨(R u21 Z1085 21),Z2486,Z3832,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1515 32),(R u123 (R u121 Z3041 121) 123),Z4027⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u37 Z1907 37),Z3500,(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨Z930,(R u37 Z2284 37),Z3712,Z930⟩,⟨(R u85 Z1156 85),Z2594,Z3875,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z3158,Z4055⟩,⟨(R u78 Z719 78),(R u37 Z1969 37),Z3540,(R u78 Z719 78)⟩,⟨Z985,Z2369,Z3756,Z985⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u37 (R u21 Z2716 21) 37),Z3902,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z392,(R (R Z1762 u100 100) u106 106),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4125⟩,⟨(R u32 (R u12 Z796 12) 32),(R u36 Z2024 36),Z3591,(R u32 (R u12 Z796 12) 32)⟩,⟨(R u21 Z1057 21),Z2415,Z3783,(R u21 Z1057 21)⟩,⟨Z1331,Z2797,(R Z3973 u15 15),Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z1340 u122 122),(R u56 Z2812 56),Z3981⟩,⟨Z405,(R u36 Z1774 36),Z3317,Z4131⟩,⟨(R u78 Z818 78),Z2046,Z3615,(R u78 Z818 78)⟩,⟨(R u85 Z1065 85),Z2437,Z3791,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1452 21),(R u57 Z2924 57),Z4007⟩,⟨Z528,(R u37 Z1873 37),Z3432,Z4156⟩,⟨Z904,(R (R Z2193 u44 44) u59 59),Z3660,Z904⟩,⟨(R u85 Z1108 85),Z2548,Z3858,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u78 Z1543 78),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4034⟩,⟨(R u78 Z648 78),(R u101 Z1932 101),Z3509,(R u78 Z648 78)⟩,⟨Z944,(R (R Z2325 u105 105) u125 125),Z3719,Z944⟩,⟨(R u85 Z1167 85),(R (R Z2618 u52 52) u59 59),Z3880,(R u85 Z1167 85)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u42 (R u36 Z1723 36) 42),(R Z3182 u64 64),Z4060⟩,⟨Z764,Z1983,Z3566,Z764⟩,⟨(R (R Z1014 u28 28) u52 52),Z2382,Z3761,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u57 Z1242 57),Z2753,Z3911,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1365 u28 28) u59 59),(R u63 Z2824 63),Z3985⟩,⟨(R u65 Z437 65),Z1809,Z3322,Z4136⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 (R u42 Z2067 42) 57),Z3619,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1073 85),(R (R Z2460 u44 44) u64 64),Z3817,(R u85 Z1073 85)⟩⟩,⟨⟨Z87,(R u85 Z1487 85),(R u57 Z2928 57),Z4014⟩,⟨Z551,(R u101 Z1894 101),Z3437,Z4165⟩,⟨Z921,Z2255,Z3666,Z921⟩,⟨Z1128,(R (R Z2565 u52 52) u58 58),Z3862,Z1128⟩⟩,⟨⟨(R u12 Z149 12),Z1591,(R u123 Z3085 123),Z4042⟩,⟨(R u78 Z704 78),(R u101 Z1938 101),Z3517,(R u78 Z704 78)⟩,⟨Z957,(R u42 Z2340 42),Z3742,Z957⟩,⟨(R u32 Z1187 32),Z2677,Z3884,(R u32 Z1187 32)⟩⟩,⟨⟨(R u78 Z288 78),(R u42 (R u36 Z1727 36) 42),(R (R Z3206 u122 122) u125 125),Z4086⟩,⟨Z771,Z2009,Z3572,Z771⟩,⟨Z1028,(R u63 Z2390 63),Z3765,Z1028⟩,⟨Z1256,(R u56 Z2767 56),(R Z3962 u15 15),Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u123 Z1387 123),(R u56 Z2863 56),Z3997⟩,⟨(R u78 Z502 78),(R u36 Z1822 36),Z3328,Z4142⟩,⟨Z883,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3647,Z883⟩,⟨(R u21 Z1080 21),Z2483,Z3828,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1504 32),(R u123 (R u121 Z3029 121) 123),Z4024⟩,⟨(R u12 Z570 12),(R u101 (R Z1904 u69 69) 101),Z3491,(R u12 Z570 12)⟩,⟨Z926,Z2276,Z3707,Z926⟩,⟨(R u21 Z1141 21),(R (R Z2591 u113 113) u122 122),Z3868,(R u21 Z1141 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u57 Z3112 57),Z4047⟩,⟨(R u78 Z716 78),(R u37 Z1959 37),Z3524,(R u78 Z716 78)⟩,⟨Z970,(R Z2353 u14 14),Z3752,Z970⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2698 u100 100) u120 120),Z3899,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z335,(R u42 Z1732 42),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4098⟩,⟨Z775,(R u56 Z2019 56),Z3578,Z775⟩,⟨Z1039,Z2409,Z3776,Z1039⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),Z2771,(R Z3968 u15 15),(R (R (R Z1311 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1429,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4002⟩,⟨(R u12 Z516 12),(R (R u36 Z1841 36) u52 52),Z3339,Z4148⟩,⟨Z898,Z2170,Z3653,Z898⟩,⟨Z1102,Z2487,Z3833,Z1102⟩⟩,⟨⟨(R u65 Z115 65),(R Z1525 u14 14),Z3052,Z4028⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R u37 Z1908 37),Z3501,(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44)⟩,⟨Z932,(R u37 Z2287 37),Z3713,Z932⟩,⟨(R u85 Z1157 85),Z2610,Z3876,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3178,Z4056⟩,⟨(R u78 Z720 78),(R u37 Z1970 37),Z3559,(R u78 Z720 78)⟩,⟨Z989,(R u78 Z2370 78),Z3757,Z989⟩,⟨Z1214,(R u37 (R u21 Z2719 21) 37),Z3905,Z1214⟩⟩,⟨⟨Z400,Z1765,Z3302,Z4126⟩,⟨(R u32 Z797 32),(R u56 Z2025 56),Z3598,(R u32 Z797 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2417,Z3784,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z2802 u120 120),(R Z3974 u15 15),(R (R Z1336 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1341,(R u56 Z2813 56),Z3982⟩,⟨(R u1 Z417 1),Z1782,Z3318,Z4133⟩,⟨Z830,Z2052,Z3616,Z830⟩,⟨(R u85 Z1066 85),Z2444,Z3792,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1456 21),(R u57 Z2925 57),Z4008⟩,⟨Z532,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3433,Z4157⟩,⟨Z906,(R (R Z2194 u44 44) u59 59),Z3661,Z906⟩,⟨(R u85 Z1109 85),Z2551,Z3859,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1544,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4037⟩,⟨(R u78 Z651 78),(R u101 Z1933 101),Z3510,(R u78 Z651 78)⟩,⟨Z945,Z2329,Z3721,Z945⟩,⟨(R u85 Z1169 85),(R (R Z2619 u52 52) u59 59),Z3881,(R u85 Z1169 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u36 Z1724 36),(R Z3183 u58 58),Z4062⟩,⟨Z767,(R u101 Z1985 101),Z3568,Z767⟩,⟨(R (R Z1015 u28 28) u52 52),Z2383,Z3762,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u57 Z1245 57),(R u56 Z2764 56),Z3915,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 Z2826 63),Z3986⟩,⟨(R u65 Z443 65),Z1811,Z3323,Z4138⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 (R u42 Z2070 42) 57),Z3620,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2461 u44 44) u64 64),Z3823,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z88,(R (R Z1496 u89 89) u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4017⟩,⟨Z555,(R u101 Z1895 101),Z3439,Z555⟩,⟨Z922,(R (R (R Z2271 u76 76) u100 100) u106 106),Z3668,Z922⟩,⟨Z1129,(R (R Z2567 u52 52) u58 58),Z3863,Z1129⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1596,(R Z3104 u122 122),Z4043⟩,⟨(R u78 Z706 78),(R u101 Z1941 101),Z3519,(R u78 Z706 78)⟩,⟨Z959,(R u42 Z2341 42),Z3746,Z959⟩,⟨(R u56 Z1189 56),Z2682,Z3885,(R u56 Z1189 56)⟩⟩,⟨⟨Z331,(R u36 Z1728 36),(R (R Z3207 u122 122) u125 125),Z4088⟩,⟨Z772,Z2011,Z3574,Z772⟩,⟨Z1033,(R u63 Z2394 63),Z3769,Z1033⟩,⟨Z1288,(R u56 Z2768 56),(R Z3963 u15 15),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1388 u89 89),(R u56 Z2869 56),Z3998⟩,⟨(R (R Z509 u76 76) u106 106),(R u36 Z1825 36),Z3331,Z4143⟩,⟨Z894,(R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58),Z3649,Z894⟩,⟨(R u21 Z1081 21),Z2484,Z3829,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1511 32),(R u123 (R u121 Z3039 121) 123),Z4025⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1905,Z3495,(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44)⟩,⟨Z927,(R u37 Z2278 37),Z3708,Z927⟩,⟨(R u21 Z1142 21),(R (R Z2592 u113 113) u122 122),Z3873,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 Z157 36),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R u63 (R u57 Z3117 57) 63),Z4048⟩,⟨(R u78 Z717 78),(R u37 Z1960 37),Z3525,(R u78 Z717 78)⟩,⟨Z971,(R u78 Z2359 78),Z3754,Z971⟩,⟨(R u32 Z1199 32),Z2700,Z3900,(R u32 Z1199 32)⟩⟩,⟨⟨Z344,(R (R Z1759 u100 100) u106 106),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4100⟩,⟨Z777,(R u36 Z2022 36),Z3579,Z777⟩,⟨(R u21 Z1046 21),Z2412,Z3778,(R u21 Z1046 21)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z2778,(R Z3971 u15 15),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1435,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4003⟩,⟨(R u12 Z520 12),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3341,Z4149⟩,⟨Z899,Z2181,Z3654,Z899⟩,⟨(R u85 Z1103 85),(R u57 Z2490 57),Z3835,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u78 Z1532 78),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4029⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1910 37),Z3505,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z936,(R u37 Z2290 37),Z3715,Z936⟩,⟨(R u85 Z1158 85),Z2613,Z3877,(R u85 Z1158 85)⟩⟩,⟨⟨Z173,(R u101 (R u65 Z1692 65) 101),(R (R Z3179 u58 58) u64 64),Z4057⟩,⟨(R u78 Z721 78),(R u37 Z1971 37),Z3560,(R u78 Z721 78)⟩,⟨Z995,(R u78 Z2371 78),Z3758,Z995⟩,⟨Z1220,(R u37 (R u21 Z2720 21) 37),Z3908,Z1220⟩⟩,⟨⟨Z401,(R u36 Z1770 36),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4127⟩,⟨(R u78 Z805 78),(R u56 (R u36 Z2028 36) 56),Z3601,(R u78 Z805 78)⟩,⟨(R u85 Z1060 85),Z2421,Z3786,(R u85 Z1060 85)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z2803 u120 120),(R Z3976 u15 15),(R (R Z1337 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u63 (R u56 Z2814 56) 63),Z3983⟩,⟨(R u1 Z421 1),Z1785,Z3319,Z4134⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2058 u100 100) u120 120),Z3617,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1068 85),(R (R Z2456 u44 44) u64 64),Z3810,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1470 u31 31),(R u57 Z2926 57),Z4011⟩,⟨(R Z538 u15 15),(R u101 Z1890 101),Z3434,Z4158⟩,⟨Z908,(R (R Z2195 u44 44) u59 59),Z3663,Z908⟩,⟨(R u85 Z1111 85),(R (R Z2562 u52 52) u58 58),Z3860,(R u85 Z1111 85)⟩⟩,⟨⟨Z139,(R u78 Z1545 78),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4040⟩,⟨(R Z670 u69 69),(R u101 Z1934 101),Z3512,(R Z670 u69 69)⟩,⟨Z954,(R u42 Z2330 42),Z3722,Z954⟩,⟨(R u85 Z1170 85),(R Z2643 u113 113),Z3882,(R u85 Z1170 85)⟩⟩,⟨⟨Z285,(R u36 Z1725 36),(R (R Z3184 u58 58) u64 64),Z4063⟩,⟨Z769,(R u101 Z1986 101),Z3569,Z769⟩,⟨Z1016,(R u63 Z2385 63),Z3763,Z1016⟩,⟨(R u57 Z1248 57),(R u56 Z2765 56),Z3916,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1373,(R (R Z2854 u120 120) u127 127),Z3990⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1813 u100 100),Z3325,Z4139⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 (R u42 Z2074 42) 57),Z3644,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1077 21),Z2472,Z3826,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1500,(R u123 (R u121 Z3027 121) 123),Z4018⟩,⟨Z556,(R u101 Z1896 101),Z3449,Z556⟩,⟨Z923,(R (R (R Z2273 u76 76) u100 100) u106 106),Z3670,Z923⟩,⟨(R u21 Z1130 21),(R (R Z2588 u113 113) u122 122),Z3864,(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1601 u96 96) u127 127),(R u63 (R u57 Z3106 57) 63),Z4044⟩,⟨(R u78 Z707 78),Z1957,Z3521,(R u78 Z707 78)⟩,⟨Z962,Z2343,Z3747,Z962⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2688,Z3886,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z333,(R u42 Z1729 42),(R (R Z3209 u122 122) u125 125),Z4090⟩,⟨Z773,(R u36 Z2016 36),Z3575,Z773⟩,⟨Z1035,(R u63 Z2399 63),Z3774,Z1035⟩,⟨Z1293,(R u56 Z2769 56),(R Z3964 u15 15),Z1293⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1422,(R u56 Z2875 56),Z4000⟩,⟨Z512,(R u36 Z1831 36),Z3333,Z4145⟩,⟨Z896,(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),Z3651,Z896⟩,⟨(R u21 Z1083 21),Z2485,Z3830,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1513 32),(R u123 (R u121 Z3040 121) 123),Z4026⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u37 Z1906 37),Z3496,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,⟨Z929,(R u37 Z2281 37),Z3710,Z929⟩,⟨(R Z1154 u31 31),(R Z2593 u122 122),Z3874,(R Z1154 u31 31)⟩⟩,⟨⟨(R u12 Z158 12),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u63 (R u57 Z3118 57) 63),Z4052⟩,⟨(R u78 Z718 78),(R u37 Z1961 37),Z3534,(R u78 Z718 78)⟩,⟨Z972,(R u78 Z2365 78),Z3755,Z972⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u37 (R u21 Z2710 21) 37),Z3901,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1760 u100 100) u106 106),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4124⟩,⟨(R u32 (R u12 Z794 12) 32),(R u56 (R u36 Z2023 36) 56),Z3589,(R u32 (R u12 Z794 12) 32)⟩,⟨(R u21 Z1050 21),Z2413,Z3780,(R u21 Z1050 21)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),Z2796,(R Z3972 u15 15),(R (R (R Z1314 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1445 u76 76) u96 96),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4004⟩,⟨(R u12 Z521 12),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3372,Z4151⟩,⟨Z901,Z2188,Z3656,Z901⟩,⟨(R u85 Z1104 85),(R Z2511 u33 33),Z3841,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1533,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4031⟩,⟨(R u78 Z645 78),(R u37 Z1911 37),Z3506,(R u78 Z645 78)⟩,⟨Z941,(R u37 Z2291 37),Z3716,Z941⟩,⟨(R u85 Z1159 85),(R (R Z2615 u52 52) u59 59),Z3878,(R u85 Z1159 85)⟩⟩,⟨⟨Z179,(R u101 (R u65 Z1698 65) 101),(R (R Z3180 u58 58) u64 64),Z4058⟩,⟨(R u78 Z723 78),(R u37 Z1972 37),Z3563,(R u78 Z723 78)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u78 Z2375 78),Z3759,(R (R Z1011 u28 28) u52 52)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u101 (R u85 Z2736 85) 101),Z3909,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z403,(R u36 Z1771 36),(R (R Z3313 u96 96) u127 127),Z4128⟩,⟨(R u78 Z807 78),(R u56 (R u36 Z2030 36) 56),Z3613,(R u78 Z807 78)⟩,⟨(R u85 Z1061 85),Z2426,Z3787,(R u85 Z1061 85)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2806,(R Z3978 u15 15),(R (R Z1338 u89 89) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
