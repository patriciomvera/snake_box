import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2617846 : Store4 := (node (node (node (node (node (lf 57349) (lf 5436399625) (lf 12080021528) (lf 57349)) (node (lf 12550627475) (lf 1827023) (lf 138554572243056) (lf 12550627475)) (node (lf 385069) (lf 7449927727) (lf 385069) (lf 385069)) (node (lf 29140413874196) (lf 3178773) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 2617434119) (lf 1712333) (lf 15301640227) (lf 2617434119)) (node (lf 1335331) (lf 7248584740) (lf 1335331) (lf 1335331)) (node (lf 12684992677) (lf 8892402629997261095088) (lf 12684992677) (lf 12684992677)) (node (lf 12550824091) (lf 3326251) (lf 12550824091) (lf 12550824091))) (node (node (lf 9731940485) (lf 8781650092566125265038) (lf 15771959336) (lf 9731940485)) (node (lf 55528894275589) (lf 132506789404841) (lf 55528894275589) (lf 55528894275589)) (node (lf 3288719401) (lf 1007707) (lf 3288719401) (lf 3288719401)) (node (lf 16980091061) (lf 3277139) (lf 16980091061) (lf 16980091061))) (node (node (lf 5570224147) (lf 6376104027) (lf 15301640288) (lf 5570224147)) (node (lf 11745435815) (lf 68726792429645) (lf 11745435815) (lf 11745435815)) (node (lf 132503030800529) (lf 8255299647) (lf 132503030800529) (lf 132503030800529)) (node (lf 4026925088) (lf 3219847) (lf 4026925088) (lf 4026925088)))) (node (node (node (lf 9518817198302440767492) (lf 655368) (lf 15435874328) (lf 9518817198302440767492)) (node (lf 103364831690892) (lf 53332622934096) (lf 103364831690892) (lf 103364831690892)) (node (lf 1925293) (lf 132507191861423) (lf 1925293) (lf 1925293)) (node (lf 101167217918116) (lf 3227927) (lf 101167217918116) (lf 101167217918116))) (node (node (lf 13355835527) (lf 5436465223) (lf 1925155) (lf 13355835527)) (node (lf 811043) (lf 61029808136231) (lf 811043) (lf 811043)) (node (lf 1433647) (lf 1007715) (lf 1433647) (lf 1433647)) (node (lf 4094124085) (lf 3277117) (lf 4094124085) (lf 4094124085))) (node (node (lf 11745239183) (lf 6510223437) (lf 12080382004) (lf 11745239183)) (node (lf 125905692598437) (lf 893035) (lf 125905692598437) (lf 125905692598437)) (node (lf 3288702993) (lf 16846119099) (lf 3288702993) (lf 3288702993)) (node (lf 516143) (lf 3211615) (lf 516143) (lf 516143))) (node (node (lf 1243022085866012676) (lf 6376087579) (lf 16107044960) (lf 1243022085866012676)) (node (lf 15503515783) (lf 139104396091621) (lf 15503515783) (lf 15503515783)) (node (lf 3557187603) (lf 8188051518) (lf 3557187603) (lf 3557187603)) (node (lf 1876173) (lf 92368640737296) (lf 1876173) (lf 1876173)))) (node (node (node (lf 89070240841860) (lf 1925325) (lf 16912449560) (lf 89070240841860)) (node (lf 122058542678170) (lf 1859683) (lf 122058542678170) (lf 122058542678170)) (node (lf 1417261) (lf 62129856946225) (lf 1417261) (lf 1417261)) (node (lf 12752191654) (lf 3227941) (lf 12752191654) (lf 12752191654))) (node (node (lf 22541666164741) (lf 7449731143) (lf 16107462768) (lf 22541666164741)) (node (lf 1859747) (lf 60480052314150) (lf 1859747) (lf 1859747)) (node (lf 4228243495) (lf 2056419) (lf 4228243495) (lf 4228243495)) (node (lf 8389107765) (lf 3293511) (lf 8389107765) (lf 8389107765))) (node (node (lf 6493974569610265067656) (lf 7584096337) (lf 15772057652) (lf 6493974569610265067656)) (node (lf 8412490009117514285188) (lf 1941739) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7583703057) (lf 68727664902236) (lf 7583703057) (lf 7583703057)) (node (lf 4228358177) (lf 3178861) (lf 4228358177) (lf 4228358177))) (node (node (lf 17593863946260) (lf 68725987057741) (lf 138553766936676) (lf 17593863946260)) (node (lf 26391030841380) (lf 139104396091565) (lf 26391030841380) (lf 26391030841380)) (node (lf 12148170899) (lf 3195139) (lf 12148170899) (lf 12148170899)) (node (lf 1630279) (lf 125353990062096) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1155205) (lf 1679437) (lf 12080930868) (lf 1155205)) (node (lf 2214797329) (lf 7248584802) (lf 2214797329) (lf 2214797329)) (node (lf 4094009381) (lf 62129655382064) (lf 4094009381) (lf 4094009381)) (node (lf 4228358203) (lf 3195179) (lf 4228358203) (lf 4228358203))) (node (node (lf 2751668233) (lf 14966972615) (lf 11274838056) (lf 2751668233)) (node (lf 29139809902597) (lf 1071984270166769830) (lf 29139809902597) (lf 29139809902597)) (node (lf 16040452263) (lf 2056315) (lf 16040452263) (lf 16040452263)) (node (lf 12685107381) (lf 3260747) (lf 12685107381) (lf 12685107381))) (node (node (lf 7674638256168252833928) (lf 132505178579089) (lf 15301640259) (lf 7674638256168252833928)) (node (lf 56627600613383) (lf 1941613) (lf 56627600613383) (lf 56627600613383)) (node (lf 132503030849681) (lf 140754468946156) (lf 132503030849681) (lf 132503030849681)) (node (lf 4161241136) (lf 3285391) (lf 4161241136) (lf 4161241136))) (node (node (lf 155037179535378) (lf 6510338139) (lf 16107044971) (lf 155037179535378)) (node (lf 97318121824421) (lf 7584211047) (lf 97318121824421) (lf 97318121824421)) (node (lf 1482805) (lf 3293443) (lf 1482805) (lf 1482805)) (node (lf 15503843527) (lf 138548129792016) (lf 15503843527) (lf 15503843527))))) (node (node (node (node (lf 155653) (lf 655430) (lf 548888) (lf 155653)) (node (lf 12684845197) (lf 53332690051153) (lf 12684845197) (lf 12684845197)) (node (lf 876603) (lf 110620845065368920025317422) (lf 876603) (lf 876603)) (node (lf 32988905898004) (lf 3227925) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 4764917767) (lf 1941709) (lf 15302156388) (lf 4764917767)) (node (lf 303139) (lf 15906676901) (lf 303139) (lf 303139)) (node (lf 11611185293) (lf 9445818464107209818288) (lf 11611185293) (lf 11611185293)) (node (lf 16845856923) (lf 3211569) (lf 16845856923) (lf 16845856923))) (node (node (lf 11611021453) (lf 1712209) (lf 131952670539816) (lf 11611021453)) (node (lf 88253503491431971867082756) (lf 132506789388457) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62125695688745) (lf 1007675) (lf 62125695688745) (lf 62125695688745)) (node (lf 16980091053) (lf 3178845) (lf 16980091053) (lf 16980091053))) (node (node (lf 11946639507) (lf 6241869907) (lf 15435874400) (lf 11946639507)) (node (lf 15503532199) (lf 68726792429613) (lf 15503532199) (lf 15503532199)) (node (lf 1080961229026328744) (lf 7449862207) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 581699) (lf 9663873040) (lf 581699) (lf 581699)))) (node (node (node (lf 1335429) (lf 630851) (lf 876568) (lf 1335429)) (node (lf 12617777292) (lf 53332622934048) (lf 12617777292) (lf 12617777292)) (node (lf 1925295) (lf 131407143362735) (lf 1925295) (lf 1925295)) (node (lf 103366241173668) (lf 3277079) (lf 103366241173668) (lf 103366241173668))) (node (node (lf 13356032135) (lf 6376005711) (lf 1335403) (lf 13356032135)) (node (lf 1351843) (lf 60480052543558) (lf 1351843) (lf 1351843)) (node (lf 3288719399) (lf 1007667) (lf 3288719399) (lf 3288719399)) (node (lf 8389107771) (lf 3350935) (lf 8389107771) (lf 8389107771))) (node (node (lf 13892722831) (lf 7583965261) (lf 125356405981236) (lf 13892722831)) (node (lf 125906229469349) (lf 909419) (lf 125906229469349) (lf 125906229469349)) (node (lf 7583703085) (lf 2072701) (lf 7583703085) (lf 7583703085)) (node (lf 1564859) (lf 3244383) (lf 1564859) (lf 1564859))) (node (node (lf 152833659912198) (lf 16846119067) (lf 16912449632) (lf 152833659912198)) (node (lf 8486285992611741450374) (lf 132507057823949) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11289668610479358230546) (lf 7382745150) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1679493) (lf 98965710602256) (lf 1679493) (lf 1679493)))) (node (node (node (lf 1089541) (lf 1794255) (lf 11274616867) (lf 1089541)) (node (lf 999903581619568782) (lf 6913040483) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 3288703013) (lf 62129789829200) (lf 3288703013) (lf 3288703013)) (node (lf 12752142502) (lf 3211559) (lf 12752142502) (lf 12752142502))) (node (node (lf 1677795333) (lf 7449862223) (lf 16912449571) (lf 1677795333)) (node (lf 1351717) (lf 1071984270166999238) (lf 1351717) (lf 1351717)) (node (lf 7449468967) (lf 2056371) (lf 7449468967) (lf 7449468967)) (node (lf 8389107757) (lf 3162443) (lf 8389107757) (lf 8389107757))) (node (node (lf 7674566190327676371080) (lf 6510223377) (lf 131953475846196) (lf 7674566190327676371080)) (node (lf 8412526037914533249156) (lf 1958123) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 91882494582086001678942224) (lf 68727664902204) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 4228259873) (lf 3195245) (lf 4228259873) (lf 4228259873))) (node (node (lf 13745371906056) (lf 1567305453124927564) (lf 15435915366) (lf 13745371906056)) (node (lf 22542538801160) (lf 139104127590605) (lf 22542538801160) (lf 22542538801160)) (node (lf 1532083) (lf 3227907) (lf 1532083) (lf 1532083)) (node (lf 6912860231) (lf 126453501706256) (lf 6912860231) (lf 6912860231)))) (node (node (node (lf 1351813) (lf 6241787981) (lf 1335363) (lf 1351813)) (node (lf 6509830169) (lf 59380406698020) (lf 6509830169) (lf 6509830169)) (node (lf 7315234853) (lf 132507192107185) (lf 7315234853) (lf 7315234853)) (node (lf 8254890043) (lf 3244331) (lf 8254890043) (lf 8254890043))) (node (node (lf 92918464454791) (lf 13893165199) (lf 11275075624) (lf 92918464454791)) (node (lf 55528894308389) (lf 1071983720075411622) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040583343) (lf 1024123) (lf 16040583343) (lf 16040583343)) (node (lf 16980091067) (lf 3293515) (lf 16980091067) (lf 16980091067))) (node (node (lf 1543675923) (lf 114912791199888) (lf 15435874371) (lf 1543675923)) (node (lf 56628003266567) (lf 68727060930661) (lf 56628003266567) (lf 56628003266567)) (node (lf 97318390276241) (lf 140754468946108) (lf 97318390276241) (lf 97318390276241)) (node (lf 4161241120) (lf 3342703) (lf 4161241120) (lf 4161241120))) (node (node (lf 1269907) (lf 6510338127) (lf 16108052592) (lf 1269907)) (node (lf 128104984289447) (lf 7584211023) (lf 128104984289447) (lf 128104984289447)) (node (lf 33538661720085) (lf 3318163) (lf 33538661720085) (lf 33538661720085)) (node (lf 13893165191) (lf 286744) (lf 13893165191) (lf 13893165191))))) (node (node (node (node (lf 548871) (lf 573448) (lf 786456) (lf 548871)) (node (lf 10738679948) (lf 53332690051105) (lf 10738679948) (lf 10738679948)) (node (lf 10994736881380318609442) (lf 132507192058063) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 846777897163571364) (lf 3277077) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 4765048839) (lf 1679501) (lf 15435874339) (lf 4765048839)) (node (lf 319523) (lf 1062977070778040484) (lf 319523) (lf 319523)) (node (lf 15906349229) (lf 9445818464106941382832) (lf 15906349229) (lf 15906349229)) (node (lf 9224227824150620029082) (lf 3326257) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 13758505101) (lf 6510223439) (lf 138549740404776) (lf 13758505101)) (node (lf 88255274378863047984037892) (lf 131957033566376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7583703087) (lf 16980599003) (lf 7583703087) (lf 7583703087)) (node (lf 1564735) (lf 3277149) (lf 1564735) (lf 1564735))) (node (node (lf 29138736029715) (lf 8255152219) (lf 876640) (lf 29138736029715)) (node (lf 11745419399) (lf 110016382146554406048989228) (lf 11745419399) (lf 11745419399)) (node (lf 1466419) (lf 8188182622) (lf 1466419) (lf 1466419)) (node (lf 680003) (lf 9663963152) (lf 680003) (lf 680003)))) (node (node (node (lf 1335431) (lf 12175328519692063703106) (lf 1925144) (lf 1335431)) (node (lf 104464343318670) (lf 53332622835744) (lf 104464343318670) (lf 104464343318670)) (node (lf 1925307) (lf 1080995317913600174) (lf 1925307) (lf 1925307)) (node (lf 12752191666) (lf 3293463) (lf 12752191666) (lf 12752191666))) (node (node (lf 1122313) (lf 7449747535) (lf 1925283) (lf 1122313)) (node (lf 1368227) (lf 60480052543526) (lf 1368227) (lf 1368227)) (node (lf 4228259887) (lf 811059) (lf 4228259887) (lf 4228259887)) (node (lf 68723570860085) (lf 3211591) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 11745222791) (lf 62128917192781) (lf 126455917625396) (lf 11745222791)) (node (lf 125906229502117) (lf 876643) (lf 125906229502117) (lf 125906229502117)) (node (lf 3288670225) (lf 68727732019293) (lf 3288670225) (lf 3288670225)) (node (lf 1564847) (lf 3293535) (lf 1564847) (lf 1564847))) (node (node (lf 13745439023113) (lf 137453853434010) (lf 15301697636) (lf 13745439023113)) (node (lf 1384489) (lf 132507057823917) (lf 1384489) (lf 1384489)) (node (lf 1482931) (lf 2105596) (lf 1482931) (lf 1482931)) (node (lf 1876101) (lf 9664225296) (lf 1876101) (lf 1876101)))) (node (node (node (lf 2483200005) (lf 1925327) (lf 11275624488) (lf 2483200005)) (node (lf 122058542678158) (lf 15504023779) (lf 122058542678158) (lf 122058542678158)) (node (lf 4094042157) (lf 62129789829168) (lf 4094042157) (lf 4094042157)) (node (lf 12416622761) (lf 3227943) (lf 12416622761) (lf 12416622761))) (node (node (lf 1677860873) (lf 14027448519) (lf 16912769148) (lf 1677860873)) (node (lf 29140078370853) (lf 1071984270166999206) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449600047) (lf 1859763) (lf 7449600047) (lf 7449600047)) (node (lf 68723570810925) (lf 3195211) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 7674638256168252850316) (lf 7583965201) (lf 138550545711156) (lf 7674638256168252850316)) (node (lf 1368103) (lf 1925347) (lf 1368103) (lf 1368103)) (node (lf 97318524493969) (lf 68727664771132) (lf 97318524493969) (lf 97318524493969)) (node (lf 4094042145) (lf 3342701) (lf 4094042145) (lf 4094042145))) (node (node (lf 17593863946248) (lf 1567320846287716428) (lf 15772467302) (lf 17593863946248)) (node (lf 26391030841352) (lf 139104127590573) (lf 26391030841352) (lf 26391030841352)) (node (lf 1466515) (lf 3252619) (lf 1466515) (lf 1466515)) (node (lf 6912794631) (lf 15771762704) (lf 6912794631) (lf 6912794631)))) (node (node (node (lf 2617319431) (lf 7315529805) (lf 786467) (lf 2617319431)) (node (lf 6509830161) (lf 6778798116) (lf 6509830161) (lf 6509830161)) (node (lf 7315365933) (lf 9445818464107210014928) (lf 7315365933) (lf 7315365933)) (node (lf 8254906427) (lf 3260715) (lf 8254906427) (lf 8254906427))) (node (node (lf 92918464454789) (lf 16040845519) (lf 126455112319016) (lf 92918464454789)) (node (lf 55528088969221) (lf 132506789404901) (lf 55528088969221) (lf 55528088969221)) (node (lf 8781505959783715618958) (lf 8389615707) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12685058221) (lf 3342667) (lf 12685058221) (lf 12685058221))) (node (node (lf 3422724115) (lf 1522266157645053970) (lf 1925187) (lf 3422724115)) (node (lf 10846892702916925472774) (lf 68727060930637) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 132503030833321) (lf 139105000063164) (lf 132503030833321) (lf 132503030833321)) (node (lf 34088887386144) (lf 3252619) (lf 34088887386144) (lf 34088887386144))) (node (node (lf 1532059) (lf 1576312652513886286) (lf 16912449643) (lf 1532059)) (node (lf 8560118009301034123428) (lf 7584210991) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 32988906012708) (lf 3326211) (lf 32988906012708) (lf 32988906012708)) (node (lf 15503777927) (lf 1335320) (lf 15503777927) (lf 15503777927))))) (node (node (node (node (lf 548883) (lf 5369282568) (lf 15301640216) (lf 548883)) (node (lf 12617777306) (lf 53332555735073) (lf 12617777306) (lf 12617777306)) (node (lf 1433773) (lf 132507192058031) (lf 1433773) (lf 1433773)) (node (lf 103366442524850) (lf 3162391) (lf 103366442524850) (lf 103366442524850))) (node (node (lf 13355786375) (lf 1695823) (lf 15436374118) (lf 13355786375)) (node (lf 417827) (lf 1892455) (lf 417827) (lf 417827)) (node (lf 8707709976289488437388) (lf 9445818463007429755056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1548349) (lf 3162419) (lf 1548349) (lf 1548349))) (node (node (lf 9731956871) (lf 62128917192783) (lf 12080144436) (lf 9731956871)) (node (lf 99517413531813) (lf 1925227) (lf 99517413531813) (lf 99517413531813)) (node (lf 3288703017) (lf 16980598971) (lf 3288703017) (lf 3288703017)) (node (lf 516155) (lf 3293533) (lf 516155) (lf 516155))) (node (node (lf 29138736029701) (lf 6376087635) (lf 1925216) (lf 29138736029701)) (node (lf 15503581351) (lf 110016824881924623630434348) (lf 15503581351) (lf 15503581351)) (node (lf 3959857203) (lf 8188182590) (lf 3959857203) (lf 3959857203)) (node (lf 811075) (lf 10939924496) (lf 811075) (lf 811075)))) (node (node (node (lf 1335443) (lf 1695949) (lf 16107044888) (lf 1335443)) (node (lf 122056529363086) (lf 53332488618016) (lf 122056529363086) (lf 122056529363086)) (node (lf 1053944579064430754) (lf 1974385) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 12349489318) (lf 3195163) (lf 12349489318) (lf 12349489318))) (node (node (lf 1677795335) (lf 6375989319) (lf 16107044899) (lf 1677795335)) (node (lf 1466531) (lf 56631426072614) (lf 1466531) (lf 1466531)) (node (lf 7449485359) (lf 67076786634802) (lf 7449485359) (lf 7449485359)) (node (lf 4094074925) (lf 3227975) (lf 4094074925) (lf 4094074925))) (node (node (lf 1187857) (lf 53331750395921) (lf 12080472116) (lf 1187857)) (node (lf 6641602578041397330052) (lf 1007723) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7583703081) (lf 68726792364093) (lf 7583703081) (lf 7583703081)) (node (lf 4228358193) (lf 3318163) (lf 4228358193) (lf 4228358193))) (node (node (lf 18143619751945) (lf 68725987057755) (lf 15772450916) (lf 18143619751945)) (node (lf 26940786647049) (lf 139104396091597) (lf 26940786647049) (lf 26940786647049)) (node (lf 12550840499) (lf 2105584) (lf 12550840499) (lf 12550840499)) (node (lf 15302492292) (lf 9664462864) (lf 15302492292) (lf 15302492292)))) (node (node (node (lf 9463472261) (lf 128657491869900) (lf 12080021539) (lf 9463472261)) (node (lf 1318945) (lf 59930162520101) (lf 1318945) (lf 1318945)) (node (lf 7315267629) (lf 62129789599792) (lf 7315267629) (lf 7315267629)) (node (lf 12416614568) (lf 3162411) (lf 12416614568) (lf 12416614568))) (node (node (lf 2751602697) (lf 16040730831) (lf 98967321215016) (lf 2751602697)) (node (lf 55528357437477) (lf 1044962122311188646) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226791) (lf 16779067570) (lf 12819226791) (lf 12819226791)) (node (lf 11658900734477227950124) (lf 3244363) (lf 11658900734477227950124) (lf 11658900734477227950124))) (node (node (lf 7674638256168252850312) (lf 132505178595473) (lf 786499) (lf 7674638256168252850312)) (node (lf 56628003282983) (lf 2056427) (lf 56628003282983) (lf 56628003282983)) (node (lf 132503030849705) (lf 68726725247036) (lf 132503030849705) (lf 132503030849705)) (node (lf 34088887386144) (lf 3211631) (lf 34088887386144) (lf 34088887386144))) (node (node (lf 17593863929864) (lf 1826911) (lf 138553901154406) (lf 17593863929864)) (node (lf 26391030824968) (lf 1957999) (lf 26391030824968) (lf 26391030824968)) (node (lf 12550824083) (lf 3260675) (lf 12550824083) (lf 12550824083)) (node (lf 12027736546106338197510) (lf 131951059927056) (lf 12027736546106338197510) (lf 12027736546106338197510)))) (node (node (node (lf 4764803079) (lf 7315628109) (lf 1335392) (lf 4764803079)) (node (lf 1319057) (lf 59380406698020) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 9445818464107210014896) (lf 15906250925) (lf 15906250925)) (node (lf 4501284810151336230938) (lf 3309867) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 92368171745412) (lf 16040714383) (lf 11275165736) (lf 92368171745412)) (node (lf 55528894341157) (lf 128108608659625) (lf 55528894341157) (lf 55528894341157)) (node (lf 1450033) (lf 8389615675) (lf 1450033) (lf 1450033)) (node (lf 139100905971885) (lf 3162451) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 5570207763) (lf 1818822) (lf 16107044931) (lf 5570207763)) (node (lf 10847144907794593103878) (lf 68727060930605) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 132503030833297) (lf 140754468831420) (lf 132503030833297) (lf 132503030833297)) (node (lf 4161142816) (lf 3187075) (lf 4161142816) (lf 4161142816))) (node (node (lf 1794203) (lf 1827035) (lf 16913358972) (lf 1794203)) (node (lf 8560081976655523119240) (lf 7449927759) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 32988906012692) (lf 3350935) (lf 32988906012692) (lf 32988906012692)) (node (lf 126457663250566) (lf 11274616856) (lf 126457663250566) (lf 126457663250566))))))
set_option maxRecDepth 65536 in
private def p2617846 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda2241c16d0319 0xcd415a44858676 0x122617c8366890f 0x43a245c3e10769) (w 0x2ac06380cb08de 0xe3e1f0838e818f 0xcac1b2448d8792 0x1246174835e891f)) (q (w 0xeea1bdc37b0719 0x414106839f079e 0x4141bf83a0871b 0x124e196829c8743) (w 0xe2224ac347021d 0xd041b4438987ba 0x12660b2818e892f 0xd521cfc39f0209))) (q (q (w 0x2ec0be449b8676 0x127e128828c893b 0x1286106848b07ad 0x2cc07844a38606) (w 0x129e04e828c894b 0x241cd83dd06e5 0x12ae0f882028953 0xd4a256c2710511)) (q (w 0x5b40c444af8362 0x9b603f826c8963 0x7761ae81a703b9 0x6ee0dd81c3021d) (w 0xdf2259c0bb0539 0x5c4031437d86fe 0x72c090810e82e3 0x5b42418189030e)))) (q (q (q (w 0xd240b98336830f 0x12d60b9810e86ff 0x76a25bc251051d 0x78225cc09b0362) (w 0xe410344bb8362 0xdd41b98008897b 0x24603e809086e7 0xf6a1bac0390409)) (q (w 0x12d40c644bf8742 0x61225ac0ad01ce 0x7141b3418582da 0x12a625481048983) (w 0x80a261c253051d 0xe6c08244c584a2 0x131e19482988737 0x43a1dbc3b70419))) (q (q (w 0xa32264c1bd0372 0x10404544cb8136 0xe401a83e8899b 0x134617a82a4899f) (w 0x4d418181c7097d 0x1da25fc36506d2 0x26c24f44d380ce 0x135e01c807489ab)) (q (w 0x21a26cc0bb01e5 0x5440f044db80f6 0x137e021805489bb 0x129a270c15f00a9) (w 0xe403b44a784a6 0x139601c84d889c7 0x18a273c175066d 0xcac0bf44e980f6))))) (q (q (q (q (w 0x68c0d0833689d7 0xb7c0da83528343 0xb7e0a681e08347 0xf26106848b0791) (w 0x15a245c03901e9 0xa4c15644ed8092 0xbfc180838c89df 0x13ce14a82b489e3)) (q (w 0xaaa27ac2f90559 0xcec1b244f78652 0x13ee16d835289f3 0x69209ec0490279) (w 0xbe427c41a580fa 0xdf61be800889fb 0xada27fc33b06a1 0x822280c295057a))) (q (q (w 0x12404a4503806e 0x120c09b818e8a0b 0x7140c8413782da 0xbe418a450781aa) (w 0x4de09b8186862b 0xd9a0c3c2950565 0x2b407545098676 0xc36169830c81d7)) (q (w 0x33a068c0ab01a1 0x2ac06940cf8156 0xb9e16482e681a7 0x372172c2c905c9) (w 0x29406f40dd814a 0x5ae053816a81bf 0x7da12ec1e504b9 0x28c06141f783c6)))) (q (q (q (w 0xc0e16583028187 0x13c2062c0a30189 0xde400444f18596 0xdc61b8800886f3) (w 0x412004c3770011 0xe640824377872e 0x4161ce8104872f 0x8320b5c3a702d5)) (q (w 0xed410643998766 0xe9e1dc820c873b 0x8321d9c3bb0419 0xf0412e420d877a) (w 0x9761df825c876b 0xdda1c3c3df070d 0xf7c0b5437787be 0xe661ef839882d7))) (q (q (w 0xf4a12ec3df04b9 0xf841b843b987c2 0xe5e1f0839686e3 0xe0a1cec3e10739) (w 0xf741c8438387ba 0xe561ee83948723 0x221d7c3dd075d 0xf64082400987b2)) (q (w 0xe9e1ec83a6820b 0xf1a1d8c3cf0761 0xf3c1e643bb879e 0xde61e78378877b) (w 0xe921d9c3cf0765 0x10b410b43a58756 0xefe21580108757 0x421e0c41b0021)))))) (q (q (q (q (q (w 0x105400843c78162 0xf3e2118010879b 0x421e9c4310021 0xff400843d9884e) (w 0xf7e20f801087bb 0x421f0c4190021 0x12d40c843e787ce 0x2ec249817c8847)) (q (w 0x5a40b384a8884f 0x60c0bf80b9085b 0x124e07182b68173 0x113622982f90899) (w 0x12da254c0e30569 0x47c24a44b58136 0x125a08fc35f06b6 0x934106449584f2))) (q (q (w 0xd841974247848e 0xd861b1828c849b 0x125e1a2827f04d9 0xe2a25bc07b02e1) (w 0xea2004c06b0012 0x9d20dbc1b7020a 0x3da1d4c3990786 0xa6c210450b8072)) (q (w 0x143e05180a90a1b 0x822288c2330625 0xc4a289c03904a2 0xd4c23e451585f2) (w 0x13ea28bc2c9059e 0x640f744fb8676 0xd4200cc08b044a 0xcfc1aa4519859e)))) (q (q (q (w 0x4b409783668a37 0x147e0b6818a8a3b 0xb241cc83d105cd 0xb9a291c1170a43) (w 0x73409e4525822e 0x149e0f18374827b 0xa6a1c2c38500d1 0xc0c1b34529859a)) (q (w 0x97c0f883748a57 0x26c14582770a5b 0x146616485188a5f 0x6035800100d1) (w 0x14c605280a301e5 0x146a1abc11506ad 0x131c1a845338356 0xa5c19744c785c2))) (q (q (w 0x14d6059851e852f 0xaba29bc09b0515 0x4ac27745398046 0xa4c14d453b825e) (w 0x8bc11982aa8a7b 0x14e601085388a7f 0xa822a0c2930531 0x87c1504543817a)) (q (w 0x62c199835a8a8b 0xf441c3806a8a8f 0x148e10f8522870f 0x81a1c2c1050709) (w 0x1dc02d80090046 0x26c07780bd00ea 0xf5c29545498506 0xb341c6839d038e))))) (q (q (q (q (w 0x151414d853d0652 0x148c287854907af 0x14bc289826104f6 0xf52287c1470282) (w 0x14ae16485250742 0x151616782cb06c9 0x69c0ed81c70709 0x1d403b805b0a3e)) (q (w 0x2cc05180ef017a 0x26c0a3814102f2 0x71c24a43858a8a 0x12fa291c52b0a46) (w 0x148c14d853d0652 0x14ac14d45238a8a 0xdac1b281c70652 0x148e10d8523045a))) (q (q (w 0x148c295c0390a61 0x144c287828d070a 0x51c0a0809b0a5e 0x71c1a18368870b) (w 0x14941c380748a1f 0x82c14e829901de 0xe14002800703ce 0xa62003c5130136)) (q (w 0xa4c29c4385843e 0x148e0d381da870f 0xd92292c37b00d5 0x14c613d828d045a) (w 0xd4a294c2c90a51 0xcba2a4c2e3022a 0xe6408182cd02d6 0x16c034838104ba)))) (q (q (q (w 0x3bc05e807500ee 0x2f60e381da80d3 0x14a41eb838d069e 0x5e404d853100d2) (w 0x152428e826f04e2 0x2a414e40698676 0xd3414b41038146 0x149c081806882d7)) (q (w 0x97600d801080d3 0x144c2978069000d 0x1a61298208800f 0x8c02d838b00d5) (w 0x91403a8077074e 0xe41048205050e 0x1164236827104de 0x27c00c4287800e))) (q (q (w 0x11c40a683f10382 0x1e2978007050e 0x77a143c11706ad 0x14d407b42978392) (w 0xd5e0e28368869b 0xd9a12ec0ab04b9 0x95c02a43818686 0xbdc260438b8096)) (q (w 0xc140fc824087af 0x906140804b04ae 0x7840d380390699 0xc0a003c0070136) (w 0x6ac05e434d87b6 0x5040a3839e817b 0xc1c07382b487b7 0x130601c820887e3))))))) (q (q (q (q (q (q (w 0xe32289c1f104bd 0xd1c1ae45298a1e 0x14d6149829c8a5f 0x152613d82790765) (w 0xede13d8279076d 0x782127c24f051d 0x94c265454b8366 0x56402480548a9b)) (q (w 0x154602380508a9f 0x1a211bc2370619 0x8bc1464069806a 0x77a117c2450406) (w 0x88c0f745538a76 0x155605980fe8447 0xa322abc1f30405 0x8a415545598a7e))) (q (q (w 0x15662ac855b845a 0x80a2aec1e70531 0x5c02a455f83c6 0x5240f0401780ae) (w 0x158617483588293 0x1620c8c0e50321 0xbd41ae45638086 0x159e16d84fe8acb)) (q (w 0x7822b4c2950549 0xcba143c1b3050e 0x15ae0f381e50676 0x11622b6c1e30989) (w 0x79c16c82e90532 0x15be0f182048533 0x10e22b8c1e70965 0x6c40be45738a4e)))) (q (q (q (w 0xb40b080fe8aeb 0x117c0b0832481ff 0x94c12882f707da 0x78c10182ab0486) (w 0x117410b432583ce 0x79c0f182aa8aef 0x54412a83168af3 0x15e617c85788af7)) (q (w 0x1622bec14f062d 0x15ca2bfc259008a 0x148c1ae45738586 0x16060e281928a47) (w 0x63a2c1c1b1084d 0xd24273458581c6 0x7a412e810f0aee 0x117420d82a50192))) (q (q (w 0x43c1bf85768193 0xc1c06482ed05d6 0x140415a81f903fa 0xb0422e841b052a) (w 0x5842aa40c981c6 0xb401a83ed053a 0x38c06484590ade 0x149c21c81e70582)) (q (w 0xd2c1b640c98806 0x46c19182e705d7 0x79c2ae829d05b2 0xdb2105c45f0416) (w 0x15cc19283210532 0xe4c1dc820b08b2 0xbdc099824301ba 0xaac157855f02c2))))) (q (q (q (q (w 0x116c2b7803507da 0x149c22f84390192 0x140f184570ada 0x12c2064c40303ce) (w 0x100a105c1950196 0x98410642998a4e 0x4cc06e42ed843e 0x124a192c2ab055e)) (q (w 0x6ec297437f852a 0x103410b43b9821e 0x10b6216817e87db 0x15d21bfc2bf06fd) (w 0x116620b80a3014e 0x124e05480a509e9 0x14ac1fd44e7884a 0x82c081842089eb))) (q (q (w 0x82e07384f28207 0x40e08184f50825 0x1162268c0cd09a1 0x69c0be44598206) (w 0x124416c850c89e7 0x69c05480a306be 0x9d610d827489eb 0x7820d2c1730349)) (q (w 0x10a410b450d8136 0xc9c18482210a4f 0x6c0678157063e 0xd140e181bb054a) (w 0xba42b084910662 0x33e08184290142 0x105c05180a709e5 0xc2c15941578206)))) (q (q (q (w 0xbcc087852703f2 0x10940ab835f05ea 0xcc41a383450926 0x33c21784290142) (w 0x2840ab835a8143 0x2a4051829e8143 0x10840ab835f05b2 0xafc21040a18142)) (q (w 0xfec2958413053a 0x139c05080a90146 0x13d40be40a1885e 0x105c05080a3014e) (w 0x28622c84330206 0x7a429381f906fd 0x33e174835d068a 0xc820abc36d0141))) (q (q (w 0xd1417b852704ae 0x584212835d055a 0xb0c06782e903d2 0xa74034842107ca) (w 0x69c05480a502ae 0x107405180a702fa 0x40c20b852b0826 0x2861fd80a106de)) (q (w 0x131a051c2c905d9 0xa4c25940a58436 0xd7c1518546814f 0x6c11140a98382) (w 0x6e0e0854706be 0x33e0958133062d 0xd52081c2670769 0x2640a441578366)))))) (q (q (q (q (q (w 0xa3410d828a8447 0xbb605084be853f 0x2e2184c0a109e1 0x2841b840b98142) (w 0xd6e050837c8617 0xde21b8c0a106e5 0x2841cf43738142 0xdf605083a086f3)) (q (w 0xdda1bfc0a10735 0x2841cb43778142 0x4160508104872f 0x14a2004c0a10011) (w 0x2841c6439b8142 0xe7e05083da871b 0x10b20dbc0a1036d 0x9141c640a18142))) (q (q (w 0x9d41d383c48743 0xe9e12983f884eb 0xed61bf839501b9 0x85a1e2c251062d) (w 0xd6c10643db88ce 0xf96199835886b7 0xe661cc83c304e5 0xbec1b2822b0625)) (q (w 0x6160ca81848787 0x1222181c12f0605 0x2ec07b43fb8676 0xb5c16883588827) (w 0xb5416b8336882f 0x1142210c16d083b 0xd6423f44258826 0x10b61ae847e8853)))) (q (q (q (w 0x103207cc0f90549 0x4fc217c0f50072 0xb5415a80d50882 0x1c212443385a6) (w 0x103401c846f027e 0x10cc15e844108ce 0x426085810902c6 0xdbc18c82db0851)) (q (w 0xb04237847b04a2 0x4fc16882d7057e 0xa920b1c4670212 0x434085846f018e) (w 0x12a2063c2d505a2 0x424085c2d505a6 0x6c4216410982c6 0x4360d382d105ae))) (q (q (w 0x784233809b0819 0xa6a0b1c13f021a 0x63a14dc119023a 0x58c228819502da) (w 0x10960d881d882c7 0xe32214c09b03bd 0x54004442d8366 0x1d403b80d900b6)) (q (w 0x26c01c80f501ee 0x119c22e813f081a 0x42423a81630882 0x30c1c8837e81b3) (w 0xb4407d80f88187 0x77207cc0d905aa 0xc74146836d06c6 0xfd412d8253013a))))) (q (q (q (q (w 0x13bc17c847b02c2 0xb5c07d80f908de 0xb4410a821105a6 0x119c06c80d5027e) (w 0x110207cc10908ea 0x35409f80f9085e 0x53c28540d981b2 0x3ee19d835281f3)) (q (w 0x7fa084c26f0611 0x9bc14441638052 0x84606a84ee83bb 0xd9210ac06506b5) (w 0x82212dc27b05fe 0xe5c1d18153006a 0xb1c05e81e10a3a 0xcec0d8835305c6))) (q (q (w 0xc2621084508513 0x3da18ec37707a1 0x13a205bc0b7028e 0x26c233417582ea) (w 0xc8c12184c086b7 0xfd606c82d105a6 0xd6c12182890611 0xfd422082c308de)) (q (w 0xb4c06c831f0646 0x1034175847b05a2 0xb5c0e385228513 0x92410442eb85a2) (w 0xe7c0fa85248613 0xd740d381e1040a 0xb4416382d705d6 0xe403a807700b6)))) (q (q (q (w 0x119c206809b0882 0x136216bc28908fe 0x150c22883710042 0x9ec1db8521000e) (w 0xe422e82c704f2 0xa5a175c46f00b6 0xd041d9839b073e 0x143c146824505da)) (q (w 0xaf423780b705d6 0x117416382d708ea 0xe4184807700ea 0x119c206809b0882) (w 0x82216bc47b0512 0xe416b83210486 0x11ec06c82d105a6 0xa7206cc441081a))) (q (q (w 0xe1c02d8371002a 0xa4c22e807500ee 0xe542898324802b 0xb1c1db8015005e) (w 0x5613b829308ba 0xb4e1248385051d 0xcbc16bc1650839 0xea4145826504c6)) (q (w 0x156416980150516 0x26c22e82c70526 0x43416b817c802b 0x31c15284510166) (w 0xb54168846f0586 0xbc18583a2818f 0x42a086c1530066 0x31c00a84750582)))))))) (q (q (q (q (q (q (q (w 0x36423d846701da 0xe0200ac40d0512 0x4c407a40c7838e 0xc3c1b7841681b3) (w 0xd42085c47f002a 0x120a131c33d04c2 0x52c0ec4265832a 0x135420642898366)) (q (w 0xc4a168c01508ce 0xc4a169c317022e 0xb5616e83510436 0xb5e0e481c706f1) (w 0x68c16a82eb8a92 0x1174163833b06c6 0x119c00a810b05a2 0x114425c842108a2))) (q (q (w 0x42c20684670842 0x42e089817c802b 0x93a163c3290559 0x4d4156424f84e2) (w 0x8ac18b42d18262 0xb8c1a942ed8466 0x3dc09580de8613 0xcfc1a940df81e6)) (q (w 0xc861898478863f 0x2fe0d780bf0305 0xc7a184c1b30611 0x3a415b431f8356) (w 0xce41ab818c8647 0xb3c166832e867f 0x37e1c980de86a3 0x6661a1819906d1)))) (q (q (q (w 0x108a087c015021d 0x5409b4357802a 0x6ee00a81ba826f 0x85a1adc0150991) (w 0x5408f4217802a 0x5600a83b8823f 0xe0609981310a11 0xde2195c32b02f9)) (q (w 0x6221c2c1a9035e 0x76a0c4c0af0156 0x1f4087439f8356 0x6ec04580870086) (w 0x7340e5810e8773 0xfd614983248397 0xd9a206c16d0b09 0x46c0be441785fa))) (q (q (w 0xd9c18881d8883b 0x6c41a981a305ae 0xc0c0ec44218676 0x244087430386ce) (w 0x14740ec40918396 0x5fc08c80c48847 0x86c10140c58302 0x86e18382b48303)) (q (w 0xa92183c09d0985 0x12aa161c2e90586 0x724211442f8486 0xf2e1b883ca8847) (w 0x137218ec31d05c9 0x7340c944338132 0x114603f80848883 0x56e0ad8155021d))))) (q (q (q (q (w 0xcd40b9821b021d 0x81a0b9c1cb0326 0x94c281421b84a6 0x11760ac84ec88b3) (w 0x43a0d2c1a5021d 0xfc6198834707e2 0x15a2233c1cb0129 0x72c1ab446f857a)) (q (w 0xbd40e581a486af 0x26c27141a586ba 0x11ee073844088eb 0xe1223fc363062d) (w 0x2d40be4483828a 0x10360ca840c8913 0xcfa09bc189026d 0x2a400d41898666))) (q (q (w 0x2a60dd81a48037 0x69604c803500ed 0x24219fc3330325 0x13aa248c1cb0a0a) (w 0x304050449383a2 0x22a05fc0bf0306 0x2b40c740c18086 0x120c0ef44a9815e)) (q (w 0xd5a241c2d703b6 0x52c16b43578952 0xcfc1eb82b48953 0xbc41ae83310672) (w 0x782198c17305e3 0xe1219fc1db0952 0x406241833f0202 0x78219fc16702fd)))) (q (q (q (w 0x6bc0c183d78226 0x3de0a680f68907 0x76a0a6c1e9042d 0x70c0b944a98136) (w 0xcc607182c10662 0xee206fc30b01bd 0x11c02943b9813e 0xd361be834c8957)) (q (w 0xfca174c2e908dd 0x5040ef446f84a6 0xde01b80f68283 0x43a07bc1c90281) (w 0x94c1fb414182b2 0xc601884d282b3 0x42a25fc36f06bd 0xc82085c153091e))) (q (q (w 0xea2190c2c90596 0x123e1478313043e 0xe32261c57908bd 0x65407e44c7838e) (w 0x11e4128832081fb 0xb3416582aa8643 0x61e182818688f3 0x35401c81cf01e9)) (q (w 0x5b41328193087e 0xfc419b41cf838a 0x11cc14a82bd09a2 0xb2c21582ab0642) (w 0x1512132c16d059a 0x9940f8825f04ee 0x844239426588ca 0x10fc0ca8585031e)))))) (q (q (q (q (q (w 0xb2c132846d000e 0x846205846502da 0x11f428481cf0a2d 0x73e20582cb0422) (w 0x11e423983310641 0x97c25781f108fa 0x9dc167842b0592 0x10fa108c4650a8a)) (q (w 0x151413b82110a5a 0x73e0e7844f0816 0x81a108c15f021d 0x2c419b42078a26) (w 0xac0c94265815e 0xb360a3854a8557 0xb3e143853306fd 0xaba198c1b50911))) (q (q (w 0xe1c03a801d003e 0xe1e12a8502803b 0xfc605680b1056d 0xaea236c2f907b1) (w 0x1062239c0b1015a 0x2bc0d381b10316 0xf2413e44798156 0x2c405582a48793)) (q (w 0x11f62ad85568163 0xeae13f82810755 0xbaa11ac23503fd 0x52c10f842b0836) (w 0x9441b183c50626 0xff425a809b093e 0xd3c288838c85d7 0x10ac20d839f04e2)))) (q (q (q (w 0x52c130809b03b6 0x52e1fe8429028a 0xecc1c281850831 0x69c215841b0156) (w 0xbdc239846c830b 0x6140c0848f03e2 0x51420a814b04f6 0x12d41308429029e)) (q (w 0x2c00781db093e 0x944215841b001a 0x64a0a2c3fd0136 0x52e0e280ad015e) (w 0x51620f82eb0289 0xf941af847b0375 0xbae0a28010830b 0xadc15981390619))) (q (q (w 0xcdc13582168273 0x5c2159c29503f2 0xbec27c41a18342 0x19418542ed85da) (w 0xb4429d81d68617 0x44c06141d78526 0x76c0ce829d01de 0xa4c00181d703c2)) (q (w 0x66c19d81b68007 0xa4c16885528187 0xc14d80c301df 0x19402e832f06a2) (w 0xe149807500e2 0xa3a02ec09d05bd 0x61a061c24904e2 0x53c1e2418783f2))))) (q (q (q (q (w 0x6760a784248337 0x86017802100e9 0x47608e811703c1 0x60a0dbc27f0299) (w 0x153a0ebc1150226 0x11340cd429b84b2 0x66e21b830f08a6 0xc4a14ec1f50409)) (q (w 0xbdc27c42d184a2 0xcc017837085bf 0xd3e023808e8627 0x9fc1a8c281042d) (w 0x61e15e818686bf 0x9141b282310405 0x7c0fb423184f6 0x12421b1c2030412))) (q (q (w 0x4641eb4371813e 0x46604d811d0542 0x10b2031c08100c5 0xda427c81350332) (w 0x144c10140818676 0x5c2a782108333 0x1f40fd83e10082 0x12c047825f00f6)) (q (w 0x23a0fdc09f0832 0x10c2284211813e 0xd241088049021e 0x7ec10b807f04da) (w 0x114c1218419013e 0x66412983eb04a2 0x4540ef41fb8892 0x1ec0f583e0822b)))) (q (q (q (w 0x7f4022809f010a 0x56c0cd421183f6 0x23c12c807d08a6 0x9c04f84ab00a2) (w 0x106410881ff0052 0x7ec022820f0892 0x1a41f5402984be 0xa622484010052)) (q (w 0x23e24a848504e9 0xe6c0a681190895 0x23c0e4828104fe 0x9dc1af8219048a) (w 0x113c20084490052 0x153c1dc408f888e 0x9bc22a809f008a 0x15341f5808f0832))) (q (q (w 0xa41af82770802 0x112412884530486 0x9dc22484010a6e 0xa413b84cb0052) (w 0xc32014c4010892 0x19c185408f8276 0x82c09d81928233 0xa540d040e781ce)) (q (w 0xa94092818a8277 0x39c0874125819a 0xa54007813b024a 0x7b400840e782da) (w 0x4ee17583d2824b 0xf32092c0e70249 0x7c41fe837501fa 0x2c41f882b50636))))))) (q (q (q (q (q (q (w 0x2ac05681450862 0xa5407381250016 0x2ac0fe83228157 0x51421840ab852a) (w 0x5c40f482b28163 0x5b40fe81ed0022 0x2c605582bd0162 0x97c13581e906a1)) (q (w 0x5b419b80b102e2 0x8f404740e7852a 0x3a412f82bb0326 0x7b4073813a811f) (w 0xaf40b68295011e 0x62a047c0b10156 0x11a2055c0cd037e 0x128a058c43b0afa))) (q (q (w 0x4bc188823304c2 0x145c0ec836906ce 0xcec257821f0696 0x1282066c1b10936) (w 0x126c1a98303043e 0xcec1aa82610676 0x39e28484850466 0xe82074c4790951)) (q (w 0xa7c145828d04de 0x76408b835281fb 0x87410141258366 0x24a0a2c18109fe) (w 0x5dc031409380fa 0x56e165834c80c7 0x2020b8c519059d 0x6cc11140818a8a)))) (q (q (q (w 0xcf4130835482ef 0x8b411584f88337 0x4c409a82b08343 0x4d60af81408263) (w 0x13820a0c11d01f5 0x4bc15841bf8086 0x4c609881df0256 0x58a0fdc563021d)) (q (w 0x6b428d41638476 0x82e140825e83ff 0x6d407d811b0305 0x42613881088307) (w 0x8dc186823f09bd 0x19c10a420f820e 0x8562a481008423 0xa2115c1b306f9))) (q (q (w 0xd6c0454007800e 0x136401080de845b 0x7e415c40218072 0x15c401040df860a) (w 0x2ec03b806500ce 0xa2010c0390136 0x10741a9423786b6 0x133c10d423b836a)) (q (w 0xe642b3421b87d2 0x9dc1288198847b 0x8fe22882168333 0x57c1c5805904b2) (w 0xdc402181990886 0x1dc01684cf013e 0xfa02cc277082a 0x8d200bc057002e))))) (q (q (q (q (w 0x10c26f8051004e 0x136c1e6402782c6 0xe940854051899a 0xa4137820d0946) (w 0x1240dd835b088a 0xa341218245002e 0x105421f8439093e 0x4fc0d3809f009e)) (q (w 0x50416b4017825a 0x9841d483b30217 0x784254801704f6 0x10e404f8051034e) (w 0x86c153809b087e 0x5e0fe81f10302 0x27c02081eb047d 0x117409a81fa8083))) (q (q (w 0x10541e6803f00c6 0x7e40fe8041013e 0x110c0f8821b0486 0x26c00b828f096a) (w 0xee40838370802f 0x11140f8821b082a 0x8e4049403f84ee 0x1142148217038a)) (q (w 0x15c029813f026a 0x1054016809f092e 0x7c410d801702c6 0x90c24f8443088a) (w 0x81404d803f051a 0xc172403f83e2 0xc4c133826307aa 0x914124838d06fa)))) (q (q (q (w 0xa3c299828702e2 0xe036809b096a 0x4c400182830405 0x10f401f82050136) (w 0x10e421f81f1002e 0x782001c09b00b2 0x27c02b813f0102 0xa7c1378243048a)) (q (w 0xb4001828b051a 0x10e410d803f040a 0x5c0b1809b03e2 0x5e137828a8007) (w 0xb617e851d062d 0xcaa01fc47f03bd 0x4740f084af0226 0x92c1044051835e))) (q (q (w 0x15e0de802880a7 0xa202cc18b0051 0x5b40144063832a 0x2060b7802880db) (w 0xa2049c1b90051 0x5e40cb40cb8196 0x34e0bc80d2823b 0xa2096c1c10051)) (q (w 0x12dc0144131826e 0x50628f8028826f 0xa20b6c4b10051 0x1034014401b8036) (w 0x23e047802882df 0xa2055c0ab0051 0x98c11e4029845a 0x5c619d82db0786)))))) (q (q (q (q (q (w 0x206040809300b1 0x3ea049c1ab0455 0x2d40da80f1022e 0x3f62a480fc81e3) (w 0xf120bcc5310719 0xbe42be415182a2 0x42c0ed418b84a2 0x45c05e81788217)) (q (w 0x108c0f0827104de 0x6c424d84af0136 0x9e400b41798676 0x10e421f8178832b) (w 0x24a0cbc3ff0876 0x48c085810f0252 0x22c10683b300fa 0x1f60ca8271010e))) (q (q (w 0xe340e4851d0851 0x13fc1478157043a 0xcec05e819500fa 0x26c21c8415087e) (w 0x65c1ff843b0282 0xeca03ec217044e 0x126c085827104de 0x85c113807d034e)) (q (w 0xffc04d8439087e 0x1a41f4407d8876 0x784026813f00aa 0x641e68029034e) (w 0x7a40f582250442 0xffc04d841500fa 0x1360cb81370876 0x1f61f480690875)))) (q (q (q (w 0x1361ff804d013e 0x27c020834f0799 0x84c13f807f00fa 0x65c1ff8137009a) (w 0xc1af825e809b 0x1f61ff843b03d6 0x153c177815f0029 0x114221824300aa)) (q (w 0x9dc1af849f051a 0xf34023800304be 0x1f420a8175013e 0x13422283ff0136) (w 0x9dc10340038876 0xffc26780158a9a 0x10ec00183e904a6 0xb406782c68007))) (q (q (w 0x4540ed402d85f2 0x147409582c6809b 0x1f6180850880ab 0x1522043c0e50881) (w 0x97c20281f1028a 0x14cc1bc848504ee 0x22e0e2840b0806 0x100c0d581090809)) (q (w 0x87c1428398819f 0x98406781db01f6 0xc0409282ff0116 0x102c20184850a12) (w 0xa045c33b038a 0x4cc0b78141094a 0x6ac0d9815b0a3a 0x39c11980cd034e))))) (q (q (q (q (w 0x102c20184850a12 0x71404584090676 0xe3413884048117 0xb6c2b3831f04c6) (w 0x10240478289080e 0x8cc17c82fd019a 0x100c04584850a12 0x22045c1c50816)) (q (w 0x147414b40cf8046 0xecc106810b0126 0xcec04e824f032a 0x32e06580028127) (w 0xf6a072c25102b1 0x1452084c28104fe 0x26c1f7410b85ba 0x274202411587c6))) (q (q (w 0x15c060409d8132 0x21c1ee40c186e2 0xfb402280290082 0x454060827f0502) (w 0xff404b806d013a 0x57c0934029826e 0x6c2354087897e 0x23c23082db0037)) (q (w 0x30623482f908c6 0xf22091c12d097d 0x13e417681d10336 0x874091846b0a12) (w 0x115c16c80c10162 0x11a40a7836f08ca 0x18c00180290136 0x5c424240b18262)))) (q (q (q (w 0x6c27d80a503a2 0xc54231808f08c2 0x11a40a780b10632 0x115c031800306de) (w 0xa404d813108ca 0x4f416f846a8037 0x20411b812d026a 0x122c05980d500b2)) (q (w 0x18c001806d0a16 0x4c404c8115083e 0x20600d80290136 0xd740a082a30031) (w 0x11ac09683690672 0x25c04081d3090a 0xee2040c0290136 0x9640df40a5820e))) (q (q (w 0xf7c03f8047042e 0x57c1c584cd0112 0x4dc1b880570086 0x6c0408277083e) (w 0x26c04b8099022a 0x29c003401b8052 0x9e428783768053 0x11e173852107a2)) (q (w 0x11c10e821f051d 0xbac04d80ef0ab2 0x46c14983c1077e 0xf3c1ec85410a6a) (w 0x1474251404787be 0x52c2148367092a 0x7bc19c82310432 0xbac02382a704ca))))))))) (q (q (q (q (q (q (q (w 0x441ef83c1077e 0xc07f8204808f 0x1a40f883e706ea 0x9741e3813b056e) (w 0x15e1ef8011015a 0xb040018583000d 0x11c1e7813b00ae 0x66c00b405787be)) (q (w 0x7840a983a3073a 0xbac04d80ef08f2 0x46c00883c1077e 0x11f42a082e10a6a) (w 0xf3c1ec80690526 0x15c1ec802907be 0xff41e783df008e 0x160407440178022))) (q (q (w 0x441ef80ad015e 0x97a014c01107fa 0xc1ba81f10756 0xa421a82c307fa) (w 0x7a412e83c70276 0x452008c0170022 0xb2418e4017813a 0x11e09780548053)) (q (w 0x7202ac33b0845 0x574001401d8526 0x1fe15f800280af 0xa040c2c10005) (w 0x554001408982c2 0xf601e8002813b 0xa01dc03b0005 0x384001406380c6)))) (q (q (q (w 0xe0718002814f 0x342056c0ed01d5 0x3b406940af81da 0x30607682c48163) (w 0xada068c0ed0239 0x3e423440d38006 0x8c03940e18176 0x32c0b6401f803e)) (q (w 0x32e0d6833e80e7 0x1f2071c03b0aa1 0x7c40c0407d8392 0x14e400440e98752) (w 0x67400d81de81d7 0x3be01a810c81db 0xf4042807b0021 0x2242bf80450076))) (q (q (w 0x4402280e28077 0x27c01ec041042e 0x2c006801080f7 0x18c098400b801e) (w 0x3e013825e801b 0x9e1b2849306d5 0x125c10b828106e1 0x21600582f305ea)) (q (w 0x85a071c00b0309 0x23414080830536 0x70c0e6804906e2 0x2c24b809f0376) (w 0x6fc14084668093 0x2c04f82570096 0x2b4015825e8097 0x6340c78277039a))))) (q (q (q (q (w 0x13da015c3330312 0x20e12d82ff03e6 0x236198849d0051 0x5d4044804b00f5) (w 0x7dc08c83ac80f7 0x2b614081b68113 0xdc2052c00b0149 0x2c04f827f001e)) (q (w 0x7cc0fa8210801f 0x2740dd811e81f3 0x2941b88281007a 0xf6005809f092e) (w 0x97a03dc49700f5 0x2c087409d82c6 0x3fe00581ba814b 0x242086c00b0395))) (q (q (w 0x2c0b940918016 0x2a600580a8821f 0xee208ac00b06e1 0x27404a400b8016) (w 0x27604280e2812b 0x35e06b804701e9 0x9e42a482470215 0x3c0af811481c7)) (q (w 0x1fc15a400f84fe 0x43a03fc2950006 0x53c076410b8006 0x71c256838c81db) (w 0x13e40ee82fd01da 0x3b6128833b0346 0x13f2012c0250409 0x9ec1b240e381c6)))) (q (q (q (w 0xec41b1410f85f6 0x94424f810104f6 0x5208ec09b0237 0xfdc072811f806a) (w 0x3962408175007a 0xc8408e845f02f2 0x87c10a411d86de 0xbe425a849f05a2)) (q (w 0x5e41b780e50136 0xf2072c3210986 0x39408e403d82ea 0x47601e83ee81cb) (w 0xbc1044123834a 0x48c033806506e6 0x95408e412388ae 0x452091c4690246))) (q (q (w 0x13e403f8277041e 0xfbc1888461013e 0x10cc07d84fb027e 0x48c23581b10976) (w 0x11a41b784650202 0x28c16f412381ca 0x11841be82ed00fe 0x1540d181c703a6)) (q (w 0xcec06680fb09f6 0xf423581b10936 0x118c1b78123002e 0x394234845708ca) (w 0xbe42bd811c80ff 0xb5413940a388d2 0x126c19d84fd0336 0xeec051846b0362)))))) (q (q (q (q (q (w 0x11a417c84650202 0x40601e846a8147 0x74c1de82ed04f9 0xfec27e84210336) (w 0xfbc05181010362 0x1fc17c857b06de 0x1fe072846908ca 0x1540d1810f098d)) (q (w 0xcec066827104de 0xf420881b10936 0x100c1b7811b002e 0x1fc202840b081e) (w 0x38c01e84108147 0xdbc1bc837d07c6 0xb416980c702a2 0x101412880a305f2))) (q (q (w 0x1fc201840f0816 0x8e0118088805b 0x138c26b8375045e 0xf6016809b0532) (w 0x1941ba81f50011 0xa6401884e309ae 0xf6016803d0136 0xdd426082290045)) (q (w 0xe414c84e300ea 0x104c04e84608047 0xe1c1f7814f06de 0x11a4016803908c6) (w 0xd6203fc03d08d6 0x2141b780d10056 0x11841c383ef054e 0x11a4235807f01c2)))) (q (q (q (w 0x122a03fc02d007a 0x3440a780cd0a0e 0x3ca042c4690532 0xde40bd8373004a) (w 0x9614c81ff06aa 0x2260a180d9082d 0x3e41cc81a10979 0x138c032802504c2)) (q (w 0xcec01c82990062 0x9404b8094804b 0xfec27e81c504ee 0x14c0448085054e) (w 0x119403f833b0346 0xb401c803d08d2 0xf8c1b7809c804b 0x101420782510a06))) (q (q (w 0x4e201ec02d004a 0x12cc0f882910416 0xf40608407098a 0x942028411081e) (w 0xf60128409005a 0x127c1db83af06c5 0x3b2029c2510186 0xa640d8849b050a)) (q (w 0x43c029833b021e 0x102c14c803d0676 0x94207802d080a 0x103c01684050316) (w 0xcc0504025804a 0x52016c077005e 0xd4027846b074e 0xfcc237811e802b))))) (q (q (q (q (w 0xd6231847700f6 0xf603a80cf0409 0xc08581c305e1 0x14e01a804f8102) (w 0x27c021803b047d 0x14c00a83f90216 0xd4040800301be 0x19401e4015804a)) (q (w 0xa6404d84e30062 0x118c00a80318072 0x3540f88500806b 0xba405980f306ea) (w 0x126424e40438072 0x104c06a80d103aa 0xc4011846109ca 0x5401c80250086))) (q (q (w 0x2b412f4023806a 0x54018c37503e2 0xd40108470806b 0x56011801508d6) (w 0x860da82e301f5 0x12e2011c1cf02f1 0xcbc00181650b02 0x8c0f281e708b6)) (q (w 0x10bc19340238676 0x42c19a805701a6 0x12bc0e282d90326 0x204001836d019a) (w 0x94011845708c6 0x8e00a833b0696 0xcec28e838101e9 0x87c0b2808c806b)))) (q (q (q (w 0x126c0e28043831a 0x3340e384af01a2 0xd414c833b0362 0x9418780150072) (w 0x7c10240158046 0xa40b48313017e 0x1540c1817f06fe 0x126c19d84af043e)) (q (w 0x934214401f8362 0x3140a9829309de 0xe5c1da83910746 0x724214402386fe) (w 0x1840114035808e 0xb400481a902d2 0x120c03881a5039e 0x26c03b8033005e))) (q (q (w 0xfba004c0c9006a 0x8e235802500f6 0x941878009034a 0x3bc01e4009802a) (w 0x26c03280670a1a 0xc4c14e402d806a 0xe14019c37f06e6 0x19c0e7802d0352)) (q (w 0xd82016c03500ca 0x37419282ad0402 0xbe01781190726 0xcb401780eb00e9) (w 0x134286811302fa 0x194033802d035e 0xb606480350136 0x3bc017c29d06e5))))))) (q (q (q (q (q (q (w 0x76c0f081c905ae 0x67c1348078806b 0xe5c0b3850f0686 0x7640a983a3071e) (w 0xb5c0ec8047009b 0xd404c806f005e 0xde201ac06500ce 0x11c14b40338066)) (q (w 0xf2c13e40478066 0xd04163853f01b6 0xc041b583670652 0x1bc0e8802f070a) (w 0x73c01a81a9008e 0xd6016806500ce 0xd40d782230045 0xc3c00a8009005a))) (q (q (w 0x240168457004a 0x2600a8025061e 0x78c002839507e9 0x60c00f837f0052) (w 0x3ec10f807d0196 0xca00fc1b10936 0xb5a011c07d017a 0x264037804d005e)) (q (w 0x19c0d8807d0046 0x422011c01f00ca 0x941f781150076 0x4440288177012e) (w 0x73c00481790046 0x8e012830f002a 0x1bc0b380510769 0x79c2b7856b055e)))) (q (q (q (w 0x7c01181e3000a 0xc3c0e7800900fa 0x142a002c015004a 0x9f2004c0b503ae) (w 0xaa401383670682 0x7440ea83bd0916 0x7d40f980b9070a 0xa640e7800909c6)) (q (w 0xdd423a803901ae 0xde2004c005002a 0x19c01c8299005e 0x123403c401f80ca) (w 0x67c17f826904fa 0x71c1a180c70952 0x8e0d481670a1e 0x7c05a81470a15))) (q (q (w 0xe406b81cf0046 0x1400a800900ca 0x260278024800b 0x22c0bf81650325) (w 0x2420840158362 0x142048003002a 0x9402784088013 0x17c0814015800a)) (q (w 0x5f417b816b09f2 0xa40c98165090e 0x71c10f81050006 0x12bc02a849b038a) (w 0x104419d81b1019a 0x102c201830f002a 0x2401284090102 0x2040854003800a))))) (q (q (q (q (w 0x102401280030222 0x3a412f4003800a 0xc1c13b827904f6 0x101403d83e3094e) (w 0x10442058403004a 0xa1405e4009800a 0x96c137839b071a 0x12bc10f84050676)) (q (w 0xcec0d880158936 0x102c201800900fa 0x522001c0050006 0x9403d83e3002e) (w 0x260028003035e 0x64c05380ad0121 0x101c0b281e1012e 0x8411d808b022e))) (q (q (w 0x24208833b01f6 0x140018111035e 0x4841a285648007 0x101a004c2e9029a) (w 0x9041ab8009084e 0x344012805d07c6 0x532004c0050006 0x153c0524017830e)) (q (w 0xd740228347010e 0x85c05882ef04b2 0xf8c1208041013e 0x5c20380bb006e) (w 0x9400481a7092e 0x10442028003000a 0x71c0214009800a 0x12bc24d8055038a)))) (q (q (q (w 0xc3c06881b101ce 0xc2058403004a 0x1420480090676 0x440e681908013) (w 0x5e0ba81ed0152 0xf8c16c804906b9 0x101c05d80370a7a 0xa9c012802b002e)) (q (w 0x34400280030012 0x5e00280030822 0x100c0d8807d0029 0x5c19d80090816) (w 0x22c0c94009800a 0xcc4078816501aa 0xc0028009002e 0x12c007814c8007))) (q (q (w 0xfe4002c003011e 0x32004c41100d2 0x94424f803f029e 0x104404d80090902) (w 0x1ca004c46b0006 0x42006c00300c6 0x2b412f82ab026e 0xc036810d03da)) (q (w 0x24001806d0156 0x24c00283e28013 0x10140c58083081e 0x73c20180090812) (w 0x16001808f001a 0x16c1c183890001 0x3dc05e807506fe 0x73c00d84e3059a)))))) (q (q (q (w 0x32000c0030072 0x162002c0050062 0xc03640098006 0x3e001812c801b) (w 0x1a008c0030261 0xc00d40078006 0xe0018062802b 0x5e06180fd06f1)) (q (w 0x3e002800f0031 0xf8a001c0030021 0x3e007809f08b2 0xcec18480bd002d) (w 0xc07b800f0822 0x1400a8403080e 0x3c0038002801f 0xfba003c005039e))) (q (q (w 0x2bc01b81070016 0x140d380090166 0x2423d80fe8017 0x3cc00e80b308c6) (w 0x16041bd80d500d6 0x3400581db05ae 0x1d402d80b7039e 0x118400a84e30072)) (q (w 0xf2002c005080a 0x16c22b80050026 0x54271803900ea 0x42354005880a) (w 0x1c2028003000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2617846 : (runProg 5 (evenMask 217) (s2617846,get4 s2617846 0) p2617846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h63 h64 h74 h78 h79 h91 h96 h100 h106 h107 h110 h122 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u107 (R u91 (R u79 Z557 79) 91) 107)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u108 := (R (R (R u106 (R (R Z2166 u74 74) u105 105) 106) u110 110) u122 122)
  have u98 := (R (R (R u106 (R (R Z2168 u74 74) u105 105) 106) u110 110) u122 122)
  have u112 := (R u108 (R u107 (R u106 Z2250 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2252 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2253 106) 107) 108)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s2617846 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u36 Z1825 36),(R Z3923 u76 76),(R u1 Z3 1)⟩,⟨(R u79 Z656 79),(R u107 (R u79 Z2426 79) 107),Z4163,(R u79 Z656 79)⟩,⟨(R u21 Z1044 21),(R u63 Z2824 63),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3412,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 (R u98 Z1932 98) 101),Z4001,(R u1 Z102 1)⟩,⟨Z830,(R (R (R (R Z2567 u34 34) u52 52) u58 58) u178 178),Z830,Z830⟩,⟨(R u85 Z1107 85),Z2908,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u85 Z1490 85),Z3525,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u78 Z284 78),Z2009,Z4029,(R u78 Z284 78)⟩,⟨Z903,Z2680,Z903,Z903⟩,⟨(R u32 Z1187 32),(R u63 (R u57 Z3117 57) 63),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u78 Z1545 78),Z3703,(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨(R u1 Z421 1),(R u37 Z2278 37),(R Z4133 u112 112),(R u1 Z421 1)⟩,⟨(R u91 Z967 91),Z2770,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1227,(R u63 Z3226 63),Z1227,Z1227⟩,⟨(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z3868,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52) u164 164),(R Z3933 u76 76),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R u78 Z721 78) u110 110),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨(R u85 Z1064 85),Z2842,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R (R Z1338 u74 74) u122 122),Z3425,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 Z1959 37),Z4006,(R u65 Z127 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2613,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1129,(R u57 Z2923 57),Z1129,Z1129⟩,⟨(R u32 Z1501 32),Z3602,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z2022 36),(R Z4041 u112 112),(R u79 Z334 79)⟩,⟨Z922,(R u37 (R u21 Z2710 21) 37),Z922,Z922⟩,⟨(R u32 Z1196 32),(R u121 Z3150 121),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z3752,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R u37 Z2291 37),(R Z4137 u112 112),(R (R Z484 u14 14) u42 42)⟩,⟨(R u91 Z982 91),Z2790,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u57 Z1245 57),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z3900,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u101 Z1892 101),(R Z3938 u76 76),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u79 (R Z773 u75 75) 79),Z2488,(R u79 (R Z773 u75 75) 79),(R u79 (R Z773 u75 75) 79)⟩,⟨Z1076,Z2863,Z1076,Z1076⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),Z3491,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩⟩,⟨⟨Z155,(R u37 Z1970 37),Z4010,Z155⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z2619 u52 52) u59 59) u179 179),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1140 21),(R u121 Z2939 121),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u32 Z1513 32),Z3649,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z400,(R u36 Z2028 36),Z4045,Z400⟩,⟨Z932,(R u101 (R u85 Z2736 85) 101),Z932,Z932⟩,⟨(R u32 Z1202 32),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u32 Z1609 32),Z3810,(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2343,Z4146,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2794,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1271 121),Z3319,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1765,Z3910,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z1905,Z3984,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u32 Z794 32),(R (R (R (R Z2562 u34 34) u52 52) u58 58) u178 178),(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u21 Z1081 21),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u21 Z1449 21),Z3519,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u36 Z161 36),(R u101 Z1995 101),Z4020,(R u36 Z161 36)⟩,⟨Z897,(R Z2645 u123 123),Z897,Z897⟩,⟨(R u85 Z1168 85),Z3105,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u78 Z1532 78),Z3666,(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩,⟨⟨Z405,Z2053,Z4087,Z405⟩,⟨Z946,Z2753,Z946,Z946⟩,⟨Z1218,(R (R Z3205 u110 110) u122 122),Z1218,Z1218⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3823,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u63 Z2385 63),Z4154,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z1016,(R u63 Z2811 63),Z1016,Z1016⟩,⟨Z1288,Z3325,Z1288,Z1288⟩,⟨(R u107 Z1808 107),Z3916,(R u107 Z1808 107),(R u107 Z1808 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52) u164 164),(R Z3926 u76 76),(R u1 Z5 1)⟩,⟨(R u78 Z705 78),Z2437,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u21 Z1057 21),Z2829,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3415,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z103 1),(R u101 (R u98 Z1937 98) 101),Z4002,(R u1 Z103 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u98 Z2586 98),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1108 85),Z2909,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u85 Z1493 85),Z3546,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u78 Z287 78),Z2011,Z4030,(R u78 Z287 78)⟩,⟨Z904,Z2686,Z904,Z904⟩,⟨Z1189,(R u63 (R u57 Z3118 57) 63),Z1189,Z1189⟩,⟨(R u78 Z1546 78),Z3742,(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u105 105),(R u37 Z2281 37),(R Z4134 u112 112),(R (R (R Z455 u74 74) u75 75) u105 105)⟩,⟨(R u91 Z971 91),Z2771,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1230 u96 96),(R u63 Z3231 63),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z3895 u76 76),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u37 Z1874 37),(R Z3934 u76 76),(R u65 Z22 65)⟩,⟨(R (R u78 (R Z723 u74 74) 78) u110 110),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R u78 (R Z723 u74 74) 78) u110 110),(R (R u78 (R Z723 u74 74) 78) u110 110)⟩,⟨(R u85 Z1068 85),Z2851,(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨(R (R Z1339 u74 74) u122 122),Z3427,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1960 37),Z4007,(R u65 Z130 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1130 21),(R u57 Z2925 57),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u32 Z1504 32),Z3613,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z2023 36),Z4042,(R u79 Z335 79)⟩,⟨Z924,(R u37 (R u21 Z2716 21) 37),Z924,Z924⟩,⟨(R u32 Z1197 32),Z3158,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z3753,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩⟩,⟨⟨(R (R (R Z538 u15 15) u27 27) u43 43),(R u101 Z2322 101),(R Z4139 u112 112),(R (R (R Z538 u15 15) u27 27) u43 43)⟩,⟨Z985,Z2791,Z985,Z985⟩,⟨(R Z1256 u27 27),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z3901,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1895 101),Z3981,Z35⟩,⟨(R u79 Z774 79),(R u57 Z2490 57),(R u79 Z774 79),(R u79 Z774 79)⟩,⟨(R u21 Z1077 21),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z3500,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩⟩,⟨⟨(R u36 Z156 36),(R u37 Z1972 37),Z4013,(R u36 Z156 36)⟩,⟨Z883,(R Z2641 u123 123),Z883,Z883⟩,⟨(R u21 Z1142 21),(R u121 Z2941 121),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u32 Z1515 32),Z3661,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨Z401,(R u36 Z2029 36),Z4046,Z401⟩,⟨Z933,(R u101 (R u85 Z2742 85) 101),Z933,Z933⟩,⟨Z1205,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1205,Z1205⟩,⟨(R u32 Z1614 32),Z3811,(R u32 Z1614 32),(R u32 Z1614 32)⟩⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z2351 u14 14) u42 42),Z4148,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2796,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z3321,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u36 Z1771 36),Z3911,(R u36 Z1771 36),(R u36 Z1771 36)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u37 Z1907 37),Z3991,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u32 Z796 32),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u21 Z1083 21),Z2889,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u21 Z1456 21),Z3521,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨Z173,(R u101 Z1997 101),(R Z4025 u112 112),Z173⟩,⟨Z898,(R Z2646 u123 123),Z898,Z898⟩,⟨(R u85 Z1170 85),(R u63 (R u57 Z3106 57) 63),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u78 Z1536 78),Z3668,(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z2059 u100 100) u112 112),Z4089,(R u1 Z408 1)⟩,⟨Z955,Z2764,Z955,Z955⟩,⟨Z1220,(R (R Z3207 u110 110) u122 122),Z1220,Z1220⟩,⟨(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z3825,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R u63 Z2390 63),Z4155,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1022,(R u63 Z2814 63),Z1022,Z1022⟩,⟨Z1305,Z3326,Z1305,Z1305⟩,⟨(R u107 Z1809 107),(R Z3920 u76 76),(R u107 Z1809 107),(R u107 Z1809 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52) u164 164),(R (R Z3931 u76 76) u112 112),(R u1 Z11 1)⟩,⟨(R (R u78 (R Z719 u74 74) 78) u110 110),Z2439,(R (R u78 (R Z719 u74 74) 78) u110 110),(R (R u78 (R Z719 u74 74) 78) u110 110)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2838,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1336 u122 122),Z3417,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u1 Z104 1),(R u101 (R u98 Z1938 98) 101),Z4003,(R u1 Z104 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2589 u122 122),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1111 85),Z2910,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1496,Z3551,Z1496,Z1496⟩⟩,⟨⟨(R u78 Z288 78),(R u36 Z2016 36),Z4032,(R u78 Z288 78)⟩,⟨Z906,(R (R Z2699 u100 100) u124 124),Z906,Z906⟩,⟨(R u32 Z1191 32),(R u121 Z3137 121),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1553,Z3746,Z1553,Z1553⟩⟩,⟨⟨Z462,(R u37 Z2284 37),(R Z4135 u112 112),Z462⟩,⟨(R u91 Z979 91),Z2776,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1235,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z1235,Z1235⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3898,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 (R Z1888 u5 5) 37),(R Z3935 u76 76),(R u65 Z26 65)⟩,⟨(R u79 (R Z771 u75 75) 79),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u79 (R Z771 u75 75) 79),(R u79 (R Z771 u75 75) 79)⟩,⟨(R u85 Z1073 85),(R Z2856 u127 127),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),Z3428,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩⟩,⟨⟨Z141,(R u37 Z1961 37),Z4008,Z141⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1131 21),(R u57 Z2927 57),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1507,Z3644,Z1507,Z1507⟩⟩,⟨⟨(R u79 Z343 79),Z2025,Z4043,(R u79 Z343 79)⟩,⟨Z927,(R u37 (R u21 Z2719 21) 37),Z927,Z927⟩,⟨(R u32 Z1199 32),Z3166,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z3755,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩⟩,⟨⟨Z567,(R (R Z2325 u105 105) u110 110),Z4142,Z567⟩,⟨Z989,Z2792,Z989,Z989⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z3904,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1896 101),Z3982,(R u1 Z43 1)⟩,⟨(R u79 (R Z775 u75 75) 79),(R u121 Z2516 121),(R u79 (R Z775 u75 75) 79),(R u79 (R Z775 u75 75) 79)⟩,⟨(R u21 Z1078 21),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u91 Z1422 91),Z3501,(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨(R u36 Z159 36),(R u101 Z1985 101),Z4014,(R u36 Z159 36)⟩,⟨Z894,(R Z2642 u123 123),Z894,Z894⟩,⟨(R u21 Z1144 21),(R u121 Z2943 121),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1518,Z3663,Z1518,Z1518⟩⟩,⟨⟨Z403,(R u36 Z2030 36),Z4048,Z403⟩,⟨Z936,(R u101 (R u85 Z2745 85) 101),Z936,Z936⟩,⟨Z1214,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1214,Z1214⟩,⟨(R u32 Z1620 32),Z3817,(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z2354 u14 14) u42 42),Z4149,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2797,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3322,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u36 Z1775 36),Z3913,(R u36 Z1775 36),(R u36 Z1775 36)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u37 Z1908 37),(R Z3999 u112 112),(R u1 Z91 1)⟩,⟨(R u32 Z797 32),(R (R (R (R Z2565 u34 34) u52 52) u58 58) u178 178),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u21 Z1085 21),Z2906,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u21 Z1462 21),Z3522,(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩,⟨⟨Z179,(R u101 Z1998 101),Z4027,Z179⟩,⟨Z899,Z2674,Z899,Z899⟩,⟨Z1180,(R u57 Z3111 57),Z1180,Z1180⟩,⟨(R u78 Z1543 78),Z3670,(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z2086 u42 42) u43 43),Z4092,(R u1 Z414 1)⟩,⟨(R Z957 u27 27),Z2767,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1221,(R (R Z3209 u110 110) u122 122),Z1221,Z1221⟩,⟨(R (R (R u32 Z1630 32) u64 64) u160 160),Z3854,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R u32 Z1630 32) u64 64) u160 160)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R (R Z2404 u15 15) u43 43),Z4158,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1037,(R u63 Z2815 63),Z1037,Z1037⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z3327,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z1811 107),(R Z3921 u76 76),(R u107 Z1811 107),(R u107 Z1811 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z3932 u76 76),(R u1 Z16 1)⟩,⟨(R (R u78 (R Z720 u74 74) 78) u110 110),Z2450,(R (R u78 (R Z720 u74 74) 78) u110 110),(R (R u78 (R Z720 u74 74) 78) u110 110)⟩,⟨(R u85 Z1060 85),Z2839,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1337 u74 74) u122 122),Z3422,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩⟩,⟨⟨(R u65 Z118 65),Z1958,Z4004,(R u65 Z118 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2594,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1128,Z2911,Z1128,Z1128⟩,⟨Z1500,Z3553,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z331 79),Z2019,Z4036,(R u79 Z331 79)⟩,⟨Z920,Z2700,Z920,Z920⟩,⟨(R u32 Z1193 32),(R u121 Z3138 121),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z3747,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨Z473,(R u37 Z2287 37),(R Z4136 u112 112),Z473⟩,⟨(R u91 Z980 91),Z2777,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u57 Z1242 57),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3899,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1889 101),(R Z3936 u76 76),(R u65 Z31 65)⟩,⟨(R u79 (R Z772 u75 75) 79),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u79 (R Z772 u75 75) 79),(R u79 (R Z772 u75 75) 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2859,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),Z3443,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩⟩,⟨⟨(R u36 Z150 36),(R u37 Z1969 37),Z4009,(R u36 Z150 36)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1133 21),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u32 Z1511 32),Z3645,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z353,Z2026,Z4044,Z353⟩,⟨Z930,(R u37 (R u21 Z2720 21) 37),Z930,Z930⟩,⟨(R u32 Z1200 32),Z3178,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u32 Z1608 32),Z3756,(R u32 Z1608 32),(R u32 Z1608 32)⟩⟩,⟨⟨Z576,Z2332,Z4143,Z576⟩,⟨Z1001,Z2793,Z1001,Z1001⟩,⟨(R u121 Z1268 121),(R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R Z3909 u112 112),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3983,(R u65 Z62 65)⟩,⟨Z777,Z2548,Z777,Z777⟩,⟨(R u21 Z1080 21),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z3517,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩⟩,⟨⟨(R u36 Z160 36),(R u101 Z1987 101),Z4017,(R u36 Z160 36)⟩,⟨Z896,(R Z2644 u123 123),Z896,Z896⟩,⟨(R u85 Z1166 85),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R Z1525 u14 14),Z3665,(R Z1525 u14 14),(R Z1525 u14 14)⟩⟩,⟨⟨Z404,Z2047,(R Z4085 u112 112),Z404⟩,⟨Z943,(R u101 (R u85 Z2746 85) 101),Z943,Z943⟩,⟨Z1215,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1215,Z1215⟩,⟨(R (R u32 (R Z1627 u28 28) 32) u160 160),Z3820,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R u32 (R Z1627 u28 28) 32) u160 160)⟩⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2382,Z4152,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2806,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1280 121),Z3323,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1791 u43 43),Z3914,(R Z1791 u43 43),(R Z1791 u43 43)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u37 Z1913 37),(R Z4000 u112 112),(R u1 Z92 1)⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R Z2566 u34 34) u58 58) u178 178),(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1106 85),Z2907,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R Z1470 u157 157),Z3524,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u101 Z2000 101),Z4028,(R (R Z191 u76 76) u100 100)⟩,⟨Z901,Z2677,Z901,Z901⟩,⟨Z1182,(R u57 Z3112 57),Z1182,Z1182⟩,⟨Z1544,Z3697,Z1544,Z1544⟩⟩,⟨⟨(R u1 Z415 1),(R (R u107 (R (R Z2222 u75 75) u105 105) 107) u123 123),Z4095,(R u1 Z415 1)⟩,⟨(R Z962 u27 27),Z2768,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1224,(R (R Z3210 u110 110) u122 122),Z1224,Z1224⟩,⟨(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z3866,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R u107 (R u79 Z2421 79) 107),Z4159,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1038,(R u63 Z2823 63),Z1038,Z1038⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z3328,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z3922 u76 76),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2617846 ok2617846)
