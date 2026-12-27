import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2738947 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449600047) (lf 51682885648406) (lf 3326271)) (node (lf 11745239183) (lf 34088551759894) (lf 1827031) (lf 16912449571)) (node (lf 14765490316) (lf 4161142816) (lf 893035) (lf 136354743648356)) (node (lf 127005875314855) (lf 14027432077) (lf 2072827) (lf 127005875314855))) (node (node (lf 4630585349) (lf 3288719377) (lf 1843417) (lf 3318163)) (node (lf 1204243) (lf 1116994424628740264) (lf 1153045214564942040) (lf 13087703092)) (node (lf 158336117121040) (lf 13758931077) (lf 110016824868412175078228012) (lf 158336117121040)) (node (lf 97318121824421) (lf 14966989007) (lf 1153060609606779068) (lf 97318121824421))) (node (node (lf 10134560903) (lf 1466419) (lf 1567305453124927564) (lf 10939924496)) (node (lf 12282159239) (lf 4094124085) (lf 130307766132933) (lf 136351656640566)) (node (lf 55528894341157) (lf 1035945575395639430) (lf 7449976881) (lf 55528894341157)) (node (lf 483373) (lf 6510223437) (lf 3195139) (lf 483373))) (node (node (lf 92918464454791) (lf 29140413874196) (lf 16980353229) (lf 12214255651)) (node (lf 14497022102) (lf 4228341815) (lf 127008828350631) (lf 123159664394326)) (node (lf 8412490009117514285188) (lf 1925325) (lf 2056371) (lf 8412490009117514285188)) (node (lf 7315234853) (lf 1794259) (lf 3244321) (lf 7315234853)))) (node (node (node (lf 1204357) (lf 16040468655) (lf 122609976533143) (lf 3293509)) (node (lf 13892968591) (lf 855785096552530070) (lf 53332690051105) (lf 11274838056)) (node (lf 12819062927) (lf 581699) (lf 1941739) (lf 136354877866086)) (node (lf 127005338427527) (lf 15906611405) (lf 2072701) (lf 127005338427527))) (node (node (lf 11074084997) (lf 401453) (lf 6376104027) (lf 3342701)) (node (lf 945853788618670227) (lf 4228341811) (lf 1859683) (lf 126455917625396)) (node (lf 417827) (lf 5839118407) (lf 1067481769849749676) (lf 417827)) (node (lf 97318121808009) (lf 16040714439) (lf 140754267521246) (lf 97318121808009))) (node (node (lf 13355835527) (lf 3959873587) (lf 16980353243) (lf 13087408144)) (node (lf 14429642899) (lf 8389107765) (lf 1062977070778040484) (lf 15033172035)) (node (lf 99517413531813) (lf 5436383241) (lf 7382859824) (lf 99517413531813)) (node (lf 1532077) (lf 663569) (lf 3326211) (lf 1532077))) (node (node (lf 11342520453) (lf 103916265447589) (lf 1576312652513886286) (lf 1597603)) (node (lf 1269907) (lf 12819325111) (lf 1044962122311188646) (lf 15772336214)) (node (lf 30239321546759) (lf 1794243) (lf 137454121795762) (lf 30239321546759)) (node (lf 11879686285) (lf 14698569875) (lf 3309861) (lf 11879686285)))) (node (node (node (lf 1335431) (lf 12819226767) (lf 999917878962077846) (lf 3244363)) (node (lf 114908697059465) (lf 101717107974313) (lf 53332622934048) (lf 125355600674856)) (node (lf 14966513807) (lf 1630403) (lf 1941613) (lf 16912449643)) (node (lf 8486322024707295297670) (lf 1695823) (lf 68727664902204) (lf 8486322024707295297670))) (node (node (lf 13221798021) (lf 3288670225) (lf 14967087323) (lf 3309935)) (node (lf 47832446984199) (lf 12685107355) (lf 8634112179769926238370) (lf 138550545711156)) (node (lf 1466531) (lf 56630687948871) (lf 7449927727) (lf 1466531)) (node (lf 128105521225897) (lf 16040714383) (lf 137454927200446) (lf 128105521225897))) (node (node (lf 7305658333200028598407) (lf 12148170899) (lf 16980386013) (lf 126453501706256)) (node (lf 14429905047) (lf 139100906021045) (lf 1892455) (lf 15436636262)) (node (lf 125906229469349) (lf 5369266184) (lf 1007699) (lf 125906229469349)) (node (lf 1925295) (lf 123159329751244) (lf 3227913) (lf 1925295))) (node (node (lf 95117487743109) (lf 103366241173668) (lf 15101321431) (lf 15033720928)) (node (lf 14698111123) (lf 1564855) (lf 128108608659625) (lf 126458870415456)) (node (lf 56628540137479) (lf 6241787981) (lf 140754200363224) (lf 56628540137479)) (node (lf 12684992653) (lf 14765719762) (lf 3326247) (lf 12684992653)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 1777879) (lf 3342685)) (node (lf 936828446616682632) (lf 16711622839) (lf 141302345490653) (lf 136350717116456)) (node (lf 122058542629014) (lf 6778626117) (lf 8389501005) (lf 122058542629014)) (node (lf 26391030841380) (lf 6375989319) (lf 141304224522429) (lf 26391030841380))) (node (node (lf 4764803079) (lf 97318457409704) (lf 9224371956933029675162) (lf 3219847)) (node (lf 14429642899) (lf 12550824091) (lf 59380406698052) (lf 125356540198966)) (node (lf 55528357437477) (lf 127008023044231) (lf 131407143362735) (lf 55528357437477)) (node (lf 8560118009301034123428) (lf 663631) (lf 141304224751841) (lf 8560118009301034123428))) (node (node (lf 2751537157) (lf 6863008549520194945170) (lf 16980386013) (lf 11274616867)) (node (lf 14564139159) (lf 16980091061) (lf 60480052314150) (lf 16643981379)) (node (lf 125905692565637) (lf 12175328519692063703106) (lf 679987) (lf 125905692565637)) (node (lf 3288703013) (lf 1728595) (lf 3293461) (lf 3288703013))) (node (node (lf 11610988677) (lf 34638307581975) (lf 1843423) (lf 1925155)) (node (lf 14832607373) (lf 4228259873) (lf 128108541542568) (lf 138553498501216)) (node (lf 100617059377319) (lf 7315628109) (lf 2056315) (lf 100617059377319)) (node (lf 3288719399) (lf 1761367) (lf 3260715) (lf 3288719399))))) (node (node (node (node (lf 155655) (lf 11879702695) (lf 47834259308566) (lf 3350935)) (node (lf 13892722831) (lf 101717107859607) (lf 1827023) (lf 16912769148)) (node (lf 10403111055) (lf 4026925088) (lf 909419) (lf 138553766936676)) (node (lf 127004935774343) (lf 14832738501) (lf 16980599003) (lf 127004935774343))) (node (node (lf 2483200005) (lf 3288703017) (lf 2040025) (lf 3309923)) (node (lf 1543675923) (lf 1531963) (lf 1153045214564942032) (lf 117659824472116)) (node (lf 1335331) (lf 15369543813) (lf 139104127590605) (lf 1335331)) (node (lf 101716705222823) (lf 16040730831) (lf 1139548160517701820) (lf 101716705222823))) (node (node (lf 11208302727) (lf 3691421747) (lf 1567320846287716428) (lf 92368640737296)) (node (lf 14429642887) (lf 8389107771) (lf 128108474179749) (lf 138550679928886)) (node (lf 55528894275589) (lf 5436399685) (lf 7449747505) (lf 55528894275589)) (node (lf 10994736881380318609442) (lf 53331750395921) (lf 3227907) (lf 10994736881380318609442))) (node (node (lf 11342520455) (lf 32988905898004) (lf 1826911) (lf 12215148598)) (node (lf 118759605059720) (lf 4228309039) (lf 131407143297191) (lf 125358687682646)) (node (lf 1368103) (lf 1695939) (lf 1859795) (lf 1368103)) (node (lf 7315365933) (lf 1728659) (lf 3178789) (lf 7315365933)))) (node (node (node (lf 1335429) (lf 12819226791) (lf 999917878962176198) (lf 3342661)) (node (lf 927837190414786694) (lf 828762948696850582) (lf 53332689952801) (lf 13087604776)) (node (lf 14966546575) (lf 680003) (lf 1958123) (lf 138553901154406)) (node (lf 127005875298439) (lf 14832738445) (lf 68727732019261) (lf 127005875298439))) (node (node (lf 13221568645) (lf 3288702993) (lf 6241869907) (lf 3211631)) (node (lf 151734014066692) (lf 8254906427) (lf 6913040483) (lf 12080472116)) (node (lf 811043) (lf 6912860231) (lf 1135037413930401964) (lf 811043)) (node (lf 128104984289445) (lf 13893165199) (lf 140754267521214) (lf 128104984289445))) (node (node (lf 11208417415) (lf 3691405331) (lf 1810651) (lf 117657408552976)) (node (lf 118209782145171) (lf 8389107757) (lf 1044961022799544484) (lf 15033983072)) (node (lf 95119098552453) (lf 5369282628) (lf 7382630448) (lf 95119098552453)) (node (lf 1925293) (lf 6510223377) (lf 3350935) (lf 1925293))) (node (node (lf 11342585993) (lf 846777897163571364) (lf 1576312102422495310) (lf 14362001443)) (node (lf 1532059) (lf 1564859) (lf 1071984270166769830) (lf 136353804124246)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 2039929) (lf 56628540153895)) (node (lf 12684992677) (lf 14832787653) (lf 3211559) (lf 12684992677)))) (node (node (node (lf 1597575) (lf 16040583343) (lf 999917328870719638) (lf 3293515)) (node (lf 114908697043081) (lf 12416639157) (lf 53332622835744) (lf 126455112319016)) (node (lf 14966841487) (lf 1728707) (lf 8389501029) (lf 16913358972)) (node (lf 1384489) (lf 5436465223) (lf 68727664771132) (lf 1384489))) (node (node (lf 882795696314450053) (lf 401425) (lf 16846135515) (lf 3342703)) (node (lf 1252030384766599174) (lf 16845873339) (lf 1876069) (lf 13087719478)) (node (lf 1859747) (lf 56630687883271) (lf 13503516619794991923246) (lf 1859747)) (node (lf 128104984289417) (lf 8781650092566125265038) (lf 17249050873) (lf 128104984289417))) (node (node (lf 1122313) (lf 12550856883) (lf 1843421) (lf 15771762704)) (node (lf 118209782145159) (lf 16980091067) (lf 60480052543558) (lf 1925187)) (node (lf 125905424130181) (lf 647245) (lf 1007667) (lf 125905424130181)) (node (lf 1925307) (lf 114912791199888) (lf 3293449) (lf 1925307))) (node (node (lf 112709673787525) (lf 103366442524836) (lf 15101321431) (lf 15302156388)) (node (lf 12684845197) (lf 1564847) (lf 136904835915945) (lf 15033262176)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 140754200363192) (lf 88858040197222780681601030)) (node (lf 15906349229) (lf 14497235140) (lf 3162411) (lf 15906349229)))) (node (node (node (lf 1089541) (lf 3288719401) (lf 15101272279) (lf 3211615)) (node (lf 936845489248256140) (lf 12416622761) (lf 141302345490641) (lf 138549740404776)) (node (lf 122058542629006) (lf 6778560517) (lf 8389500973) (lf 122058542629006)) (node (lf 22542538801160) (lf 7449731143) (lf 139104127525053) (lf 22542538801160))) (node (node (lf 2617434119) (lf 97318457409680) (lf 1810525) (lf 3277179)) (node (lf 1237127) (lf 16845856923) (lf 59380406698020) (lf 126456051843126)) (node (lf 29139809902597) (lf 1035945575865442498) (lf 16040714415) (lf 29139809902597)) (node (lf 8560118005452542083208) (lf 6510223439) (lf 141304157634784) (lf 8560118005452542083208))) (node (node (lf 2751602697) (lf 1482805) (lf 16980353229) (lf 11275624488)) (node (lf 14564139145) (lf 16980091053) (lf 131407277777095) (lf 16644595832)) (node (lf 125906229436549) (lf 1695949) (lf 67076786634802) (lf 125906229436549)) (node (lf 4094042157) (lf 6107619411) (lf 3326229) (lf 4094042157))) (node (node (lf 13758472325) (lf 34088551858214) (lf 14967070935) (lf 1335403)) (node (lf 12617728140) (lf 4094042145) (lf 136355080093864) (lf 126459138850916)) (node (lf 96218610196615) (lf 14027432133) (lf 8389615707) (lf 96218610196615)) (node (lf 7449485359) (lf 52232641470535) (lf 3309867) (lf 7449485359))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 51682885550102) (lf 3178821)) (node (lf 11745222791) (lf 105015642742935) (lf 1843297) (lf 98967321215016)) (node (lf 12819062935) (lf 1597507) (lf 876643) (lf 15435915366)) (node (lf 100617059360903) (lf 15906480325) (lf 2056411) (lf 100617059360903))) (node (node (lf 4630683653) (lf 3288703017) (lf 16711950553) (lf 3195245)) (node (lf 5570207763) (lf 4228358203) (lf 1153045214564909264) (lf 123157382692916)) (node (lf 303139) (lf 1026932878448541828) (lf 139104127590573) (lf 303139)) (node (lf 128104984289447) (lf 14027448463) (lf 17248936159) (lf 128104984289447))) (node (node (lf 13355786375) (lf 3959857203) (lf 15101305051) (lf 98965710602256)) (node (lf 14429905047) (lf 68723570860085) (lf 130307497435301) (lf 14362001475)) (node (lf 88255274378863047984037892) (lf 4765294601) (lf 7315529777) (lf 88255274378863047984037892)) (node (lf 1433773) (lf 794705) (lf 3252619) (lf 1433773))) (node (node (lf 9731907717) (lf 101716973740197) (lf 53332690034775) (lf 1597475)) (node (lf 118759605059720) (lf 1432179320012849198) (lf 1071984270166999238) (lf 126458199326806)) (node (lf 30239724216359) (lf 1794255) (lf 1859763) (lf 30239724216359)) (node (lf 11879686309) (lf 14698602707) (lf 3195173) (lf 11879686309)))) (node (node (node (lf 1597573) (lf 11745419407) (lf 999917878962176150) (lf 3162443)) (node (lf 1187857) (lf 855785096552431766) (lf 53332555735073) (lf 117659019165736)) (node (lf 14966841499) (lf 811075) (lf 1925347) (lf 16643981419)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 68726792364093) (lf 6715398561535624495238))) (node (node (lf 11074117765) (lf 3288670225) (lf 8255152219) (lf 3244399)) (node (lf 1237015) (lf 12819341499) (lf 106993846205060452603936802) (lf 15772057652)) (node (lf 1351843) (lf 6912925767) (lf 1957999) (lf 1351843)) (node (lf 128104447385737) (lf 16040845519) (lf 140754267390142) (lf 128104447385737))) (node (node (lf 13355901063) (lf 12282405043) (lf 16980353243) (lf 123154966773776)) (node (lf 12282159239) (lf 68723570810925) (lf 1062975421309026468) (lf 15301640259)) (node (lf 125905692598437) (lf 4698177544) (lf 7248412720) (lf 125905692598437)) (node (lf 1433763) (lf 123709085573265) (lf 3178761) (lf 1433763))) (node (node (lf 756683911430455428) (lf 103366442524850) (lf 15101321435) (lf 14362632278)) (node (lf 1794203) (lf 12819292335) (lf 1071983720075411622) (lf 138552827412566)) (node (lf 56627600613383) (lf 1679437) (lf 141303956185305) (lf 56627600613383)) (node (lf 11611185293) (lf 14832836805) (lf 3227943) (lf 11611185293)))) (node (node (node (lf 1335443) (lf 16040452239) (lf 15101272279) (lf 3342667)) (node (lf 114910844559501) (lf 136901614297269) (lf 53332488618016) (lf 11275165736)) (node (lf 104463940632718) (lf 1859779) (lf 7315693645) (lf 138555109113976)) (node (lf 26940786663461) (lf 6376005711) (lf 68726725247036) (lf 26940786663461))) (node (node (lf 1543577607) (lf 97318524493969) (lf 14967070875) (lf 3252619)) (node (lf 1237139) (lf 12819325083) (lf 59930162520101) (lf 117659958689846)) (node (lf 1351717) (lf 127008023109831) (lf 16040911055) (lf 1351717)) (node (lf 128105521160329) (lf 1712209) (lf 17249050849) (lf 128105521160329))) (node (node (lf 1140924423) (lf 12282388627) (lf 139103322218701) (lf 136349106503696)) (node (lf 12416376969) (lf 12685058221) (lf 60480052543526) (lf 1597547)) (node (lf 99517413499013) (lf 745549) (lf 811091) (lf 99517413499013)) (node (lf 1053944579064430754) (lf 123159329751184) (lf 3178773) (lf 1053944579064430754))) (node (node (lf 11611021453) (lf 1499191) (lf 15101321423) (lf 15435874339)) (node (lf 14832328845) (lf 4228358193) (lf 136904835899561) (lf 15772418144)) (node (lf 88859811084653856798556166) (lf 6241755205) (lf 140754200232120) (lf 88859811084653856798556166)) (node (lf 15906218125) (lf 14765670596) (lf 3195179) (lf 15906218125)))) (node (node (node (lf 1409359877) (lf 3288719401) (lf 16711885015) (lf 3244383)) (node (lf 936845489248256136) (lf 16711622837) (lf 141302345474257) (lf 100067638165556)) (node (lf 122058542596238) (lf 11953940561512599404548) (lf 68726792429645) (lf 122058542596238)) (node (lf 26391030841352) (lf 7449862223) (lf 1153060609606910172) (lf 26391030841352))) (node (node (lf 4764917767) (lf 97318457376912) (lf 68725987057755) (lf 3342715)) (node (lf 1499287) (lf 9224227824150620029082) (lf 55531914428452) (lf 12214689846)) (node (lf 55528894308389) (lf 963883583311200390) (lf 1076488969238724782) (lf 55528894308389)) (node (lf 8560118009301034123400) (lf 6510223437) (lf 3162371) (lf 8560118009301034123400))) (node (node (lf 9740061023700435124228) (lf 32988906012708) (lf 1810637) (lf 12080021539)) (node (lf 12349259912) (lf 1135011022429913260) (lf 131407277777063) (lf 16912449603)) (node (lf 6641602578041397330052) (lf 1679555) (lf 2056419) (lf 6641602578041397330052)) (node (lf 7315267629) (lf 5839151123) (lf 3211543) (lf 7315267629))) (node (node (lf 918828891648401540) (lf 34088551858198) (lf 1827035) (lf 1925283)) (node (lf 14765211788) (lf 4161241136) (lf 136355080077480) (lf 15301697636)) (node (lf 127005338443943) (lf 14832771277) (lf 8389615675) (lf 127005338443943)) (node (lf 4228243495) (lf 52232641372183) (lf 3326251) (lf 4228243495))))) (node (node (node (node (lf 1106053) (lf 11879702671) (lf 122610110881991) (lf 3227973)) (node (lf 13892706439) (lf 855785096552530086) (lf 53332690051153) (lf 100066832859176)) (node (lf 14966546583) (lf 565315) (lf 1007723) (lf 15772467302)) (node (lf 127005875364007) (lf 13758931085) (lf 2056379) (lf 127005875364007))) (node (node (lf 4630814725) (lf 3288702993) (lf 1794139) (lf 3309933)) (node (lf 12013723795) (lf 4094124083) (lf 1153045214430691536) (lf 125356405981236)) (node (lf 319523) (lf 1630279) (lf 130307497500845) (lf 319523)) (node (lf 101716705222821) (lf 14966972615) (lf 17248936127) (lf 101716705222821))) (node (node (lf 11208351879) (lf 3557187603) (lf 15101305051) (lf 100065222246416)) (node (lf 12282159251) (lf 4094074925) (lf 1062977070778040516) (lf 14362894422)) (node (lf 88255274414894044026257412) (lf 5436399625) (lf 7382859856) (lf 88255274414894044026257412)) (node (lf 1417379) (lf 6510223377) (lf 3293443) (lf 1417379))) (node (node (lf 92918464454789) (lf 103915996995749) (lf 53332690001999) (lf 1335363)) (node (lf 14497022088) (lf 12819325111) (lf 1071984270166999206) (lf 14362173526)) (node (lf 56628003282983) (lf 1925327) (lf 1728691) (lf 56628003282983)) (node (lf 12685025453) (lf 14430134419) (lf 3227941) (lf 12685025453)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 972895731106496662) (lf 3195211)) (node (lf 97316511015053) (lf 855784546461073558) (lf 53332622934096) (lf 123156577386536)) (node (lf 12819030159) (lf 1614019) (lf 2056427) (lf 16644923512)) (node (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 68727664902236) (lf 8486285992611741450374))) (node (node (lf 13221601413) (lf 401449) (lf 8255168603) (lf 3285391)) (node (lf 47832446984211) (lf 12685107379) (lf 15504023779) (lf 136351522422836)) (node (lf 1368227) (lf 5839052807) (lf 7449927759) (lf 1368227)) (node (lf 101716705222793) (lf 14966972559) (lf 140753462083774) (lf 101716705222793))) (node (node (lf 13356032135) (lf 12550840499) (lf 15101305037) (lf 125353990062096)) (node (lf 14429642887) (lf 12685107381) (lf 1062977070777794724) (lf 15302418532)) (node (lf 99517145063557) (lf 5369282568) (lf 1007715) (lf 99517145063557)) (node (lf 1532079) (lf 123709085556881) (lf 3211529) (lf 1532079))) (node (node (lf 9731940485) (lf 101167217918116) (lf 15101321435) (lf 15033172003)) (node (lf 12550627475) (lf 12819292335) (lf 136904835916005) (lf 125359358771296)) (node (lf 56628540203047) (lf 5436448837) (lf 141303956185273) (lf 56628540203047)) (node (lf 15906218149) (lf 120960776290500) (lf 3309863) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 8781505959783715618958) (lf 16711885015) (lf 3178845)) (node (lf 792713258540826760) (lf 12416639145) (lf 123710025212121) (lf 15771959336)) (node (lf 122056126677134) (lf 1613893) (lf 7315693613) (lf 122056126677134)) (node (lf 22542605918217) (lf 7449747535) (lf 141304224768221) (lf 22542605918217))) (node (node (lf 2617319431) (lf 97318390276241) (lf 16846119067) (lf 3187075)) (node (lf 12282159251) (lf 16845889723) (lf 59930162274341) (lf 123157516910646)) (node (lf 29140078370853) (lf 127007486173319) (lf 16040911023) (lf 29140078370853)) (node (lf 6789194545579406164104) (lf 6510223439) (lf 17249018081) (lf 6789194545579406164104))) (node (node (lf 2751537159) (lf 12550824083) (lf 15101305037) (lf 138548129792016)) (node (lf 14563860617) (lf 139100905971885) (lf 56631426072614) (lf 1925315)) (node (lf 125906229502117) (lf 745551) (lf 811059) (lf 125906229502117)) (node (lf 1417261) (lf 123159329734800) (lf 3227925) (lf 1417261))) (node (node (lf 13758505101) (lf 34638307680295) (lf 15101321423) (lf 15436374118)) (node (lf 14832607387) (lf 4228358177) (lf 136355080093924) (lf 136354475212896)) (node (lf 88859811120685952352403462) (lf 7315497029) (lf 136904768684216) (lf 88859811120685952352403462)) (node (lf 1433647) (lf 14765719748) (lf 3244331) (lf 1433647)))) (node (node (node (lf 2483101701) (lf 401455) (lf 16711950553) (lf 3293535)) (node (lf 936845489248239752) (lf 16711622825) (lf 1013431976714764496) (lf 12080144436)) (node (lf 6509830161) (lf 15369609413) (lf 68726792429613) (lf 6509830161)) (node (lf 26391030824968) (lf 14027448519) (lf 1153060609606910140) (lf 26391030824968))) (node (node (lf 4765048839) (lf 97318323159184) (lf 68725987057741) (lf 9663963152)) (node (lf 1761431) (lf 1548349) (lf 59380406452260) (lf 15772074038)) (node (lf 55528088969221) (lf 1035941177349128326) (lf 7449976913) (lf 55528088969221)) (node (lf 8560118009301034107016) (lf 663629) (lf 3187075) (lf 8560118009301034107016))) (node (node (lf 9731907719) (lf 32988906012692) (lf 2072797) (lf 12080930868)) (node (lf 14496743560) (lf 1564735) (lf 128108608413863) (lf 16913031292)) (node (lf 8412526040113757855906) (lf 1794253) (lf 2056403) (lf 8412526040113757855906)) (node (lf 4094009381) (lf 1761491) (lf 3211553) (lf 4094009381))) (node (node (lf 9731956871) (lf 30239925518358) (lf 14967038159) (lf 16644333688)) (node (lf 14765490330) (lf 4161241120) (lf 1925227) (lf 15772450916)) (node (lf 100616656707719) (lf 15906513101) (lf 13946297033705294348346) (lf 100616656707719)) (node (lf 7449468967) (lf 51682885648454) (lf 3277119) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xffa2bfc5070afd 0x119c1ff4717865a 0x117c2d147198662 0xa2238ec2bf0e37) (w 0x53c139471f849a 0x7ac0f680fa8e43 0x1c961c3807c8e47 0xd32393c47f0815)) (q (w 0x155c13f4729865a 0xcb4202472b89ae 0x22e10a808a8e5b 0x16a2397c56509cd) (w 0xf841f847318abe 0x11dc237836a8e67 0x1cd62ac840088df 0x167439bc55f07e1))) (q (q (w 0x1cee121827c8e73 0x103239ec5810b39 0x3a407d473f817e 0x2d405d80188e83) (w 0x1d162d9873c8e87 0x183a3a3c4ab09a5 0x16042d047498c72 0xa6c14e86988e97)) (q (w 0x1d3e2d985708e9b 0xa223a8c2f10519 0x11cc206475385e2 0x1a1414f86ae88e7) (w 0x16042cf474d8e9a 0x54437f81d48eab 0x2ca3abc12d0292 0xe342d140b38bba)))) (q (q (q (w 0x1d6612182608bbb 0x1d6e21d85110b45 0xd642fd86210c25 0x944136475d8386) (w 0x70c2e585fc8ebf 0x1d861ef83f08bfb 0x12f23b1c17f0519 0xb642d047658aae)) (q (w 0x1da616f83008ecf 0xfc239fc4810e7d 0x11741b5476b88be 0x934136476d8896) (w 0x1a1414b869c8edf 0xa6c14986868ee3 0x7940ea47718ee2 0x19fc36d80188ee7))) (q (q (w 0x117c2c087668db7 0xba617481d48ecf 0x70a3bac56707e9 0x11e425245fb8bf6) (w 0x1a3c14f86f68eef 0x10c41c1836a8ef3 0x19b436387428ef7 0xa2c3314743817e)) (q (w 0xfc23bec12f0262 0x97a3b6c3df0eda 0x35408e477f8486 0x1e0608f864b013a) (w 0xfc23c1c32307e5 0x1db23bdc3f30ef6 0x1dec206476d83a2 0x157c2d8477b87be))))) (q (q (q (q (w 0x1a723c2c4810e7e 0x164a3c3c299053a 0x165c2b447898af2 0x1dec05c83f104b2) (w 0x6340e781d107be 0x1dee09e825c8b2f 0x164a3c5c11f0605 0xb7c13d478d8aa6)) (q (w 0x1e461e284928f1f 0xd2a3c9c1350331 0x47c2494795862e 0x1e66121827a8f2f) (w 0x170a3cdc5810b51 0x1e7600285f70c6a 0x131c26581ef0a55 0xb5e16b81d483df))) (q (q (w 0x15323cfc13d0331 0x10ec1fa47a18a22 0xb4616882d68f47 0x16c216bc3270695) (w 0xb242c847a58ac2 0x1ea60b1827e8f4f 0x15323d5c32303dd 0x90c12e47ad8a26)) (q (w 0x1ec631a86108f5f 0x9ba3d9c54f0975 0x8bc2a647b5849a 0x1ee615f826c8f6f) (w 0xb4e16982db03a9 0x2a22e4c5cb0b91 0x7ac0ea45cb84a2 0x1c7c137826d05ce)))) (q (q (q (w 0x94c2b442e7849a 0x1ef612981d48f77 0x15c23dfc5130d71 0xbfa203c5af080e) (w 0x68c0c647c18592 0x161c0ea47c38406 0x1f1e16483028f8b 0xd3a3e4c22f0339)) (q (w 0x90c13f47cb878a 0x1f3e28d85908f9b 0x123e3c22f0f8d 0x4622e1c5c50b86) (w 0xc40ae45c581d6 0x1f4e10c83008fa3 0x70a3eac17d03a9 0xa543da479d8f3a))) (q (q (w 0x1f661e384948faf 0x70a3edc3c50695 0x153c25c45f78bee 0x184630883588fbb) (w 0x1f7e16a82cf03a9 0x1c0a3f0c4630b61 0x3b421c47e38b66 0x1f962c2847d0873)) (q (w 0x1f9e13481eb02bd 0x9b23f4c22f0f3d 0x42c04b47eb83d6 0x1fbe03781008fdb) (w 0x123f8c5250991 0x1f122dec5bf0b7a 0x16042d545bf8a1e 0x1f0e09787c28f8b)))))) (q (q (q (q (q (w 0x9fa3f9c3110679 0x1fde20187f58ab2 0x16c23fcc3230995 0x3a407f47fb85e2) (w 0x1ffe03a809a8ffb 0x9fa3c6c78d04bd 0x10ec24a4801815a 0x1e5e1e387969007)) (q (w 0xc0a402c32307ed 0x9542b44807845e 0x3a4054480987c6 0x203617585b09017) (w 0x15c414e85b30d61 0x203e26f84230aee 0x25c04e807707a1 0x204e03280989023))) (q (q (w 0x15da40ac05b0f91 0x206614c88178846 0xa7c2cb481b89be 0x107419a85770ae2) (w 0x137c0278311025e 0x206c407825b09c2 0x203e14f88168b2f 0x14c02d809d0c8d)) (q (w 0xf8c3b5481d8f92 0x20862118570903f 0xe9c411c5b30f35 0x13c1888597067a) (w 0x3b407f459789c6 0x16c4088656904b 0x1a6c10687c900a6 0x15dc14f87c3031a)))) (q (q (q (w 0x4bc0b1841d066a 0x165c26f8485009e 0x3a408a48279036 0x14c04e86569053) (w 0xcf43e48815073e 0x1f0c0c6869b041a 0x4bc0b18577053e 0x206c26f804f0622)) (q (w 0x165e2118597104e 0x15a2413c5130b1d 0x164215cc2bb0572 0xc0a15dc51b059a) (w 0x1d2430d482b845a 0x204a3a4c46b06b2 0xac416e482d80de 0x20be07e81e70563))) (q (q (w 0x1fda406c5871019 0x834105811d015a 0x4bc0b1829f031a 0x205c13a804f064e) (w 0x137c40b47f789be 0x20ce029809c9063 0x83419e839f1039 0xa7c3e1818d0d0e)) (q (w 0x58c3fb88310532 0x1fde0278311025e 0xcf41cf87810605 0x634117820d0416) (w 0xa6414f87c30d1a 0xc4409787f7102e 0x165c16484df009e 0x1e061d3833c8b2f))))) (q (q (q (q (w 0x165e02783110b2e 0xa6414f876d0319 0x13c188812f102e 0x1db619a841d09be) (w 0xa742bb45978b2e 0x1f2441986448fef 0x58c19e839f102a 0x634106804f0622)) (q (w 0xa7414f874d0f86 0x13c2b5812f0532 0x137c40b876d0b2e 0x101c3c085ae841b) (w 0xa7c0c644078622 0x101c10585730532 0x137c271804f025e 0x165e1c284c8880f))) (q (q (w 0x14ac0f787d10991 0xd6c3c2833c8edb 0x1fa437784230eda 0xc4409781630d4a) (w 0xcf60c986f5009e 0xcf43b6c4230fed 0x206c0c681c50416 0x138426f804f025e)) (q (w 0x8340c985b309c6 0xfca19ec4070b6e 0x1de440b44e187be 0x16dc19e84df0ad6) (w 0xa2219ec20d080e 0x15da203c299017a 0x155426944e3882e 0x46a3c0c4030ef3)))) (q (q (q (w 0x20404e47858112 0x1f4625784e88f87 0x75240ac0750201 0x11e42d6481b8a6e) (w 0x20c618b84cc903b 0xa2a419c4ab09a9 0x40241ac04d009e 0x155426b483783da)) (q (w 0x20ee25784e69073 0x39241ec16b09b1 0xa4137483f8086 0x14b426c484181ce) (w 0x1a84356846e9087 0x2116289859088df 0x14b4423c32709d9 0x103c26f828a9093))) (q (q (w 0x213601583f29097 0xfda427c43b07ed 0x13bc2bb48518056 0x21561e4835090a7) (w 0x61c143485780b6 0x216e41c840290b3 0x9ca15ec0eb0579 0x3ac07f485d8052)) (q (w 0xa14025818c90bf 0x8143b948618416 0x218e02284e88ee7 0x2196276855d0b55) (w 0x9ba433c31706a1 0x172400248698aca 0x21ae02d83508b93 0x472436c32d09b1))))))) (q (q (q (q (q (q (w 0xbbc174486f8102 0x21c60ad826e85d3 0x21ce16f852d0b55 0x93438f820b0515) (w 0x1fae3f5826e8e3f 0x40243ac3c90a99 0x12ac26b4877805a 0x79411c4879865a)) (q (w 0xb9e38f82e690f7 0x11e0218047012d 0x1c7e096813104dd 0x16b243ec0bd01c1) (w 0x154c2bc827d05be 0xd643d8860690ff 0x93405e87528f63 0x75417585ac9103))) (q (q (w 0x7b40b048838b7e 0xec40454885805a 0x1c9601787248117 0x2212430c12f10c1) (w 0x4c412c4885825a 0x14f6285853c84b3 0xcfa19dc3110675 0xc54258433f8622)) (q (w 0xc9618783248963 0x6420c6c12f0319 0x4bc0c74191825e 0xd061888340831f) (w 0x14aa294c5090a51 0x4b40b0452b8a12 0x576096815c82c3 0x1f9a0afc12d02bd)))) (q (q (q (w 0xa4c44047e7825a 0x138620c84e09103 0x14823b9c12d0ee5 0x49c0b945218a02) (w 0x5de093817682e7 0xc720bac12702e9 0x140c299431d860e 0x12b628284ac8a67)) (q (w 0x51a0a2c1250289 0xa543b74147824a 0x171e2e380048edf 0x70a002c5c10009) (w 0x17d40e145c18be6 0x70e2fc81c28be7 0xd622fac60d06b1 0x184c1ac45f98c1e))) (q (q (w 0xd6630a83588c1b 0x15fa256c6230959 0x18f42bf460f8c76 0x170631b85c08aff) (w 0x17922fac6370be9 0x18e431245e58c72 0x1631c80048c27 0x17e22f9c6390be5)) (q (w 0x18d42e845f98c72 0x175e31a85d68ba3 0x17b22f3c6350bcd 0x18d430345ed8c6a) (w 0x70e31781c28c0f 0x17622e9c6210ba5 0x188430445d98c42 0x1856310861e8c13))))) (q (q (q (q (w 0x18322e3c6210b8d 0x180c300460d8c42 0x17c630185f08c03 0x622edc6030bb5) (w 0xd8c00c46038dae 0xc4e189801886c7 0x62187c30f0031 0x1b5400c461f8cca)) (q (w 0xc1618280188c43 0x62188c3110031 0xd7400c4315862a 0xda61b4801886bb) (w 0x62311c68b0031 0x1b7c00c46258d9e 0x18d636380188c5f 0x6231bc6b30031))) (q (q (w 0x1b2c00c46398da2 0x18f635080188c77 0xdaa00cc6490031 0x19a41b54017802e) (w 0x36006836a8c93 0x1922009c01306d5 0x19f4301436b8cfa 0x12c609984b08c07)) (q (w 0x188230fc1230c3d 0x199c18246218cf6 0xc560998314860b 0x188a256c12b0959) (w 0x19cc31246238cb6 0x18be341862e8c4b 0x18da31ac66d0c69 0x19dc31c46378cc6)))) (q (q (q (w 0x18ee338863a8c73 0x6231ec65f0c79 0x144426640198c82 0x10ec2b185950c83) (w 0x12fa324c3f707e6 0x1d9412e4665827a 0x9143ce4669827a 0xa40b0468b848e)) (q (w 0x1b6a350c26f0fd6 0x1c3c0068013002e 0x30405b830e8d67 0x1b2e0c084e88d8f) (w 0x1b3e23684750025 0x1b4629481f30b41 0xfc41fb83850abe 0x1b5e22886d58e72))) (q (q (w 0x1b7e0a8825104dd 0x21d2387c2e90511 0x221e11987658a26 0x170a444c32d0d51) (w 0x100420283dd065e 0x223611983009117 0x1672447c14f04dd 0xf8c18746d18da2)) (q (w 0x224e1fb83f11123 0x30444ac0b70c79 0x226622f85a0912f 0x1dea44dc31707e9) (w 0x25a44ec8450aa6 0x40244fc2050422 0x163a442c273110a 0xd42450c4bb0a9e)))))) (q (q (q (q (q (w 0x5b43ce48a3878a 0x16042d6416d82ce 0x229e127826c914b 0xf061dd83c106b1) (w 0x1532454c5150a8d 0xaf23adc4950eb6 0x118c2d448ab849e 0x1522457c52d115b)) (q (w 0x662458c5010a06 0x1482459c127024a 0x9f2313c60d0c4e 0x120445248b58496) (w 0x22e6296854a916f 0x47245dc55904f9 0x185c22148bd80fe 0x230621488bf8bea))) (q (q (w 0x1682461c16b09ad 0x12dc2a648c58712 0x5a413f48c7833e 0x232e03a80969193) (w 0x140c2a348cd80fe 0xbc19248cf8a02 0x234608083f5070e 0x164a469c2490ab5)) (q (w 0x59c26a48d58afa 0x76c2ca41678a62 0x236616188d491af 0xdbc46dc7dd0b1d) (w 0xf426b48dd8a3a 0x7ec0fc883291bf 0x238e25584ba91c3 0x23961cc839d09a5)))) (q (q (q (w 0x12e246fc03b11bd 0xde425f48e78956 0xde425c48e986ea 0x23b624085b091d7) (w 0x1642477c3df07e9 0x16420edc51f03b6 0xedc1a747dd8fba 0x23ce018830e91e3)) (q (w 0x76e28f87b303b5 0x3400b80130c49 0x235e0ee88d691eb 0x67247bc5bb0b59) (w 0x4b447948f982c6 0x23ee1c1803291e7 0x104a47ec163051d 0x17ea142c5b1050a))) (q (q (w 0x1bb2111c21b0446 0x4c31a441388be 0x23fe3748017001a 0x12522ffc5ff05c9) (w 0xb8417f4901877a 0xe0c19249038586 0x24482c3f107e6 0x242618b834c920f)) (q (w 0x34192490b87e6 0xfc41f98383121b 0x11ae214846a921f 0x124a488c5b30ea9) (w 0xea42d8491388c6 0x245e1cf83d0922b 0x125248cc10f0131 0x143c2d443c38786))))) (q (q (q (q (w 0x4c4096826a9237 0x246e285891a84d7 0x103a48ec56104dd 0x15ec2c7491f8672) (w 0x248e16583029243 0x2496188844b06d5 0x13a4272820f0319 0x12c628684b0924f)) (q (w 0x2442494c16b0331 0xf9c18948c5918a 0x24ae03b81009223 0x16aa3a4c43d0e91) (w 0xf143d6492d85e6 0x21661768858925f 0x14ca498c07f012d 0x90413d493382d6))) (q (q (w 0x23864708300926b 0x24de18c851d0971 0x124a49cc3850649 0x5bc13d493b91ca) (w 0x5c413f493d85c6 0xe5c1c984d2927f 0x89c18143939276 0x24ee23d840a844f)) (q (w 0x139a4a0c5510b25 0x250e272833d867a 0x251626d83a9067d 0x1341d384090fe5) (w 0x251e29e85aa8813 0x15224a4c5b70ae9 0x2ec311494b8a26 0x118c1ff494d816a)))) (q (q (q (w 0x254622883f6929f 0xfca4a9c4c10da1 0x2556420802b0ace 0x16a24abc5130fb9) (w 0x2fc2394959928a 0x10c431441b8836 0x218e212894888e7 0x255a4adc83f0515)) (q (w 0x194073495d8592 0x25861e5854c92bf 0x2d405d80650c45 0x17c05d80e492c7) (w 0x38402080e692cb 0x25a6204886492cf 0x25ae13787eb02c1 0x1c5a4b6c5250b45))) (q (q (w 0x14b440648399072 0x139410684e692df 0x25c603280dc841b 0x25ce27784af098d) (w 0x6340408203012d 0x13bc257820c92eb 0x25e620a876092ef 0xc0a083c10701f9)) (q (w 0x9ea46bc2cb11ae 0x22724bdc1270252 0x105c206497d8592 0x9b412888f292ff) (w 0x15d2479c3f504e6 0x85408e49818846 0x10841f849838b5e 0xc1c18487da930b)))))))) (q (q (q (q (q (q (q (w 0xa6c0a882728fb7 0xf7c20c873e930f 0x1f6e3ed86c88e7f 0x100a4c4c3b5093d) (w 0xd324c5c30b0612 0x2b421080df00a6 0x1b1418383091316 0x139a183c7db12f2)) (q (w 0x11d42d746c58342 0x1f6c229830692f3 0x1f6e29a84ec860f 0x16ba4c5c32307e9) (w 0xe9c207498d88f2 0x1ac06e498f881a 0x264e2d988a49323 0xe0e1f8838307e5))) (q (q (w 0x1c9a4cac2c904b9 0x11fc4bf4997866a 0x266e11683009333 0x15c220dc3df0835) (w 0x113c1fb499d89de 0x26861ef840a933f 0x268e205804d0819 0x103a4d2c58b0971)) (q (w 0xc241ff49a78096 0xed41a543098616 0x97409a86488617 0xf7c20c876a9353) (w 0x26b605d80de9357 0xc4a4d7c4530945 0xf8c1f849b187c6 0x26d60fa852a9367)))) (q (q (q (w 0x16ba4dbc4af0995 0x16724dcc3a10746 0xdec1bf83ef0abe 0x1f3e16587ce9377) (w 0x26f611983c90a95 0x268a4dfc1f30a55 0x13cc2bb49a387ca 0x26ee1be89ba9383)) (q (w 0x172a4e1c22f0a95 0x10643b049c587c6 0x272614c8576938f 0x168a4adc0c112b5) (w 0x1da42d849cb8f42 0x2736178828e8ed3 0xb7c17e49cf8ace 0x274e2d9857493a3))) (q (q (w 0x114439ec5b50e79 0x275e0c0828a93ab 0xbf24ecc02b01c5 0x54413749db8432) (w 0x277e0f6815c93bb 0x1ed614881510f69 0x58c29687a51399 0x9fa3d2c4d709a6)) (q (w 0xbac45549e18e6a 0x103419c89109157 0x28c3ce49118822 0x9ec49e827f05c2) (w 0x278e018815c8f3b 0x134c26b81ff02e5 0x157c2da881c93cb 0x279e15681d4903b))))) (q (q (q (q (w 0x16862d0859d03e6 0x97a4f4c0bd0519 0xf9449d468b8d16 0x24ee166859287cb) (w 0x5124f5c5270999 0x171c2f380b11192 0x15fa4f6c5fb0bee 0x7842ca49ef885e)) (q (w 0x8541d8853c93e3 0xb344f8825c842b 0x7140e782dc93e3 0x9fc01f840293e7) (w 0x8bc45949f58162 0x27de19684d69167 0x27e609281291329 0x27ee20e80bf01c1))) (q (q (w 0x10124fec9f90cb9 0x49c4fb49ff864e 0x108c1f9412b8256 0x334447861e93ef) (w 0xa441268753018e 0x20ee0c3883a9403 0x49c0cd805301b9 0xa4c5008659024a)) (q (w 0x159c1374a01817a 0x281645986589407 0x168a503c2df116d 0xc0c21d8511057e) (w 0xf2c08f84950a9a 0x118c2d74a098466 0x3a42e54a0b8a5a 0x18c30f8a0d87c6)))) (q (q (q (w 0x2b414d80dd00d2 0x49c500866104fe 0x2642093ca050252 0x10642054a018536) (w 0x28461d487f2941f 0x18c06e4a1389ce 0x95430f4a158182 0x285406e828b00d2)) (q (w 0x27f230fc0bd0302 0x14b42a349fd824e 0xe340fa8528942b 0x28662af83f4942f) (w 0x97415f85811131 0x19744fe8681024a 0x1f0a44cc129024e 0x28760358a1b846a))) (q (q (w 0x28243ad863f076a 0x3fc0fa80eb03aa 0xbdc22f871b0202 0x97432c82bf05ea) (w 0x16042da866f1166 0x48c094897b1132 0x27f434081250cf2 0x129a091c1270cba)) (q (w 0x187c33a41258742 0x48c33082970256 0x94c15e4123940a 0x27e43b586808253) (w 0xd42093c1270cba 0x1064335412b86ee 0xf7c33542bd8246 0xaf409341238246)))))) (q (q (q (q (q (w 0xc3425641238246 0xaf61c689b4824f 0x2662256c3df12fd 0xa6c4ee461f87be) (w 0x196622487328c7f 0x189a32ec5811189 0x7640ed46278a02 0x1986114892283b7)) (q (w 0x8f611e81c5047d 0x8fe1eb835b07a9 0x241a1eac2510c7d 0x16cc32e43d787c6) (w 0x19761b888dc8c7f 0x1e6a335ca170201 0x5ac13f466f8b6a 0x19e60b588788ceb))) (q (q (w 0x9ea2bac29d0ae9 0xc92152c2a5054e 0x134a261c0310986 0x1d6e2558681865a) (w 0xffc1a583d91135 0x226637f88f48ed7 0x5ca44dc5810ad1 0x220436148b3806e)) (q (w 0x237614d826c918b 0x23d6031817f0375 0x241e2fc861b08d1 0xfda491c32d0805) (w 0x145425c497b8f2a 0x9fa4bfc5550632 0x14ca4ccc0af0496 0x7640a349b583fe)))) (q (q (q (w 0x27e62f1814693bb 0x16c24fec53709d5 0x2ec06e4a058a6e 0x144c3d98844942f) (w 0x2ec05a863a8f67 0x206e285881a943f 0x4942504a2189da 0x116622c85a2824b)) (q (w 0x288e0fc81ff0a95 0x151c2a581dd0c4d 0x1e1617987848c4f 0x3fc10881f113cd) (w 0x84608c811701fa 0x3236fc6df07ad 0xfd24f3c3cf079a 0x48c0b64a258ac6))) (q (q (w 0x16f609185bc82db 0x1722002c1230009 0x48c2e145c98246 0x171e09185c68b87) (w 0x17f22fdc1230bf5 0x48c2fb45fd8246 0x170609185c08bef 0x70a2f9c1230be5)) (q (w 0x48c44541c38246 0x1d76091875c9117 0x1e72111c1230445 0x48c345479d8246) (w 0x48e09189ec8d17 0x5d24f6c06b0ca1 0x17ea513c5c70bde 0x1ac0db4a298b8e))))) (q (q (q (q (w 0x28b61e386569457 0x17a22e6c5bd0b99 0x28c60a28a2f8b8e 0x5ce2fb85ed02e5) (w 0x18ea519c3c50a95 0x1bd400b800d0026 0x28de2e48358946b 0x28e61db83290695)) (q (w 0x15f42bd851d0eb9 0x40251dc5930b2a 0x1f5251ec1f503e6 0x185c22047d5825e) (w 0x8c5184a3f8bea 0xffa518c25d04be 0x140594a418652 0x17fe0e185fe8167))) (q (q (w 0x1842521c14104b9 0x1ef2522c46708ca 0x1ef6146828902f2 0x211a438c29310e1) (w 0x4f40cf484782c6 0x29260c084ec948f 0x167e284850f0b3d 0x1812525c0450fe5)) (q (w 0x6ac3624a4d8b82 0x1392362c50d0a16 0x142c527c4e7009e 0x5ac13d4a518a1a) (w 0x167c3894a538486 0x2dc060860294ab 0x143c456848e94af 0x5ac0ce48ad8a16)))) (q (q (q (w 0x20c609a883094b3 0x1434284819f06a2 0x297614386be94b7 0x1f3252fc51b0eb9) (w 0xcb41a54a6182d6 0x299638d871294c7 0x72c26489e3098d 0xca4f1c50d0a12)) (q (w 0x1332533c06f0646 0x2bc2004a698646 0x29b605a80e094d7 0x20fa537c04b0319) (w 0xf642b4483f8096 0x1fea538c50d0a1e 0x142c2878a7388c6 0x934149826e94eb))) (q (q (w 0xafc1648a5494ef 0x7440e5823894ab 0x2fc3f98a2094f3 0x6940d880dd0176) (w 0xd9c0e9867d0396 0x1fca53dca790a1a 0x29ec272873f14a2 0x142c08f865300d6)) (q (w 0x29ee53c850d06ce 0x143c2d882df0fa5 0x1f4e37a8a7b0a16 0x74437f87570991) (w 0x1d5e286850903a6 0x29ee17e82bf04e5 0x142c28785b105be 0x29e40d081a30432))))))) (q (q (q (q (q (q (w 0x686286850b09ce 0xafc16484590e25 0x864284850f05fa 0x116616f85b08347) (w 0x1ab253ec50b0a1e 0x29f43e981a10346 0x143c1648a648343 0x1ab20d1c2bf0a12)) (q (w 0x6c436281a304e6 0x29e40d082fd057e 0x8ea0d0ca7d0432 0x7440e581b11322) (w 0x139c0d0840914f2 0x1b16286850b009e 0x1b143f984810341 0x142c52441a186ce))) (q (q (w 0x72c51046c58a1a 0x1f4e28681d30cfa 0x142c3e981a509c9 0x6860d08a790a1a) (w 0x27a20d2c2c71485 0xafc46e47d3852e 0x9b40d3827091bb 0x122451d49e9857e)) (q (w 0xcc4217860f08d2 0xf7420184010ab6 0x1b4c13f81710b86 0x186c0e185f70956) (w 0x1e720e1c4ff0be6 0x50c0e180b104f2 0x97412f82e10282 0x1b4c27f82fd0606)))) (q (q (q (w 0x1c1c121893d0432 0x90c52e41c38342 0x4d40d3825d0482 0x68c17e82df0992) (w 0x69e10c850d0a12 0x23b2217c2e30eb9 0x13fe16f850b0a1e 0x183e10c81a305fa)) (q (w 0x186e16f84790b61 0xbf2476c50b0a1e 0x290e10c8a3b8346 0x68c0e187d30d7d) (w 0x183c3748a4305be 0x180a0d3c1a70dfe 0x6ec05d80b5029e 0x47c329806b1402))) (q (q (w 0x1bd410c829b0606 0x142c28785b108f2 0x8644e881a70d5a 0x29c405689228387) (w 0x1c1c148824d0516 0x6ea148c6e90342 0x183e35681350536 0x118c23c84930de9)) (q (w 0x143c16f82f70b62 0xa6c06e49d18a16 0x27a4120827d015a 0x1ab40e182910d7e) (w 0x6a41394291834e 0x14fc4e849e9835e 0x27a430782910976 0x1ba40e182bf0d02))))) (q (q (q (q (w 0x69c35687570956 0x3720e1c1a10e0e 0x69c356829b017e 0x13fc53d42918386) (w 0x70c14881af0352 0x69e10c81a70d5a 0x5b20d4c2c905f9 0x1d720b6c245048e)) (q (w 0x20e20d7c2c30596 0x69c11c41c3865a 0x216a0d3c1d10396 0x16aa148c3330162) (w 0x143c2d5433385e2 0x163445644ff8a16 0xf142cf854d0e26 0x13fc16f82fd057e))) (q (q (w 0x144c389460f8432 0x1d5e27a85b30dfe 0x16ea41cc0b51321 0x15b407e80fb0b32) (w 0x20b403789910206 0xf4441c8a170c06 0x12141b3836101ce 0x8ec11c81b30362)) (q (w 0x69c30781cb03a2 0x16662f385f68367 0xbf2307c9190b61 0x143c13982bf0c36) (w 0xbf2456c2190a16 0x22b435682c911da 0x8e438981ab0362 0x8640e881cb0b6a)))) (q (q (q (w 0x69e0d986f5034e 0xffa0d5c2df0b55 0x11e42d441b18ab2 0x143c0d986f5034e) (w 0x13c4d341a78a16 0xcfc2408284809f 0x142c287804f0322 0x6840d3836703a2)) (q (w 0x1afa027c41907be 0x143c53a85b10f1e 0x118c0d381630a16 0x58c0e184d70aae) (w 0x684383832d034e 0x18ca027c04f0dd2 0x4d412e41a18bfa 0x6ce298875c834f))) (q (q (w 0x194c06d80f9012d 0x1bd40898491023e 0x16ac2b88463092e 0x167c285804f1046) (w 0x143c284859d0876 0x139c528818c850b 0xa161428712831b 0x63224bc13d11c5)) (q (w 0x63628681d10a16 0x278c37f8513092d 0x167e14e86970d5a 0xa1414f818d0e0e) (w 0x16cc0c6c5730532 0x205c14f859e850b 0x1434285820d0e0e 0x1bd2142c2850e26)))))) (q (q (q (q (q (w 0x6360c682850b6e 0x2112142c22f1251 0x10ec4bd459f8592 0x39c03586528f1f) (w 0x213c1e28495023e 0x12ac34b84b9062e 0x16dc3ab86f50dfe 0x15b427a84f30e0e)) (q (w 0x12e60c686971302 0x12f23abc5590e2d 0x1da209fc13f0636 0x244c411476988c6) (w 0xafc21d8884909f 0x1f1c40384950d5a 0x64c285884f0e26 0x1f1e25983c50972))) (q (q (w 0x167408980f90135 0x16cc3e288230eaa 0x13c284850b0a1e 0x44c3d687128227) (w 0x12e4117811f0ca6 0xd9c242836107a2 0x1e42089c7c7078a 0x8bc285850f0ed2)) (q (w 0x108c07247558972 0x1cb43e480ad00a6 0x1c1c4fd86e902d6 0x63408986ff09de) (w 0x20fc0c747698972 0x2f42d587510ada 0x744285850f05e2 0x63e25c8193031a)))) (q (q (q (w 0x2742b6810f01c9 0x118c029891b0b62 0x142c28787690f92 0x12141b083d1009e) (w 0x5ac08f865306ce 0x12e43aa818f0d7e 0x44c37f84ef0e0e 0x2b43c040e5831a)) (q (w 0x39443186f48227 0x63e15f82fc81cb 0x1ab41178a5505f9 0xb7c14f829d0d2e) (w 0x15bc285850f0b56 0xbf2072c18d01ca 0x10f4247418d845e 0x15b6122825c8973))) (q (q (w 0x28a23aac24904f5 0x1f023b4c0230146 0x31c40547c785be 0x125241fc3e304aa) (w 0x213e1de835106ea 0x1252442c2d90e35 0x22b61de831911d6 0x20ce419819511c5)) (q (w 0x23ae2fb81690b85 0xa02476c50913a9 0x118c53e49139446 0x15ec214858e9233) (w 0x124c21e83c09253 0xb142c8497b8922 0x1343f949a78afa 0x604362828d13a3))))) (q (q (q (q (w 0x1cb438346c586ce 0xb2c11482fc93c7 0x142c287833293d3 0x27ee10f875c8667) (w 0x17aa514c1350f65 0x1bd2521c1750be6 0x17c4d64a498842 0xbc392860314a3)) (q (w 0xfdc07f810101d2 0x1f2252ac1cb08a6 0x297634b816300a6 0x295a532c0e30516) (w 0x9341498a651082 0x58c43c870694cb 0x39a538c28b13ae 0x1bfc5388a5700d2))) (q (q (w 0xa4c1268a650f6a 0xd3441886fe8f6b 0x5ac19688790336 0x142c52584ed0e0e) (w 0xfe4286850906ce 0x1ed435f8a5d00a6 0xfda418c0df0d2e 0x27442764a5788a6)) (q (w 0x274628683670a16 0x1c1c0b5861b0501 0xfe4285850f13a2 0x1a5c4188a6f015a) (w 0x10843da86bf03a2 0x1b7c30141d18dea 0xa6c4b380e700d2 0x74637a842103a2)))) (q (q (q (w 0x72c47682dd14a9 0x29240e886f503a6 0x186e39f86e883a3 0x70c38341d183a2) (w 0xfe43e986c502c6 0x202430146c5852e 0x204404f807f00de 0x14342878a5b00a6)) (q (w 0xd841e88697009e 0x1ba61b381d1090a 0x9740cf83450361 0x1ba437f813d0cd2) (w 0x1e4408f82f70ca6 0x1a5c53a822f078a 0x6c60e888810d5a 0xd1650489910ca5))) (q (q (w 0x29d416f86c50361 0x1ab41178a3a8363 0x6c634b81b11102 0xa5c28780bd0689) (w 0x3942dd81d10362 0x6c60e884850666 0x2212199c06901b9 0xd1635685090a1e)) (q (w 0x10ec284c3c5091d 0x118c0e8810d01fe 0xb7c17e82bf1236 0x12142dd822f09fe) (w 0x2882086c1d101ca 0x72c0b1827913fe 0x72e28681d30cfa 0x27a0e9c4650eb9))))))))) (q (q (q (q (q (q (q (q (w 0x2ec301806f07a2 0x194c41c806b1402 0x13c1b38361023e 0x13e14d81d1090a) (w 0x142c28781ab05fd 0x23442b388dc8357 0x4d428988a10876 0xafc4c382730dfe)) (q (w 0x1a5c14d804f0356 0xd14389810d0b76 0x74407286ad090a 0x39621f83c2809f) (w 0x17da086c0b10b85 0x6543cc41ab85c2 0x72c4f141d185fa 0x72e0d886bf04f2))) (q (q (w 0xd162de85d50155 0x72c4cc89e10162 0x97c12e80230da6 0x13c0d886bf0486) (w 0x2c405783448397 0x1b4c0e5836184fa 0x90c12f825d0046 0x68c02781b10d7e)) (q (w 0x5c414841cb809e 0xd8448c81ca82e3 0x97c12e80230da6 0x13c0d886bf0486) (w 0x1352027c04f0346 0x23f20d1c1fd0402 0x13c30d41b18482 0x1e640ca825c809f)))) (q (q (q (w 0x24220cac24305fa 0x47c4cd41cb80a6 0x183409c85fa8523 0xe741ca854a86c3) (w 0xe5605885c886cf 0x16421e1c42d0ab5 0x7e40bb44ff8a3e 0x66a285c19b033e)) (q (w 0x15f42c8450d807e 0x66c4ee819c8a1f 0x186e119854c8c07 0x194e163814104c5) (w 0x1ada27fc2cb09fd 0xb0c287467d9102 0x1ab611788b08d2f 0x67a35fc18b09d1))) (q (q (w 0x1b0a362c01d0046 0xbcc43746d38526 0x4dc16382628dd3 0x1bfe03f80508deb) (w 0xca4196860d024d 0x89410e85f6824f 0x1c4e1bc85208e0f 0x16c22b6c2c50ad9)) (q (w 0x14323dac11d0762 0xd40cd40398072 0xe601c84030076 0x1334286c02d13bd) (w 0x20e605784029063 0x21be19780570699 0x752442c0af1169 0x13c3d541d5809e))))) (q (q (q (q (w 0xb9e02782e68f57 0x1f7a169c04f05a5 0x13c0f747df809e 0x1dce027877283df) (w 0xb42174c04f05d1 0x13c44142d1809e 0x1c3e027870e9107 0x4a006c04f0019)) (q (w 0x13c00b4013809e 0x1b3e02786ce802f 0x2432458c04f121d 0x13c2d048b5809e) (w 0x237602789e68b43 0x1f52108c04f0421 0x13c3de47d5809e 0x15340fd8532809f))) (q (q (w 0x7840a347bd8a8e 0xc1c05180b291db 0x242605a862e91fb 0x1a92469c57d11a5) (w 0x3431e467d8cfa 0x243e13c8198921b 0x14a248cc2e30bf5 0x4042d1838d147a)) (q (w 0x3400b86369237 0x274600b862e9337 0xb644eec5811235 0x5c009863893bf) (w 0x15742d449e1801a 0x279e12189f493c7 0x5c486c0131219 0x15602a834e93ff)))) (q (q (q (w 0x2f4027c2f1009d 0xd4c1aa84689403 0x3400b862286ab 0x292617981d49477) (w 0xca4f2c8df13c9 0xb242ca4a5580de 0x29762a9825c94b7 0x27424dbc4f1136d)) (q (w 0xbf24e8c00d0026 0x299612e8a3103b2 0x29c616082c70bf5 0x100a53aca5d0b25) (w 0x85408e4a79865e 0x260e179898294f7 0x168c03a80770a51 0xbcc50245298202))) (q (q (w 0x29f64c18882940b 0x12fa53cc0b114f1 0x8d404b4a7f8a26 0x3f4080810305a6) (w 0x20404b4a8180de 0x2a160c082149507 0x7523b1c0c10ec5 0x40407f807501d6)) (q (w 0x2a142d84a8785a6 0x2f41788751023a 0x512542c2970b02 0x5442944a898bc6) (w 0xb6413682730ac2 0x5ec04280509517 0x251e2418946951b 0x18f2108c0e90421)))))) (q (q (q (q (q (w 0x120c51a4a8f81d2 0x11f451a4a9188fa 0x275e12a89d69527 0x1f54502855d1441) (w 0xb8c3cc4a9583aa 0x28ea54bc533136a 0x4c4cd4a3b8026 0x2a66298854a9337)) (q (w 0x2a6e171821f0601 0xb4c42fc85f03a9 0x2a7e0fe8174953b 0x1772550c999110a) (w 0x2a2c0a4807d0ac2 0x1c84139810104da 0x1c860c082868bbb 0x84250bc063142d))) (q (q (w 0x18c0db4211816a 0x54108417b82f6 0x100c01a834c8423 0x77c0a24a8b865e) (w 0xd2a0efc26104be 0x284c274426186e2 0x228a509c4f306e3 0x1d2a551c01d004a)) (q (w 0x5343f8474b8b66 0x2d405d86da8fe3 0xf341e786b2954b 0x7542df88aa954f) (w 0x1f6608f87d89157 0x128a554c4770d65 0x11e4368859d06fe 0x2aae23e86b28da3)))) (q (q (q (w 0x18da466c0611199 0x5c42e44aad816a 0x18ba38cc71906b2 0x1892557c06900c6) (w 0xe142954ab1816a 0x2ad62658ab38992 0x75255bc7df04e5 0x5240ea4ab983ee)) (q (w 0x2aee1368273049e 0x8dc4664abd8fbe 0x14c40b784d4919b 0x135628c8a5e82df) (w 0x5a52fc0b50c79 0x152222bc44708ae 0x16c255fc54d072e 0x14d43374ac18a76))) (q (q (w 0x2aa62368aa88cdf 0x2432555c4831555 0x2422223c44708ae 0x2ec55644578176) (w 0x10be170842e9213 0x6ec0c8c2030321 0xbac2e2490d837e 0x2ab6176828e8b8b)) (q (w 0x3f2561c4790941 0xbc42034ac581da 0x2b1e2f68a44880f 0x752446c11f1119) (w 0x512564c237046a 0x17942e74acb8b32 0x2b3e3f984ec959b 0x24624b0c23312c1))))) (q (q (q (q (w 0xbcc3e2491985c2 0x2a044844ad18a6e 0x1292569c06b0cc6 0xbec2a644a5884a) (w 0x11f4241899a95ab 0x2b5e1e3886a9337 0x16042d583ad1149 0x2b665088926914b)) (q (w 0x142c0cf85ed0e0d 0x1c1e0f5815c8a17 0x13a2042c08503a9 0x14dc2734adb8096) (w 0x7523eac1d50faa 0x1c0ae41298252 0xbae1758a4895bb 0x3ea524c0bd01bd))) (q (q (w 0x14f43e241f583ea 0x26410382388a7b 0xa6443e4207813e 0x1494174812895bf) (w 0x11842ce41298b46 0x11f451d4ae18a46 0x14f6452853c95c7 0x270a452c1871559)) (q (w 0x11542374aad868e 0x10942dc84a7094a 0x2b9629b883a88ab 0x1fea0d9c52f0365) (w 0x29ee17880bd14f6 0x672573c13704b9 0x17c36d4ae980ae 0x21c6126887095d7)))) (q (q (q (w 0x24223b1c2970ec5 0xa5c47a4909817a 0x1e16241878491eb 0x2802059c3070165) (w 0x1f7c4554a01852e 0x2af638f8abc9157 0xb9a135c26b1575 0xc3409342e78e3e)) (q (w 0xc3628084d4824f 0x17720d9c5030365 0xc55044d585b2 0x2a060058a808bbb) (w 0x131447980071271 0x15842d1856707ea 0xb64139845f04da 0x49e2828126898b))) (q (q (w 0x4a2479c0bd15a5 0x16451b412985a6 0xb7c5294939877e 0x2a862b0828e946f) (w 0x24e61a589390699 0x4620d0c1a10a65 0x5ac3e44abb81da 0x120c1798ac095a7)) (q (w 0x2bb603280de9583 0x12bc27785351285 0x2bc624189fe95df 0x2bce114821f0bf9) (w 0xa22135c2d104d5 0xa5c02742d18aca 0x2f414b82d0809f 0x159412987d485a3))))))) (q (q (q (q (q (q (w 0x2bd60c082e9050e 0x246252fc0bb14bd 0xf8c40546098c12 0x98c0a1868a9017) (w 0x26ec23746538ca6 0xf3424f4af78942 0x22e61e288b895f3 0x142a57dc977045e)) (q (w 0x61c0ea450b8072 0x40c46e809895fb 0x4ec2e34aff81da 0x2c0e041811c9603) (w 0xe8404e4b0588ee 0x1332583c083023a 0x1532584c523063e 0x752585c1e103b2))) (q (q (w 0x1e455c4b0d840a 0x3fc0808a7101d6 0x2a0255cc01b0b8e 0xc443654a8180ce) (w 0x1bc57f46cb862a 0x2c3e079809695ff 0x222c1ed897f0c21 0xdec192488b8802)) (q (w 0x2c4e03086fe9623 0x2c561748253051d 0x272e15f82fb1395 0x2c413f803f0809) (w 0x2c6622f86d4962f 0xc3a58dc22d033d 0xc7c1b58013002e 0xc4c1fa4b1d8646)))) (q (q (q (w 0x4c00688b5002e 0x181418e4b1f86d6 0x160c1f084389643 0x4dc091458388be) (w 0x267436b4123827a 0x48a36bc5b9083e 0x85a091c3070486 0x5f411a808105e6)) (q (w 0x1fea591ca870a6e 0x116c4ff4b258a5a 0xbc0158098964f 0x4841e480549653) (w 0x175c2de85e1065e 0x15618380ab0baa 0xd122ebc3db0801 0xf745354345860e))) (q (q (w 0x101401d87c88bc3 0x1002535c32f00ae 0x23f61a288fd07ba 0x2c8a595c0a30689) (w 0xed43db4b2d88be 0x16742538511165f 0x204c1d7849e8b3b 0xbc19188dd163e)) (q (w 0xfc41f083f70642 0xac52448dd8842 0x8bc11986429493 0xa5c05b89d6963f) (w 0x13b41d8805093af 0x1fc04c4b31866e 0x232605888c89667 0x270259ac1810fa5))))) (q (q (q (q (w 0x6c43cf49c1853e 0x1b141a241b18ef6 0x2cde121877a8d8b 0x70a59cc2bf0ef5) (w 0xc5c47341c39416 0x2cee1f085689417 0x2cf6098813306d6 0x2cfe2c082f30b41)) (q (w 0x13a25a0c29f1301 0x125c3784b438f52 0x125e352868f0dde 0x28d2332c3170cc9) (w 0xeca224c44908b6 0x108432c43418682 0x2d1e2108124968b 0x6245a4c33709d9))) (q (q (w 0xf6449145398a72 0x11442c086d09697 0xdae1b583128da3 0x2262337c4750cdd) (w 0x2c6a5a6c48308fa 0xcb41854b1b80b6 0x2d3e29d85ae8617 0x2d461e2832d0ed5)) (q (w 0x8e25a9c5e10689 0xf144334b5583ce 0x2c5c580825c90cf 0x2c0648c85e10486) (w 0x2c06580824315cd 0x51a5abc2010bfd 0x17dc0cc85e7003e 0x2d66298816b14b2)))) (q (q (q (w 0xc0c17f82291231 0x2894029886685ff 0x2b0427282031022 0xcb4349853713fa) (w 0x219e0408485064e 0xfd434980ad1695 0x118c18b8a05023a 0xf14433876b0696)) (q (w 0xb4c179808109fa 0x190c22f865b0a52 0x219e2b585811412 0x277a0c2c1850dfd) (w 0x23a445f49df88be 0x2d2e02f80dc91d3 0x2d6e02c831b1145 0x246a5aec18713f9))) (q (q (w 0x91c1a2491b88be 0xc242f0839496bf 0xe5439a8b16872b 0x2d862f083090b92) (w 0x2d8e29783310e8d 0x5dc2ad84b50331 0x17cc2f88b610552 0xcb4299862b0c66)) (q (w 0xffc200803d16b6 0x1edc17e85170402 0x10b411789cb1386 0xc1c2c488bf07b6) (w 0x123c21d84930b02 0xf41bc87b6807b 0x219c1e286ad091e 0xffc1ee85c8807b)))))) (q (q (q (q (q (w 0x270c1cd8a6b16b6 0x162424784430c32 0xedc1ab8353060e 0xbf201ec867007a) (w 0x14b42c089cb08b2 0x125411789c308be 0x118c1838589117e 0xf4356846508ce)) (q (w 0x14543db417790ce 0x246a0bbc86702ee 0x160440382a9857e 0xf40bb848b10ce) (w 0x5de1ee8402807b 0xcb435c8b5d0df5 0x1bf43b58b01064e 0xbcc17e87e10d9a))) (q (q (w 0x28cc54382bf0a5a 0x13f4353891b078a 0x8bc339845f13be 0x1604504864f10ce) (w 0x13ea01ec03d0ad6 0x4d426684cf095e 0x15340cf83170a22 0xe6e118805b10d6)) (q (w 0x752216c5bd0c09 0x1444292854712de 0x1a4a25ac581140a 0x190c1968a87140a) (w 0xdd43db834b0cb6 0x133e21d858106f2 0x133c45f85030c4d 0xc1c2c483c5092a)))) (q (q (q (w 0x1e44231846708ca 0xf425985811412 0x17c65028a9c899f 0x20441fa80651361) (w 0x11f40c48203163a 0x12bc5028a211582 0x1dac193832d0d26 0x73c0408581078a)) (q (w 0x190c22f8a87038a 0x47c01e84850cb6 0x15c2de4189899e 0xffc1a7802107ba) (w 0x110c1948a390c2e 0x243c1724443917e 0x180438981c103c2 0x14cc31586330c26))) (q (q (w 0xf6c10084010e2e 0x272c22182fd06ae 0x123c3db843b06f2 0xc1c2c483c51466) (w 0x6243568581045e 0x62601e84b3099e 0x248c31183d91315 0x47434980ad0176)) (q (w 0x2a1c04082f3140a 0x160432d86430422 0x14b422c41c188be 0x8bc4e189cb05fa) (w 0x1604231845f0382 0x133c08f81890916 0xca4445403d807a 0x70655183448313))))) (q (q (q (q (w 0x10ec3bf85811395 0x2c8c44441e1891e 0x1352172c65f0c8a 0xb9617283578536) (w 0x1dac19781c103c2 0xf14247843b0bc2 0x7063c8811f007a 0x198c3238b230d75)) (q (w 0x26420f0c03d052e 0xccc00c444391e6 0x191c32880bd13ae 0x123c21d8a170886) (w 0xcb40f0811f078a 0x123c21d803d0ed6 0x1e440e0811f078a 0x4bc51580188383))) (q (q (w 0x540058011025a 0x436057810c8033 0x786281875b0e09 0x9fc17182e11485) (w 0x2a2c1fe84438e76 0xc642aa84ab0696 0x119c0d288bf115a 0x116624a824308ca)) (q (w 0x2cb41a5832d0df5 0x282445f864f06ea 0x64c2c484590ce6 0x11942338307007a) (w 0x233c24a85810382 0xa6c2624459878a 0x9f42e98918899f 0x29e41fe822900ba)))) (q (q (q (w 0x7c2ab834b0a9a 0x22b418c837912fe 0x162447488bf109e 0x12542328467060e) (w 0xf1450488cf078a 0x160401e81c10326 0x16f626786a689ab 0x116622c803d09aa)) (q (w 0xd3c1a580210639 0xcb44da827e89ab 0x18ac31384d507fa 0x119c52285f90c0e) (w 0x17ca300c3c508ca 0x14cc39d862b05c2 0x87c11483fd065a 0xdd42a3854d0696))) (q (q (w 0x90c233860106f2 0xf142598495119e 0x70422c83070b12 0xdd4172834a8453) (w 0x10ec1838589117e 0x8a450488cf092a 0xf40e0846708ca 0x22ca114c3c50b02)) (q (w 0x14c41a788ad158e 0xcb43ad88790956 0x29ec35d42e5878a 0x118c18381e105ca) (w 0x198c543864683c3 0x14542a38b2505cb 0xf1424a843b0b02 0x16240f08a05117e)))))))) (q (q (q (q (q (q (q (w 0x118c183803d0326 0x8a40e0846508ce 0x233c24a85811412 0x60453d41e1878a) (w 0x78435c82f10fa6 0x8a40e08463007a 0x181c52241e18b02 0xd2c1ba837989aa)) (q (w 0x1aec50282e488b3 0x11641968a850b02 0x282424a88cf0876 0xf142c084b3060e) (w 0x8a40f081c108c6 0x4340bb41e1807a 0xc6c18c8a450b86 0x5de19681710696))) (q (q (w 0x17ac29688a90bf1 0x7f416f81750b62 0xff4197827f04fa 0x1cea114c8cf08c6) (w 0x2914306810d1232 0x8a41a5831b0632 0x64c0d288cf02ee 0x11942338307007a)) (q (w 0x16040e081e10916 0x2c3c3c243198486 0x2a1c44c8081046a 0x117c2c1891b00d6) (w 0x18041b6811f0c9e 0x90c18c86fd0ce6 0x118c183803d0b12 0xc662c081e10382)))) (q (q (q (w 0xc6c1a8801f0979 0xcbc11485c30aae 0x1fd2114c5ed0bba 0x43422cca79006e) (w 0xd2c1a7831b00ba 0x8a618385d10452 0x18b452285150f79 0x64c46781770452)) (q (w 0x122c2328467060e 0x47c01e81c10b02 0xf418c85bd03c2 0xc661ee88388453) (w 0x12f61968171068a 0x1742e783190009 0xc9c1fe8b42800b 0x17456681de8633))) (q (q (w 0xd2c1a78021097a 0x77e121832d02e2 0x2c1c10b80ad0f51 0xbcc04082350a76) (w 0x160c1b68a8713c2 0x1c144f6860108be 0xc1c2c486770ca2 0x4b425a451588c6)) (q (w 0xd2c18b89b7098e 0x145425784f10632 0x64c121811f03be 0x7842458463007a) (w 0x77e11484b30382 0xd2c1a780210009 0x16183832d02e2 0x197c3228b230d51))))) (q (q (q (q (w 0x47c002845f06ae 0x122c01e819303be 0x2cd20efc1c103c2 0x23cc374422985e2) (w 0x117c542864705ca 0x704231803d023e 0xbfa01ec1df03c2 0x120e0c60d14e2)) (q (w 0x119c45f41df878a 0xdec26341e188ca 0x2a72172c3d106fe 0x4ec059431988be) (w 0x15541ee88df04ba 0x4ee38b872d0ab2 0x4fc0b6871d0ef5 0x1fa425585110a2e))) (q (q (w 0x1bcc36486ef092e 0x4fe352868f0de2 0xb8c17080590245 0x294c52c89990332) (w 0x118c53d416d82d6 0x10d451a413b8276 0x4a407f8a7b1582 0x4ec15f85a30a46)) (q (w 0x5b435b85810ce2 0xf437986f1045e 0x1a3c352813f08be 0x1c5a09dc03d0b02) (w 0x93444d83d914e6 0x19e43ad86b70a5a 0x160437884b10dde 0x109c0418b1c827f)))) (q (q (q (w 0x2b416f8463023a 0x9ec38b84cb08d2 0x4d4326861d04fe 0x170c2ab85550952) (w 0x664297805b00b2 0x29640b8899909ae 0xcb4364816b107a 0x96c01e867d045e)) (q (w 0x1bc4347813b027e 0x4ee2b584fb007a 0x2d1451d413f8da2 0x11444ea8523168e) (w 0x10842c0859c82db 0x4ec09f816d08a2 0x1b5209dc13b0b6a 0x207209fc4510b6a))) (q (q (w 0x1f920b6c5b5167e 0x2b04549435787c2 0xdfe2c086710252 0xa3a066c0cd051d) (w 0x22ec49144278086 0x8cc2a18004886b 0xf6c4bf835888d3 0x9e417089230bfa)) (q (w 0x122c15482fc8917 0xc1c3ad887908d2 0x12ac0b78b630de6 0xf43778243034a) (w 0x133c352416f8326 0x5be01e858102de 0x16c405684630e59 0x14b40b182f1051a)))))) (q (q (q (q (q (w 0x1604377875b10f2 0x5bc35b8297007a 0x24fa0b7c13b007a 0x24642fb85c7021a) (w 0x108409f446985c2 0x12f20b7c16f0917 0x90c3bf825d0046 0xed450e864c892f)) (q (w 0x14942a68875153a 0xafc17a871b0a22 0xf4338845f092e 0x1334191863a85eb) (w 0xb440a685251012 0x1d8c2c086711402 0xb7c17a86b705a3 0x286a17ac581007a))) (q (q (w 0x2a740358b13122e 0x148c292807d0c76 0x1c6c55c87fd0202 0x299405682bf08be) (w 0x22140b8843502c6 0x12cc0c982430f32 0x125e01e86710de6 0x125c35b82f105a1)) (q (w 0xf4183858105ea 0x2542168c13b02de 0x10845a38b45163a 0x125e22882f58b6a) (w 0x1362168c16f05a2 0x5ea25ac78104f2 0xc8c2d8863b0412 0x112451a83f508fa)))) (q (q (q (w 0x15842b382f31582 0x21a4584826f04d6 0x1a941ea81510536 0x4ec0b782d10ce2) (w 0x4ee0b78497007a 0xf409d848b0de1 0x128c1d189e082df 0x11e459f87e50b5e)) (q (w 0x148c2da867702da 0x1bc4228816f13aa 0x97209dc03d0276 0x1bbc09e82430552) (w 0x277c352416d807a 0xf4347858102da 0x2f415481b082db 0x8bc2c086ef05e2))) (q (q (w 0x1a3c0b6867d0d6e 0x8a435b416d807a 0x118c2f0805482df 0x1dfc12e8a050286) (w 0x8cc15f82d30606 0x90c596864d1236 0x1a94377816d0ce2 0x15609d803d0b02)) (q (w 0x5ba0bdc1890809 0x4ec01e816d00aa 0x156245816d099e 0x1b12066c18b0199) (w 0x2a720b6c2431192 0x118c50282d312da 0x1604338816d0bc2 0x3b45608a3482db))))) (q (q (q (q (w 0x2c2429280ff153a 0x1d6415f81350b46 0x154257816d0efe 0xf409d85810ce2) (w 0x17c498416d88be 0x159c18f83f482df 0x4a450288a506fe 0x5b435b8671017a)) (q (w 0x15434786a5045e 0x4a609d803d0b02 0x4a20b6c4830b61 0x2a442f8412988be) (w 0x160438d85230a4a 0x154094867105b2 0x4a622f803d0276 0x73c01e86710631))) (q (q (w 0x1fc401e86710faa 0x4ec02a84af09e2 0x125c02a403d8252 0x4a60ad8a6880ab) (w 0x1d3a01ec0550079 0x19e438440558846 0xf409dc7010d32 0x16cc09d41899042)) (q (w 0x61209dc03d0312 0xca0c2c0bd00be 0x61436d832100ca 0x57c08a833b01e6) (w 0xb6c04082f31582 0x1604404867f05a6 0x2aac48d80bd0962 0x201c08f865514f6)))) (q (q (q (w 0x160447185110e3a 0x1a64384813d07f2 0x1b0401e86af0e02 0x4ec02a803d0dee) (w 0x1d9c02ac48b09f2 0x220433c86c08277 0xf402a87010d32 0x4ea02ac13b0b66)) (q (w 0xf402a87090b66 0x1c6c28887b680ab 0xf437b83c505b2 0x4ee01e86990b02) (w 0x90c2c08b391235 0x57e01e87010d82 0x14dc0c3872f1149 0x160405e891b05a6))) (q (q (w 0x13f409d86af02be 0xf434c867f00aa 0x8bc46388a28277 0x108c58c415f878a) (w 0x4ee09d85b30276 0x1520c2c05301cd 0x4ea02ac13b0dae 0x4ee09d85b50da2)) (q (w 0x50c2f982c104b9 0x6940ba8a270bd6 0x1e64442827d0162 0xf1446741438486) (w 0xa342d3857282eb 0x5c49241898e5e 0x11ec207800d0026 0xf7c20b83f10706))))))) (q (q (q (q (q (q (w 0x134a0d8c4ad0c3e 0x1c42114c5050a06 0x9ae28385010f4e 0xaa628085070f4d) (w 0xb461ef84150815 0x23aa16dc41d13a5 0x11dc57c431982ca 0x4c409985688677)) (q (w 0x13b40978afc86ff 0x4c19f4415895e 0xe8c1e84449873e 0x112c1ab44778b62) (w 0x125e48c82fc86af 0x1392251c5810b45 0xfba256c4af09de 0x2b9a258cb1d089e))) (q (q (w 0x2d4c47e44bd859a 0x141621e8358899f 0x102e18883130815 0xe6a28ac73f0c69) (w 0x18a4290439b8792 0x13bc26545178bfa 0x15f42bd830c8a43 0x1e0445784048a87)) (q (w 0x167649b875c8ae7 0x6ec47a80690d95 0x169e4eb82970302 0x16f623f847b13fd) (w 0x8ea2e7c03d0d45 0x71c0dc890d00d6 0x734097812d0022 0x86411980188477)))) (q (q (q (w 0x19cc2778ab48033 0x4b40e3858912fa 0xf7c1bf45d18266 0x177614e871e86ff) (w 0x19fc2ee8a530c79 0x17b6008800b002a 0x136229ec5b30a79 0x163a0e1c32d0386)) (q (w 0x1641868719087e 0x19c438b87c908ca 0x16dc297854f0aaa 0x70c4cc84d909ae) (w 0xb8429e8683065a 0x5ac2f682df05c6 0x134433d8667039a 0x70e33f873f0cda))) (q (q (w 0x24bc33885b71319 0x1a0c16f875b0a5a 0x13440e682df0a7a 0x1a0c2d98b40839b) (w 0x13d431281cd0352 0x196c14f80190476 0x1cfc33682750386 0x5426885dd0c7a)) (q (w 0x6633f800b0022 0x4c400c84070c6d 0x5400580110cfe 0x4bc0088a128033) (w 0x13bc3a741c38266 0x1744341842300aa 0x6433b81c30c46 0x1cfc33685dd0c7a))))) (q (q (q (q (w 0x4400580150cfe 0x70e2c0837e8033 0x4cc097801106e1 0x8ee33b873f039b) (w 0x197a1bfc45307dd 0x4c415f82c904e2 0x7e41864407825a 0xbf43fd863704f6)) (q (w 0x15e42bd85b105be 0x23642c985950aa6 0x5401e86830cce 0xffa26bc00b0022) (w 0x982214c3db0852 0x76c4fd426186ea 0x88c32d84f10c4a 0x1834008800b002a))) (q (q (w 0x13520edc67b0cce 0x143c111c5130a8a 0x181c20382fd03b6 0x10a433382610c22) (w 0x4cc33b84ed064e 0x19ec01e8683025e 0x18dc05e89cc89b3 0x2c098801505c2)) (q (w 0x241a098c12f0022 0x47405684050912 0xc0c1c8867b0cce 0x136416f813103b6) (w 0xeac26b842904c2 0x4bc2768327074e 0x1a0c20386770266 0x2b3c11d8391007a)))) (q (q (q (w 0x19dc099812f0cda 0xb42097c73f0022 0x13c4339413188e2 0x270c2a3865b0a26) (w 0x4c433883c505a3 0x70c34141318a5a 0x4bc00889450262 0x2cf2098c6770476)) (q (w 0x133458e831f0b0a 0x188c11785490a22 0x44005801509e2 0x76a0e1c133025a) (w 0x21142a4850f0af6 0xee40e186250a26 0x5429a82d1077e 0x101c29680110016))) (q (q (w 0x4c4336803d0d06 0x4be33b823b025e 0x1652098c22f1295 0x13220e1c3f70876) (w 0x1a0a0edc133025a 0x279211dc03d0a26 0x18442f78139021a 0xffc1ce860d0eba)) (q (w 0xc6c2a8857b1246 0x239c2c8850f0976 0x21e449b81ff0476 0x19ec33384ab0eb6) (w 0xf43418407065a 0x132c18f852a8477 0x71c11d867303b6 0x71e01e8133025a)))))) (q (q (q (q (q (w 0x181426a83c5120d 0x1a041ff839d0bea 0x153c2a8857b04c2 0x19ec33385910b2a) (w 0x76e01e8683065a 0x118c3388421093d 0x164c1ff843b090e 0xed4269854f0aaa)) (q (w 0x144426683170696 0x4cc096840703b6 0xcb401e86830ce6 0x133418b834b0a7e) (w 0x4b433981db0a22 0x1a0c203832d0266 0x4b600c812f007a 0x71c09684b309ed))) (q (q (w 0x6409784d10ad6 0xc5c25b81c28033 0x4be1c18324825b 0x4400580150a29) (w 0x168c291866a8017 0x64005401188c2 0x6618b87288017 0x16bc2dd85810b61)) (q (w 0x70e50a84ec8267 0x71e2888b1d0999 0x163a0edc43d1241 0xdf4250423b8c82) (w 0x107c2298ac285a3 0x120450743258b6e 0xe7600583130622 0x3ea203c41707e5)))) (q (q (q (w 0x50452e441f80ea 0x27da15dc2bb059a 0xb36005830f0626 0x28f426681eb106d) (w 0x1186279880e8853 0xffa269c29f13a5 0xfda26bc3db1252 0x10ec21e8a350842)) (q (w 0xdfe210837e89b3 0x13ce1e28465091d 0xc3c26c837f146a 0x23fc01e862f0626) (w 0xda41ae8363073a 0xdfe16686db0016 0xc3410e8a230331 0x156c27882a70c46))) (q (q (w 0xcb41fd81270c72 0x1334303813509aa 0x14642338a4503de 0x163c24788990a22) (w 0x188418a88270b26 0xf4317830f060a 0xd741b1839d11fe 0xb3436d800b06d2)) (q (w 0xc3c3d183c506fe 0xfba153c00b0626 0xc4c1538a350842 0xc3c1b4835d06c6) (w 0xa9c51a84530016 0x2c1b4835d06c6 0x22640d384cc854f 0xc542ca85110a26))))) (q (q (q (q (w 0x18bc1538553061e 0x23fc16686db007a 0xda41ae8363073a 0xf431782c90016) (w 0xe7447f82cd0db6 0x2c1b4835d06c6 0xdfe2108a56834f 0x22aa26cc58b15a9)) (q (w 0x22640fb84cd02ae 0x165428885130a86 0x1254247846709b2 0xfcc2108a35078a) (w 0xc1418a81a70c7a 0x18bc1538313061e 0x23fc16686db007a 0xda41ae8363073a))) (q (q (w 0xc3c18987a30016 0x154420141a78016 0x15a421b8016854f 0xae2166c4af066a) (w 0x2cea182c9c507c6 0x30431a43158b0a 0x17c31a435d816e 0x1a431a443780ca)) (q (w 0x68c470451580c6 0x130c1f941a38956 0x14f613984c38706 0x15c229fc11f1055) (w 0x1ce42af838512a6 0x27da2a2c3f107ee 0x1252097c423025e 0xe9404b4571887e)))) (q (q (q (w 0xb243d7458b813e 0x177611781a88ba3 0x101a2f6c3df080d 0x2c72203c3df0062) (w 0x24442078431074e 0x2b6c49345f187be 0x1174225800c8bf3 0x78c0ee83028c03)) (q (w 0x78e1f183f283bb 0x402302c0e901f9 0x37a158c0fd0562 0x184e02981971002) (w 0x37a18ec36f0639 0x259c02f82a10d8e 0x1486257852086df 0x269230bc44b07e1))) (q (q (w 0x108c070461d8a9e 0x12b2313c2990c43 0x1be219ec4af067a 0x2242256c9d31292) (w 0x259c07383f10056 0x103a314c45306fe 0xdf44ff440f8172 0x267a316c4310742)) (q (w 0x2bdc22a4633863e 0x115621185b908a2 0x114c319846f0941 0x2cbc3bb446f884a) (w 0x1ac423786a70a26 0x218c3a6842508aa 0xf344ff44558ad6 0x177c090446f879e)))))))))) (q (q (q (q (w 0x16dc22a45b98be6 0x18e63ec864488ab 0xeac1cf86419026 0x25d429a84ea8cc7) (w 0x199c56b86448ccf 0x27fc33186850d4a 0x10ec2258317005e 0x1a941f883f30706)) (q (w 0x297c00389c108aa 0x205c06a84231392 0x17e4508820c8cc7 0x2724331856307be) (w 0x108c4e084550d4a 0x18e2106ca5f000e 0xeac1cf8639905a 0x1a9421d80070fe6))) (q (q (w 0xebc31c466388aa 0x1a9427688610b62 0x18b423b43af88aa 0x14d427683af10c2) (w 0xebe21d845506b6 0x21842d881110c81 0x285422a86a509da 0xebc4ff838b06fa)) (q (w 0x15435885130cc6 0x1a8c2af856307c2 0x108c4e085ed07e6 0xf1427786a714be) (w 0x10ec22a86a5041a 0x11de2898546875f 0xf4421984310c1d 0xbc01583211162)))) (q (q (q (w 0x215c3228a5f07d6 0x1ac423b852d0d0a 0xc5c21189c100aa 0x115435283c5075e) (w 0xfae10684ef0d4e 0x120c307c9e309d9 0x39c14c856f12ea 0xbc015800707d6)) (q (w 0x1a1442b864514be 0x15435884770a5a 0xc5c21189c10d46 0x115435283c5075e) (w 0xae10684ef0d4e 0x1fcc48b83ab1059 0x115442b86450056 0x1c21189c10d0a))) (w 0x297c1d78321062e 0x2b817e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3800421136335905292304),(5,163),(6,119860593524869),(8,139104999809212),(9,119860593524871),(11,119860593524883),(12,108308808261640),(21,9187519001729394991156),(28,391858250309730311),(30,16979533911),(35,792725353370058887),(39,824253301151514774),(66,837764099563708551),(69,131401304367238),(89,243207025469734916),(102,1040435979809603719),(114,563003284902903825),(131,122610311684236),(134,14647106643980540108804),(137,680104023785398342),(145,17614035657403322253988199937570127876),(146,1153045214430691535),(147,3689794720588882346055),(148,1062975421308903557),(149,59928753053704),(150,7969556445325915815973),(151,136904500199556),(152,68726859538473),(153,1117023564505792702),(157,139103523110999),(159,139103523578072),(161,17614340000019892293831591029203386408),(162,10773348923201055662084),(163,10773348927599370608644),(174,810742502202318980),(175,55531847098376),(176,1026915284316102788),(179,56631425884201),(182,137454927077566),(183,96766755176583),(184,56630687752199),(185,262460819745340580137078677510),(186,876641),(187,2150190464164125894784522895507511),(189,32040260885476760617140228),(194,14497021961),(196,616564265784881550394473627798),(198,4161241129),(199,12684083248),(200,1035927981732978822),(202,279256165937225769),(208,33551602663459632861003820),(209,56631627210784),(210,55528894382125),(211,9798992004),(212,68723637919792),(213,14610298722576773791788),(215,309517049676330112222436499502),(216,16711868566),(217,33551491928950896100589612),(224,2150158270771006118240178770657312),(225,8523413684432390684752),(227,8449626719135353569389),(229,13221568582),(230,127558852722851),(232,2287666511357753499685),(233,17614238573116594006839822205619388460),(234,102266259734690),(237,68726725288027),(238,7315234848),(239,3800466176180469694480),(240,307041169856090339245495517250),(241,14497120403),(247,9298203974172413624516),(250,130304745775258),(259,7674620246167789863048),(264,14899970195),(266,16040902799),(273,11954053169645695320113),(275,32988368994321),(276,7181492294),(285,69219341984054532276961372),(286,11879645328),(287,15034097808),(300,837769598330101906),(304,6241755206),(309,16912310325),(322,56628540153892),(328,53330475032593),(338,33539064520742),(339,67625804152854),(340,8389484597),(344,1135028064457425036),(348,124258908332187),(349,68726255165485),(350,16913375373),(358,4685803659969039927738732335292563),(360,9445746397715736699085),(361,139100905914530),(363,13355319364),(365,139104932782264),(370,8560320698775747829966),(371,101167352160406),(372,105015642783906),(373,12819202210),(378,139103590686940),(383,1819512527600934944),(386,1017916332270862483),(387,67),(388,6308945987),(389,114905878028356),(390,37782953658532082238308398),(391,887298196832829572),(392,896305396087570564),(393,950348591616016516),(394,15168397490),(396,2150098843603716459575852614696964),(398,1459221260285812740),(402,2040033),(409,101166412382341),(413,1013430876934627473),(414,1121527164670107877),(415,126457663250566),(416,589328980125787105439928926342),(418,11546080100356),(426,192420978090061),(427,219),(428,15053020595190753755202),(430,963870935705747542),(432,17614319690372888063741565640026431525),(433,932334193106534532),(435,6375989296),(436,986377388634980484),(437,65894242622850078675615876),(439,5030572431348823749998504605442180),(440,8560329705974331129990),(444,2150183035314890539879303909785666),(447,1843396),(449,14497235149),(457,463924644199129120),(458,15089860038491833032708),(461,1117018612943888401),(462,118207298977924),(480,15053020599039849799746),(481,441403896880578610),(490,125906229469331),(491,15302590611),(498,120411020517574),(515,136903627415685),(516,14966907031),(517,67103352950414751847989380),(519,972895731106496659),(521,121510397182038),(522,71939609694265668510605484),(525,1843415),(527,103365704106129),(531,7010587004608040738951),(532,1031448574247338157),(534,1463706163987136516),(535,262470492037476332793527459884),(538,463918594536169494),(539,963850594338021462),(540,1126021967399051474),(545,2150187974379776882291625731211270),(547,8302030241950336450612),(548,1035947775090065607),(554,136904298627124),(555,138548599619708),(556,391843405627465735),(560,16711999657),(564,144296839149656701945826493130459018575876),(565,1576312102623821902),(567,8302016732799110881332),(569,1044962122310688903),(571,68726859538512),(581,16980410593),(587,14905446626106859192364),(593,139104060407996),(594,1153058408905818320),(598,1121515066820100192),(600,69219305189674169667272909),(602,4058747614811174461495),(604,563003286044237904),(606,562979093835259945),(609,128107601871013),(610,16980050101),(615,423386195137970180),(617,139104932790441),(618,1459221260218761286),(619,563009333156831302),(620,563017578755629089),(624,1761476),(625,136904768676024),(633,53332488708183),(639,68727664844845),(642,1010196854899879905402200621122),(644,6510329948),(645,2150187984052253386399228927180808),(646,98967322140813),(647,68726724984891),(650,963863238788849750),(651,307042076882518952194490089516),(656,1121523316177797284),(660,9335178526562966798481),(661,138554371571884),(665,1648378493358686254),(668,1040455772629491847),(670,8597155631329501970613),(671,53330340814865),(673,4612240021110173220910),(674,1153060609539670232),(694,68723436593188),(696,563003285104599072),(697,9445858922276820926486),(698,140754200232117),(703,1837536825943212090),(705,16980361435),(709,932341889620869256),(715,8560320698774472663204),(716,1319612968828518444),(718,20771337619650807530179547996350693420),(719,68727664844853),(720,77380587633858430155210914),(723,8560329682331811217570),(732,32040076255883895471611920),(734,1004420928095289396),(735,138000387637410),(736,1751958533056086060),(737,1787965337157812228),(738,14899699862),(739,1823994134176776196),(740,1842008532686258180),(741,945855437886111891),(742,1193490186344906756),(743,1139528365549494324),(744,68723168157732),(745,3318025),(747,51683154124822),(748,3318037),(749,3350805),(750,68723637919785),(752,51682885427219),(754,3219749),(755,3252517),(758,16711868612),(760,4685803661782650067628055927636100),(761,1769972931565568044),(762,14352044320389790793794),(763,1783483730447679532),(764,70126220951332925597876375),(765,1819512527466643500),(766,1842030525603495980),(767,3910993502292410744876),(768,14832746629),(769,88255274414892394825711620),(770,14765154444),(771,3252549),(772,1463728157239992364),(774,14942340130748496445506),(775,9445804949459097403558),(776,14610298737421724516418),(777,7969241165312574136329),(778,3318111),(779,14698610898),(781,7248412689),(782,563017580164972605),(783,136903627759766),(784,16711614614),(785,756685010740740136),(786,1026900988382969956),(787,16711606422),(788,123709555146914),(790,1004424226965717044),(791,1134987379439861884),(793,125909182644429),(794,963850593599782998),(795,819735405523927094),(797,1008886589873487968),(798,810728206269186100),(799,139104932700348),(804,8449581671041633067068),(809,262473816140686350512724017158),(812,16980336856),(814,68726255394893),(816,8388976672),(818,887268506998317097),(820,454900949786730537),(823,139103724904655),(826,463901001544704022),(828,463926292795285545),(830,123151745204276),(832,60480052543575),(837,2150098844208105591415719610859524),(843,8389492795),(848,8412544059460740776073),(854,876585),(857,1117012568181407864),(863,8560329705973257527431),(867,887309742778802308),(871,123710025072775),(873,1135008823070654518),(875,139104932913377),(877,1116972980930379896),(879,972878686729871507),(890,29140078370836),(895,7305658333200229924999),(899,851279296895164548),(903,6789226075725002719382),(907,56631157776466),(909,139105000063164),(910,139105000063037),(912,8523251547150365376681),(913,11611185306),(914,108313439240333),(915,972895731106570438),(917,463909248217432086),(918,56631157776406),(920,140753462083795),(921,14765744344),(922,51682885394454),(923,16846127320),(925,34088551882774),(926,139104060448988),(927,215),(928,12617670796),(929,10134519894),(930,139104932954332),(931,60480052568134),(932,2535563673064743729522496907083842),(933,139104932823228),(934,101712879058984),(935,139104932921560),(936,101167352037526),(937,101167352135830),(938,34088820334630),(939,56631157776435),(941,60480052568151),(942,262470492037476332793191841836),(943,103366442524819),(944,14765719767),(946,68726255124497),(947,17181941941),(948,2150098843603384418180325745795078),(949,990843600907141190),(950,16712007861),(951,136901815623861),(952,101708449873960),(953,105015844151461),(954,14765555891),(956,60480052420678),(957,454896551270432809),(958,101166009729078),(959,32989040254996),(961,125908578615429),(962,13892968602),(963,136901613240372),(964,137997098647612),(965,53330340872209),(966,563000534983155732),(967,118753497579590),(968,6510329888),(969,90712930852902),(970,13221101638),(971,6510329873),(972,34088551882790),(973,140754468847838),(974,17614360195764021198591594200123359236),(975,454892702644117542),(976,15905456176),(978,67102393575601130919706694),(979,68727664902197),(981,9298203974172413624453),(982,68726255386672),(983,32989040255012),(984,11990861078954968186946),(985,68726255222820),(986,1126021966526398614),(987,7248412713),(988,101167217918013),(989,1126024165750956215),(991,1026920778988101686),(992,68723637919776),(993,936845491261546632),(994,140754468847806),(995,105011749494816),(996,2751774728),(997,6510133256),(998,30240126844950),(999,8389607469),(1000,1044962122512515238),(1003,136901480063140),(1004,6510313489),(1005,1040455772629680294),(1006,563009333827764284),(1007,103915996954786),(1009,1157562008733712484),(1011,1026924631305814181),(1012,55528894308390),(1013,101167217918125),(1014,8228040575630760312968),(1015,120958896709765),(1017,117661570228358),(1019,136904768684213),(1020,1044961022799282309),(1021,137454927200439),(1022,14765490323),(1023,936845491127328910),(1024,83016819294246),(1025,121502545084448),(1026,125908847100037),(1027,4026867744),(1028,137454121574547),(1029,11946606739),(1030,15973728443),(1031,16712007849),(1032,8265069183311872639112),(1033,936828446616682629),(1034,120958896939153),(1035,16712007864),(1036,16712007863),(1037,1076487317018214562),(1039,16980312211),(1041,139104932970718),(1042,14765744316),(1043,68727664844892),(1044,104463672172686),(1046,114358941237381),(1047,9298149908983565394060),(1048,71335072983970160288530573),(1049,4058770141607484596265),(1050,896317493198864519),(1053,8781695141208258961583),(1055,1499283),(1056,972878686729945221),(1057,131398552305702),(1058,68727664844860),(1059,1071983720074371111),(1060,1040455769877504071),(1061,4726373431238916359465472586301590),(1062,118761349783685),(1063,53331481591816),(1064,120960775692421),(1065,1121523316177961144),(1066,4563542024),(1067,4563738641),(1068,1040432681274720431),(1069,463918595072901142),(1070,846777897163235461),(1071,990895283792871586),(1072,105014636109975),(1074,9445804949457486725286),(1076,124806919266468),(1077,43985028849681),(1078,60480052453414),(1079,47833319546887),(1080,125906363785349),(1081,140754266480703),(1082,7248150545),(1083,120958896873605),(1084,56631627538470),(1085,97318457376933),(1086,14497022135),(1087,1153043558652370966),(1088,1499317),(1089,1153043562075881634),(1090,47832917008403),(1091,8389435409),(1092,1035926876180766772),(1094,6510067729),(1095,828761849185247365),(1097,990910676150042756),(1098,6752319061932744146996),(1099,824257697989820468),(1100,1026940575633997924),(1102,563005482785480745),(1103,860283745827127432),(1104,563009333827960868),(1105,6510116872),(1107,103366643876021),(1109,99517480665250),(1112,1026940576305135822),(1114,1026940575633998021),(1115,140754468659390),(1116,16039813168),(1118,999903580948406407),(1119,37480611536681379444654146),(1120,37480611545690227966836802),(1121,463924642386993193),(1122,138550612820022),(1124,391843407506776071),(1125,792728651904958600),(1126,95119098388615),(1128,125359091237052),(1129,563003834994483255),(1130,68725651243067),(1131,68725651120160),(1132,8389361723),(1133,563009333827960900),(1134,123709823262853),(1135,56631425687559),(1137,59380540940324),(1138,56631426277455),(1139,59380540940356),(1142,10773389486384832880644),(1143,14765711556),(1144,53331616120840),(1146,1044935730206638215),(1147,9298285049410932687038),(1148,91812442480648),(1149,8154384208672582598789),(1151,981902380337037398),(1152,53332488593440),(1153,68723436609568),(1154,125358822801540),(1156,10134519862),(1157,118761349234696),(1160,69823657410009289765077124),(1161,360322058741473302),(1162,1126021966526472382),(1163,123159329734855),(1164,1819512527802261548),(1165,139104999997628),(1166,138001058799780),(1167,8523368657784918950023),(1169,56630687973398),(1171,70126220951332925597876358),(1172,68726725271643),(1173,120960037912721),(1174,140754267521199),(1175,68726255525936),(1176,792713258406576263),(1177,110620808023233943598080039),(1178,98410451886118),(1179,68726255534157),(1180,2150158270770784766324540019195910),(1181,563017029805056045),(1182,56628540227631),(1184,68725651431484),(1185,1121527164670107874),(1187,9445858992104937078958),(1189,68726859538480),(1190,92369111253032),(1191,122601385640006),(1194,972878686729609349),(1195,68726255288380),(1196,9445858993754137485446),(1197,972878686864162951),(1198,68726255288373),(1199,118759605018757),(1200,7248551953),(1201,756687760258048040),(1202,118759605018759),(1203,14497022087),(1204,77380034145969475148890263),(1205,8412544059460740776068),(1206,9335178527112722612397),(1208,101165137272965),(1209,1121526065091354820),(1210,55012323650655255618715782),(1211,1121527164602982497),(1212,1153052361591742654),(1213,123315045764145496331927584),(1214,68726255165481),(1216,17181909176),(1217,140752387956886),(1218,15101296850),(1219,125906699329705),(1220,1013431976714764369),(1223,972895731106570390),(1225,139104932839614),(1226,68723033915428),(1227,1040450275608510671),(1228,47832447107091),(1229,122609238196278),(1230,1153058409308528856),(1232,122060287959238),(1233,999919528296767623),(1235,68726724976693),(1236,69218973049151613246545970),(1237,2072791),(1238,14496628871),(1239,140752589668560),(1241,14765719699),(1244,140751515803838),(1245,1153060607324987597),(1246,901137),(1247,138554371571901),(1248,136904701575337),(1249,7382630441),(1250,99516138307731),(1251,1802455),(1252,136904768684215),(1253,9335178522155524005921),(1254,100617260679318),(1255,116010759012502),(1256,1135026966690889852),(1257,139104932790456),(1258,16980476129),(1260,972885833756622981),(1261,11878776892),(1262,139103523537084),(1266,88859848212345678522023959),(1267,391858251249393671),(1268,8389115949),(1269,8449626711987856973988),(1271,1837536825943253050),(1272,563000534513369133),(1273,138551150149807),(1274,391858251249369095),(1275,16711827652),(1276,14315123789751604518916),(1278,1044962120431952038),(1279,981897982156111924),(1281,116010826244260),(1282,137454457438383),(1283,140754468659263),(1284,139104998924305),(1285,108309143937125),(1286,12147933331),(1292,16846127300),(1293,936844941103079560),(1295,123155436830816),(1296,69823804902881143901438114),(1298,15235514564),(1299,252559716987521837668862312452),(1300,90718098726972),(1302,1134986279256858705),(1303,1319590975911280644),(1304,2028404386586195586886435954900998),(1305,7382769712),(1306,1008926177124515936),(1307,860244157368016937),(1308,53332153065540),(1309,981897982156013608),(1310,15906603181),(1311,32040076413534073967444034),(1312,51682885648463),(1313,262474118076930293647676858374),(1314,119687567288493311217205314),(1315,454892702644117512),(1316,118760477745285),(1317,117661570228361),(1318,1463728156904374316),(1319,1071984270166999175),(1320,14496702599),(1322,882795696649994373),(1324,463901001410486280),(1325,68726725247029),(1326,67623992074276),(1327,98966181019700),(1328,463901001746030614),(1329,56630687957060),(1330,2028404387190916764624879892971526),(1331,1031414484353220741),(1334,14497022099),(1335,819750800968704151),(1336,1819512527668027438),(1338,563000534983155748),(1339,12282405028),(1341,137454390329527),(1342,1153043561941581974),(1343,68726255288356),(1344,9335043386133921800325),(1345,792729751416569992),(1347,1139531663682060433),(1348,14315123785353289572356),(1350,7305698876042572267655),(1351,810733154071511092),(1352,123160269258848),(1354,69823657328928554225049762),(1355,13503516617594357866549),(1356,56630217932847),(1357,3691372576),(1358,1139531663682142370),(1359,10847144917140509089798),(1360,1130507972356915350),(1362,136349576364152),(1363,9150598490336890331256),(1364,1117016417612955768),(1365,136354408792184),(1366,60477904592905),(1367,1135000024628928636),(1368,1026903737162039396),(1369,76170886956420411942076580),(1371,828761848916770978),(1373,122060489080982),(1374,101167217885353),(1375,7248404528),(1376,16778911919),(1377,140752589652184),(1378,14765744268),(1380,837766848812695697),(1381,262473513614020486333089488900),(1384,140754468790447),(1385,56628540153864),(1388,591805464999363113123472277638),(1390,810742502202318983),(1391,16711876791),(1392,1153060609606852813),(1393,1004415980292866088),(1394,1044962122512392367),(1396,26391030841351),(1397,9150242665829321703544),(1398,118757323317381),(1399,136904701681871),(1400,1004422577362731060),(1401,224857241894961),(1402,70126220762173494240026786),(1405,1121523316176986153),(1407,8301732974134400450693),(1409,999912929481638033),(1410,1013423728363749521),(1411,7637807827212045525128),(1412,1139536614974398628),(1413,5369077797),(1414,860289795288826018),(1416,125358352932996),(1418,6899906536868322492566),(1419,423386197420032007),(1421,2751758353),(1422,125908712800453),(1423,11275468849),(1424,1747451636101980164),(1427,9335047916675275325492),(1428,936857034120347781),(1429,12645793054724),(1432,69823804943402543954854023),(1433,936828446482432135),(1435,454896551404675113),(1439,1153060607593275554),(1444,8781690634858375987335),(1445,101165137272967),(1446,125359292514404),(1447,1153043564290621615),(1448,990848549380669527),(1450,103915728519336),(1451,4095654600562530762796),(1452,18445188631979568191954002848950616105),(1455,238718819206479876),(1457,56631627538511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2738947,get4 s2738947 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2738947 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b443082d709d9 0xc5c19089ff0a6a 0xfdc2af856307c2 0x297c1e2802b07e2) (w 0x108c22a86a51382 0xf6449186a88057 0x15601586a3015a 0x108c02a8a0b07e5)) (q (w 0x156289802b0d52 0x11f42418b27167d 0x28cc29688230f8a 0x2604352874d045e) (w 0x16cc32f856b08aa 0x324205416d8d62 0xc62064c911019e 0x9c2e340cf8492))) (q (q (w 0x896112854c841b 0x27fa16bc3c50a8d 0x3ac07d43ab81da 0x95e12b80a8875f) (w 0x15a21f5c4b113fd 0xfcc21985f1014e 0x2425783df07e2 0x29e1ef86168013)) (q (w 0x27fc58e845d07dd 0xf7c4cb83df014e 0x268c19f40a78832 0x3a408b433f87ca) (w 0x19402f863d14be 0x27da048c62d0122 0x47c24a440b8ac6 0x111e1be84468963)))) (q (q (q (w 0x153425b839b0d4d 0x8c402d819f10aa 0x1672118c56b0d0a 0x15ec2be82210456) (w 0x144c413854d0a9e 0x12bc27884e48443 0x1aac34f82210d4e 0xe7c1d18391076a)) (q (w 0x191411883cd0c8a 0x10ec1da8447079a 0x2a52110c45f0d62 0x45a115cac91196) (w 0x8c603780f514be 0x299c1f6836f12e9 0xbc43b984cd09da 0x16a44dc86a70aba))) (q (q (w 0x15342dd85110a26 0x8ac11880970432 0x15ac1da865f101a 0x8fc04883a50746) (w 0xdf4110891707a2 0x88622f86b10c5a 0x1c9a115c44b13fd 0x11241d1836f8e62)) (q (w 0x18b424e844513fe 0x1c9a1f6c22106fa 0xfb41e8891707be 0x27fa1f6c41906fa) (w 0x2d644e144479372 0x27a400281770432 0x26e411882df012e 0xd5c04889ff074a))))) (q (q (q (q (w 0x123c25885bb0c8a 0xed4355869f090a 0x1a8c2b5837d0c5a 0x88435488d907da) (w 0x1a7422f86b10876 0x5dc22986a482ef 0x112c178844682ef 0xdf40bb84530b76)) (q (w 0x1a920bbc45f0ad6 0x5dc357822188aa 0xc8c39889f68463 0x37c52f80550d4e) (w 0x27fc1d1862d0122 0xdf422583f90846 0xe960bb86af02da 0x8c421d83b50961))) (q (q (w 0xfb41d2864487db 0xe944d086a2874b 0x5dc357862d0846 0xdf422589ff073e) (w 0xfb620b89a0874b 0x111e11883b51005 0x1a9c3d583230815 0x37c2b7805514be)) (q (w 0x1914211809101ce 0xdf41fc8447023e 0x5dc357816d0b12 0xfb202ac3a50462) (w 0x1a8c1be822b073e 0x5dc357862d00aa 0x24634b81b280ab 0xd3c01085cd00b9)))) (q (q (q (w 0x16f420841778696 0x3ac3b9422b817e 0x2cca118c117023a 0x32c14543a580be) (w 0xc9c48543ed84aa 0x14c20c83df0456 0x37c20c876108ba 0xfba115c419017e)) (q (w 0x112c21c43ef8f2a 0x10460a580328817 0xeaa21cc44b1589 0xeae08e81190106) (w 0x20431e841103a9 0x27c04b837b00fe 0x197c07e80eb1592 0xc8c477441180ee))) (q (q (w 0x1684109879a888f 0x2c32224c5810b5a 0xa7c34d42b5856a 0x16c42b08286893b) (w 0xab40f38b0c8963 0xf6c1ee8938855b 0x1f3c2a984bc8b3b 0x1736418838e8b7b)) (q (w 0x17c63f983a71229 0x249c38186790e15 0x1c13a869b0ff2 0xaf406d80328c5b) (w 0x13f4191812907e6 0x159c13285f10c5a 0xfe42b585610aca 0xe3a132c007007a)))))) (q (q (q (q (q (w 0x13f2039c32100e6 0xa0c2e5438f8ad6 0xa3a141c24d04da 0x61c41d862d8426) (w 0x190606587f28c73 0x13a4273828f0752 0xf8c2b482b7001e 0xacc14184af049a)) (q (w 0x12bc1f185690572 0x7cc1384283849a 0x75415bc1570992 0x5412684af030e) (w 0x190431c42b98506 0x139c1d482b703aa 0x5414182b909d2 0xa0e12684af001e))) (q (q (w 0xae626587f9061d 0xae4187c15b034d 0xa3c15b82e88573 0xae40c584e9009a) (w 0x734141824d095e 0x12bc14182b8839b 0xce435f42838016 0x73625781cd0506)) (q (w 0x1332141c52705d1 0xade13482d9137e 0xa3c02680c70621 0x9340ad815705d2) (w 0xc4419182b68573 0x1343f9835b018e 0x12bc1768287051e 0x73400584df049a)))) (q (q (q (w 0x9c215bc00b0fbe 0x2c26f824d0572 0x133215bc2b7039a 0xe2400642b98572) (w 0xbb622381290866 0xb3418f82830571 0xc4406589c5051e 0xcd41ef856905da)) (q (w 0x12bc26f82b70672 0xa0e0e6800b049a 0x75420a81870c59 0xade141800b049a) (w 0xae60ab82d504e1 0x12bc1268305056e 0x161c51040c7818e 0xae612682b8856f))) (q (q (w 0x15a4141800b056d 0x9c2166c4af049a 0x62c20a82b3061e 0x73415c82cd09ba) (w 0x9342b480c70506 0x206c20a41cd895e 0x168a15cc2830016 0xb3c13842cd88b6)) (q (w 0xbb60ab89ea859f 0x2c12682e90199 0x336257831f05da 0x334189815b059d) (w 0x2c12681cd0572 0x12bc18f82ed018e 0x14d418a8012819b 0xa0c0c584ed039b))))) (q (q (q (q (w 0x336257824d019a 0x31c0668871034d 0x2c2438382cc818f 0xa0e58e84c6819b) (w 0x2c540ea42b98a4e 0x13bc0c48834859b 0x626026818b0532 0x13c4027814d11e9)) (q (w 0x69c15c8012809f 0x2c57282cd095e 0xb360d3804d0316 0x126404c838707e9) (w 0x2c242dd42cf8936 0x75410b823d059e 0x16c42d5856704a6 0x5741748aa1051e))) (q (q (w 0x11400980c7095e 0x2c02781890092 0x136c0d3818b009a 0x12bc0664049859a) (w 0x149c005804f018e 0x62c55080130092 0x1732066c1a7009a 0x16ec24d8499063e)) (q (w 0x2a842d885ab019a 0x2c02780c7095e 0x136c0c5804d0312 0x4c0248527059a) (w 0x1732024c2f1034e 0xe2c1c683870702 0x62c19b87da809f 0x11142278a3a818f)))) (q (q (q (w 0x62616487dc819b 0xcf211ec2530ee5 0x2ec5a542cd89de 0x9b412881a6859f) (w 0x70a182c27302b6 0x12a420183270686 0x70e25f84bb0aaa 0xc3e13e8a9f04fd)) (q (w 0x2a42188c0eb0235 0x3141ae431588f2 0xcf61f3840e8673 0x102a1a1c42101bd) (w 0x140428b435d87c2 0xdbe23f836e8703 0x29f215bc55d056d 0x1604008438d8016))) (q (q (w 0x5ee184817a8023 0xac2184c1930735 0xac21cdc2bd147a 0x80c27343a98e4a) (w 0x69a1f3c55d0b7e 0x7ac019440b801a 0xdf41bd82b10202 0x103e169871a83d7)) (q (w 0xd3220ac03d0d35 0x2aea18ec34f063a 0x78424a443388fa 0x1be4516811f0926) (w 0xdb439f86ed0686 0x1fc04380130cae 0x2aec08e86dd0e22 0x111e2dd85ae810f))))))) (q (q (q (q (q (q (w 0xc8c19088b50762 0x15ac03c814b0066 0x1ec22e82b080f3 0x1e40ea808913a2) (w 0x3ac08e86830686 0x21c317829b1576 0x1c5408c80e901ba 0x3a455780dd053e)) (q (w 0x5ac39540798232 0x21e15589ee80f7 0x28821d8c6df155d 0x229c2b085650be2) (w 0xc0415f82df04da 0x6640b583030e16 0x9d4003868312ea 0xb41178155026a))) (q (q (w 0x1084073444f8d36 0x37405f844e88b7 0x113c58d8656889f 0x113e35881350d36) (w 0x16ec27e83e70b55 0x19e404b870b0412 0x1bb417588ab0102 0x1be408f8657017e)) (q (w 0x113c07380dd0842 0x56c0aa802d0e06 0x1a6c358856b0d06 0x79c0f8809687cf) (w 0x17c447b8a210222 0x19d40b182df0e16 0x1584127827f04fa 0x2b405f826f0482)))) (q (q (q (w 0xafc29f865701ba 0x1a0c1f3886904e6 0x1c242869b0ad6 0xafc29f41f184b6) (w 0x7c4032885d0cae 0x2d42e541f18d36 0x274431780eb07d2 0x204041807f03aa)) (q (w 0xf9e03b80750d06 0x20407982f30229 0x113e193876a87d3 0x120431786ed0dfe) (w 0xed407480f708c6 0x2641018115023a 0x2041f48097113e 0xfa622b86830fbe))) (q (q (w 0x4041f482690065 0x16a21f4c37d06f6 0x8c415682710ac2 0xe841d185bb023a) (w 0x452118c68313a2 0x8c407680fb055a 0x1a0c06e82a107d2 0x25c24282750ad6)) (q (w 0x55447d42318132 0x3ac07681d513a2 0x1d0407d81010c5e 0x1e21f4c6830fbe) (w 0x3f203cc1090216 0x10e44e8410988ba 0xfa415080790212 0x1fc041808101ba))))) (q (q (q (q (w 0x1bb203cc2750ad6 0xb8408c81230902 0x8c0e882df05c6 0x1f7c358877f0f5e) (w 0x28407480fb057e 0x194035862f0d36 0x204341871100f2 0x1fcc493407980fe)) (q (w 0x42e49e84688213 0x48e2c2847d0b59 0x115a0e8c2950aed 0x38407383e992aa) (w 0x125442781e088d3 0x195c516811f0926 0x18ba0f0c6dd0e22 0x14c0f0805f141a))) (q (q (w 0x116601a845888ff 0x1266032805f0c5d 0x214c097856712d5 0xdfc18b8856825f) (w 0x9c224dc29b0d36 0xbf417582bf02ae 0x3c458e8b0505be 0xf8c12881e30b96)) (q (w 0x126c32b849907ae 0xa6c34d8683045e 0x1c0a078c42101be 0x67c42b8309096e) (w 0x78e02d83c90a9a 0x78c32b845311b9 0x1a6c078822f08ae 0x2612078c29d0536)))) (q (q (q (w 0x1be20f1c3e1088a 0xfa407040f181e2 0x3c437c842108b6 0xa6c1d880e681e3) (w 0x9f416f82648763 0x115c01882710482 0x2b436980bf0dda 0x17e2018c29d0e2a)) (q (w 0x56c193870b071e 0x158c13884031246 0xc41f9856707b2 0x2fc37684570526) (w 0xa7438a83b1015a 0x3e4019403188d2 0xc9c3ed426587ee 0x158c1f0840313a2))) (q (q (w 0x3dc3c2438f87b2 0xfc422588b10fbe 0x25d433c870b071e 0xc84191802f0e06) (w 0x9a429f865704ca 0x2fc3768031057e 0x2b405d80d508ae 0x1a6c36982930d06)) (q (w 0xc623480f10762 0x125442783991181 0x28b408f8493069e 0x14c50684990cae) (w 0x1b74388803101be 0x1e4118403181e2 0xf9c175811c80f3 0x195c03c806f00ea)))))) (q (q (q (q (q (w 0x14b422342318522 0x8bc16f84851466 0x36434182310d36 0x1a6c07886d301b6) (w 0xc421187150536 0x1e603b80788463 0x1e432b805b03c1 0x8c4241847d13a2)) (q (w 0xa6c06c80db0d36 0x108c38a80f10da6 0x1e601884190dda 0x115c0f0c47f01b9) (w 0x1e420c86ed03e2 0xc4211871501e2 0x3c419981e083e3 0x1e401884190dda))) (q (q (w 0x223c19087748063 0x3c422b803081e3 0x3c603c845d03e2 0x15841ab8ac113a1) (w 0x3c40188457111e 0x231403c81f1157a 0x1e625787028063 0x11941ac83c10ae1)) (q (w 0x173a078c97b08ce 0x1abc35881e18456 0xd8425d416d82da 0xbf42a7857b0402) (w 0x252c1cb850f108a 0x144c3db865d045e 0xd1c47c84ea83e3 0xd240ce4231864e)))) (q (q (q (w 0x1d7441381ff0c3a 0x13f411884d7147e 0xf140f882c30596 0x1edc29683970cba) (w 0x1aac11586a31296 0x144c0c984b30d3e 0x15ac117816d0d52 0x8bc497816c8463)) (q (w 0x88611886af0442 0x8c628988331295 0x6cc0ed837f0d49 0xb2c3db82310cba) (w 0x239c0f883170586 0x884289869f0d56 0xca4478416d82da 0x3c62fe80f08367))) (q (q (w 0x25620edc32107ed 0xf7c48241f18ade 0x15ac3a681848443 0x1aa4444807a8463) (w 0x1e1c06f80ad0056 0x1a8c0298231030a 0x2b4c354402b8456 0x1e1c2b5874d0056)) (q (w 0x292c23989268463 0xcce45c897684cb 0x8bc22a86a50462 0x15ac3a6816d0d4e) (w 0x2704444834e8463 0xac0b683c50d0a 0x1154352822b0d46 0xac3e543478d4e))))) (q (q (q (q (w 0x214c44484550d4a 0x8ac3518231068e 0x62c31e402b8846 0x13c40a685a68463) (w 0xd260c08750868f 0xd1e278834715e9 0x3142e787650d61 0x6dc10c82370c8a)) (q (w 0xd241a386a70302 0xd8601586af0cbe 0xd8402080691129 0x144c35840418692) (w 0x1abc35185cf0386 0x34c1ce41c38056 0x52c05681c307da 0x1a9c0c08041026a))) (q (q (w 0x10632f8349068e 0x288429b84090b61 0x15842b2825303aa 0x197c02082e90e42) (w 0x1dc2020c3490302 0x10613a80410326 0x157c1ec894f0b61 0x1040b686848387)) (q (w 0x2c744f589fe868f 0xa8c1ec850a8693 0x58c15b8a210f76 0x9d409a81590336) (w 0x1eea0cdc4af09a2 0x2ca151c1d50b7e 0x16741a6840300b2 0x18f418b80a110de)))) (q (q (q (w 0xd6c1c887ab03de 0x139c193818b0fe6 0x1a1434f86ab09ca 0x173c0208275095e) (w 0x2ce01586af0d46 0x2a8406c8783112d 0x31c1d385f10962 0x70c05984df095e)) (q (w 0x1a8c1a386a7064e 0x16ac23685ba8387 0x3040248aa10b62 0x70c3f9800f000e) (w 0x1abc05985cf09be 0x1261a386a70056 0x16141a4822f0f25 0x18f41f188090546))) (q (q (w 0x58c32f80410d0a 0x124276818b030e 0x2ce1a386a7095e 0x16142df81590691) (w 0x108431941c38cbe 0x173c4ff85bb056f 0x61c05981c30b56 0xac357804909da)) (q (w 0xd261a386a7095e 0xd241f0843107e9 0x2cc19181c30b62 0x12bc02484ed030e) (w 0x8ea059c3470d4e 0x16fc1fa81590876 0x120c2d8855f0af2 0x51a0e1c65f0646)))))))) (q (q (q (q (q (q (q (w 0x67402c8057145e 0xa8c0eb822f0332 0x70c31e80a107c6 0x58c0c3818b0166) (w 0x1a7c32f804909da 0x12bc2e786b10d0a 0x1a9c01580410d5e 0xae44ff4049868e)) (q (w 0x137431e88090b0a 0x2ce29a84af0316 0x191402f83430d49 0x8bc4de863d1466) (w 0xa8c0598aa11012 0x10425786850cbe 0x14dc29683470d4e 0xa3a059c8970092))) (q (q (w 0x2cc2b383e30462 0x108435240b3912e 0xe242a38805078a 0x51e19184c70a22) (w 0x100c0198aad0335 0xa3c14380ad01aa 0x27fc027814709ba 0x197c2b383d907c2)) (q (w 0x14b425786850d56 0xd1c35383230d46 0x2cc00387f30082 0xb5a027c0490a6a) (w 0x108426686a50a22 0x13c15183f302b2 0x14b429b80b30646 0xd1c35384af0092)))) (q (q (q (w 0x5b435340498cbe 0x1240208685014e 0x11741fa404185e2 0xd2c23183170756) (w 0x1f6432283c5091e 0x2f4020888905e2 0xd2a024c22b0d46 0xfd45a88317090e)) (q (w 0x1aa444480490876 0x1a9411586a30082 0x127c1da83ee8093 0x8ac21086a3065a) (w 0x10435484630092 0x2222027c04908a6 0x29e11586a30082 0xf6c27f85130121))) (q (q (w 0x29c1ff87470aa2 0x27fc1f5836d0d4e 0x1aa434f846d08ea 0x124210804f0082) (w 0x8ac2e786b10d46 0x1e92024c02b0d5e 0x1cb42aa80ad05e2 0x1a8c027832d0e2e)) (q (w 0x8ac02086a90092 0x1fec0b188428093 0x2b438b8463139a 0x104354832d1246) (w 0x1a8c1ec85670abe 0x13ea020c04907be 0x12626384cd02a6 0x180a027c2e30b81))))) (q (q (q (q (w 0x179c2e1816900ae 0x15e020869d0d3e 0x2460108027033d 0x14ca053c51b0449) (w 0x181c31884d5065a 0x119c2328a450c1a 0x18c449982a48167 0x51e3ae860d0a1e)) (q (w 0x10f40a383290ed5 0x7ec059848f0876 0x1a7c355854d0a8e 0x10434e83c5014e) (w 0x1642f0842c8167 0x6cc23384d508b2 0x1c1c08041478652 0x12bc18b84cd0a1a))) (q (q (w 0x6c02c88891146 0x1844303805709aa 0x1784247843b087a 0xf140a386a70d56) (w 0x1a7c020869d0d0a 0x28cc100828080af 0x234c186821d02ca 0x13541fd812707fa)) (q (w 0x15c2328a450c0e 0x1aac0598511028e 0x104342869d0d3e 0x13642ca4057878a) (w 0x10fc28c84950b1e 0x1a8a02bc3c500ae 0x5b402b80b38456 0x1aba02bc6850d4a)))) (q (q (q (w 0x1ac2093c02b03c2 0x123a02bc12700ae 0x1a94093c3bb08ce 0x1dc3028410828f) (w 0xd5c32289ff00d6 0xeec21d8493023e 0x119c1c88057028e 0x12d421a41478d4a)) (q (w 0x6bc17f4169865a 0x10f421f860d1536 0x1aac34f80410d3a 0xfe42e786b10d4a) (w 0x5b60a3802b0d5e 0x15c0c98735061d 0x10434e860d0bde 0x10f421f816d0912))) (q (q (w 0xfe42e786b10d4a 0x51c355802b0d5e 0x1dc57841878d3e 0x3f20c5c2b1071a) (w 0x62c03a88cd151e 0xd5c08f85bb0c8a 0x1a9421d8057015a 0xac35783f90b9e)) (q (w 0x172400d818702da 0x10fc1ac832f065a 0x1aac0a3869f087a 0xfe42e786b10bc2) (w 0x10434e802b0d5e 0x61e352816d0912 0xd2c1a780210729 0x10434e8187080a)))))) (q (q (q (q (q (w 0x1ac421e843f06b2 0xac35783f90b9e 0x12240a3869f0d56 0x5b6352816d091a) (w 0xc320c3c2e30619 0x164c2c782f71226 0x5da0c5c8d910fe 0x62c05880af07fa)) (q (w 0x123c24a846308ca 0x1a7c2dd83c50fb2 0x15c0c980410d3a 0x1abc1fc85cf0d62) (w 0x5b40a386a50056 0x15439940418166 0xc8c52f834280af 0x21d402985130d4e))) (q (q (w 0x11bc322823306a2 0x1041fb831700ae 0xac35785cf0d62 0x127a015c055076a) (w 0x11e424f405588a6 0x1084015804108a6 0x224a015c22b0082 0x11d447f404192aa)) (q (w 0x16142d6405788da 0xaac2fe80868167 0x38403582a0810f 0xb8c0d5414781be) (w 0x179c2ec80ab110a 0x5b601181450bd2 0x26e20bbcb17099d 0x4ec158829d0b76)))) (q (q (q (w 0x204c04b8ac903ce 0x3ac57f8103020a 0xc8421c80fd1132 0x2ac4371806f0fde) (w 0x39c4d683f7017e 0x16ba0c5c67301be 0x2b245aa85bb0412 0x41c0818105012e)) (q (w 0x3ac380803d0ce6 0x1f7c0f5410381fa 0x25c04180811132 0x66e0378673013e) (w 0xcc4dc83211131 0xab43f382070b76 0x3740cd8ac903ce 0x10e407e810301d6))) (q (q (w 0x1084339806f0fde 0x1b8c2118701007a 0x1420cdc18b0832 0x4741018463089e) (w 0x2b240f382ad0472 0x1fc5998097076a 0x40c07580e90c4a 0x66c339810101fa)) (q (w 0x108421184190dc6 0x2ec55841038316 0x6ae24188988317 0x62c08a811d01da) (w 0xab407f41af80ee 0x19cc04781af056a 0x19cc175408f80ea 0x2a615780a88387))))) (q (q (q (q (w 0x3b41b481d501fe 0x2264040807f07c2 0x23c0e18b07035e 0x62c081807500ee) (w 0x2a2047c6730336 0x22640ea862507c2 0x454041808100fe 0xacc0ea40a98ce6)) (q (w 0x444040889906ba 0x1dc03a86730106 0x40c5a6811a8207 0x3cc03a806f0152) (w 0x1d433982eb00ee 0x24e04983b28153 0x112c07a87851131 0x85c04a83b281e7))) (q (q (w 0x414026804b0a76 0x3cc3fe86250026 0x1dc03780a90102 0x17c047409581da) (w 0x24e022809281eb 0x24c028839f0139 0x4741058213040a 0x18940768013012a)) (q (w 0x1dc07987fd01fe 0x14604080a900de 0x142049c44b1049 0x46a028c077169a) (w 0x75407582eb0906 0x20c03a867300a2 0x1dc05480931132 0x2561ab889880a3)))) (q (q (q (w 0x14404180fd08ba 0xe8444c40a981d2 0xab4218809b06fa 0x45c33980fb01fa) (w 0x62c07480510152 0x2a621881aa8137 0x2a408d80830129 0x3a402880fd08ba)) (q (w 0x21242a540958136 0x247c0d3409b8696 0x3b6061891e8153 0x33a06bc0d712a9) (w 0x2d40d340cf8496 0x3fe16288d481e7 0x10ec2c6866507ed 0x34c06581a68207))) (q (q (w 0x34e01e86e48197 0x1b8a088c03d0dc1 0x2acc2904115807a 0x214a0c5c4ef095e) (w 0x5740c5419b853e 0x13240f981f48317 0x16dc35b41ab8e46 0x66c343899d15f6)) (q (w 0xe244b9419b8846 0x12bc40287ab0646 0xb243c541af89de 0x66c27788188387) (w 0x78619286f88337 0x2282059c46d0165 0x40e44e813d0206 0x1a1c4be813b0d85))))))) (q (q (q (q (q (q (w 0x7d60cd86b908c2 0x1a1c4be89ab0d85 0xdba0fdc19b0d72 0x1ad2102c535066a) (w 0x11843c381f503f6 0x8844ec85ec83eb 0x7ee05f84230336 0x2134073420783ea)) (q (w 0x2104097420b920a 0x82c2b3897d0056 0x81c35a813b0d86 0x1a1c0cd86b90846) (w 0x17f20fac1f508c2 0x144c08142078596 0x21643ef876e8207 0x82e12682950016))) (q (q (w 0x212a054c0cb0151 0x2a606580a904aa 0x1f5a065c29903e9 0x3440d84213880e) (w 0x6140cf40d183ea 0x32c09e8423045e 0x2dc03281a6830b 0x108c31380e712ce)) (q (w 0x6c429f864e8363 0x1b8c09d87030592 0x7d406580d1030a 0x1a320c2c19b08c2) (w 0x221c32142218276 0x88434d81f50362 0x61434880cb01a2 0xaa065c4610336)))) (q (q (q (w 0x32e0fa80cb0416 0x1dbc15f8a290fad 0x4ec37c40d18dde 0x2a2068c6e101a2) (w 0x105c1ef84e30426 0x25f40f040a981a2 0x1a3c0fd86e10276 0x7d437780a90056)) (q (w 0x32c192819b08c2 0x402054c1f50532 0x18041f840cb8fbe 0x616164877e81a3) (w 0x37c576805f0625 0x7d623285d68337 0x236a0fdc0bf131d 0x344482420b8a26))) (q (q (w 0x3430081da81a3 0x84e04188ca83b7 0x5b2110c0f301c1 0xcbc20242258286) (w 0x7e40a1422b8162 0x7e624080c88287 0x246405880230b8d 0x266412e825f034a)) (q (w 0x90c183879904fe 0x8ee03787428463 0xa02143c2e30341 0x33e183827d019e) (w 0xa0621282d10949 0x2262147c53512f1 0x7841408a3b12fa 0x15d401584791326))))) (q (q (q (q (w 0x16dc059899d051e 0x1b82059c2df084a 0x25f40f088b70276 0x26742ba86ef0056) (w 0xb7c21182818d1e 0x422147c4610166 0x22a132c265135a 0x7e408e800715da)) (q (w 0xb342d28265017e 0x1bbc25784ef15de 0x1a3c13a82c9113a 0x22e2d981e10152) (w 0x7e631d825112d5 0x7e2132c8870ddd 0x994326895f12ca 0xac14e885303f3))) (q (q (w 0x16cc0f084230116 0x118416f80b3051e 0x7e4015408b8016 0x2ce34786ef12fa) (w 0x2ca097c95f025d 0x2ce4e981e110a6 0x113441185351469 0x1dec15f863f062a)) (q (w 0x16cc1408ad10b42 0x1bbc4be81e10b02 0xa7401582430d1e 0x7820fcc0a90166) (w 0x7e4277874f0352 0x8bc059829d0056 0x22c00584230d1e 0xb240ca40b388c2)))) (q (q (q (w 0x14d41cf860e83f3 0x87c01d876884cb 0x1e6413e825d04be 0x90c18382fd13d2) (w 0x1a442cf857d0592 0x15d4015899d0d2a 0x177405484250b6e 0x7842db85750056)) (q (w 0x1094230808b0dae 0x72412c408b8166 0x1fdc2938adc8167 0x25cc29081ef0212) (w 0x9d425784ef15de 0x6bc06441098152 0xf8430b40c98b4a 0x1f7409687b28393))) (q (q (w 0x2b644bb42598a26 0x25604a81a68503 0x9d425784ef0501 0xa0604584610152) (w 0x724416808303b5 0xe941408423012a 0x8240f482388503 0x2b64239807f013a)) (q (w 0x9d425784ef12ee 0x14404584610152 0x2cc0e6409d8502 0x9d43b6818b0167) (w 0x13bc25784610152 0x736007808b12ee 0x7320aec76d02b9 0x11840ae41cd8b12)))))) (q (q (q (q (q (w 0x13bc25782b909de 0x14820aec35f06b6 0x2b640e6815d0b2e 0x12bc23080a904ea) (w 0x576045897709de 0x25dc0ae800715b1 0x2a413a84af09de 0x250a0aec08b08c2)) (q (w 0x736054827515b2 0x22341618329050d 0x28cc29f86610f96 0x8b437e84d100b6) (w 0x574348864f023e 0x22c0548461013a 0x1214046823e813b 0x19404a408d8116))) (q (q (w 0x4ba047c0f5011e 0x163a07ac423053a 0xb842d8830d0af2 0x11942ee82df05c6) (w 0x1a440548307091e 0x3d4015808b08c2 0x22641c883a30742 0x23c21c843b08ba)) (q (w 0x193c0288461076a 0xb92028c09d011a 0x12bc27789770746 0x22c242809d00a2) (w 0x22c19986e280a3 0x1184028868d045e 0x159c42681a680a3 0x3844b386a1016a)))) (q (q (q (w 0x25f4259802b01ce 0x882046c05108c2 0x232047c96512be 0x10ec3ec408d8846) (w 0x188c03288510c86 0x39c0708967016a 0x22c230808d0846 0x1442118258811b)) (q (w 0x23414e802b0592 0x63c31f40518e7e 0x268c0f8408d845e 0x23204ec3e508f6) (w 0x2741028899140e 0x1f8c16d874f0b02 0x14423087030d22 0x1d3c064408d883a))) (q (q (w 0x2342778977133a 0x236005808b083a 0x62c18f800f0165 0x1d3c0d78109039a) (w 0x118405482750fee 0x22c4bb84ef095e 0x4ec371400f8846 0x1184046800f0e06)) (q (w 0x14c0af400f80a2 0x29bc1c7408d81be 0x115c0ed835b1582 0x9d42af808d015a) (w 0x15bc275408d8d36 0x2ca44ba839f04ca 0x67c02d86570106 0x1c426802f01ce))))) (q (q (q (q (w 0x24141f985350906 0x1bb40e4808d01a2 0x8bc09e84b304ea 0x3c34d80310056) (w 0x22c054846100a2 0xf7c0fd80d080a3 0x3e028800f0966 0x1512028c5b30891)) (q (w 0x108c00785b308be 0x204179811a801f 0x22ac3ef841e8117 0xdaa045c0e90116) (w 0x4c205400d801a 0x1f7c0154017802e 0x27629b892c811b 0x32054c4650971))) (q (q (w 0x17d4590400d8026 0x32622989b28167 0x1352027c2e1009d 0x2b8a068c5130a32) (w 0x120c3da40f58906 0x46e2418b028213 0x4be3f787fd0c45 0x1e9a0aec20b0d21)) (q (w 0xe0a0afc2c914ba 0x188a0c5c41707be 0x11740ed89b3135a 0x14c211835f06b6) (w 0x117400c83f6831f 0x108c0078693031e 0xcfa00cc18b0d1a 0x187a0c5c36508f6)))) (q (q (q (w 0x3c0c58a3b017e 0xaa0c5c4170032 0x120c51d418f84a2 0x73600c8431035f) (w 0x108c4b3804101cd 0xac2b5865b0e9a 0x76e14c895a8083 0x108c1f883e1035d)) (q (w 0x1e3a0d7c019039a 0x108c0078693065a 0x7360c5868d078a 0x2144017882f012d) (w 0xfdc097825b0c46 0x108c52880410422 0x10608f8643035e 0x79c08b8963012d))) (q (q (w 0x1a4208bc07501ee 0x16c45338579104e 0x41404b83a310f6 0x188c5768065105a) (w 0x1d408b80fb01d2 0x20c0208a51038a 0x108c34d81cd035e 0x2b02020c11f0c86)) (q (w 0xbac18881d50f12 0x73432d82c90082 0x190c34d81af0106 0x257c4a64041823e) (w 0x108c020874d01c2 0x10608f86430ad6 0x10451d84230391 0xd5c51d40418032))))))))) (q (q (q (q (q (q (q (q (w 0x3844aa894c81f7 0x416015874d01ce 0x18343e086611231 0x1a24248890108ca) (w 0x1a1c1c8868d0d2a 0x15ac211810515be 0x734020801901f6 0x188a00cc18b0d36)) (q (w 0x7cc3ff807300fe 0x3a407582dd03ce 0x196c07e8101150e 0xbc4091404180ee) (w 0x3ee01e871080e7 0xc0c3d381d914b9 0xaa082c2c703ba 0x554015411785aa))) (q (q (w 0x5260a4802a825f 0xaa0aac29d0055 0x9b401541af84de 0x7a6138802a839b) (w 0xaa0f8c2730055 0x53c01541fb8536 0x816149802a829f 0xaa105c24d0055)) (q (w 0x93c015422184ce 0x5460a8802a8473 0xaa0abc1570055 0x96c150415b82b6) (w 0x93e134802a849b 0xaa128c2d90055 0x2204015426585ce 0x9a63f5802a84cf)))) (q (q (q (w 0xaa136c8410055 0x261c015426f90d2 0x9ce12d89f284e3 0xaa140c3d50055) (w 0x21c4015428f8ece 0xa56455802a8527 0xaa14dc75f0055 0x1314015429d956e)) (q (w 0x4a6094802a8543 0xac2151c7b90055 0x14f401542a584b6 0xab6176802a8557) (w 0x7aa157c25b0751 0xc1401541eb84b6 0xace12d839a8563 0xaa018c0310055))) (q (q (w 0x280c01542b5923a 0xb364aa802a8573 0xaa168ca770055 0x96c0a341d183a2) (w 0x35e06b802a828f 0xaa045c08b0055 0x96c020402b8196 0x32e2b583088083)) (q (w 0x96e0ce8847069d 0xb56225845d002d 0x2c7416bca250999 0x161c11c856885b3) (w 0xe5c32e875c85b7 0x144c09887b70402 0x23440a829485bb 0xfd41c484cc85cb))))) (q (q (q (q (w 0x88618f85670442 0x81a173c4210c51 0x2ba42e342078586 0x166447642ed8632) (w 0x104a182c5130a36 0x221c325430d8592 0xc6619286ea861f 0x13d4371808f061d)) (q (w 0x1bac14f8423101e 0xcfe1f189048667 0x28ca1a3c04f1511 0x134c37643498466) (w 0x1bac19984230dd6 0xd4621186ea8667 0x1bac14c842313a5 0xc6451986e086b7))) (q (q (w 0xc66199868d045e 0xc642968a370f89 0xccc346800f0dca 0x1bac2d9835b0d6a) (w 0x5ac30987c88633 0x1bb416483510f5e 0x1bac00786e50632 0xc66199868d0486)) (q (w 0x1ad4375842315bd 0x90440043198632 0xc640aa826d01c2 0x3c372868d02d6) (w 0x382199c3330dd6 0xc640aa83330e86 0x1bac21186b50dd6 0x554211826c8667)))) (q (q (q (w 0xc64199820b0dd6 0x9b419c826484db 0x1bac18c81550666 0x7fc100879884db) (w 0x15f42898aca8633 0xcce2c989f10b2a 0xc6610e83190a95 0x1d0c1a8c18f1015)) (q (w 0x194533435b8c6a 0x2c6c325435d82b6 0x4d40ad8635059e 0xd6a14dc1f10536) (w 0x1b8429f864b059e 0x56c3a180e10842 0x1b821adc29b057e 0x8b407084210f16))) (q (q (w 0x1d0c31a82cf0c96 0x3dc3c2860086bf 0x4a41fa81f303aa 0x8e40c7835f0646) (w 0xd6c13782b9035e 0x3de336829b057e 0xfd40f9859b0a55 0x88415c83230252)) (q (w 0x7ce0a8826f035e 0x14540f9874301b9 0x3dc34682710502 0xb2422986f881ef) (w 0x87610e8a9883e7 0x32110c4510221 0xb5a006c3e307c2 0x1de41ff42398a22)))))) (q (q (q (q (q (w 0x9c6233852f0662 0x224a140c4530675 0x12bc1a1809b0096 0x1a440298693100a) (w 0x1534289885514c6 0xdfc18b849f076a 0x190c2298475163e 0x1a3420a865b0502)) (q (w 0x341f8404b8836 0x12c06683f706f6 0x40415f82588137 0x5c58e83870d22) (w 0x3341bf849f08da 0x106c34684150096 0x7a2025c4210136 0x9a4387409b82ae))) (q (q (w 0x1a1c3b8820b0cb6 0x1a3a066c687017a 0x11a134c04b0f2e 0x6c43286230406) (w 0x184434985c30a6e 0x12e400283270652 0x3a411583c50ed6 0xdb422e807701fa)) (q (w 0x16ec2f086890d2a 0xf42b582690c86 0x1a3c066841505e6 0x3d45a740478096) (w 0xd5c1798047002e 0xf4025856b0b76 0x20b41d28622808f 0xb542478083076a)))) (q (q (q (w 0xb9403a87410876 0x190c0238295011a 0x12c347865b04d2 0x7a40b18934808f) (w 0xe7c16f81e50dfe 0x17c1d2811b012e 0x17e0418623129a 0x2954533831702b9)) (q (w 0x10ec02f8065025e 0x118c04582e500ea 0x33420a8295008e 0x3c202fc65b011a) (w 0x223408f82e305c2 0xb9402f82d481e3 0xa540eb80f10c86 0x1054344865b0d2a))) (q (q (w 0x17e025868f019a 0x14b429b81690d25 0xbcc4c185af015a 0xf42b585bb00be) (w 0x11c231804b019a 0x17e1038226808f 0xe3416f89db0ffd 0x20c416894d0236)) (q (w 0x87c11285d0819b 0xbf434380050efe 0x26e416f82f113d2 0x5c07a80cd076a) (w 0x105416486890d2a 0x1940f540cd8c86 0x5bc31140f180ee 0x79c074804101e2))))) (q (q (q (q (w 0x40407e82a504e6 0x190c066845d00ee 0x15ac2dd8357008e 0x70a020c03d0096) (w 0x1a3c20a80410466 0x1a32020c0470096 0x24aa020c0410e7e 0x62c34c404788ba)) (q (w 0xc9434c404b8082 0x117c02840cd8082 0x196c066868f0032 0xa3a028c0410d32) (w 0x2b8407a412f8b66 0x10434c85810b66 0x12c346813b00a2 0x64066868e8097))) (q (q (w 0x6602580410d32 0x151a020c88514c9 0xec39d404b8772 0x154c4f8403b8f32) (w 0x1763cb805c80a3 0x17ea066c523002d 0x110a07ac30705da 0x57612180030146)) (q (w 0x42c13c83dd1245 0x22141a2410b860e 0x2a320b4c1710216 0xf8c189800d073e) (w 0x1dc5888aa507ea 0x8d450d809700de 0x2a1c040813b00d6 0x1b6a006c45f0cfe)))) (q (q (q (w 0x2814384413b8422 0x90c1fa86750abe 0x41c12883230032 0x1bc3f7800d1502) (w 0x2b433f845f150e 0x1bac05e86c1154a 0x15ac136400d817e 0x62e1e4861a82df)) (q (w 0x70e07b82050d69 0x620dfc1bf0031 0x63c0d7415182a2 0x1b6c55288bc83cb) (w 0x39c01481a683d7 0x18c00c402992ce 0x108c56f86b680c7 0x1adc59b86ee844b))) (q (q (w 0x6ee0dd8018844f 0x2caa0a1c1430f31 0x1cec01d822b8046 0x120c300810684d3) (w 0x9ce363837e820f 0x15a13cc03d0d69 0x141c043405788e2 0x35606a80d6810f)) (q (w 0x68206bc2990361 0x3c47b41a18a06 0xa0616482a28363 0x22a143c503050d) (w 0x3c0994015802a 0x4ce28083048117 0x1c3a111c5190445 0x62147c2750efa))))))) (q (q (q (q (q (q (w 0x8dc00c429b853e 0x52e0a58018846f 0x620a4c1490031 0x13c400c429f89ea) (w 0x8d611a80188547 0x62035c06b0031 0x19c00c406980d2 0x186030801880cf)) (q (w 0x620a7c14f0031 0x6d400c4297852e 0x5e60bc8018836b 0x620bec17d0031) (w 0x60400c41838306 0x5360a680188303 0x620a9c1530031 0x5fc00c41ad835a))) (q (q (w 0x7ee0fd801882ff 0x620dcc1b90031 0x6f400c41b7836e 0x5860c981608033) (w 0x13e20dec19309f5 0x64c03642d78326 0x64e0c9824c80db 0x91c01280390689)) (q (w 0x1dec33482630ab2 0x8140e64025827a 0xfb40d340398416 0x27a0e6c29700d2) (w 0x91e038823700ce 0x93617985370115 0xfd2025c52f0095 0x9040f442ed8572)))) (q (q (q (w 0x30606081a68483 0x512182c32d10b5 0x9142b6825f0046 0xb162f285f3058a) (w 0x3ca189c9570ddd 0x3bc12b40f38176 0xafc260822681df 0xa6414d815507ee)) (q (w 0x1d3c22f874b0e8a 0x125a0f0c1e1095a 0x69a113c5190c1a 0x4d432480b50646) (w 0x8943d7896701c2 0x1b2112c6f70592 0x23c4b380e7059a 0xa042b382aa80db))) (q (q (w 0xc7c1fb408f857e 0x564324425788ba 0x76c0d341598646 0x1fe20edc56707c6) (w 0xa0615184af02a6 0x130a155c32309c1 0xa4c0e882d103b6 0x7360c081cc83a3)) (q (w 0xf5c0c78151035d 0xb2412c418f83f6 0x6bc0478258835f 0x1bbc14d84ad102e) (w 0x23c14f8816811f 0x1a4073408f8536 0x6fc0c881ba853f 0xa2c11e80188323))))) (q (q (q (q (w 0x5e40ea4019851a 0x1c3c1748253051a 0x3ac04281a682f3 0x21608c811d01d2) (w 0x2062047c423011d 0x19e435b800f05ae 0x3c37884b3011e 0x23c0aa806c81d7)) (q (w 0x894256406d8846 0x3ac37784230ad6 0x61411587ae8233 0x108c0f042258592) (w 0x90c33a80b1044a 0x23c00786f100da 0x108c08c81d080db 0x1bbc03686b70532))) (q (q (w 0x201416b406d81d6 0x90413d408f83b6 0x3ae0f881fb02ca 0x52410d81650331) (w 0xb8c0758295026a 0xe435b81f70ce2 0xe60fb8671011a 0x221449e814314c9)) (q (w 0x90c0ca803b05fa 0x1a406e40eb85c6 0x1d4c0bf8255034e 0xbf416f80bd051a) (w 0x4661648297043e 0x16ec2a48073038d 0x46c43686f1095e 0x66409a805b0c9a)))) (q (q (q (w 0x2f40ce879f0dde 0xbf416f81fd0402 0x3ac35b81190436 0x1bcc36480390592) (w 0x1bdc1fc81110df2 0xe64200403980da 0x2b43a841198806 0x60418286f08287)) (q (w 0x7940d3416582c6 0x5fe0318069035a 0x16e2085c2770215 0x201c2de80390de6) (w 0x1be437783090592 0xfe403686f70222 0x2f408d82d88333 0x66417086b700e6))) (q (q (w 0x177416f85bb0a22 0x44437c83090c9a 0x1bbc03686f707f2 0x28fa039c43b026a) (w 0x164455f83bf0af6 0x1bcc36480730f6e 0x44437c82c9045e 0x1ce1fc806d0dee)) (q (w 0x164c2a183671481 0x6b6164894114b6 0x6b4039856d0331 0x1be401c86c9045e) (w 0x1b437b83f90222 0x17442ff81a880e7 0x6660af851b0ada 0x1bc40c082a30fa1)))))) (q (q (q (q (q (w 0x1be41118681064e 0xfe403686f70222 0x17f430581990a82 0x15b435b85570a36) (w 0x1bcc2e8899502be 0xfe408886f90072 0x16420afc06d0dee 0x21b44f285410a9e)) (q (w 0x58c3788165065a 0xa5c0df81b70546 0x1bdc08886f90d6e 0x1ac10c83f900da) (w 0x1020b2c2330c9a 0x5142f1804f0076 0x59412181850046 0x1b240ec82c50bd6))) (q (q (w 0x1be416480390de6 0x1b437b83f90222 0x1bbc039815f026a 0x287c18a838c8083) (w 0x21d4326806f00ee 0xd1c0eb851b054a 0x61401183330876 0x16ec01c86f30486)) (q (w 0x1bbc039815f0592 0x44437c80410352 0x5161fc806d0dee 0x15840c089470b59) (w 0x5e4144828d038a 0x51435b8297017a 0x1cc02081a905be 0x4442dd86f90ce2)))) (q (q (q (w 0x10603683f90dee 0x5440fd811703e1 0x6dc0bf81b880e7 0x7542d58209041e) (w 0x9bc16d807305d6 0x5440fd82b9056a 0x1bdc08885bb0ce2 0x1bbc020806d07f2)) (q (w 0x2afc1df8a3e80e7 0x146c053857b0b2a 0x4842ef85f30f9e 0xafc18182fd05c2) (w 0x1bcc36482cf0562 0xe432686f9045e 0xfe408880410612 0x1bbc03686f700e6))) (q (q (w 0x1040e782948243 0x36c04c41458ce2 0xfd41f9837d0716 0x1c5c29b86f081b7) (w 0x36c2af83d90b56 0x118c18a847d163a 0xbac2dd838d0236 0xc2432680810ce2)) (q (w 0x1bdc03983f90222 0x287a06dc6ef00da 0x5140ea80db06ba 0x104184864d0ce2) (w 0x484377806d00e6 0x11c18a85ac81b7 0xafc16f81e90ac2 0x48611788070602))))) (q (q (q (q (w 0xab20a2c2c30b71 0x48c1d68315163a 0xbf416f85ad0b56 0x1bcc2b08565028a) (w 0x4840eb822f0072 0x99c35b80db02ae 0x1cc37783090c9a 0x44437c85bb0082)) (q (w 0x1ce03686f707f2 0x55c039808d03d1 0x99c35b80db038a 0x10633886ef0082) (w 0x7ec0c6813905b9 0x4d418b843b05da 0x1ecc18985950af6 0x12cc37986c9108a))) (q (q (w 0x238a039c5130d2e 0x6840b888e7041a 0x17ec4428549157e 0x1a5c16582f705f6) (w 0x1cc02040db8a26 0x1bdc1fc81110df2 0x5a4521407380da 0x25f432982310576)) (q (w 0x154401389f500e6 0x21143d983130aa6 0x12cc01c86f30d92 0x1be402085130d2e) (w 0x1b437b83f90222 0x4c44398300804f 0x7a40fd8561045e 0x4340bd407383e2)))) (q (q (q (w 0xdd422089290636 0x1cc09a8a7f1142 0x81c06d85f70c32 0x9c15f82c90596) (w 0x16ec01c86f30d92 0x1be402085130d2e 0x1b437b83f90222 0x50a039c67d004f)) (q (w 0x2d8c08c86f10302 0xdd42a8857b0eba 0x296c3d382bb052e 0x1b24039897d12ba) (w 0x144c34b80390de6 0xfe408886f90082 0x9c35b806d0dee 0xe60308930804f))) (q (q (w 0x12ea00cc0190375 0x1322020c51f0282 0x69a036c525029a 0x992031c06300d2) (w 0x9c3704073816e 0x36e5798358816f 0xf0a088c1490539 0x90c45f81198856)) (q (w 0x4c60fd80f68243 0x4e61e783cd002d 0x62c068851b0c11 0x44414a41438792) (w 0x46c00b411183f6 0x12244f841458866 0x147452d4149820a 0x5b40a48176829b)))))))) (q (q (q (q (q (q (w 0x6142e880230486 0xd9c17082868293 0xd1c01d8a3082bf 0x39c05a80628077) (w 0x1d411b809e82cb 0x1e5c0af8348813f 0x84a0afc233111a 0x13c2ea4169846e)) (q (w 0x5e601180ab04d2 0xd9c17081dd050d 0x22344b083490926 0x5fe08f82330796) (w 0x5040c6c15d02f1 0x11402680188283 0x12bc15187d106e2 0x279c52140198302))) (q (q (w 0x211411889a70aa2 0xd1c16485130576 0x85a022c243132a 0x5f41798081046a) (w 0xe144df404d8a6e 0x666291873c8303 0x26a0d0c87703d1 0x45e2b0809b822e)) (q (w 0x9fa027c04f13f1 0x12f20d4c24b0146 0x2f40a241ad8486 0x6e613485d0836f) (w 0xb7c17c88b90b5d 0x6e60dc81848377 0x1860308067034d 0x2a1a033ca710d15)))) (q (q (q (w 0x1ae20dfc45f0016 0x62636187bf0312 0x71e2e8818d0309 0xe0a0e7c5db0c15) (w 0xd320e8c3df0832 0x2d5c2ee41d9806e 0xbac04241db9386 0x216005806f00ea)) (q (w 0x13220eec4770e01 0x25c40d341e18546 0x25b40ea41f7859e 0x160412685c505a6) (w 0x206435c41fd8016 0x2a1a100c00f05ae 0x2a0a0e2c00b038a 0x2c42f4207846a))) (q (q (w 0x75600581d48413 0x232106c00b05a5 0x2c441408d8016 0x84e0058362841f) (w 0xa7210bc00b0529 0x2c54e42198016 0x2600580088437 0x103a10fc00b05d5)) (q (w 0x2c0cd42238016 0xae005802a8337 0xb9a112c00b1125 0x2c172423d8016) (w 0x94e00582728483 0x1b6a005c00b0221 0x2cc2088c2cf12e2 0xebc0ea42558306))))) (q (q (q (q (w 0x4ea132c207041a 0x162c1e880f106fa 0x27e11b8085013e 0x3c610980c3131d) (w 0x1334214802d0549 0xb60d382b30646 0x1aca09dc4af03c1 0x12bc15b802d018e)) (q (w 0x14bc3d8402d88a6 0x31e2a6854b01a2 0x1f20f0c06301b9 0x7aa03ec5230a4a) (w 0x24aa0f5c2110fde 0x20fc0f0421385aa 0x2baa139c297017a 0xc841e8406580ca))) (q (q (w 0x1c40a5858b0066 0x46a038c237048e 0xdb432a86b3001a 0xbfc181860d0466) (w 0xd020a5c70d0db2 0x1c14080890a76 0x1f4359823f0436 0x246c00881eb147a)) (q (w 0x52c15f871d0202 0x117c2338465090a 0x160437584630b06 0x28f411140078e7e) (w 0x1604003821f05e6 0x44c08e400788be 0x118c3848215065a 0x1f6296873f0dd6)))) (q (q (q (w 0x1acc1fa831f03b9 0x2262af835705aa 0x14b403e81b10a6a 0x16ec23183c50b5e) (w 0x1c543e38715090a 0x992003c6c1000e 0x117c00681c5010a 0x81c0ea407d80d6)) (q (w 0x474552807100de 0x69a038c06b0622 0x6c41088a190642 0x20c10a82d50d66) (w 0x16bc1ab807100fe 0x1214038c07d0b76 0x25c087809e80ff 0x87c03a82370072))) (q (q (w 0x1ac03e807f0073 0x118c003811f0caa 0x1dc1324007890a 0x1c3c840759556) (w 0x1f40e28074800f 0x195203ac06b08be 0x1214003811f00e2 0x195403a806b0072)) (q (w 0xe62428007023e 0x3f415281e70fd9 0x1c603b845d0426 0x1d401c8aab0906) (w 0x1c08f865500d6 0xdd442b400784e6 0xa4417181c1092a 0x11941e2870d0db2)))))) (q (q (q (q (q (w 0x1bac003879108ce 0x3408840398e7e 0x118c10880390caa 0x1b040c9845f0f22) (w 0x2044144039800e 0x340df811105e6 0x64c01c811f0caa 0x83448d4039800e)) (q (w 0x2f453d824d03fa 0x160422f848508c6 0x27341bd877480eb 0x204403b82030132) (w 0x4240408065036e 0x340df883f05e2 0x1d43c8811f0caa 0x121422f85810072))) (q (q (w 0xe608680ce801b 0x1c541648807000d 0x29c1134075801a 0xf1423284670f6e) (w 0x16aa03ec2c9045e 0x2aac18f845d1432 0x14b40fc82df0376 0x12142dd822f1466)) (q (w 0x3438a897d0e02 0x1d603a80070d82 0x16bc2d6852d0111 0x194038407f8236) (w 0x6dc08d807f107e 0x47c32a82f1017a 0x16ec1648075100e 0xf14003800d0e2a)))) (q (q (q (w 0x2a9c1e94007890a 0x114425381251376 0xaf42b18048801b 0xc8c0a9803307e6) (w 0x12606f8aa50502 0x12432a88870e01 0x127c38a8063154e 0x2b0c23c85b50422)) (q (w 0x1bdc229842106ae 0x3240314049800e 0x108414b887c80cb 0x1c11e86f680eb) (w 0x3203fc0490326 0x29ea006c5b50cb2 0x3240e48aa9005a 0x1c544be870104ae))) (q (q (w 0x1084229800d0e6e 0x1fc02480070dee 0x3240cd83f0800f 0xdfc2108a4904a6) (w 0x16042d98572801b 0x18c073402d865a 0x1c2c14d8423103e 0xa6c3104049801e)) (q (w 0x5bc024802d015a 0x382016c73f000e 0x1274211804982ca 0x19a016c007005a) (w 0x14c41a285c70dea 0x29640578a3300b2 0x19e183822f0162 0x117c1e287a10e89))))) (q (q (q (w 0x2dc016822f000e 0x2b7c361407f8e7e 0x3c385842314c2 0x19c31386c28107) (w 0x3c3858083015a 0xb405b807f0e22 0xb639f800702de 0x272203fc29b0091)) (q (w 0xb2041c00f011e 0x1eda016c007064a 0x108c03f40858a32 0x1a044c00700ff) (w 0x19c33a408f8846 0x2141bc40678486 0x2164be832d078a 0x25e19683c5018d))) (q (w 0xc1c56f807d0d75 0xb840c3407d801e 0x35c35d81f90f6e 0x1f43cb84b90ca2) (w 0xf1412b80170722 0xc1c00786fb0392 0xf92fa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3800421136335905292304),(3,16643981365),(4,8523427206779501207699),(5,11677368360),(6,123709823574161),(7,5050854819189080251962904271036457),(8,16980222140),(9,119860593524871),(10,122055656874036),(11,14631420108),(12,8523427204028574392360),(18,454911395147194409),(19,15033172055),(20,118759605182610),(21,120957957144628),(22,8322482229),(24,16912449588),(28,8052379082234613485014668005416964),(29,1182075619436239447877977903349492772235264004),(30,16979533911),(32,563005485335617581),(34,170158797800434582048920358064474422575108),(35,13758857361),(36,14497021992),(37,7248601167),(38,127005338247208),(39,262473513798528463865146286084),(40,563017579560869933),(42,123709958062288),(43,123710025072726),(46,79792683186276180993032196),(47,123617277219021112790482961),(48,80274080735272),(49,9799016488),(50,123709554761768),(51,32040334685963853599514665),(52,9195003944),(53,9731907624),(54,9335097462319832473640),(56,76170554811432745378578485),(57,101167351881780),(58,15100993576),(60,1135034114925101156),(61,463909248217456662),(63,2039848),(65,9187469459386795483177),(66,2535563674878206254928483712409641),(67,4575346525265165926444),(68,8053497896),(69,1071983719941390526),(70,12685000756),(71,14563606581),(72,37936372719621),(73,1794236),(74,1026900438627156068),(75,2535563674878206232410486246752304),(77,125906028175412),(78,140754267463855),(83,68724845813801),(84,563003285842878544),(89,262473514794756239832709087236),(91,15034138720),(96,100615448576132),(100,15101264019),(101,125902201888785),(102,1139541013222342862),(104,1459235006060298310),(105,1139537163924217958),(106,83022322901044),(109,32039854985043497655418929),(114,563003284902903825),(117,32039744250527063038402607),(118,1040450275608510599),(119,115461271502995),(120,7969961829225024602244),(121,1237124),(122,2150079035656135283372299070357508),(123,1031441974760751156),(125,68177841971287),(127,68725651234869),(129,972846245767192617),(130,68723033874464),(131,122605681082501),(133,262474421378372920821372215300),(138,1139536064412590180),(139,138004078633012),(140,53882311630898),(141,113812205387921),(144,2515281263763249659466419337093173),(145,17181663422),(147,53332488675407),(148,1062975421308510260),(149,59928753053704),(150,7969556445325915815973),(151,16980582452),(152,1031441968183803944),(153,37782953514402599168942084),(156,123709689569425),(157,1062976521021718568),(159,139103523578072),(160,262474119663390821331146940437),(161,4612163438475024457745),(162,112162937946257),(163,9150557938145075273781),(164,309517050045350568136123260968),(166,563005484933161013),(167,90718635196456),(168,125905154768936),(170,16711622708),(171,125905692565556),(172,8449581658395168972860),(173,125905155432500),(174,262474117966281354402810994707),(175,459420491997085713),(176,1026915284114505769),(179,56631425884201),(180,932340240353394728),(182,262473514683972175004889817109),(184,56630687752199),(185,262460819745340580137078677510),(186,876641),(187,3468379729264902316036),(188,32038563600350753170038802),(189,3911164658871674519556),(190,127005338427432),(191,56081603026961),(192,138554371514557),(193,127004801294376),(194,68723168157716),(196,9298185933924776460341),(197,884753),(198,262474117966281354402811125781),(199,118757121228840),(200,574473698252265853157117050920),(201,1116994424627699753),(202,279256165937225769),(204,1139536614907412685),(205,972893528056283281),(208,990895284060987444),(209,56631627210784),(210,55528894382125),(211,9798992004),(212,30239120072723),(213,1044961022799356058),(214,562980193548214313),(215,118755645235253),(217,53332153065480),(218,128105520898088),(219,112162938216593),(220,68723637936181),(221,1153043556907606049),(222,136355080093737),(225,1031441968183820340),(227,37782843032098190253195304),(229,13221568582),(230,8523364136588206456872),(231,2662677),(232,1761485),(233,17614238573116594006839822205619388460),(234,12483674284),(236,38487470694407),(237,309517049307305146660197597225),(239,3800466176180469694480),(240,101165137281064),(241,1843419),(242,101166076813364),(244,103366039732276),(247,9298203974172413624516),(248,103366442385460),(249,1135028608575184949),(250,53332421566486),(251,101165137281169),(252,562984041973194793),(253,12415565864),(256,1121521658252148777),(258,12416639028),(259,788209658779205672),(260,120958896947372),(261,12282388532),(263,140752387948716),(264,14899970195),(267,11678351412),(268,101166748041268),(269,139102986289324),(270,56630217924649),(272,1139532216121892960),(273,139105000063150),(274,120960775667844),(276,7181492294),(277,20342508789766),(280,32040260853936719080628262),(282,97318524297256),(284,1031445274101579885),(285,83022859837526),(286,1843384),(288,120957957185588),(294,127008627212463),(295,103916265316404),(296,16980090932),(297,123707340284036),(298,69823804943393746922299432),(300,118755645235260),(301,71939609680689989180268552),(304,6241755206),(307,1499188),(308,279253417023807509),(309,16912310325),(310,14362280022),(311,124806919127092),(312,56631359103055),(313,1499176),(316,1139528365683712054),(320,127008962027560),(321,8707908163813708087502),(322,56628540153892),(327,828762948696899734),(328,53330475032593),(329,125906363392052),(331,12416639016),(335,118759604920360),(336,16980049972),(337,128108608659496),(338,1135028063920291893),(339,67625804152854),(340,8389484597),(341,15369691269),(343,9298149913381074763829),(346,138001058660404),(348,116010826104884),(359,12349218951),(360,12282265652),(362,1810638),(378,139103590686940),(387,67),(388,136354810109969),(389,114905878028356),(390,995413171164913717),(391,963849493483921494),(396,360318210316558377),(398,1459221259547115524),(402,2040033),(409,20771337597356400662571190830609244164),(412,100615448461398),(414,118761685827731),(415,125358822285444),(417,15100723336),(419,262473513798528459466831339524),(420,7382769681),(424,10067533876),(426,192420978090061),(427,219),(430,125903813255220),(440,8560329705974331129990),(444,2150183035314890539879303909785666),(447,1843396),(448,37480722248663321169739820),(454,140752387932310),(457,463924644199129120),(525,1843415),(531,7010587004608040738951),(532,1031448574247338157),(535,262470492037476332793527459884),(539,963850594338021462),(565,1576312102623821902),(581,16980410593),(588,1134987380178100348),(593,139104060407996),(624,1761476),(633,53332488708183),(642,1010196854899879905402200621122),(644,6510329948),(647,68726724984891),(660,9335178526562966798481),(661,138554371571884),(668,1040455772629491847),(671,53330340814865),(694,68723436593188),(703,1837536825943212090),(705,16980361435),(734,68723033874473),(744,68723168157732),(745,3318025),(750,68723637919785),(761,1769972931565568044),(765,1819512527466643500),(766,1842030525603495980),(774,14942340130748496445506),(776,14610298737421724516418),(777,7969241165312574136329),(778,3318111),(793,125909182644429),(794,963850593599782998),(795,819735405523927094),(812,16980336856),(823,139103724904655),(843,8389492795),(854,876585),(857,1117012568181407864),(871,123710025072775),(909,139105000063164),(914,108313439240333),(918,56631157776406),(923,16846127320),(925,34088551882774),(927,215),(929,10134519894),(932,2535563673064743729522496907083842),(938,34088820334630),(939,56631157776435),(941,60480052568151),(942,262470492037476332793191841836),(949,990843600907141190),(952,101708449873960),(959,32989040254996),(966,563000534983155732),(968,6510329888),(971,6510329873),(974,17614360195764021198591594200123359236),(982,68726255386672),(983,32989040255012),(987,7248412713),(991,1026920778988101686),(993,936845491261546632),(998,30240126844950),(999,8389607469),(1004,6510313489),(1012,55528894308390),(1022,14765490323),(1026,125908847100037),(1027,4026867744),(1032,8265069183311872639112),(1055,1499283),(1058,68727664844860),(1066,4563542024),(1067,4563738641),(1077,43985028849681),(1084,56631627538470),(1091,8389435409),(1105,6510116872),(1121,463924642386993193),(1124,391843407506776071),(1128,125359091237052),(1131,68725651120160),(1135,56631425687559),(1138,56631426277455),(1153,68723436609568),(1156,10134519862),(1157,118761349234696),(1164,1819512527802261548),(1169,56630687973398),(1179,68726255534157),(1181,563017029805056045),(1182,56628540227631),(1184,68725651431484),(1204,77380034145969475148890263),(1214,68726255165481),(1218,15101296850),(1220,1013431976714764369),(1223,972895731106570390),(1226,68723033915428),(1229,122609238196278),(1233,999919528296767623),(1235,68726724976693),(1236,69218973049151613246545970),(1237,2072791),(1238,14496628871),(1239,140752589668560),(1241,14765719699),(1246,901137),(1249,7382630441),(1251,1802455),(1253,9335178522155524005921),(1254,100617260679318),(1255,116010759012502),(1258,16980476129),(1262,139103523537084),(1272,563000534513369133),(1274,391858251249369095),(1278,1044962120431952038),(1282,137454457438383),(1284,139104998924305),(1292,16846127300),(1298,15235514564),(1299,252559716987521837668862312452),(1304,2028404386586195586886435954900998),(1305,7382769712),(1308,53332153065540),(1313,262474118076930293647676858374),(1315,454892702644117512),(1318,1463728156904374316),(1319,1071984270166999175),(1320,14496702599),(1324,463901001410486280),(1325,68726725247029),(1329,56630687957060),(1330,2028404387190916764624879892971526),(1331,1031414484353220741),(1334,14497022099),(1336,1819512527668027438),(1338,563000534983155748),(1355,13503516617594357866549),(1363,9150598490336890331256),(1376,16778911919),(1398,118757323317381),(1413,5369077797),(1422,125908712800453),(1435,454896551404675113),(1444,8781690634858375987335),(1451,4095654600562530762796),(1455,238718819206479876),(1457,56631627538511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2738947 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x20c0d38a510c8d 0x10ec4d983f1100a 0x80404287970a12 0x3c4be830700ce) (w 0xb4136808f0552 0x1cfc05b8089000e 0x3c1928006801f 0x3e241820e800f)) (q (w 0x10ba016c48706f1 0x1c2a03ec27d03ea 0x10f4279408381a6 0x160c09c89ae810b) (w 0x62c32585b508f2 0x1cfc37689d50a22 0xb1c1608b568113 0x26639f86e4811f))) (q (q (w 0x1bb204fc73f0dcd 0x1cfc37040af8e7e 0x31e13c86c28163 0x248c4a082610059) (w 0x1d5a067c32d0e5a 0x1e3412f80d3805a 0x34c53a40d7865a 0x28c196822b1462)) (q (w 0x39e18380cf01ae 0x10fc1a583770b29 0x1cfc37140fd877a 0x3ee07d86e68213) (w 0x1412086c2350f85 0x14449d410f887e 0x10ec09a823880a3 0x3fe07f856d134e)))) (q (q (q (w 0x1bb2088c421035d 0x10843718111027e 0x44e058841b016e 0xea00cc2970031) (w 0x4ec29581d702ba 0x18cc3d781350046 0xc1c2c482c90efe 0xee12184210966)) (q (w 0x275433786590199 0x6435a803b0dda 0x44c37386e50842 0x762066c0b10836) (w 0x8c0968a27007e 0x8c40d287af02ba 0x1ae2089c77f01d6 0x1c1fc80c7035e))) (q (q (w 0x5740228a64823b 0xed41a58b0b065e 0x10ec1fb849f062e 0x1ebc01184790666) (w 0xb2412c818501d6 0x9ac1218421060e 0x3340138007007a 0x18c034833e808b)) (q (w 0xdc2b1890a81d7 0x58c5218371007e 0x1cec3e682e105c6 0x3ac06f80ad0176) (w 0x18c0da8a6c81d7 0xf6c1dc860c824b 0xfc01b89f5069e 0x5ec521861506aa))))) (q (q (q (q (w 0x6c17082e31232 0x2b4079873b0f9a 0x694075812501be 0xfe418380450e06) (w 0x1d408e826b0486 0x334013803d0842 0xc5c42a401b800e 0x51c0f780530cae)) (q (w 0xfe079863301be 0x191a022c06501bd 0x37c0a3805310aa 0xc5c48480070ad6) (w 0x12bc151863303de 0x1c2108281007a 0xfe400d80270032 0x9ac01d4065819a))) (q (q (w 0x6c0328007007a 0x6401f80cd004e 0x12bc15183f90ad6 0x6c1408007007a) (w 0x6606680270842 0x6e0668075004d 0x33401380750d75 0x90c089403b8032)) (q (w 0x1c1418386fb0076 0x20c16480270842 0x1c06683f90032 0xc8c07980448077) (w 0x6c35d82431352 0x108404182c90076 0x9c1fc80070032 0x9cc35a4019819a)))) (q (q (q (w 0x3140e680e28037 0x51c323403b852e 0x2fc20684630f2e 0x10641ef80ed0076) (w 0x64003856b0036 0x6ac0ea403b89a2 0xf8c074817d01de 0x12bc14081a706e2)) (q (w 0x1444141403f8546 0x293c29685350a8e 0xf144848357007e 0x6415184af0502) (w 0x11601d83f909a2 0x16a41c880711335 0x15e406d852d00d6 0x15342a383750c8e))) (q (q (w 0x214422850f14b6 0x16ec0c483c5110e 0x9ac242856b0f7e 0x31c16486b9007a) (w 0x114003830707f2 0x9cc26880190076 0xf14585816c8077 0x90c12f825d04d6)) (q (w 0xfc12a8016808b 0x195c023835700d6 0x3cc022817f057e 0x12cc14084af0292) (w 0x64135803b07f2 0x116003803d09a2 0x17440c281410291 0x63412f40658032)))))) (q (q (q (q (q (w 0x2fe12181a504ba 0x11c00b8169001d 0x57c32b806b009a 0x64242856b0b76) (w 0xd5c01d800709a2 0x1c0c0d280bf057e 0xf4135804500ca 0xec121800709a2)) (q (w 0xc7c0eb852a801f 0x6e4265813b068e 0x17440c281350046 0xec007809f0b12) (w 0x11615184af0966 0x97c1e28b0b0319 0x6404f824304ba 0xcdc4fe40c589a2))) (q (q (w 0x4404981830026 0x26ac22f803f0436 0xec07980c5057e 0x114057806d0502) (w 0x4e25782a3001e 0x134401d809f017d 0xafc22f89dc807f 0x6940e380af007e)) (q (w 0x3c04f80130212 0x3e01d824309a2 0x4e12e822b04bd 0x97c12e802302ed) (w 0x43c0a6403b8486 0x119c23285fd0c1a 0x6e401d82e11232 0x24f40a481a50592)))) (q (q (q (w 0x9ac0328243060e 0x48201fc007007a 0x1f641ba802d0956 0x119c1e280050696) (w 0x77a016c32d060e 0xfc041802d0f2e 0x1c01e800f04d6 0x18c4d681a6805b)) (q (w 0x4043fe83f7005e 0xbe21082bf03e6 0x90c12f822b04f9 0x42c3ce403f8f5e) (w 0x2c2c1da8054808b 0x1ebc011803f008a 0x5c423c802f04be 0xf4121830704d6))) (q (q (w 0x2dc2108019000e 0x1741a74019805a 0x1d7419583b711ca 0x12ac49b855b0af6) (w 0xd1c2e98003014a 0x90c49e85fb02f2 0xb840c285d10046 0x2c2a001c3070372)) (q (w 0xc4f88105091a 0x26437382430ba2 0x1252001c00f0032 0x12c4e5879108d6) (w 0x168c30a8511078a 0x1b9c15f830d14e2 0xb62c08243127a 0x15fc04381190a11))))) (q (q (q (q (w 0x2942fe84ab0ab6 0x9a40bc82e1068e 0x1ebc011893d0dce 0x1bb4016824304be) (w 0x6400780990006 0x1ebc1e28b0a8007 0x3ca001c003058e 0xabc1a1810902b2)) (q (w 0x84409c80630222 0xdfc2298357093e 0x11e416485890842 0x66402b84a08047) (w 0x1bb4110848b0b6a 0x8c3708421000e 0xe00c80030dc2 0x3e00782730d75))) (q (q (w 0x6619682a71089 0x237c009824502e5 0x1d6c43c81ff0032 0x6616484ab0082) (w 0xd418e81cf0155 0x142000c0a30002 0x4073801301a6 0xcb406780fd01ae)) (q (w 0x9ac1648019060e 0xc0078007007a 0x18dc36789888003 0xc5c191831f0696) (w 0x10841bf84530192 0x1d4088832d0d72 0xc0078001016e 0x413980c68003)))) (q (q (q (w 0x6a000c0070006 0x639f80010006 0x1bc16f81070115 0xe05680f30e76) (w 0x14c523807904b5 0x14b432b800301ba 0x19c519808302fe 0x121407d86ed078a)) (q (w 0x1c39f8001045e 0x5ac1a98a968007 0x17cc0d483810c56 0x65409b817905c2) (w 0xafc3bf8b370f5e 0x1edc18c85110946 0xc22f83c51466 0x31c0c980fb045e))) (q (q (w 0x1c000873f0ad6 0x3e11e80b68007 0x15ac0c980030e7e 0x18d2001c0070002) (w 0x5e4050843714ce 0x192c3718135059e 0x61429f8b370f5e 0x6b4154873f0592)) (q (w 0xdcc09540138002 0x43c03e819714b6 0x8ac2fe84670f9a 0x265417182e10076) (w 0xc1c0fc82c9030a 0x412188c9035a 0x415481930026 0x4e003856b0006))))))) (q (q (q (q (q (q (w 0x266a00cc0250001 0x76c0dd80ff063e 0x16f440383c50b76 0xb2400c86b90bba) (w 0x162424280130d6a 0x439f856b0552 0x64c00780070006 0x1c000873f0ad6)) (q (w 0xfd410189ce8007 0x20421b831f1022 0x2f441f81b70236 0x1edc288822305de) (w 0x2824325845f078a 0x437680030b02 0x2d7a007c73f016e 0x974131801d006e))) (q (q (w 0x4f43f482bf033e 0x192c00781150a52 0x160405b845f1412 0x1c39f86ed045e) (w 0x6da007c0890002 0xbc408d81bb00e2 0x2f441f84370bba 0x1b8c40380cb0c96)) (q (w 0x15ac4be82c90b76 0x162400180070002 0x4e39f80b7001e 0x18d41a180431399) (w 0xfc406483390ace 0x10840d786e30646 0x4c007837f08a6 0x5a007c73f0006)))) (q (q (q (w 0x10a2009c093008e 0x23c1a4401b944a 0x9d432b853f0522 0x2dc000826b0006) (w 0x1c42d7401d8e7e 0x2f417881b70236 0x28cc296883f0932 0x15ac05b85bb003a)) (q (w 0x3c01e80030e7e 0x76000822f000e 0xdfc18b88570001 0x195c229800c8047) (w 0xf4001801d0046 0x2c72006c007001e 0x201c07f81bb0906 0x16ec05381db0bba))) (q (q (w 0x643278357078a 0x34164853f0ad6 0xc13a873f016e 0x4007803d04d6) (w 0x64007401d800e 0x6c15240198592 0x51416a8b1d00ee 0xc09180bd0236)) (q (w 0xf42b585bb003a 0x1c00785dd05be 0x1bea00dc00d0002 0x25c029855d04b6) (w 0x14b41b680710b56 0x6ec05e811b028a 0x6c1e280851466 0x177440385bb05be))))) (q (q (q (q (w 0x2dc00e8019045e 0xc39f83070ad6 0x3c01e800104d6 0x1e00682c9000e) (w 0x69c2b384270685 0xc8c06483f104a6 0x3e229837f0842 0x25200cc023000d)) (q (w 0x193c05e8a5115da 0x40c001800f0032 0x177416f80070842 0xc2000c001001a) (w 0x3c2001c0011356 0xaac1ef8419031e 0xcf40d340078002 0x1c6a006c0ed066a))) (q (q (w 0x1604007c00104a2 0x661e287b70a22 0x6405b822105e9 0xc018803d0262) (w 0x2b0410440038002 0x94400886b30a4a 0x16041ab800f08be 0xc000812f0002)) (q (w 0x85a001c0010062 0x10c44d1400f8136 0xaac0f28017034e 0x7ec0038419138e) (w 0x460008130800f 0x7440008151000d 0x40fd823c800f 0x240068b1c8037)))) (q (q (q (w 0x10641ef80ed034e 0xd42004c2ab09c2 0x604265400d8002 0xc2c482a30276) (w 0xfd200ec00102a2 0x8e5608b1d05aa 0xad415c800b06ae 0x9600081fb02a2)) (q (w 0xae41ab80230431 0x1d52011c001056a 0x296400f8133009e 0x8bc0b58285043a) (w 0x93c266402d8002 0xbe0008013163a 0x120c2d481170719 0x4a43a1802f006b))) (q (q (w 0xd5c0168099095e 0x144439f80f70c96 0xc2429680a70f6e 0x121451983c50b76) (w 0xc04f85890966 0x3d2016c001045e 0x92412587cf02ce 0x7c30985530aae)) (q (w 0x8bc04f828514b2 0x4a45a48224803f 0x674288845302c6 0x12bc117805b0316) (w 0x108431980170a6a 0x152017c00103c6 0xbc32580378272 0x7c04c800900ae)))))) (q (q (q (q (q (w 0x2c421081e30c66 0x272004c003005a 0x2c7416a808d1432 0x4e00083570026) (w 0x183402c89190071 0xc1c51c88a30c22 0xca421d876a803f 0x2440598467024e)) (q (w 0x1edc00fc519003e 0x8bc1e28085014e 0x240ba83070966 0x3a016c003004a) (w 0x201411285670a72 0x18cc00b8453130a 0x425781e30842 0x7bc0e580de801f))) (q (q (w 0x230c03d84a9015a 0xbe268832d037a 0x11d418480370ca1 0xdc0078026806f) (w 0x18cc00b8589005e 0x9c00181e30842 0x260128009005a 0x146c06882c31499)) (q (w 0x62c0a182fd0a62 0x3e1e48233137a 0x5412080610219 0x2a9c000847908a6) (w 0x2ca00ac65506ae 0xd3c53180fd0042 0xf141388085065a 0xafc35e801d0d76)))) (q (q (q (w 0xb440f8826f016e 0xc25987710036 0x44183800102a2 0x40e14007800e) (w 0xd72008c0090e7e 0xd4009401d8002 0x146429680970d76 0xc243db89c30c8e)) (q (w 0x16ec1e28085045e 0x2435e80030b12 0x1c1fc80b70002 0x4e00483070022) (w 0x7421d87d90c8d 0x4c07980d9100a 0x2400883f9016e 0x2a404880b28027))) (q (q (w 0x8b408f886b01ca 0x6cc0fb8647078e 0x1af400680dd00a6 0xae407c83f4803b) (w 0x354191803303e2 0x4c00e80f302b6 0x1c1fc8307016e 0xc00884b30012)) (q (w 0x14e435d40038002 0x1c941a6802b065a 0xc5c06f819b00a6 0x26c05d80010ac6) (w 0xc8c4c282250ace 0x5c1bf84530192 0x40f184210c66 0xe00880090006))))) (q (q (q (q (w 0x55c14780730181 0x82c1688293040a 0xa2001c0030002 0x55401180e1016a) (w 0xc21180010006 0x69c03481908007 0x2600081e8800f 0xc2008c0010119)) (q (w 0x415040138002 0x7600081fa802f 0x99a010c001029d 0x400540238002) (w 0x600081a08017 0x69a012c0270161 0x263c06180b9053e 0x10644e383df05aa))) (q (q (w 0x4543814027803a 0x1ae2014c0030e02 0x122011c0030046 0x7b40b0402b8842) (w 0xc08080010012 0x122a000c8d10ace 0x3c00240098006 0x8f437783c5065a)) (q (w 0x1cfc01486fd003a 0xc35c80030212 0x3e00e8016800b 0xe4c3a440298026) (w 0xb608f87d90f2e 0x1ac06e823b040d 0x9c005802d0c96 0xa42558307126e)))) (q (q (q (w 0x9e002809f003a 0x74013802b0161 0x43c02f875c804f 0x235c0e9402d887a) (w 0xe4c072802d0922 0x47c25589030346 0xb6196822903be 0xc1c016801b0049)) (q (w 0x6e00280270052 0x2143d6869701b5 0x24dc1e2851316c6 0x12ac183823d004a) (w 0x1af400280270052 0x92002c01b003a 0x340f0401b8056 0x161398004801b))) (q (q (w 0x1bb4005804d061d 0x140848099001e 0x1a007c0030e7e 0x2ec05a802109ee) (w 0xc00e800d01e6 0x5f44b4824c800f 0x2c00682f30a6e 0x74003800b8b76)) (q (w 0x6c007803d090a 0x5c0054007803a 0x121400e80050e12 0x221c00a4005800e) (w 0x1437b848b0e2a 0x9cc00180070e02 0xc000400580fe 0x28140084001800a)))))))) (q (q (q (w 0x11e422980010e6e 0x2e0018108800f 0x9400980190009 0x8bc3d6800a801b) (w 0x3e0028025078a 0x1eb42a6801f0d71 0x8bc05486ad014e 0x3c0018005078a)) (q (w 0x3e012800d060e 0xf1411787ad0045 0x940078275000a 0x240094005801a) (w 0xafc22980008013 0x2c000c42104b2 0x1bea005c0050012 0x1c24f83170616))) (w 0x11e4210845306fe 0xe00580050006 0x1400180010011 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h28 h32 h36 h44 h52 h56 h58 h59 h64 h74 h76 h78 h79 h96 h100 h106 h120 h122 h123 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2738947 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3612⟩,⟨(R u79 Z334 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u127 (R u79 Z2427 79) 127),Z4013⟩,⟨(R (R u78 (R Z723 u74 74) 78) u80 80),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z4145⟩,⟨Z971,(R u101 Z1935 101),(R u127 (R u121 Z3132 121) 127),Z971⟩⟩,⟨⟨(R u1 Z39 1),(R u56 Z1192 56),(R u106 (R u76 Z2262 76) 106),Z3756⟩,⟨Z406,(R Z1442 u96 96),(R Z2484 u80 80),Z4037⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u106 Z1756 106),Z2778,(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨Z1016,(R u101 Z1986 101),(R Z3207 u122 122),Z1016⟩⟩,⟨⟨(R u65 Z116 65),Z1235,(R (R Z2351 u14 14) u42 42),Z3899⟩,⟨(R u76 Z546 76),(R u32 Z1501 32),Z2579,Z4062⟩,⟨Z901,(R Z1815 u100 100),(R u56 Z2863 56),Z901⟩,⟨(R u21 Z1046 21),(R u56 Z2025 56),Z3319,(R u21 Z1046 21)⟩⟩,⟨⟨Z173,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2375 78),Z3985⟩,⟨(R (R u76 (R Z614 u74 74) 76) u80 80),(R u32 Z1554 32),Z2636,Z4124⟩,⟨Z932,(R u101 Z1892 101),(R u121 Z2941 121),Z932⟩,⟨(R u21 Z1083 21),(R u121 (R u106 Z2096 106) 121),Z3471,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1159 85),Z2214,Z3639⟩,⟨(R u79 Z346 79),(R Z1390 u123 123),Z2439,Z4020⟩,⟨(R u79 Z764 79),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z4151⟩,⟨Z981,(R u101 Z1939 101),Z3158,Z981⟩⟩,⟨⟨(R u65 Z64 65),(R u56 (R u32 Z1197 32) 56),(R u37 Z2278 37),Z3817⟩,⟨(R Z455 u74 74),(R u21 Z1458 21),Z2488,Z4043⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1770 36),(R Z2802 u120 120),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1027,(R u101 Z1996 101),(R u127 (R Z3258 u123 123) 127),Z1027⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1248 57),(R u106 Z2361 106),Z3905⟩,⟨(R u79 Z551 79),(R u32 Z1513 32),(R Z2589 u122 122),Z4085⟩,⟨Z920,(R u36 Z1831 36),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z920⟩,⟨(R u85 Z1062 85),(R u56 (R u36 Z2030 36) 56),Z3327,(R u85 Z1062 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1325,(R (R Z2406 u15 15) u63 63),Z3992⟩,⟨(R u79 (R u78 Z645 78) 79),(R u127 Z1592 127),(R Z2644 u123 123),Z4128⟩,⟨Z944,(R u101 Z1898 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z944⟩,⟨(R u85 Z1105 85),(R u121 Z2109 121),Z3495,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1169 85),(R Z2221 u123 123),Z3665⟩,⟨Z386,Z1422,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4026⟩,⟨(R u79 Z768 79),(R u101 (R u65 Z1698 65) 101),Z2753,Z4158⟩,⟨Z988,Z1958,(R (R (R Z3180 u58 58) u64 64) u190 190),Z988⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z1201 56),(R u101 Z2304 101),Z3824⟩,⟨Z532,(R u85 Z1481 85),Z2537,Z4048⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,(R u56 Z2813 56),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1033,(R u101 Z2000 101),(R u127 (R Z3263 u123 123) 127),Z1033⟩⟩,⟨⟨Z139,(R u121 Z1271 121),(R u106 Z2367 106),Z3911⟩,⟨(R u79 Z557 79),Z1533,Z2594,Z4090⟩,⟨Z924,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u57 Z2924 57),Z924⟩,⟨(R u85 Z1068 85),(R (R Z2058 u100 100) u120 120),Z3353,(R u85 Z1068 85)⟩⟩,⟨⟨Z285,(R (R Z1339 u74 74) u122 122),(R u127 Z2414 127),Z4000⟩,⟨(R u79 Z657 79),(R u127 (R u79 Z1598 79) 127),Z2677,Z4134⟩,⟨Z956,(R u37 Z1907 37),(R (R Z3099 u122 122) u123 123),Z956⟩,⟨(R u85 Z1110 85),(R (R u106 (R Z2166 u74 74) 106) u122 122),Z3506,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,(R u106 (R u76 Z2253 76) 106),Z3749⟩,⟨(R Z401 u80 80),(R u76 Z1430 76),Z2464,Z4031⟩,⟨(R (R u79 Z773 79) u80 80),(R u36 Z1724 36),(R u56 Z2767 56),(R (R u79 Z773 79) u80 80)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1969 37),Z3200,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1230 u96 96) u120 120),Z2325,Z3868⟩,⟨(R u76 Z542 76),(R u85 Z1490 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4057⟩,⟨Z896,Z1811,Z2851,Z896⟩,⟨Z1037,(R u56 (R u36 Z2017 36) 56),Z3302,Z1037⟩⟩,⟨⟨(R u36 Z157 36),Z1282,(R u78 Z2371 78),Z3981⟩,⟨(R u76 Z601 76),(R u78 Z1545 78),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4097⟩,⟨Z928,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z928⟩,⟨(R u21 Z1077 21),Z2064,Z3418,(R u21 Z1077 21)⟩⟩,⟨⟨(R u78 Z290 78),Z1358,(R u127 (R u79 Z2418 79) 127),Z4006⟩,⟨(R u78 Z717 78),(R u32 Z1614 32),(R (R Z2696 u100 100) u120 120),Z4139⟩,⟨Z967,(R u37 Z1913 37),Z3105,Z967⟩,⟨(R u21 Z1130 21),Z2170,Z3522,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3613⟩,⟨(R u79 Z335 79),Z1375,(R u127 (R u79 Z2428 79) 127),Z4014⟩,⟨(R u79 Z761 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z4146⟩,⟨Z972,(R u101 Z1936 101),(R u121 Z3137 121),Z972⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1193 32),(R u106 (R u76 Z2265 76) 106),Z3773⟩,⟨(R u1 Z408 1),Z1447,(R Z2485 u80 80),Z4040⟩,⟨Z830,(R u106 Z1758 106),Z2796,Z830⟩,⟨Z1020,(R u101 Z1987 101),(R Z3209 u122 122),Z1020⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1239 57),(R (R Z2354 u14 14) u42 42),Z3900⟩,⟨(R u76 Z547 76),(R u32 Z1504 32),Z2583,Z4063⟩,⟨Z903,(R u36 Z1819 36),(R u56 Z2869 56),Z903⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2026,Z3321,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2382,Z3986⟩,⟨(R u76 (R Z615 u74 74) 76),(R u32 Z1558 32),Z2639,Z4125⟩,⟨Z936,(R u101 Z1894 101),(R u121 Z2942 121),Z936⟩,⟨(R u21 Z1085 21),(R u121 (R u106 Z2100 106) 121),Z3488,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1166 85),(R Z2217 u123 123),Z3641⟩,⟨(R Z349 u69 69),(R Z1391 u123 123),Z2444,Z4021⟩,⟨(R u79 Z765 79),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),Z4152⟩,⟨Z982,(R u101 Z1940 101),Z3167,Z982⟩⟩,⟨⟨(R u65 Z65 65),(R u56 Z1198 56),(R u37 Z2281 37),Z3820⟩,⟨(R (R (R Z481 u12 12) u14 14) u42 42),(R u21 Z1462 21),(R u57 Z2490 57),Z4044⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1771 36),(R Z2803 u120 120),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1028,(R u101 Z1997 101),(R u127 (R Z3259 u123 123) 127),Z1028⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1251 57),(R u106 (R u78 Z2362 78) 106),Z3908⟩,⟨Z554,(R u32 Z1515 32),(R Z2591 u122 122),Z4086⟩,⟨Z921,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z921⟩,⟨(R u85 Z1064 85),(R u56 Z2031 56),Z3328,(R u85 Z1064 85)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1336 u122 122),(R (R Z2408 u15 15) u63 63),Z3997⟩,⟨(R u79 (R u78 Z647 78) 79),(R u127 (R u79 Z1595 79) 127),(R Z2645 u123 123),Z4130⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),Z3052,Z945⟩,⟨(R u85 Z1107 85),(R u106 Z2148 106),Z3500,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1170 85),(R Z2222 u123 123),Z3668⟩,⟨Z392,(R u76 Z1423 76),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4027⟩,⟨(R u79 Z770 79),(R u101 (R u65 Z1703 65) 101),(R u56 Z2764 56),Z4159⟩,⟨Z989,(R u37 Z1959 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z989⟩⟩,⟨⟨(R Z87 u74 74),(R u56 (R u32 Z1202 32) 56),(R u101 Z2310 101),Z3825⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1482 85),Z2541,Z4052⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,(R Z2832 u63 63),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1034,Z2009,(R u127 Z3291 127),Z1034⟩⟩,⟨⟨Z141,(R u121 Z1274 121),(R u106 (R u78 Z2368 78) 106),Z3913⟩,⟨Z558,(R u78 Z1536 78),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4092⟩,⟨Z925,(R u37 Z1873 37),(R u57 Z2925 57),Z925⟩,⟨(R u85 Z1073 85),(R (R Z2060 u100 100) u120 120),Z3357,(R u85 Z1073 85)⟩⟩,⟨⟨Z286,(R (R Z1340 u74 74) u122 122),(R u79 Z2415 79),Z4002⟩,⟨(R u78 Z705 78),(R u127 (R u79 Z1599 79) 127),Z2682,Z4135⟩,⟨Z957,(R u37 Z1908 37),(R (R Z3100 u122 122) u123 123),Z957⟩,⟨(R u85 Z1111 85),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3517,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1187 32),(R u76 Z2256 76),Z3752⟩,⟨(R Z403 u80 80),(R u76 Z1434 76),Z2469,Z4032⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1728 36),(R u56 Z2768 56),(R (R u79 Z774 79) u80 80)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z3204,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1232 u96 96) u120 120),Z2329,Z3870⟩,⟨(R u79 (R u76 Z543 76) 79),(R u85 Z1493 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4058⟩,⟨Z897,(R Z1812 u100 100),(R u127 Z2852 127),Z897⟩,⟨Z1039,(R u56 Z2019 56),(R (R Z3316 u96 96) u120 120),Z1039⟩⟩,⟨⟨(R u36 Z160 36),Z1288,(R u106 Z2372 106),Z3982⟩,⟨(R u76 Z611 76),(R u78 Z1546 78),Z2626,Z4098⟩,⟨Z929,(R u101 Z1889 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z929⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),Z3420,(R u21 Z1078 21)⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u127 Z2420 127),Z4007⟩,⟨(R (R u78 (R Z718 u74 74) 78) u80 80),(R u32 Z1620 32),(R (R Z2698 u100 100) u120 120),Z4141⟩,⟨Z968,(R u101 Z1932 101),(R u57 Z3111 57),Z968⟩,⟨(R u21 Z1133 21),Z2181,Z3524,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3632⟩,⟨(R u79 Z343 79),Z1384,Z2435,Z4017⟩,⟨(R u79 Z762 79),Z1659,(R u37 (R u21 Z2719 21) 37),Z4148⟩,⟨Z979,(R u101 Z1937 101),(R u127 (R u121 Z3143 121) 127),Z979⟩⟩,⟨⟨(R u1 Z44 1),(R u56 Z1195 56),(R u76 Z2268 76),Z3811⟩,⟨(R u1 Z415 1),(R u21 Z1449 21),(R Z2486 u80 80),Z4041⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1761 u100 100),Z2797,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1022,(R u101 Z1988 101),(R u127 Z3245 127),Z1022⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1242 57),(R u106 Z2356 106),Z3901⟩,⟨(R u76 Z548 76),Z1507,Z2586,Z4083⟩,⟨Z906,(R u36 Z1822 36),(R u56 Z2875 56),Z906⟩,⟨(R u85 Z1060 85),(R u56 (R u36 Z2028 36) 56),Z3322,(R u85 Z1060 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1316,Z2383,Z3990⟩,⟨(R (R u76 Z616 76) u80 80),(R (R Z1579 u15 15) u63 63),(R Z2641 u123 123),Z4126⟩,⟨Z941,(R u101 Z1895 101),(R u121 Z2943 121),Z941⟩,⟨(R u85 Z1103 85),(R u121 Z2102 121),Z3489,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1167 85),(R Z2219 u123 123),Z3661⟩,⟨Z353,(R Z1392 u123 123),Z2450,Z4024⟩,⟨(R u79 Z766 79),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),Z4156⟩,⟨Z983,(R u101 Z1941 101),Z3178,Z983⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1199 32),(R u37 Z2284 37),Z3821⟩,⟨Z512,(R u85 Z1475 85),Z2511,Z4045⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1773 36),Z2806,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1031,(R u101 Z1998 101),(R u127 (R Z3260 u123 123) 127),Z1031⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1265 121),(R u78 Z2365 78),Z3909⟩,⟨(R u79 Z555 79),Z1518,(R Z2592 u122 122),Z4087⟩,⟨Z922,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z922⟩,⟨(R u85 Z1065 85),Z2046,Z3351,(R u85 Z1065 85)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1337 u74 74) u122 122),(R u127 Z2411 127),Z3998⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1596 79),(R Z2646 u123 123),Z4131⟩,⟨Z946,Z1905,Z3095,Z946⟩,⟨(R u85 Z1108 85),(R u106 Z2154 106),Z3501,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1171 85),(R u106 Z2250 106),Z3670⟩,⟨Z395,Z1424,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4028⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 (R u65 Z1704 65) 101),(R u56 Z2765 56),Z4165⟩,⟨Z990,(R u37 Z1960 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z990⟩⟩,⟨⟨(R u1 Z90 1),Z1214,(R u101 Z2317 101),Z3854⟩,⟨(R u79 (R u76 Z539 76) 79),(R u85 Z1487 85),Z2548,Z4055⟩,⟨Z883,Z1808,(R u127 Z2849 127),Z883⟩,⟨Z1035,Z2011,(R u127 Z3293 127),Z1035⟩⟩,⟨⟨(R u36 Z148 36),(R u121 Z1277 121),Z2369,Z3915⟩,⟨(R u76 Z599 76),(R u78 Z1543 78),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4093⟩,⟨Z926,(R u37 Z1875 37),(R u57 Z2926 57),Z926⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2062 u100 100) u120 120),Z3412,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1341,(R u127 Z2416 127),Z4003⟩,⟨(R u78 Z706 78),(R u32 Z1608 32),Z2688,Z4136⟩,⟨Z959,(R u37 Z1910 37),(R (R Z3101 u122 122) u123 123),Z959⟩,⟨(R u85 Z1112 85),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3519,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z1189 56),(R u76 Z2259 76),Z3753⟩,⟨(R Z404 u80 80),(R u76 Z1436 76),Z2475,Z4034⟩,⟨(R (R u79 Z775 79) u80 80),(R Z1737 u42 42),Z2770,(R (R u79 Z775 79) u80 80)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1972 37),(R Z3205 u122 122),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1233 u96 96) u120 120),Z2332,Z3872⟩,⟨(R u79 (R u76 Z544 76) 79),Z1496,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4059⟩,⟨Z898,(R Z1813 u100 100),(R Z2855 u120 120),Z898⟩,⟨Z1040,(R u36 Z2022 36),Z3317,Z1040⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 (R u78 Z2373 78) 106),Z3983⟩,⟨(R (R u76 (R Z612 u74 74) 76) u80 80),(R Z1548 u96 96),Z2627,Z4099⟩,⟨Z930,(R u101 Z1890 101),(R u121 Z2939 121),Z930⟩,⟨(R u21 Z1080 21),(R u57 Z2080 57),Z3424,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u127 (R u79 Z2424 79) 127),Z4008⟩,⟨(R (R u78 (R Z719 u74 74) 78) u80 80),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2699 u100 100) u120 120),Z4142⟩,⟨Z969,(R u101 Z1933 101),(R u57 Z3112 57),Z969⟩,⟨(R u21 Z1140 21),Z2188,Z3525,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1158 85),Z2201,Z3635⟩,⟨(R u79 Z344 79),(R Z1389 u123 123),Z2437,Z4018⟩,⟨(R u79 Z763 79),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),Z4149⟩,⟨Z980,(R u101 Z1938 101),(R u127 (R u121 Z3144 121) 127),Z980⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1196 32),Z2276,Z3816⟩,⟨(R u65 Z446 65),(R u21 Z1452 21),(R Z2487 u80 80),Z4042⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,Z2798,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1026,(R u101 Z1995 101),(R u127 Z3246 127),Z1026⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),(R u78 Z2359 78),Z3902⟩,⟨(R u79 Z550 79),(R u32 Z1511 32),(R Z2588 u122 122),Z4084⟩,⟨Z908,(R u36 Z1825 36),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z908⟩,⟨(R u85 Z1061 85),(R u36 Z2029 36),Z3325,(R u85 Z1061 85)⟩⟩,⟨⟨Z179,Z1319,Z2387,Z3991⟩,⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(R u79 Z1591 79),(R Z2642 u123 123),Z4127⟩,⟨Z943,(R u101 Z1896 101),(R u121 Z2944 121),Z943⟩,⟨(R u85 Z1104 85),(R u121 Z2106 121),Z3491,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),(R Z2220 u123 123),Z3663⟩,⟨Z382,(R Z1393 u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4025⟩,⟨(R u79 Z767 79),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z4157⟩,⟨Z985,Z1957,(R (R (R Z3179 u58 58) u64 64) u190 190),Z985⟩⟩,⟨⟨(R u65 Z68 65),(R u56 (R u32 Z1200 32) 56),(R u37 Z2290 37),Z3823⟩,⟨Z528,(R u85 Z1478 85),(R u121 Z2516 121),Z4047⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1774 36),(R u56 Z2812 56),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1032,(R u101 Z1999 101),(R u127 (R Z3262 u123 123) 127),Z1032⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1268 121),(R u106 Z2366 106),Z3910⟩,⟨(R u79 Z556 79),(R u78 Z1532 78),(R Z2593 u122 122),Z4088⟩,⟨Z923,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u57 Z2923 57),Z923⟩,⟨(R u85 Z1066 85),Z2052,Z3352,(R u85 Z1066 85)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1338 u74 74) u122 122),(R u79 Z2412 79),Z3999⟩,⟨(R u78 Z650 78),(R u127 Z1597 127),Z2675,Z4133⟩,⟨Z954,(R u37 Z1906 37),Z3096,Z954⟩,⟨(R u85 Z1109 85),(R (R u106 Z2164 106) u122 122),Z3505,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1180,(R u106 Z2252 106),Z3742⟩,⟨(R Z400 u80 80),(R u76 Z1428 76),Z2462,Z4029⟩,⟨(R (R u79 Z772 79) u80 80),Z1712,(R u56 Z2766 56),(R (R u79 Z772 79) u80 80)⟩,⟨Z992,(R u37 Z1961 37),Z3187,Z992⟩⟩,⟨⟨(R u1 Z91 1),Z1220,(R u101 Z2322 101),Z3866⟩,⟨(R u76 Z541 76),(R u85 Z1488 85),Z2560,Z4056⟩,⟨Z894,Z1810,(R u127 Z2850 127),Z894⟩,⟨Z1036,(R u36 Z2016 36),(R u127 Z3296 127),Z1036⟩⟩,⟨⟨(R u36 Z151 36),(R u121 Z1280 121),(R u78 Z2370 78),Z3916⟩,⟨(R u76 Z600 76),Z1544,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4094⟩,⟨Z927,(R u37 Z1879 37),(R u57 Z2927 57),Z927⟩,⟨Z1076,(R (R Z2063 u100 100) u120 120),Z3415,Z1076⟩⟩,⟨⟨(R u78 Z288 78),Z1352,(R u79 Z2417 79),Z4004⟩,⟨(R u78 Z707 78),(R u32 Z1609 32),(R (R Z2694 u100 100) u120 120),Z4138⟩,⟨Z962,(R u37 Z1911 37),(R (R Z3102 u122 122) u123 123),Z962⟩,⟨Z1129,(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3521,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 (R u32 Z1191 32) 56),(R u106 Z2261 106),Z3755⟩,⟨(R Z405 u80 80),(R u76 Z1440 76),(R Z2483 u80 80),Z4036⟩,⟨(R u32 Z797 32),(R u106 Z1755 106),Z2771,(R u32 Z797 32)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1985 101),(R Z3206 u122 122),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1234 u96 96) u120 120),Z2343,Z3898⟩,⟨(R u79 (R u76 Z545 76) 79),Z1500,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4060⟩,⟨Z899,(R Z1814 u100 100),(R u56 Z2862 56),Z899⟩,⟨Z1041,(R u56 (R u36 Z2023 36) 56),Z3318,Z1041⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 (R u78 Z2374 78) 106),Z3984⟩,⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z1553,Z2630,Z4100⟩,⟨Z931,(R u101 Z1891 101),(R u121 Z2940 121),Z931⟩,⟨(R u21 Z1081 21),(R u121 (R u106 Z2093 106) 121),Z3470,(R u21 Z1081 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u127 Z2425 127),Z4012⟩,⟨(R (R u78 (R Z720 u74 74) 78) u80 80),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2700,Z4143⟩,⟨Z970,(R u101 Z1934 101),(R Z3129 u63 63),Z970⟩,⟨(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3610,(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
