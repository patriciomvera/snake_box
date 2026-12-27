import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2743026 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226791) (lf 52232641470535) (lf 16980598971)) (node (lf 11745239183) (lf 4228358203) (lf 15101321431) (lf 3350935)) (node (lf 6241296397) (lf 1613893) (lf 131407143297191) (lf 12215189544)) (node (lf 127005338427527) (lf 5436465223) (lf 110621361574202983892762670) (lf 136353804124246))) (node (node (lf 4630814725) (lf 132503030849705) (lf 15101272279) (lf 2089087)) (node (lf 1543675923) (lf 4094074925) (lf 53332622934096) (lf 3211615)) (node (lf 794657) (lf 98531217821735768159698950) (lf 1117024664621465828) (lf 117659824472116)) (node (lf 128104984289447) (lf 16040845519) (lf 62129856946257) (lf 138553766936676))) (node (node (lf 2617434119) (lf 3959857203) (lf 1810525) (lf 3252619)) (node (lf 434197) (lf 17114325179) (lf 1859683) (lf 3252619)) (node (lf 55528088969221) (lf 647235) (lf 62129722662989) (lf 1491051)) (node (lf 1532079) (lf 132506252353743) (lf 8892402629997261095088) (lf 136355548954736))) (node (node (lf 2751537157) (lf 99517816152213) (lf 1826911) (lf 3326247)) (node (lf 118209782145159) (lf 12685025441) (lf 128108474179749) (lf 138548129792016)) (node (lf 1026915284316102788) (lf 6241755205) (lf 139104127590605) (lf 1597547)) (node (lf 11611185293) (lf 1794259) (lf 1728691) (lf 11611185293)))) (node (node (node (lf 1204357) (lf 16040452239) (lf 51682885648406) (lf 2072701)) (node (lf 113811198697607) (lf 8254906427) (lf 140202699612375) (lf 3342661)) (node (lf 10805764239) (lf 15369609413) (lf 1071984270166769830) (lf 123156577386536)) (node (lf 1035927981531652230) (lf 7449731143) (lf 140203907735759) (lf 126458870415456))) (node (node (lf 13221568645) (lf 11879686313) (lf 136354476007638) (lf 69827176415294)) (node (lf 3025491222364862709779) (lf 12685107381) (lf 53332622835744) (lf 3162467)) (node (lf 15100813457) (lf 963883583311200390) (lf 1117024664621449384) (lf 12080472116)) (node (lf 1044931881915957412) (lf 6510223439) (lf 62129789829200) (lf 131956831289446))) (node (node (lf 11208302727) (lf 12550840499) (lf 68725987057741) (lf 3350935)) (node (lf 12147925125) (lf 1564847) (lf 1053968771944571074) (lf 92368640737296)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 62129722466349) (lf 16912924796)) (node (lf 1417261) (lf 123709085556881) (lf 1007715) (lf 139654620758136))) (node (node (lf 2751602697) (lf 99517749035156) (lf 69825498701911) (lf 3260715)) (node (lf 2214764553) (lf 104466222547104) (lf 1044961022799544484) (lf 1490979)) (node (lf 56628003282983) (lf 14027432133) (lf 9298240007368015970476) (lf 16643981379)) (node (lf 15906218125) (lf 14832836819) (lf 2040040) (lf 15906218125)))) (node (node (node (lf 1597587) (lf 62125695688721) (lf 119311441649815) (lf 68727664771132)) (node (lf 114909770817677) (lf 16845889723) (lf 14967038159) (lf 3195211)) (node (lf 855771900466610318) (lf 1630279) (lf 128108608659625) (lf 15771959336)) (node (lf 26940786647049) (lf 4058707078566841466894) (lf 140203773452463) (lf 136354475212896))) (node (node (lf 11074183301) (lf 16174686381) (lf 6376087635) (lf 140204511707326)) (node (lf 10403111059) (lf 16980091061) (lf 123709890961569) (lf 3309933)) (node (lf 319523) (lf 4765294601) (lf 876643) (lf 138550545711156)) (node (lf 1044931881915941000) (lf 6510223437) (lf 132507192107241) (lf 16107044971))) (node (node (lf 13355835527) (lf 12550824083) (lf 15101305051) (lf 3326231)) (node (lf 5838659591) (lf 140200551866551) (lf 59930162274341) (lf 13087408144)) (node (lf 125905692598437) (lf 1925327) (lf 110016824881924623630434348) (lf 15033172035)) (node (lf 4094009381) (lf 1080978823360118928) (lf 811059) (lf 4094009381))) (node (node (lf 79174032212100) (lf 100617327796375) (lf 12913153249393756520526) (lf 3211569)) (node (lf 2147647496) (lf 565315) (lf 61029808136231) (lf 15033172003)) (node (lf 100617059377319) (lf 14832738501) (lf 62129856897103) (lf 17046683715)) (node (lf 4228259887) (lf 14564237461) (lf 2056315) (lf 4228259887)))) (node (node (node (lf 2483101701) (lf 11215841098488869093392) (lf 999917878962176150) (lf 139105000063164)) (node (lf 7674638256168252850316) (lf 1548349) (lf 53332690051153) (lf 3342667)) (node (lf 999903581619536014) (lf 5839052807) (lf 136905372803301) (lf 139649252048936)) (node (lf 26391030824968) (lf 14027448463) (lf 8855513644349823500462) (lf 15301697636))) (node (node (lf 1543577607) (lf 132503030800529) (lf 16846135515) (lf 3162371)) (node (lf 172051) (lf 1564735) (lf 1013431976714764448) (lf 3244399)) (node (lf 29140078370853) (lf 4698177544) (lf 1925347) (lf 14362787926)) (node (lf 10994736881380318609442) (lf 6510223377) (lf 132507057856721) (lf 16912449643))) (node (node (lf 1122313) (lf 32988906012708) (lf 16980386013) (lf 3211559)) (node (lf 118209782145171) (lf 17114325175) (lf 59380406452260) (lf 126453501706256)) (node (lf 125906229502117) (lf 1679437) (lf 132507057823917) (lf 15435874371)) (node (lf 12685025453) (lf 6107619411) (lf 2056403) (lf 12685025453))) (node (node (lf 112711552868493) (lf 100617260679318) (lf 140202833862875) (lf 3211583)) (node (lf 4093911061) (lf 1614019) (lf 60480052314150) (lf 16107044899)) (node (lf 127005875314855) (lf 14832738445) (lf 69826438291535) (lf 126458199326806)) (node (lf 7449600047) (lf 118761350267028) (lf 8523833435) (lf 7449600047))))) (node (node (node (node (lf 548871) (lf 11745419407) (lf 52232641470487) (lf 17114816731)) (node (lf 13892722831) (lf 4094124083) (lf 140202833862863) (lf 3178821)) (node (lf 6241624085) (lf 6778626117) (lf 1071984270166999238) (lf 11274838056)) (node (lf 127005875298439) (lf 6376005711) (lf 140203907735783) (lf 138552827412566))) (node (node (lf 9463472261) (lf 11879702673) (lf 16711885015) (lf 69826438225983)) (node (lf 3422724115) (lf 68723570810925) (lf 436900847076114464) (lf 3277151)) (node (lf 6509830161) (lf 127008023109831) (lf 1080992019110461608) (lf 123157382692916)) (node (lf 128104984289445) (lf 16040714383) (lf 62129856946225) (lf 139653278580836))) (node (node (lf 4764917767) (lf 3557187603) (lf 68725987057755) (lf 3260675)) (node (lf 3556941829) (lf 12819292335) (lf 6913040483) (lf 3187075)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 62129722662957) (lf 1925302)) (node (lf 1925295) (lf 123709085573265) (lf 1085498367919390896) (lf 138554572243056))) (node (node (lf 73733) (lf 103915996881045) (lf 53332690034775) (lf 3162411)) (node (lf 2214780949) (lf 104466222547104) (lf 130307497435301) (lf 139647641436176)) (node (lf 1026919682362613892) (lf 7315497029) (lf 139104127590573) (lf 1925315)) (node (lf 15906218149) (lf 1728659) (lf 137454121795762) (lf 15906218149)))) (node (node (node (lf 1597573) (lf 8781505959783715618958) (lf 47834259308566) (lf 68726792364093)) (node (lf 13892968591) (lf 12819341499) (lf 14967070935) (lf 3162439)) (node (lf 12819112087) (lf 13758931077) (lf 1071983720075411622) (lf 125355600674856)) (node (lf 1384489) (lf 5302181903) (lf 140203907735727) (lf 15033262176))) (node (node (lf 10000375941) (lf 97318390276241) (lf 1794139) (lf 69826371108926)) (node (lf 10134659219) (lf 16980091067) (lf 53332488618016) (lf 3309923)) (node (lf 1843361) (lf 1035941177349128326) (lf 1925227) (lf 15772057652)) (node (lf 8560081976655523119240) (lf 7583965263) (lf 62129789829168) (lf 136354877866086))) (node (node (lf 13355786375) (lf 12148170899) (lf 6510321741) (lf 3178765)) (node (lf 98966046916740) (lf 17114325167) (lf 1876069) (lf 98965710602256)) (node (lf 88255274414894044026257412) (lf 1925325) (lf 68726792429645) (lf 17047142526)) (node (lf 3288703013) (lf 132505178579089) (lf 1007699) (lf 139654889193596))) (node (node (lf 335881) (lf 846776247694688404) (lf 69825498701903) (lf 3309867)) (node (lf 2147663892) (lf 12752126112) (lf 1062975421309026468) (lf 548899)) (node (lf 56627600613383) (lf 14832771277) (lf 9298226494919463764140) (lf 16644595832)) (node (lf 8707709976289488437388) (lf 14161584277) (lf 2040024) (lf 8707709976289488437388)))) (node (node (node (lf 106662426886276) (lf 26941055115281) (lf 118211661586583) (lf 563017030879117372)) (node (lf 6493974569610265067656) (lf 12550824091) (lf 17114587351) (lf 3244363)) (node (lf 999887088542466190) (lf 5839118407) (lf 136905372803303) (lf 131952670539816)) (node (lf 26391030841380) (lf 14027448519) (lf 131407143362735) (lf 138553498501216))) (node (node (lf 13221666949) (lf 132503030833297) (lf 8255168603) (lf 140204511576254)) (node (lf 12013723795) (lf 16980091053) (lf 123709890896033) (lf 3342701)) (node (lf 417827) (lf 5436399625) (lf 1007723) (lf 139650057355316)) (node (lf 385069) (lf 7583965261) (lf 132507192107185) (lf 16108052592))) (node (node (lf 11208417415) (lf 837769598330101906) (lf 139103322218715) (lf 3178789)) (node (lf 1252047976952643590) (lf 17114325179) (lf 59380406698052) (lf 117657408552976)) (node (lf 99517145063557) (lf 1794243) (lf 110016824868412175078228012) (lf 15033983072)) (node (lf 7315234853) (lf 1080987069898670224) (lf 679987) (lf 7315234853))) (node (node (lf 9887797121270329483268) (lf 105015642742935) (lf 12913288357932669026382) (lf 3326257)) (node (lf 14698111123) (lf 581699) (lf 60480052543558) (lf 15301640227)) (node (lf 96218610196615) (lf 15906480325) (lf 62129856897071) (lf 17047249022)) (node (lf 7449485359) (lf 14832672917) (lf 8523849851) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 11216124826914795126800) (lf 972895731106496662) (lf 139104999932092)) (node (lf 7674638256168252850312) (lf 4094124085) (lf 53332690051105) (lf 3178833)) (node (lf 999903581216882830) (lf 6912794631) (lf 132506789388457) (lf 12215287860)) (node (lf 97318121824421) (lf 14966972615) (lf 9372026984762365821102) (lf 15772450916))) (node (node (lf 2617319431) (lf 16174686353) (lf 16846151899) (lf 3187075)) (node (lf 3556941843) (lf 174826577149998) (lf 1013431976714698912) (lf 3285391)) (node (lf 55528357437477) (lf 5369282568) (lf 2056427) (lf 15033876576)) (node (lf 1433773) (lf 7583965201) (lf 132507057856689) (lf 16913358972))) (node (node (lf 2751537159) (lf 32988906012692) (lf 139103322218701) (lf 3227943)) (node (lf 12282159239) (lf 17114325167) (lf 128108474425509) (lf 15771762704)) (node (lf 125905692565637) (lf 5436448837) (lf 139104396091597) (lf 15436636262)) (node (lf 11879686285) (lf 5839151123) (lf 2056371) (lf 11879686285))) (node (node (lf 94567664820356) (lf 104465886920854) (lf 15101321435) (lf 3277119)) (node (lf 6241394709) (lf 1630403) (lf 131407277777095) (lf 16912449571)) (node (lf 127004935774343) (lf 15906480269) (lf 69826438291503) (lf 14362173526)) (node (lf 11879702695) (lf 120960373522580) (lf 8523833403) (lf 11879702695))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040452263) (lf 52232641372183) (lf 17114816699)) (node (lf 113811198713999) (lf 8254890043) (lf 15101321423) (lf 3227973)) (node (lf 414348759649124364) (lf 6778560517) (lf 1071984270166999206) (lf 13087604776)) (node (lf 819750800968704134) (lf 7449747535) (lf 132507192058063) (lf 139652339056726))) (node (node (lf 10000343173) (lf 16174686383) (lf 136904298930391) (lf 69827176546398)) (node (lf 5570207763) (lf 8389107765) (lf 53332622934048) (lf 3293535)) (node (lf 6509830161) (lf 118211393151111) (lf 1117020816129425576) (lf 125356405981236)) (node (lf 128104447385737) (lf 8781650092566125265038) (lf 62129856716849) (lf 15435915366))) (node (node (lf 4765048839) (lf 11289668610479358230546) (lf 6510321755) (lf 3293443)) (node (lf 3556941829) (lf 1564855) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 55528894341157) (lf 1695949) (lf 68727060930637) (lf 16107618416)) (node (lf 1925307) (lf 132505178595473) (lf 1085498367650955440) (lf 139654083887216))) (node (node (lf 2751602697) (lf 103366241173668) (lf 69825498701915) (lf 3195179)) (node (lf 1543675913) (lf 12752224432) (lf 1062977070778040516) (lf 11274616867)) (node (lf 1026919682631049348) (lf 7315628109) (lf 130307497500845) (lf 16107044931)) (node (lf 12684992653) (lf 14698602707) (lf 2039929) (lf 12684992653)))) (node (node (node (lf 1204359) (lf 1450033) (lf 51682885550102) (lf 68727664902236)) (node (lf 927837190414786694) (lf 16845873339) (lf 17114587355) (lf 3211591)) (node (lf 14966595735) (lf 15369543813) (lf 132506789404901) (lf 126455112319016)) (node (lf 26940786663461) (lf 7449862223) (lf 132507191861423) (lf 15772418144))) (node (node (lf 11074117765) (lf 132503030833321) (lf 6376104027) (lf 140204578824383)) (node (lf 10403094675) (lf 139100906021045) (lf 123710025212121) (lf 3178861)) (node (lf 15100813457) (lf 1035945575395639430) (lf 893035) (lf 131953475846196)) (node (lf 1044928033423917192) (lf 5436465169) (lf 62129789599792) (lf 138553901154406))) (node (node (lf 10134610055) (lf 12550856883) (lf 8389402717) (lf 3227927)) (node (lf 1237015) (lf 2089151) (lf 59930162520133) (lf 12214992912)) (node (lf 99517413531813) (lf 1695939) (lf 68726792429613) (lf 14362001475)) (node (lf 4094042157) (lf 132506252353681) (lf 1007667) (lf 4094042157))) (node (node (lf 92918464454791) (lf 103366241058964) (lf 69825364451415) (lf 3326251)) (node (lf 1476558856) (lf 12617908384) (lf 1062977070777794724) (lf 1597475)) (node (lf 10846892702916925472774) (lf 15906513101) (lf 1957999) (lf 16912449603)) (node (lf 1433647) (lf 14832836805) (lf 16712007896) (lf 1433647)))) (node (node (node (lf 1089541) (lf 62125695672361) (lf 122609976533143) (lf 68726725247036)) (node (lf 7674566190327676371080) (lf 16845856923) (lf 17114587343) (lf 3260747)) (node (lf 999903581619568790) (lf 6912860231) (lf 132506789404841) (lf 136350717116456)) (node (lf 22542538801160) (lf 14966989007) (lf 140203773255855) (lf 139653010145376))) (node (node (lf 13221798021) (lf 11879653521) (lf 4501428942933745877018) (lf 140203706269886)) (node (lf 7748434236364146507923) (lf 139100905971885) (lf 1013431976714764496) (lf 3162479)) (node (lf 811043) (lf 5436383241) (lf 1941739) (lf 1491011)) (node (lf 483373) (lf 62128917192781) (lf 132507192074417) (lf 16643981419))) (node (node (lf 13355901063) (lf 1482805) (lf 16980353243) (lf 3309861)) (node (lf 12282159251) (lf 12819292335) (lf 59380406698020) (lf 123154966773776)) (node (lf 125906229469349) (lf 1925339) (lf 139104396091621) (lf 15301640259)) (node (lf 7315365933) (lf 1080987069898653840) (lf 67076786634802) (lf 7315365933))) (node (node (lf 95117487743109) (lf 104465887019174) (lf 12913288357382577635406) (lf 3227955)) (node (lf 119859250946194) (lf 680003) (lf 60480052543526) (lf 15435874339)) (node (lf 127005338443943) (lf 13758931085) (lf 69826572574799) (lf 123159664394326)) (node (lf 4228243495) (lf 120960776290500) (lf 8389615707) (lf 4228243495)))) (node (node (node (lf 2483200005) (lf 11879702697) (lf 999917878962077846) (lf 1139548160517701820)) (node (lf 7674638256168252833928) (lf 68723570860085) (lf 53332689952801) (lf 3162451)) (node (lf 1318945) (lf 56630687948871) (lf 136904835899561) (lf 12080144436)) (node (lf 92919941079177) (lf 16040714439) (lf 9372022478413690945710) (lf 131956697071716))) (node (node (lf 4764803079) (lf 8855234388183685070992) (lf 16846119067) (lf 3195139)) (node (lf 3556941843) (lf 12819325111) (lf 1013431976446263456) (lf 3309935)) (node (lf 29139809902597) (lf 5369266184) (lf 1941613) (lf 15302312036)) (node (lf 1532077) (lf 62128917192721) (lf 1085498367919587536) (lf 17046683755))) (node (node (lf 73735) (lf 29140413874196) (lf 16980353229) (lf 3260711)) (node (lf 14429642887) (lf 12819341489) (lf 130307766132933) (lf 131951059927056)) (node (lf 125906229436549) (lf 6241787981) (lf 139104396091565) (lf 876611)) (node (lf 15906250925) (lf 12470404365078690807826) (lf 1859795) (lf 15906250925))) (node (node (lf 112161729912964) (lf 855784546461073558) (lf 123710025162959) (lf 3309887)) (node (lf 4093911053) (lf 1728707) (lf 131407277777063) (lf 17046683683)) (node (lf 100617059360903) (lf 8707854109071898083468) (lf 110620845065368920025317422) (lf 15772336214)) (node (lf 12819243183) (lf 120960776175764) (lf 17114833147) (lf 12819243183))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 51682885648454) (lf 16846119099)) (node (lf 11745222791) (lf 4228341811) (lf 17114603743) (lf 3293509)) (node (lf 10805797015) (lf 11953940561512599404548) (lf 1044962122311188646) (lf 117659019165736)) (node (lf 1035923583082487942) (lf 6375989319) (lf 132507192058031) (lf 125359358771296))) (node (node (lf 11074084997) (lf 132503030849681) (lf 16711950553) (lf 69827176546366)) (node (lf 1812127763) (lf 8389107757) (lf 436900847076114464) (lf 3318163)) (node (lf 1319057) (lf 127008023044231) (lf 1117024664621465768) (lf 126455917625396)) (node (lf 792726454291169416) (lf 1712209) (lf 62129722499121) (lf 15772467302))) (node (node (lf 10134560903) (lf 12282405043) (lf 8389369947) (lf 3326211)) (node (lf 12147925139) (lf 17114325175) (lf 15504023779) (lf 9663963152)) (node (lf 55528894275589) (lf 1679555) (lf 68727060930605) (lf 16644489336)) (node (lf 128655344124076) (lf 132506252353741) (lf 1085497268139327664) (lf 138555109113976))) (node (node (lf 139273) (lf 103366241173652) (lf 53332690001999) (lf 3244331)) (node (lf 2214780937) (lf 12752224416) (lf 1062977070778040484) (lf 12080021539)) (node (lf 1368103) (lf 3984911095072614285324) (lf 8855504637150434525356) (lf 16107724912)) (node (lf 15906349229) (lf 14430134419) (lf 16712007896) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 62125695688745) (lf 122610110881991) (lf 68727664902204)) (node (lf 2951623176328392572936) (lf 12819325083) (lf 140202699579599) (lf 3162443)) (node (lf 14966595727) (lf 1026932878448541828) (lf 136904835916005) (lf 11275165736)) (node (lf 26940786663433) (lf 7449731087) (lf 140203773452495) (lf 131956428636256))) (node (node (lf 13221601413) (lf 11879686289) (lf 6241869907) (lf 140204511707358)) (node (lf 12013707411) (lf 12685058221) (lf 123710025179345) (lf 3195245)) (node (lf 303139) (lf 5436399685) (lf 909419) (lf 136351522422836)) (node (lf 1044931881915957384) (lf 62128917192783) (lf 62129655382064) (lf 139653412798566))) (node (node (lf 11208351879) (lf 12282388627) (lf 8389369933) (lf 3277079)) (node (lf 5838659603) (lf 12819325111) (lf 55531981545509) (lf 9664225296)) (node (lf 95119098552453) (lf 1794255) (lf 110016382146554406048989228) (lf 14362894422)) (node (lf 7315267629) (lf 1080987069898670284) (lf 811091) (lf 7315267629))) (node (node (lf 92918464454789) (lf 105015642841255) (lf 69825364418639) (lf 3178801)) (node (lf 2147663880) (lf 1597507) (lf 1892455) (lf 14362001443)) (node (lf 10847144907794593103878) (lf 14027432077) (lf 69826572574823) (lf 16913031292)) (node (lf 3288719399) (lf 14832836757) (lf 16712007896) (lf 3288719399)))) (node (node (node (lf 1409359877) (lf 62125695639569) (lf 999917878962176198) (lf 139105000063196)) (node (lf 7674638247921714299016) (lf 9224227824150620029082) (lf 1843297) (lf 3293515)) (node (lf 999903581619568782) (lf 6912925767) (lf 136904835915945) (lf 138549740404776)) (node (lf 26391030841352) (lf 16040730831) (lf 9372026984762366017742) (lf 126459138850916))) (node (node (lf 1105927) (lf 16174686377) (lf 14967087323) (lf 1148555359906676926)) (node (lf 1220629) (lf 1135011022429913260) (lf 8302034753247350751392) (lf 3211631)) (node (lf 1351717) (lf 5369282628) (lf 1958123) (lf 1597622)) (node (lf 385059) (lf 7584096337) (lf 132507191877809) (lf 16644923512))) (node (node (lf 13356032135) (lf 33538661834789) (lf 15101305037) (lf 3326245)) (node (lf 14429642899) (lf 140200551833775) (lf 55531914428452) (lf 125353990062096)) (node (lf 125905424130181) (lf 1053962173398220994) (lf 132507057823949) (lf 15302418532)) (node (lf 11879686309) (lf 1728595) (lf 2056419) (lf 11879686309))) (node (node (lf 112709673787525) (lf 104465887019158) (lf 123710025195735) (lf 3309875)) (node (lf 4093911067) (lf 811075) (lf 56631426072614) (lf 1925155)) (node (lf 100616656707719) (lf 15906611405) (lf 69826572574767) (lf 125358687682646)) (node (lf 7449468967) (lf 120960776290452) (lf 8389615675) (lf 7449468967)))) (node (node (node (lf 4630683653) (lf 97318524493969) (lf 999917328870719638) (lf 139104060407996)) (node (lf 1204243) (lf 8389107771) (lf 53332555735073) (lf 3227987)) (node (lf 270353) (lf 56630687883271) (lf 136905372803241) (lf 13087703092)) (node (lf 128104447402149) (lf 13893165199) (lf 1974385) (lf 136354743648356))) (node (node (lf 1543626759) (lf 1466419) (lf 9224371956933029675162) (lf 3227907)) (node (lf 172037) (lf 1564859) (lf 1013430876934635680) (lf 3342703)) (node (lf 55528894308389) (lf 745549) (lf 68727060930661) (lf 15436529766)) (node (lf 1925293) (lf 101553901350691461298487312) (lf 1085498367919587504) (lf 17047576702))) (node (node (lf 2751537159) (lf 32988905898004) (lf 1135030266232520908) (lf 3309863)) (node (lf 14429905047) (lf 12819341473) (lf 130307766132901) (lf 136349106503696)) (node (lf 810742502202318980) (lf 7315529805) (lf 132507057627309) (lf 1925187)) (node (lf 12684992677) (lf 1761491) (lf 1859763) (lf 12684992677))) (node (node (lf 9731956871) (lf 1531963) (lf 140202833862871) (lf 3326271)) (node (lf 6241624097) (lf 1859779) (lf 128108608413863) (lf 98967321215016)) (node (lf 127005875364007) (lf 1695823) (lf 110621361578709332567638062) (lf 131955757547606)) (node (lf 16040468655) (lf 1761367) (lf 16980599003) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9da3e6c317080d 0x17cc31447cf848e 0x1f4e16581c68fa3 0x172c31447d58582) (w 0x1f6624784168faf 0x14123edc3170819 0x15bc31347dd8bbe 0x1f862ec862e8fbf)) (q (w 0xfdc2aa8033061d 0xf842ff861707ea 0x1f9603380ee8fc7 0x185a3f3c5d30811) (w 0x30412d47e98bfa 0x93c12680f48fd7 0x197635d865c8fdb 0x1fbe39887e90e65))) (q (q (w 0x1cb439885550e49 0x1fce09587928fe3 0xafe15f82c9038d 0x186a3fac4c309e5) (w 0x4ac3c847f78bfa 0x1fee36286908ff3 0x12e23fec2b10fed 0x18ca3ffc12b090e)) (q (w 0xb6413d4801859a 0x201616c82769007 0x101c403c5cb0c49 0x202e2fe86189013) (w 0x71a406c14d038d 0x8dc176480f8452 0x129e23084a69023 0x1862409c5550c3d)))) (q (q (q (w 0x1a9c34b48158bb6 0x205e0dc83430cd6 0xacc29b858b038d 0x5dc13c48198556) (w 0x31c12582669037 0x207e0638012903b 0xe2e1c5838f1011 0x186a1c7c23705c9)) (q (w 0x192433648098562 0xf7c1fb466d8372 0xb140bb827a9043 0x209616681189047) (w 0x135a413c24f04ed 0x18040e348298ba2 0x1936360864c9057 0x71a328c6490ca1))) (q (q (w 0x1dac009482d83ae 0x20be23484a88ed7 0x71a418c17104f5 0x14f430f483385a2) (w 0x20de2fc8628906b 0x6e241cc45b0969 0x15bc315466b8cd6 0x20f61ce859c9077)) (q (w 0x209609584871049 0x20fe22682a50c21 0x185240fc0c9103d 0xf7c20c48418a7e) (w 0x21162f986109087 0x962423c5f10c21 0x181c2f14849827e 0x212e2e686108c0f))))) (q (q (q (q (w 0x12a2426c469080d 0x2146234884f876e 0x15f41a187fb0d6d 0x21562fe862e90a7) (w 0x18fa42bc11d0951 0x216600286670d82 0x139427481e30ad1 0x217615a81c690b7)) (q (w 0xfea42fc13f0325 0xab442e48618882 0x218e22684aa90bb 0x9a2432c0f50235) (w 0x172426a480d901a 0x21a614c860e90cf 0x6c2435c24704d1 0x4fc26b486d80de))) (q (q (w 0x191e324864690df 0x71a324c24b0169 0x9a413382cf03be 0x178a438c2470f9e) (w 0x16843124873849a 0x21de12681c690eb 0x12aa43cc29905d1 0x157c1ab487b876e)) (q (w 0xbec2e285bf0726 0x17140ee85bc8abf 0x15ae2de856b10fb 0xcea43fc605038d) (w 0x220e0358881876e 0x3ba442c06b0675 0xef42544887819a 0x222e27f85e89113)))) (q (q (q (w 0x18fe320863f0009 0x190610081fb05c9 0x223610081fb05d1 0x181a447c3a70b89) (w 0x1ac19c460787ca 0x224e06680ea9123 0x9da44ac3630c19 0x99244bc17f10ee)) (q (w 0xee43654899848e 0x93414885e29137 0x22760bf81c7112e 0x71a44fc2470e55) (w 0x21640dc48a182ea 0x4dc18084e890b3 0x181412885e29147 0x229e1db8336914b))) (q (q (w 0x134a333c6670371 0x47407848a98b92 0x1a4e34983429157 0x2032456c2a9038d) (w 0x203629d85db051a 0x139a457c05901e1 0xc413348b18aca 0x22d60ef82669167)) (q (w 0x1ac45bc0670d91 0x22ee2b184e69173 0x1245ec5cd0c51 0xb8a31cc63b0c72) (w 0x484252463b858a 0x2306066840c917f 0xb8a43fc53b10fd 0x17f431848c3824e)))))) (q (q (q (q (q (w 0x231e09386d2918b 0x13a2464c06301e1 0x1ac07748cb861a 0x233e226860c919b) (w 0x652468c2d90c6d 0x17cc41f48d3827e 0x235e18088a691ab 0x96a46cc84b04b5)) (q (w 0x23762f188db847e 0x237e06082a504b5 0x2302470c4690941 0x110425548c18622) (w 0x239606080ea91c7 0x12a2473c4690949 0x1ac07848e98772 0x23b6066811891d7))) (q (q (w 0x23be12d80b707f5 0x1c62478c06b11a5 0x178a479c70708d2 0x213247ac3e3049e) (w 0xb4c31b48f787b2 0x24c1b783ce91f3 0x85c0cb40938136 0x23f6056811291f7)) (q (w 0x178a47fc53f0c19 0x183a149c2950526 0x1a8214ac5470546 0x11d43fdc3430ff6) (w 0x23e630288f888eb 0x22b2046c2030119 0x5fc13388ad855e 0x240e22684a09203)))) (q (q (q (w 0x1b52482c5770c49 0x109c2f3490780ca 0x242e03581969213 0xfe2486c393096d) (w 0x174426a490f87be 0x16fa489c25d1223 0x17aa48ac5c506da 0x47404e4917884e)) (q (w 0x102c2e784f29233 0xb9c11188ac9237 0x8bc3ea491d85d6 0x17aa48fc2e705da) (w 0x75c1324425884a 0x24860ee86190bb6 0x1892491c3bb0675 0x131c28349258ade))) (q (q (w 0x24a62c881c6924f 0x2262495c47d082d 0x243a459c2471166 0xf9c20d492d8842) (w 0xf7c20d492f81b2 0x24ce06c876a9263 0x24d615887bb1159 0x13aa49bc4870c65)) (q (w 0x130c27a49398602 0x9240b082649277 0x4dc136493d837a 0x25061ce859a927f) (w 0x250e2bc857b102d 0x207a4a2c5cf09ed 0x131c282481f85f6 0x25262b7893a928f))))) (q (q (q (q (w 0xbaa4a5c56f09e9 0x116425f494d844a 0x25462f98624929f 0xb9c1768231057d) (w 0x255624084bc92a7 0x255e1e0847d0979 0x142a4acc53f0c1d 0xeec19e495b8622)) (q (w 0x257e0fd82ea92bb 0x258615788ad057e 0xb9c176822f057d 0x88c040820a92c7) (w 0xabc4568961057e 0x8c40e3496192c6 0xb9c17682bd0586 0x259e0bf827492cb))) (q (q (w 0x187a4b4c2bd038d 0xb1c13a496b88b2 0x25be210884292db 0x6124b8c30109ad) (w 0x25ce100827300a6 0x1dfa4bac5550c31 0x7f44164977862e 0x25e60258506905b)) (q (w 0x99c13682491059 0x15bc4a8497b85da 0x142c2eb863092fb 0x26062ef826492ff) (w 0x9a24c1c3010679 0x191c00249858bbe 0xbac10385c28c8f 0x17cc3064987844a)))) (q (q (q (w 0x131c28685069313 0x2636034833c9317 0x9d24c7c2251159 0x9e24afc2c312be) (w 0xb0c45649918306 0x1b8a4c9c2ed05d6 0x13e24cac7c5042e 0xb5c4194997862e)) (q (w 0x26660ae82689067 0xb5c318820504e9 0x80413c499b8bfa 0x71c4cec2470f9e) (w 0x15bc2d6499f8c02 0x22d413449a18776 0x268e23f8418916b 0x59c4d2c2b904f5))) (q (q (w 0x26a62b785aa934f 0x16ba49fc299127d 0x130c27b49ab8776 0x18724d7c317135b) (w 0x267443849b18be2 0x26ce0f1861e90e3 0x21724dac2c70f9d 0x18c24dbc2471336)) (q (w 0xafc17549b990fe 0x14c13a49bb8256 0x26fe22c83f6937b 0x71a4e0c1ff10fd) (w 0xada4e1c2b30556 0x23124e2c1bb0382 0x18c24e3c9c303fe 0x131c28149c98bb6))))))) (q (q (q (q (q (q (w 0x2736162827a9397 0x21fa4e7c5f30c4d 0x274631a86330b16 0x1f4e2c188f90fa6) (w 0x263e4c9898f12c9 0x264e157823105d9 0x185c4e9c5d709d5 0x71c169863293ab)) (q (w 0x14d430c42d390fe 0xb9c133897b0bb6 0x13c046497b8562 0x167629b859c811b) (w 0x16622cbc5370b2d 0xbec19545998a6e 0x132617f84c88657 0xc3a194c2fb0651))) (q (q (w 0xbec196430f85f2 0x166e29b859a865b 0x15a22b3c5350acd 0x14dc41e45698a6a) (w 0x250629b8940907b 0x15422a9c52d0aa5 0x14b42a745518a5a 0x5b6098816c8a9f)) (q (w 0x9120b7c13102dd 0xbd41ee42458266 0xc1e178830687bb 0x15fa190c2f30641) (w 0x14bc2c0457f8a5e 0x15f6297857c8b03 0x522262c5310989 0x4bc0a54149825e)))) (q (q (q (w 0x208e06d88228297 0x157a490c2b51241 0x49c4b1455f837e 0x1f8e1a987e292c7) (w 0x250a1c5c46f0715 0x49c4b049438a5e 0x275e3a182be92c3 0x12322c6450009)) (q (w 0x190c002463d8c7a 0x190e33181b8800b 0x6e2331c6650371 0x19d412241b98cd2) (w 0x91633b82448ccb 0xd0a334c68f0685 0x1a541a146758d22 0x1a3e34b83428cef))) (q (q (w 0xf721a1c6990685 0x1a741ee46918d3e 0x1a5635584c487bb 0x1a2a262c6a90989) (w 0x1b0c35a468b8d86 0x190e36186428d2f 0xf72334c6c30cd1 0x1b0c26243dd8d86)) (q (w 0x1a6636286ae898b 0x198a31ec6c50c79 0x1b1433a46638d8a 0x196e360865a8ceb) (w 0x1992342c6c10d09 0x1b0434846658d82 0x1635d80048d23 0x19da0dcc6bb0371))))) (q (q (q (q (w 0x1a9c34346778d76 0x1a7635386a48d0f 0x1a3a322c6a70c89 0x1a0433f468f8d4e) (w 0x195e34086568cff 0x19ca330c6810cc1 0x1d8c00946738d02 0xd361a680128d03)) (q (w 0x4a17ec2fd0025 0x1bb400942f985f2 0x1a963b080128d3f 0x4a177c2ef0025) (w 0xbfc00942fb85f6 0xd1e1a3801285ff 0x4a1a9c3530025 0x1d5c00946a78e0a))) (q (q (w 0x1aae3b780128d53 0x4a357c7730025 0x1d3c00946b58ece 0x1b0639b80128d77) (w 0x4a361c75b0025 0x1c7c00946c58ea6 0x4e36880128ddb 0xd5a008c01106ad)) (q (w 0x3c1ab400b8016 0xd5e09a8694801f 0x9ea262c1350989 0xd243f14695912e) (w 0xb7616e89c68da3 0x244a382c5d104b9 0x4fc26c471f827e 0x4fc41482588e6f)))) (q (q (q (w 0x90c12088588e9f 0x97c12d813d0ea7 0x3c008876a8eaf 0x9623adc7b70016) (w 0x5e428347619222 0x11e4241800e8ec7 0x1dbe0f3861a8ecf 0x20cc13b47738ace)) (q (w 0x73c1b188168f6f 0x1f8e26a84d70a5a 0x18fa44bc3170e4d 0x102420683db0632) (w 0x1cb42b787269223 0x271e0a982689227 0x12d23b9c7730c2d 0xb4441649d98782))) (q (q (w 0x1f740d781ad04ea 0xb460bc85830a2a 0x2702416c0650331 0x18cc31a89c183b2) (w 0x20b24edc2eb05ce 0xb2c17549dd842e 0x25a216ec9c305ba 0xbb41738223045e)) (q (w 0x277e16182ea92d3 0x27864b489c30446 0xb9a4f1c30107f5 0x173442442dd85ba) (w 0x15b431349e592b2 0x27a6018826493cf 0x71c49ec93d0492 0xbb4173892103fa)))))) (q (q (q (q (q (w 0x1724306497b92f6 0xedc19e49eb89aa 0x27be0f1856693db 0x77441549f186ee) (w 0x17aa415c61f0c36 0x5ac42c49f38846 0x17f4319485982d2 0x25ee158897a93eb)) (q (w 0x99c01881e302c1 0x187c30d85db04ca 0x92449e826693ef 0x8bc11181c6927b) (w 0x27ee15c82e293f3 0xd0a41bc465106d 0x10d24fec3af076a 0x176c30e44358bf2))) (q (q (w 0x28062a085a893ff 0x16aa501c0bf01e1 0x64a502c52d0a5e 0x2d2503c131025e) (w 0x1b5a504c3e701ae 0x143274a0b824e 0x193e020800581a6 0x154e34786b10aa5)) (q (w 0x37c506c2c504ed 0x1752508c247141f 0x119425244cd899a 0xb14166874a9427) (w 0x285e1bb8566942b 0x180430d4a198c32 0x287604180989437 0x287e24982cd13e9)))) (q (q (q (w 0x193a509c4451425 0x3bc0cb80b9017e 0x281c035864f81e2 0x11843144a218242) (w 0x288417988829447 0x289616686349443 0x4dc513c06b0331 0x28ae1bb861a9453)) (q (w 0x186c1bb84550eb5 0x1912516c5fd1016 0x15bc2794a2f8172 0x13442d74a318986) (w 0x1ac1db833d0332 0x2c00786ae9467 0x14f42d44a358f7e 0x28e616682e8946f))) (q (q (w 0x1b3251dca110e79 0x1bca51ec1271422 0x28fe097813509aa 0xc04430c0b710c1) (w 0xedc19e80f10956 0x290e1ef8a4180d6 0x290c106863b0e71 0x1aba522c1211442)) (q (w 0x290c4634a4781c2 0x288410b8121148a 0x14fc26948c78562 0xbc417b87550eda) (w 0x14cc30787b89443 0x17cc4ac4a438a5a 0xa1433689fc948b 0x185430684ab0bea))))) (q (q (q (q (w 0x292605b83f6850b 0x29061ef81211481 0xa14525c5330c19 0xa142d384aa850b) (w 0x1842142c121089a 0x293e14f8a4d8bee 0x1bbc10782150509 0x29043bb87831466)) (q (w 0x13d2142c8c71442 0x1daa463c57302d2 0x24ca519c0d701ba 0x7cc313493381c2) (w 0x7cc3154a4183e2 0x17c44f34a5183e2 0x15743ea89f494a7 0x1040ca4a559016))) (q (q (w 0x19c252bc05b01de 0xd7c10d85510d32 0x1ab42a84699839e 0xba252cc52d0cd2) (w 0xcea52dc55d057e 0x73c52c4a5d8622 0x130c2be862494bf 0x6d40e587e30b92)) (q (w 0x19d433886b70436 0x86c321866e8fc7 0x298e00f84d894c3 0x157430c8a530b85) (w 0x1d1417482b9057e 0x19a434d4a538e86 0x299612382668d37 0x294a533c2d913e9)))) (q (q (q (w 0xe9c10682b1147a 0x1d12529c3b91422 0x29563a5874314aa 0x29a615884611422) (w 0x29ae17982f11121 0x12942558a5314d1 0x14c4328834294a7 0x194652b84d501a6)) (q (w 0x199a534c53109a9 0x294a536c2870cca 0x1d22529c121050a 0xabc4e84a6f9422) (w 0x1aaa538c2c705ca 0x29ba539c0e101b2 0x19cc1a14a5394a6 0x14b42a5821b14df))) (q (q (w 0x11ac3068a41039a 0x29d62f9884508ca 0xbdc53082830ba9 0x73417a86eb0eba) (w 0x17cc4228a751482 0x1bae2968a4a8507 0x1d762be84c30ba9 0x292e098812f0329)) (q (w 0x12ac14283b90505 0x15340e686148507 0x1bac5278a6094eb 0x10c4484a7594ea) (w 0x2840a084d1000a 0x1ac07880ef032a 0x1bac23a85f50c1a 0x49c51c4a778706)))))))) (q (q (q (q (q (q (q (w 0x1b3c3b888ad14f3 0x1b3e2558a770ebe 0x152c1ad88a90c19 0x7b40f786ce94ef) (w 0x12ac53b820d14ea 0x1ac52546cf8242 0xa0c1dc86cf14eb 0x294c14281210956)) (q (w 0x10c27b4283917e 0x294e26184d48d9f 0x13ca53dc93504d9 0x299253ec387071a) (w 0xc40b04a7f8562 0x1b3e02086ce9503 0x28fa541c4930f95 0x1712542c1b70d32))) (q (q (w 0x130c2694a878b06 0x2a2e03581949513 0x5045314a8d82de 0x2a3e1d4869294c7) (w 0x1ee4548c2b11131 0x3c405b8a7a9527 0x3c00886c094f7 0x10dc1bb848f0016)) (q (w 0xac43fb880b14aa 0x29563a4874b0e86 0x19d254ac2c705c9 0x7b410d86710896) (w 0x72c0c88a9314f6 0xd9426c4a7b826e 0x2e431f4a9786c2 0xaec3134a998d26)))) (q (q (q (w 0x290410d857d036a 0x172433d86730d7a 0x14c433b83430d1e 0x2a5c52f8a5309aa) (w 0x11ac216849b14f6 0xfc080808e8ce7 0xfe0508141000a 0xfc54b8a5f0ca1)) (q (w 0x3bc0788a4b0142 0x10b4235867300ca 0xf7201fc49b0932 0x1d72047c42f014a) (w 0x18a43128a6d070a 0x17ec0508697011e 0x298407780f10cde 0x72c0c88a930436))) (q (q (w 0x2965288255026e 0x15f435f86611519 0x13542e48625070a 0x2a140528a5714a6) (w 0x2962548a510d32 0xac451e8a5b0c3d 0xfc3a487430e8a 0x295a080c441041a)) (q (w 0x298c1358005026e 0x2dc050853d0bb6 0x3bc078861f0c36 0x1d2437480650562) (w 0xfe220803f0202 0x18941c284450fc5 0x1d04158861b0be2 0x110454280a50e92))))) (q (q (q (q (w 0x296254835d14a2 0x40613585db0c35 0xfc25483b90149 0xfe0908283050a) (w 0x1db426982b11069 0x110401f82f105ee 0x14bc312403f8506 0x10b423a40a58a66)) (q (w 0x126e2c186348437 0x3341238a1504ed 0xfc09088cd14aa 0x130c367403f850a) (w 0x19461ef83fa850b 0x11ac25483850c49 0x1a5e2968a688ce7 0x1d762a681cd0c1d))) (q (q (w 0xcea3f1c8a90c1d 0xd417c48a98752 0x292e1dc833c947b 0x29562a688670eb9) (w 0xfe141844d007d 0x1aa2141c0cd1199 0x295e0058011001e 0x66201fc03f1475)) (q (w 0x1aaa51dc14100c2 0x59c0cb4a5b8192 0x29a609b819894bf 0x1072536c4610fa1) (w 0x4dc26c4a7b88c2 0x29ee1888a7a950b 0x2a363e58a831001 0x2a4e3a2823b0d99)))) (q (q (q (w 0x1f1254bc6b90af9 0x189a54dc6e30476 0x29ac3274a9d8bf6 0xfc327c06b140e) (w 0xfe41b8845e807f 0x2a862ae880a953f 0x48401f42b5856a 0x2a8e0b3827c807f)) (q (w 0x2a9634786b10a9d 0x1842553c6bf0af9 0x5fc2824aa98bea 0x26d439c4aab8b0e) (w 0x2ab603580ef019a 0xb1c538823113a1 0x2c00786ba94e3 0x23aa557c77d0022))) (q (q (w 0x1ce414c8a65016e 0x2ab43c2844d108a 0xb0c1724aad807e 0x2ace16282e49563) (w 0x1e0c158820d0e72 0x2acc4908a80956b 0x193a540ca7f1522 0x48401f8aad156a)) (q (w 0x193e035833c807f 0xf7c20f4aad8602 0x65255bc311156b 0x1f544e84ab982ce) (w 0x8943ea89b893a3 0x17641fa49b98462 0x2af618283389577 0x183255fc4c309ad)))))) (q (q (q (q (q (w 0x8ec4614ac186be 0xfe41b8830e9587 0x240638ac587ee 0x2b261a7845e958f) (w 0x582565c6010c31 0x1862566c8991166 0x71c42e8acf8aba 0x2b4e180833895a3)) (q (w 0x129256ac00f1479 0x2c1874ad7889a 0x2b661fb83f906e2 0x2b6e31785d70a05) (w 0x2b7623584650d1d 0x2b7e23584650d25 0x28d2570c3a90951 0xfda51ac7bf0022))) (q (q (w 0x2012571c3df0846 0x11842544ae581be 0x18da574c3b715cf 0xe4c1e74aeb873a) (w 0x247410388ac879f 0x2586093896312c2 0x2bb61188225038d 0x9a215ac2b50fa9)) (q (w 0xc4420f4aef8bb6 0x1892579c0cd15e3 0x213c3e24af595be 0x4400786b495ef) (w 0x124420b4af98f66 0x132629c84c895f7 0x16624f4c9e904cd 0x27d442a8afd840e)))) (q (q (q (w 0x28ae515880a95ff 0x135449d818d0b55 0x2c0e1f382fc9603 0x1fa2582c0dd0d5d) (w 0x262583c55b08ba 0xb544b34b098102 0x2c361f9826a9617 0x2c3e09283b910c5)) (q (w 0x2c06261856f1601 0x1dfa588c3970b35 0x19c5254b1390f6 0x2c5602e80ee9497) (w 0x2c5e181854b09a5 0xcda58cc373061d 0xcda58dc2f305e2 0xc5419b4b1d870e))) (q (q (w 0x2c8653e84a8963f 0x13ca591c6870d61 0x2c84592c3850702 0xbc417b84d29643) (w 0x2ca635b857e964f 0x1842595c17104e9 0x222c2824b2d8b96 0xe741954b2f8a06)) (q (w 0xe6c20a83289663 0x48456b441580aa 0x2cd609288e89667 0x1f259bc4e307f5) (w 0x8e04c809b0046 0x59c59cc0cd04f5 0xac1bc807c9677 0x2cf604a809b03b6))))) (q (q (q (q (w 0x185a59fc53f0b55 0xb1c16e4b418aaa 0x270c57689de85bb 0x1f8a4b2c9650556) (w 0x160c4dc4b438a7e 0x25e60248978968b 0x270c17285b31015 0x16ba5a3c8c50b16)) (q (w 0x11842504b49877a 0x2d361de84aa9697 0x106c20c839b0655 0x264c3ea82e6969f) (w 0xd4270816096a3 0x9a445a816096a7 0x2d5e2b1861c96ab 0xe242bb85fb102d))) (q (q (w 0x2d66203862b0c52 0x139a4a2c9450f99 0x26225adc55902b2 0x144c2f44b5d8a7e) (w 0x2d8626384e696bf 0x1a9a5b1c5190bd1 0x1a9a5b2c0d501b6 0x1f3a5b3c0c9018e)) (q (w 0x16625b4c247137a 0x27d44cd84fd0742 0x25b416388c5168e 0x2db615a8b4696d7) (w 0x9ea5b7c053030d 0x8342d54b7182ce 0x2ac02986a696e7 0x17a25bac27704ea)))) (q (q (q (w 0x3443234b778a1e 0x1a4c1a18911019e 0xe2e1c5839096f3 0xcea1c8c5750626) (w 0x27e41714b7b862e 0x28444794b7d824e 0x2576033895c96ff 0x27825c0c0671245)) (q (w 0x38449849e1825a 0x2e1606d82789707 0x2e1e22184630949 0xfda5c4c4230831) (w 0x12aa5c5c3f50066 0x92c51e4b8d8242 0x23925c7c26d04ce 0x2e3c1fd48e58242))) (q (q (w 0x2e4e2c586349723 0x2e5631a82090231 0x229e17882f3114d 0x12ea5cbc2990fd5) (w 0x17cc2ea4b99879a 0x2e762c1862e9737 0x2e7e17a82f31099 0x102a486c47d1219)) (q (w 0x18d25d0c2f505e6 0x2e962c48ba38906 0x2e9e17882f30671 0x2ea617b82f110dd) (w 0x18d25d5c4870c69 0x2ebe2c48bad892a 0x158c2fe82b30c31 0x2ece1e184bc9763))))))) (q (q (q (q (q (q (w 0x2ed61fb837107f1 0x13ca54fca9f07ed 0xf7c20b4bb78ada 0x105c02a84189773) (w 0x2ef6192841c9777 0x2efe1ef84231775 0x139a5e0c0dd083d 0x14c20d4bc38aaa)) (q (w 0x2f1e00680f4978b 0x2f2617a82f3080d 0x18ca5e5c3a7066d 0x107a57ec62f15fa) (w 0x10f407a4bcd864a 0x474252443d8c02 0x32c1fc4bcf8882 0x2f4e11f85e297a3))) (q (q (w 0x12ea5eac5d91775 0x8dc2e34bd7890e 0x2f6e024807097b3 0x12f2565c5551595) (w 0x7a42b44bdd890a 0x2f8626384e897bf 0x2f8e1ca83970c69 0x2e6a5f2cbbb05f5)) (q (w 0x185a5cdc2f705ea 0xdb41fa8be78bb2 0xbcc2794be986d2 0x79c2b44beb85ee) (w 0x2fbe2b78bea97db 0x16fa5f4c36b17d1 0x16342df4bf1872e 0x2fd6195841697e7)))) (q (q (q (w 0x10625fbc2b904f9 0x5e40d64bf987ca 0x2ff60fb857e97f7 0x1fa25ffc45907e9) (w 0x5e413c4c0188b2 0x301623f862e9807 0x21aa603c65b02dd 0x3344e64c0982aa)) (q (w 0x3036093809c9817 0x107420c83271605 0x303e0ff859a9607 0x30460aa824904c9) (w 0xd0a407c21d101d 0x1422609c365085a 0xd40af4c158b06 0x306627281df182f))) (q (q (w 0x13cc27b81f702d9 0x307626387629837 0x307e19d80e70951 0x19261f180c70c91) (w 0x3d247ec0ab11f9 0x20cc462428f851e 0x79c14581c69843 0x2be2611c61b0c2e)) (q (w 0x96a57cc7b30016 0xa3c08947538ea6 0x53c11581aa8227 0x1594275428f80de) (w 0x30762888c1c984b 0xe8e10483a30b31 0x9d2613c31709ed 0x240637b82471202))))) (q (q (q (q (w 0x1b9401f84250de1 0x36434f899902a6 0x91c43586ef01c2 0x30a609889ae884b) (w 0x22cc13380ab0d3d 0x30b606d869e9857 0x30be05580c90d3d 0x1bca618c0d50d3d)) (q (w 0x22b40bf86f51852 0x5746184c298dee 0x21ac02984251852 0x14c6158053185e) (w 0xb1413a4425848e 0x1096123842510d7 0x1f3a595c2c31655 0x309a212c425058a))) (q (q (w 0x1bd2613c1350262 0x21124a5c6f91296 0x146c4a54c298882 0x4c453a86e50a22) (w 0x3244e3494b826a 0x26744068266938f 0x203612380d9018e 0x1a7c40dc0e11035)) (q (w 0x1bbc2f189c7101a 0x145437a84c9184e 0xf5c29f86e50df2 0x17543798a75147e) (w 0x4d409985f31296 0x20cc13a46ef848e 0x1bdc13488b5033e 0x5dc5c246f5848e)))) (q (q (q (w 0x91c37a80c70d3e 0x2012406c6ef0dfa 0x28fe1238b8500a6 0x136c22088470bc5) (w 0xa645a9816107f6 0xf8c1338269116a 0x91c51f869f018e 0x136e40686ef0dfa)) (q (w 0x266441989010a49 0x109412386f7116a 0x1bf426d80c90dea 0x208c34f44258dde) (w 0xac44f48a7f018e 0x136e12384250df6 0x1bec12386f716d5 0x1a6442b46ef884a))) (q (q (w 0x6dc37b859f12ca 0x11044d841b78df6 0x169c2d184a10c4a 0x14f415881b70df2) (w 0x65426a846900ca 0x252c379803f140e 0x136c37286ef0dfa 0x1bec09a812f0262)) (q (w 0x1940ca41b7884a 0x2784363812f0262 0x1bec26d86e50dee 0x4c60db86f1084a) (w 0x31c0dbc9c70d3d 0x1096123827902ee 0x30b40a980250359 0x4c6055813104e6)))))) (q (q (q (q (q (w 0x6da0d6c53f13d5 0x2ac098827500a6 0x9ea098c247084a 0x25c41fd427385aa) (w 0x175422083d7084b 0x217437d85f3108a 0x4d409786f70266 0x35461641358532)) (q (w 0x4d40b882d504f6 0x91c133826902a6 0x4c60988c090de6 0x201406a80db036d) (w 0x4c612381310dfa 0x251a09ac247138d 0x14f426a41b782fe 0x1a66403840889b7))) (q (q (w 0x4c60988a750dc9 0x185a34fc06501e1 0x159c30c46c788b2 0x56445d46e588b6) (w 0x1bc62c188c48ddf 0xcda379c20d05c9 0x118431a46f586c6 0x147c2f446f78ada)) (q (w 0x17cc23489248df3 0x17cc23486248df7 0x201e249896e8dfb 0x3c2406c2a91821) (w 0x4c43744847823e 0x22b43ea894c8263 0xca2374cb511326 0x16a242bc505073a)))) (q (q (q (w 0x30412e49018ada 0x4cc09886e7025e 0x4c642b8762825f 0x220a099c2991069) (w 0x162c4e146e7862e 0x215e1ca84be906b 0x16724a3c2c71189 0x252e2df85c7072e)) (q (w 0x156e2ad83c70b8d 0x25361ef8421137d 0x15a246bc8d70ca1 0xbdc1ab497186ee) (w 0x131617b84c486af 0x2e224d8c37b17bd 0x8ec53c4a0787be 0x29e62968c1294eb))) (q (q (w 0x28aa368c4550da1 0x14b42a94a2b8bfa 0x29560e58a548aa7 0xe42564c3451591) (w 0xd141e9439188de 0xf8c56343d387aa 0x29de1ae8a7687ab 0x2a421c8c3ab0721)) (q (w 0x130c4374ac7829a 0x4bc05f8a2e90df 0x4042ec8b36945f 0x2b5259bc61b0c3e) (w 0x150c2bf4ad58022 0x4bc35c852f0cce 0x2d4e0a3825c96a3 0x2dae0b5805b0329))))) (q (q (q (q (w 0x8ce2ae82330b8d 0xcea5c2c3730c3d 0x15b44474b89874e 0xf6c067840a911f) (w 0x13841874bdf862e 0xc5c2794c11806a 0x2c42613c4c31827 0x1e6c52b41ff83fe)) (q (w 0x2c462fe85e294af 0x1022615c03b02d9 0x1a842394c2d819e 0xc5c2054c2f8cea) (w 0x30ce0fb85809863 0x294a61ac1cb0295 0x219c4ac4c378a7e 0x14dc49448678a7e))) (q (q (w 0x25c427249298a16 0x44009497187da 0x30e636d800f0016 0x128242bc8570971) (w 0x16b2217c42f0862 0x2ffa218c1ef03ee 0xb3449b4c3b8842 0x30fe0bc896c987b)) (q (w 0x3106023804b0839 0x2424080d71605 0xd8c2a188169887 0x311609784d709aa) (w 0x311e2fc846d0c49 0x4bc236846f102d 0xf241e1800a9893 0x17762ee83fa9897)))) (q (q (q (w 0x3136254835d0949 0x1d5a4a1c12f1285 0x4bc42c4757825e 0x18e6097863890b3) (w 0x191a31ec12f0c79 0x4bc31f4647825e 0x191609786448c7f 0x19b2335c12f0cd5)) (q (w 0x4bc333466d825e 0x190e09786428ccf 0x6e2331c12f0cc5 0x4bc48841b9825e) (w 0x1609780049223 0x298240bc12f102d 0x4bc54c4a61825e 0x2d660978b589533))) (q (q (w 0x1d4a5bcc12f16f1 0x14742f6412f825e 0x1d4e32f816c8bdb 0x1412627c31b09ed) (w 0x314626381790a22 0x524629c6450ca9 0x199c32d816c98ab 0x31661db85ac98af)) (q (w 0x44005800f0d89 0x191c1a14c5b8f1a 0xf9c06c841898bb 0xdc61b88b8487cf) (w 0x23125c2c13f04b9 0x9c0d44835906a 0x176c30b4c5f835e 0x2c0c195841c98c3))))))))) (q (q (q (q (q (q (q (q (w 0x96c00e8c5498c7 0x7741744c5584b2 0x56c2764c6583ce 0x18941c185a898cf) (w 0xc9c2834c698aea 0x118c349417b82f6 0x5c443b4c6b88ce 0x31b613d827710ef)) (q (w 0x1ede13d88770f6d 0xfea43bc8330c6d 0x17cc3ef4c6f8192 0x31ce0b3895a98e3) (w 0x66263ac2cd0f7d 0x142a63bc06b027e 0x14ec30c4c7982f2 0x59c2854c7b8a6a))) (q (q (w 0x2214639890a98fb 0x1efa639c5390a6e 0xb143a14c7f858e 0x320e02583289903) (w 0x2f02642c50d0a09 0x4dc49c4bc1864e 0x14d40cc833d1273 0x1a41dc8c878a72)) (q (w 0x13ac09b882c9913 0x30e429c8535041a 0xd2c1aa83510476 0x2e0c4978680905b) (w 0xc5c3a18aaf0842 0xd441a583390622 0xc343c6806906aa 0x83441683011912)))) (q (q (q (w 0xd4411d8c390e22 0x1d0a416c34b06aa 0x1c42497c16704ea 0x1ac3884c899216) (w 0x2efc1ef8bf49917 0xa6409382e6991b 0x149c2734c8f908a 0x18c2648c5390a6a)) (q (w 0x2bd2649c5370a76 0x2f42e683b50c7e 0x97c12c85ad02d6 0x116400a8c5b0326) (w 0x185c14c872b02be 0x14ec0df8c7b0562 0x14ac1aa83510696 0x4dc388875f0a6a))) (q (q (w 0x12646474af58ade 0x17cc2b786250b5a 0x12ec2938970991f 0x16b423083a7097a) (w 0x14e40df812d0c4a 0x25c63dd85f30f66 0x1eec4b88c8f18b5 0x324c3df856f15ea)) (q (w 0xd441a5820d1922 0x8f42778c8106aa 0x20b43d981c3037e 0x1bf43be49718f36) (w 0x151c40b4af593e6 0x15bc57a8970991f 0x2bd63cd882d0f66 0x2bd464ac9170f19))))) (q (q (q (q (w 0x1744609497192e2 0x14ec29a86c695eb 0xd2c62c8c5a8d8f 0x15bc363835506a2) (w 0x1ecc10689710f76 0x1efa416c79b105a 0x14dc29d882d0c62 0x61c13a482d9902)) (q (w 0x91c497497181b6 0x65c09f872b0e86 0x32041068c8b0332 0x9da416c82d0e22) (w 0x9ea497c27516de 0x24d463d4b6f81be 0x1f3a645c1c30f76 0x16b24b8c24712e2))) (q (q (w 0x32046494c978776 0x14ec1ef85e29927 0x326e1238c998a72 0x8d461c820d192d) (w 0x15bc1a5835506a2 0x1efc41682370f66 0x227c13a482d9926 0x65c0cc8167027e)) (q (w 0x325e09684be913f 0x295c640820d113d 0xd441a583550a1e 0x1e9c28b871100d6) (w 0x4740774c9d905a 0x2cbc64e8742993f 0x20b43d385390a6e 0x19c11a86da965f)))) (q (q (q (w 0x3276442833b0e22 0x1c4448581670a09 0x1ecc1dd86db046a 0x83464e83a70b7a) (w 0x20b43d385390a6a 0x14e428183110a6e 0x16f629b882d0f4e 0x3286033811f01dd)) (q (w 0x8340b381a11911 0x66449c83388343 0x30e249cc52900d6 0x47409680ef00ce) (w 0x32261aa83510696 0x9f2643c06b190d 0x83449c48c19182 0x68428583110a6a))) (q (q (w 0x14dc41687a70a72 0x227a597c711165e 0x2cbc2868a5700d6 0x1e9c640820d0e22) (w 0xd2c1a88355105a 0x327244fc7430b7a 0x8dc61c87b30776 0x142c188889f046a)) (q (w 0xd441aa85bd0342 0x1e9c29c85370696 0x14d449c41a1905a 0xd2e4ad87110a72) (w 0xd562738c1709c9 0x21922dec30d09d5 0x1184468482d80a2 0x30ea432c5370a76)))))) (q (q (q (q (q (w 0xf7c5c5489f87be 0x14dc63c493988b2 0x11fc31b4b2f8a72 0x18da60bc5370a76) (w 0x75426a4c39890e 0x90c42c4c3b83a2 0x108c3be4c798482 0x251618b89449903)) (q (w 0x2ce249bc2d9126d 0x15c5e24b398572 0x327633686be978b 0x205a651c0570655) (w 0x4fc5294ca58ae6 0x32a62f9860e994f 0x197a655c3171109 0x97a656cc1b0c8a))) (q (q (w 0xfa446e4caf8182 0x17ac06085390a76 0x31ec158872b0532 0xfa629d85350c2e) (w 0x3c246ec13704bd 0xc5c5184cb18242 0x1efc63a86309967 0x240a63ac5370a76)) (q (w 0x132c01f8c7508d2 0xfa43dd85170e22 0x17a428987b3076e 0x32d615289e49207) (w 0x145c38889030e56 0x1eec2f485130f66 0xe9c442451387d2 0x147c2e183170e22)))) (q (q (q (w 0x68429a85370f66 0x17cc23489250bd2 0x1eec2f58c8118ea 0x144e28987a707d2) (w 0xb92481c5f3119d 0x6840e281bf056e 0x144e2898c94996f 0x143c3d386fb18e9)) (q (w 0x144c3cd85190f66 0x32041f487bb0bd2 0x304a1f4cc950bd6 0x205a289c7cd0b9e) (w 0xedc47046fb8502 0x117e22f83f491c3 0x18fc0a0830509ad 0x150440b4c818d26))) (q (q (w 0x48443d4c958a86 0x32ee028832a9973 0x218a65ecb9718f5 0xe9c3c68cbf8242) (w 0x21a444c4cc19916 0x13443958c8b0be6 0x59c0ca88d3026e 0xcf418887430a16)) (q (w 0x1e6c388806b110a 0x1efc29c850d0a2a 0x170c1d385bf1926 0x68429a87b30a6e) (w 0xa140a3800490d3 0x12a4075825f08d2 0xa6412181210182 0x1e343af8c7b197a))))) (q (q (q (q (w 0x330e16282ea997b 0x32f4662c8d50f75 0x146c660879b0e56 0x1efc3c685bf074e) (w 0x14d429b85c31926 0x8fc64c4cbd8342 0x33043958c7b172e 0x68429a85370b86)) (q (w 0x1df4660872b198a 0x32f43888885062e 0xe9c64987bf0f1a 0x14d43d985370b86) (w 0x1df263dc7a70342 0xe9c19d83171936 0x170c1e686db00ce 0x1ecc0d085350a6e))) (q (q (w 0x105c15c8a6c9937 0x10841ef87bb196e 0x57a536c301113e 0x29b43be4cb78062) (w 0xcec19e8311062e 0x1b6c03387431936 0x21a43d38c7b079a 0x14d429b85c3074e)) (q (w 0x1ecc64987bf0342 0x21a622184a08f67 0x24ea52ec06b14b9 0x90412c4a6d82ce) (w 0x11ac2bc862498f7 0x191c34483069927 0x120421084b69937 0xf642368406896f)))) (q (q (q (w 0x12660c317197b 0x1a6c1df4cc58486 0x5ac18f89ac877f 0xcf41b084aa8d37) (w 0x3fc4ac4cc78762 0x14fc2f9860d1993 0x1ecc3c686c70f76 0x24ec0c68a529997)) (q (w 0x183407f860e831b 0x4dc1a584e6999b 0x242c03581670332 0x14e429a85370f4e) (w 0x1c443d983e90b3e 0x32421a5cccb0f36 0x167c1a584ef1452 0x1e6c38887b307d2))) (q (q (w 0xe1c442434b9996 0x4dc63e819487d3 0xcf4188830109d6 0x28a63d3806b110a) (w 0x1e6c29c85350a6e 0x1a84655847098fb 0x14ac422842d0cea 0xaea648c7110ebe)) (q (w 0xa04667c6630cf2 0x15141f4852b1922 0x15bc4928c710b52 0x1b1c3dd85f318fa) (w 0x8541078ccb0f1a 0x31f63d987110696 0xd2c63e85a71999 0x1e3436387bb0be6))))))) (q (q (q (q (q (q (w 0x15d42d6434b8f66 0x321c3cd4c7d8706 0x321e3d9853f0b42 0x1d7c2958447102d) (w 0x16bc140835d054e 0x15d4643860d0c1e 0x17cc3e886250aee 0x1c443d986c70f76)) (q (w 0x74060814a9923 0x195c03580f10332 0x333a32bc75f14f2 0x7d44854a798a56) (w 0x195c422828114f2 0x14fc2a38c87139e 0x324463e86c70f76 0x1ecc388878d0696))) (q (q (w 0xa7c15388168697 0x16bc216857706ba 0xd2c306860f0b56 0x1d7c2958c9118fa) (w 0x1e3436387bb0be6 0x1004442434b8f66 0x11c465583570baa 0x19d440b86a1050e)) (q (w 0x14ac422842d0d1e 0x169c10a820f0ebe 0x18944e7853f0a8a 0x1eec2f9834b0b46) (w 0x1ecc388878d0d8e 0x1b6c09681a110f2 0x168c4e782b9042e 0x1e3436387bb0696)))) (q (q (q (w 0x18941f487110f66 0x1eec2f985a30b4e 0xd2c3d9878d0d8e 0x27ec3e843e98e22) (w 0x85c36d812d0342 0x1eec2f9860f0532 0x195e38887b30d8e 0x14ac350c29f102d)) (q (w 0xd7432746db8ebe 0x195c21686db06c2 0xfa4634860d0c1e 0x17cc1a5820f042a) (w 0x1ecc38886c70f76 0x7d40cb434b8f1a 0x17345cb872a87d3 0x168430e8625126a))) (q (q (w 0x14ec25284a90882 0x4843d985350386 0x31cc3d346578f76 0xedc3d985ad0ade) (w 0xa1c5cb46db8f66 0x205c49a8a9d0e56 0x12ac22083650c3a 0x83c10a85a30b4e)) (q (w 0x195c232846b0db6 0x14ac0e1853b0242 0x1c441a5875f0a6a 0x28a232bc7bb0f66) (w 0x14d429b85a90ade 0x19b236dc7b30a72 0x27f412f89050272 0x284c06085cd0482))))) (q (q (q (q (w 0xa6449a872b172e 0x129425484410c3a 0x14d429581c30a76 0x1eec09087b30ebe) (w 0x1cac5e98b968387 0x1b6c220803f0c3a 0x14e429a853b0956 0x11a43be83df076e)) (q (w 0x1eec32b81210386 0x70e3d987110696 0x1ecc31285a3190d 0x321c62c452b8be6) (w 0x297420f45398f66 0x14e42d3874301be 0x1184234877d07be 0x17cc46787b30a56))) (q (q (w 0x70e388834b0386 0x31d21a5c2d91871 0x10b430641c38386 0x110c4fe452b8bea) (w 0xb9229cc4a50952 0x3443234657859a 0xa7430746db819e 0x1b1c3c647118bee)) (q (w 0x15dc33346c78f76 0x233e240896e8ebf 0x73440b490581be 0x14dc29d834a93f7) (w 0x28a602a83288697 0xd440bc8b2f04f6 0xd2e1a587be86a3 0x70c1a887a712fa)))) (q (q (q (w 0xffc3d986c70f1a 0x297615c874306a3 0x1b1c1a887d118fd 0x32221a8c74314ba) (w 0xa6413d82e3019a 0x5e4628879b12b2 0x68429b89250f4e 0x1efc2f987b30386)) (q (w 0x1df43c682b9182e 0xd2a1a8c6c706a2 0xd44363878d0fa2 0x59c4e6434b8e86) (w 0x4844274351819a 0xd2e3d9834b0a6f 0x1e9e2d681cf0b51 0x1efe23488650f7d))) (q (q (w 0x1874432c44110f5 0x1df43df874294bb 0x2e5c52e434b8696 0x14d429d8c99047e) (w 0x1cac1a581210f66 0xd2e3dd86c71916 0xa643cd813710cd 0x91c5328c0904d2)) (q (w 0x14d63d9834b0386 0x271c06388230d01 0x1d0c0e182470a6a 0xadc17141c38e56) (w 0xd742d442b7858a 0xada29ac5450c1a 0x6840e281bf0256 0x9541a5878d0c12)))))) (q (q (q (q (q (w 0x2c720d0c7430386 0x25ba0dfc3010706 0x113443d41c381be 0x68415bc121038b) (w 0x13e20d0c7b30696 0xf342e1434b82ce 0x1a061668baa8a77 0x13d2363c44111c1)) (q (w 0x15bc492872b8b92 0x1df6034833a8e87 0x1e360fa81f909e9 0x12823cdc1d50b5d) (w 0x34407647b3876e 0xe0c2d647bb80b6 0x121c53347bf871a 0x191c18f840a94bb))) (q (q (w 0xe244a84a798db6 0x2cbe2438b98963b 0x2a625cbc2d90c69 0x7bc0b74bd3885a) (w 0x652604c1950332 0xac44fb4045808a 0x30e62fb860e982f 0x1ec2639c9cd0e91)) (q (w 0x8341744c758b52 0x65461a819698fb 0x1cf453f87a0986b 0x1c8c52e873298ff) (w 0x912643c71b0e62 0x223413e4c898c8a 0x22360d082e91056 0x199a645c2b105d9)))) (q (q (q (w 0x269c41d4c07980e 0x6844cf49a78e86 0x32460c18506933f 0x9dc15e82c3038d) (w 0x14f45424c998342 0x1752080c61f0202 0x3022299c5330a62 0xe242d44a858cb2)) (q (w 0x17e41a14cab8702 0x18ac31483890bf3 0x73e0e781989997 0x33362fd82810c51) (w 0x334628685831395 0x1cf43c38a5d0f45 0xd5e347835699a7 0x335610a820f0ccd))) (q (q (w 0x1e7263dc29d18f5 0x684392873d131e 0xa6446e89d499af 0x11246ec5551026) (w 0xe40ca4045807a 0x116022840b0082 0x27f41a183630b5d 0x33661b1855293ab)) (q (w 0x336e09c82a104bd 0x321266ec2430c8d 0x18ca642c4c70b06 0x17c19c4cdf858e) (w 0x2a443914ce18632 0x33963c98ce38e76 0x1c6a673c1d30331 0x1392674c73314ce))))) (q (q (q (q (w 0x164442a4ceb8bae 0x33be28684e499db 0x1ccc3938c850e59 0x158c0af4cf18e4a) (w 0x33be2638cee99e7 0x1c9439387f10e5a 0x1f560d087d48fe3 0xafa0e3c1a1038d)) (q (w 0x68434a42bf8342 0x22760d0889c8d2b 0x216a438c1a110e1 0x684456485b8342) (w 0x15ae0d0856a915b 0x1f4a4a9c1a112a5 0x6844c747d38342 0x20ce0d08832931f))) (q (q (w 0x26ea4b1c1a112c5 0x6844e149bb8342 0x21760d0885c9387 0x26da169c1a105a5) (w 0x68448e49b78342 0xb460d082d0923b 0x25ea005c1a10015 0x6844b4497b8342)) (q (w 0x247e0d0891e92d3 0x27e2415c1a11055 0x68400749f98342 0x460d08010801f) (w 0x26e23b3c1a10ecd 0x68456849b98342 0x2b660d08ad895a3 0x2db24e8c1a113a1)))) (q (q (q (w 0x6845a34b6d8342 0x25860d08960968f 0x1ba2576c1a115d9 0x68415a46e98342) (w 0x2d160d08b44856b 0xb724b2c1a112c9 0x6845be42dd8342 0x27860d089e096fb)) (q (w 0x3082611c1a11845 0x6844074c218342 0x312e0d08c4a901f 0x31b256ac1a115a9) (w 0x68443b4c6d8342 0x22860d088a090ef 0x1eda41ac1a11069 0x1bac3dc41a18342))) (q (q (w 0xb1c4af892e8f6f 0x2dc40ca4cf5848e 0x33de00586ec96e3 0x185267cc0db04f5) (w 0x273a49fc9eb127e 0x1cc267dc1f703ea 0x443604cfd99d2 0x2e643a24cff8016)) (q (w 0x3c3614d018d9a 0x30fa681c00b0022 0x8dc6614d05848e 0x24fe29f893e9a0f) (w 0xbb4684c2af0fa9 0x1f541734d0b85d6 0x342c10e8229115a 0x440078cf69a17)))))))) (q (q (q (q (q (q (q (w 0xbb411487d49a1b 0x15642734d0f85ce 0x344e28d8d1182a2 0xb6440285db0c65) (w 0xad615a838e9a2b 0x345e00580110d4d 0xaac3ea880f05d5 0xad2687cd0f0566)) (q (w 0x180437242b58562 0x2484407882b101a 0xac46458811043a 0xb9c15e880e8dcb) (w 0x203c4ef42bd85da 0x203615e82ab1386 0x462408c2db1725 0x41c14b41138226))) (q (q (w 0x41e0d081c7049a 0x9620d0c6cf1835 0x14445f042978b9a 0xa5e14b861093bf) (w 0xb4e16982db1729 0x20125cac15513bd 0x8b40e34be1819a 0x29743804c8b8442)) (q (w 0x1c0268dc7171a33 0x226268ec71714ce 0xb3c0e34d1f82aa 0x130c60d4d2185aa) (w 0x87411481069a47 0x348a083c2c705ca 0x77c30f4d238cb2 0x345e0078d169a4b)))) (q (q (q (w 0x16b267fc00f19fd 0x177c3b14d278ae6 0x5e413a47639806 0x34ae05586ec9a53) (w 0x1e4a696c12b0e75 0x2032697c73b14fe 0x8a415f4d318256 0xaac40789ba9a67)) (q (w 0x543234d358566 0x35406d86c49a6f 0x34ee2bb86269a73 0x34f660e894118a1) (w 0x16aa69fc3c10975 0x14543b14d418aee 0x33ae2aa8cea8ec7 0x341a6a1cb410a36))) (q (q (w 0x351624b87c30fe6 0x59662f81650351 0x52262fc65b0d25 0x74612e825b03a2) (w 0xcda6a3c2b918f9 0x2bb4174435d86ba 0x5e427a87a49a93 0x13d6298852f02ce)) (q (w 0x352e06d80d50ed5 0x1fd26a6c9410a09 0x22b26a7c727112e 0x6ba6a8c2471656) (w 0x145c2f44c839906 0x354e0a888ba8a2f 0x1d6a6aac5870a09 0x1d6a6abc3c30792))))) (q (q (q (q (w 0x121469f4d59890a 0x35762c685c29ab7 0x14126afc4610f99 0x29046a04d618ada) (w 0x9240a681c69a83 0x323a6b1c26704da 0x77c1764c8f8a8a 0x18da6b2c12b1376)) (q (w 0x19c19d4d678b2a 0xe746458c829ad3 0x300c3b1824d0fba 0x174076476382f2) (w 0x15b42844c8381a2 0x35ae36d83429917 0x35b608c83a30c6d 0x31b26b7c31918b9))) (q (q (w 0x36c3554d719a42 0x14445fd4d7381aa 0x15bc18b891a97f7 0x35de23487cc9aeb) (w 0x9f25a6c1251699 0xf1c25f42d585aa 0x1d6c3018c3c897f 0x12e425e836b17c6)) (q (w 0x35e616684870256 0xb9a6bdc51d0bd1 0x322a6bec2b9023a 0x5e42904c8b8622) (w 0x36061cb875a9aff 0x71a6c1c3290a15 0x9f42ef824d1aaa 0x299c3e44d859a42)))) (q (q (q (w 0xb926c3c46108d2 0x8dc2ae8d899a42 0x36361dc833a9b17 0x363e068831f1235) (w 0x3646246849519fd 0xb9a6c9c2bf05cd 0x4ac69a82ed1a66 0x34d60fe882a9a67)) (q (w 0x365620480cd134d 0x18cc6cbcbb10fa9 0x16d62da89b89b33 0x17f431883a113e9) (w 0x180450c882a9373 0xba44fc8223045e 0x1a7e092869e9433 0x33526cdc2bf05d1))) (q (q (w 0x367660481990cb6 0x25a417582ab13f1 0x24ba6cfc2c5024e 0x9ea6d0c2750c82) (w 0x336c3ab4da3840a 0x97c099871e9b4b 0x369e10285988267 0x1f526c9c12b1b25)) (q (w 0x157415f4da98aba 0x202a6d5c61905ca 0x13a2378c6f11b52 0x6ba679c4e519e6) (w 0x16444624da9901e 0x36be2c885049b5b 0x9d26a6cd4d0a0d 0x5e45638db19a42)))))) (q (q (q (q (q (w 0x11ec3f64db3848e 0x36b2088c1190222 0x1fb64e182b30faa 0x91c163899b12e1) (w 0x36b65638d209337 0x1e1a6a4c2bf1a91 0x5c40b24db59a62 0x36de0f68da482cb)) (q (w 0x36ba6dccacb15d9 0x28d26d7c1c71142 0x71a6ddc5830b0a 0x2aac30f8dbd8aba) (w 0x36fe30d85d70c02 0x171a2d8c5b11841 0x37061aa84e703ae 0x16c2645c1671915))) (q (q (w 0x2aac0e345b18aba 0x2d826e1c5d70c02 0x16644624b618a1a 0x371e2308a669b8b) (w 0x299c246849515f1 0x185c2eb83549b93 0x373602d80ee9b97 0xb526e2c9b91b89)) (q (w 0x349445d42d582fe 0x77c27548bb8ac6 0x17e02f888083bf 0x360a652c5711949) (w 0x21e04580870412 0x2cba49cc4211271 0x108c6464b2f8252 0x1fc630487f0991b)))) (q (q (q (w 0x3252647c52d191d 0x14bc6524c958a5a 0x21e1018086994b 0x332a3b1c5150ec5) (w 0xbc44ea42f385e6 0x41e08382bc85e3 0xbca15ec6971889 0x281417842f3814a)) (q (w 0x27d46768c2285e3 0x187c3008dbc93ab 0x19c0784c458c36 0x33b62ed827c9997) (w 0x28a2692c47b1ab1 0x314460e8763073a 0x28a60ea85aa8ec7 0x9722c0cc9d0b01))) (q (q (w 0xab449e4c9d827a 0x125416d8d66855b 0x1d9c0088cf69ab3 0x2d823b3c48308f2) (w 0x18aa60cc4c71832 0x177c2b6827d0572 0xc4406685070a12 0x33de234884d0812)) (q (w 0x71a6b3c0db0d5d 0x36ba50dc85d1436 0x20cc13a85df049a 0x81c69e4d8382f2) (w 0x3c403586fe9a7b 0x373e47587089b7b 0x3aa099c13f0265 0x311c40b4dd1819e))))) (q (q (q (q (w 0x375606a86ec9ba7 0x375e22a845d1a2d 0x33a26ecc2c71371 0x36726edc46108d2) (w 0x367c36a4045808a 0x245c3914ddd823e 0x118453388f29bbf 0x378e6cf86c89bc3)) (q (w 0x378a6f2c0f100ce 0x1fda6f1cde5024a 0x88c4154de58fda 0x1dbc3f44de785d2) (w 0x3794399476f8bfa 0xccc47b8b789bd3 0x1c6447bc0630752 0x313425484411bca))) (q (q (w 0x1c3c6f080f1094a 0x37861ff88eb0e06 0x36de14c8db71385 0x1a7c3dd86cd12c6) (w 0x1cd4380871b0e82 0x1e726f0c1211bc2 0x1c4a6f5c72d0e3e 0x90412e4ded909e)) (q (w 0x8fc13e4d9d9b3a 0x37c603580ec9bdf 0x96c690817f1bdd 0x37be14c82b31386) (w 0x30226f9c17f038d 0x20c08c4df5827a 0x2a8c4854df7890a 0xba410689f9049a)))) (q (q (q (w 0xc242754aa3858a 0x2a8c36a4df98ac2 0x2a8e3918def0e12 0x186c415817f19d9) (w 0x47c5514dfb85d2 0x2a8e6f080cd1b9e 0x474093890701e1 0x37843848df11546)) (q (w 0x2a8e6f78dfa920f 0x4426e7c0cd058a 0x270c16a85df010e 0xffc06682c51bf6) (w 0x4466f8808788b2 0xb5622c8de7116d 0x22de0e981cb0b5d 0x12ec0978713074e))) (q (q (w 0x1184364803d1732 0x174c3f3811f0816 0x270c12d825f03da 0x2d9400a82d50532) (w 0x1c3c38182c51546 0x3ac07684591b9e 0x116408886ff1b9e 0x36da088c9070256)) (q (w 0xbb216ac7410e6a 0x34b4483c2e71a6a 0x1cec3dd845905aa 0x378408887010e36) (w 0x7f60fe81c68223 0x4c2551c56d0d31 0xecc2d4413182f2 0xacc0b289c29a6b))))))) (q (q (q (q (q (q (w 0x11646df82370ec6 0x1d8e2468d0c82cb 0x36fe26381571195 0x15b428487dd1181) (w 0x172c3eb86250572 0x7fa460c46919ee 0x6ac25d85090b6e 0x102c02c84610622)) (q (w 0x7fe2e980ed0fce 0x135c26a83631891 0x174412b88bd1a76 0x25e409842578b9a) (w 0x16de69e8c508263 0x97c12e824104ad 0xc0c1d9836684af 0xf6421a43678a82))) (q (q (w 0x150469a443588da 0x19aa67bcc470686 0x4ba69ac29b0542 0x15dc69a825f028a) (w 0x33c36d864519ee 0xc144144d3d81a2 0x2a20a3c14716a6 0xd0c32383db0486)) (q (w 0x3f407b8367086a 0x15dc67b40a981fe 0x90c0a28647025e 0x203207ec25b04be) (w 0x5e460580eb023a 0x2a407e43678222 0x3ac076805d0153 0x14543a287410e6a)))) (q (q (q (w 0x37943a585110e7a 0x1d2c1c88d3d08b2 0x1d0439a84591bca 0x144439e85150e8a) (w 0x2d4e09080ea9053 0x27b415d830305e5 0x3f42bb80e7199a 0xe4467b884f183e)) (q (w 0x19e436d83b708d2 0x3440a380cf0c7a 0x27d422e8d9081cf 0x3f63a58a151bca) (w 0x20a439d8b5301ce 0x14443a2873d028e 0x39e3a087350a2a 0xbce2fe848713a9))) (q (q (w 0x1d0439a80a90e79 0x1d1422c8de50e96 0x228409b81fe8153 0xa64155825b04be) (w 0x354c6cd80eb023a 0x1b3411a80a9098e 0x1741c8806700c6 0x11646f2874b01ce)) (q (w 0x1d14075811d01da 0x118455185c48153 0x1b3411b8b99079a 0x3b408e80670152) (w 0x37943a580e701d6 0x51c69e40a988b2 0x1d143a087350e7a 0x46415d8a2283ff))))) (q (q (q (q (w 0x7b404085cd0482 0x379c14c89c304b6 0x9040a186629053 0x96c12f81ed0c7a) (w 0x20a414c89c30cf2 0x47c66541439bce 0xafc0a186cd1053 0xe440ff84c71aa6)) (q (w 0x1d2c07387410e6a 0x34b406684591bca 0x2a406880cf092e 0x20a468040a98e8a) (w 0x356c2ad8cff08f6 0x34b4054859f046e 0x2a6073849708b2 0x39e05481210e75))) (q (q (w 0x3c42548c4d11ed 0x1cec07e846901ce 0x1cd438d87410152 0x96a054c11106ce) (w 0x177c13a40e78482 0xc442b682b90a16 0x102420686990fae 0x15b44ad84068223)) (q (w 0xbca0a1c62b0fae 0x48439141ff88b2 0xd9e16689b885e7 0x1d822adc8bb1b95) (w 0x4417c4761827e 0xc341848829801e 0x14540bc88c09177 0xcec1818d6e92b7)))) (q (q (q (w 0x3945d049d5867a 0xe2454b4a23974e 0x2a5e20686991222 0x1a4c1fd83b31559) (w 0x102448883d707b2 0x2a8e31e8a849223 0xce2556c0c10151 0x3446e64ba786b6)) (q (w 0x2c560688b149a03 0x376c69ecd310e45 0x34c442787229aa7 0x48469e4d539aa6) (w 0xf846864d3d9aa6 0xc041e183c907f6 0xe9c08f864f0d96 0x4ac04384bb01de))) (q (q (w 0x354e035845908c2 0x2444043c12b010d 0x1ca422c83911aa6 0x244637f872d0e3a) (w 0x24443918ddb0a6d 0x2a405b80bf1a7a 0x2446556872d0e36 0x14540b2895b0e45)) (q (w 0x7e43eb416587fe 0x21c54b86990812 0x1c7405b80bf1aa6 0x13bc0b286ff0b3e) (w 0x3441d48a98810f 0x31342548a13119a 0x1c7439480bf0242 0x1c8c6ed81650dfe)))))) (q (q (q (q (q (w 0x2ab438d8911010e 0x48446640878152 0xaac57689ba8153 0x48442841658566) (w 0x2ab40438de88d33 0x343424a8ce89223 0x1ccc488845508ba 0x3432043caad010e)) (q (w 0x252488c45508ba 0x10224adc02f0052 0x15243af4a9787b2 0x33541d985af0b5a) (w 0x284c54745498d26 0x241a3afcc4d0952 0x152216ac70105aa 0x14f43b04549886a))) (q (q (w 0x2a3e5a086170f0e 0x1d3c54cc0b713c5 0x19b45534cd58266 0x18042ae8d48954f) (w 0x2d8269ec61b0c3e 0xc3c5ff4d498aaa 0x356e1b38a2c9aa7 0x1bdc4a24d6f8fda)) (q (w 0x371408688309b23 0x366e166880d14ce 0x1fa429e85611bd5 0x366c6e4871308ba) (w 0x372606082550e8a 0x18d2378c7ed0de1 0x375c24687f71032 0xb345d78b071a2e)))) (q (q (q (w 0x25d422a8a569033 0x373658385fd0fee 0x2d1a41ac2cd1069 0x3044754dcf859a) (w 0x30626f0c1211bb7 0x101a60cc5550a1a 0x224c4184de98b9e 0xafc06081210e96)) (q (w 0xb926f5c2b31386 0x37be11b8deb142a 0x37ee06080d11b49 0x1b8a6fec0c101d6) (w 0x30434f8a151586 0x4fc5298d029bff 0x202c6e684550a7a 0x2ebc58388350fee))) (q (q (w 0x33fa6e6c819059a 0x20d43fb810708aa 0xb345d78b070bfa 0x4846fe41079b9a) (w 0x1ef414c89c303da 0x2a6439b4e018ee2 0xf5c2e784249533 0x71c2468810884b)) (q (w 0xac415982ab1a1a 0x1b02701c2cd175e 0x4400582b51336 0x1fdc22a800f1a1a) (w 0x2c1c3788baf1c06 0x26e457c42b5859a 0x1cb43fe845508ba 0x9924cdc2cd056a))))) (q (q (q (q (w 0x2c342754b07829a 0xafc2ed8b06961b 0xac411b838f1b56 0x24846dc81609c07) (w 0x381603386de9243 0x91c55989e91241 0x24861588e031522 0xfea703c3bd0dad)) (q (w 0x3c17e8e098196 0x158445d80110016 0xb7408688029c17 0x308a706c2cd13ea) (w 0xfd2707c5fd05b6 0x59c4d74e119632 0x378a70ac2751c27 0x378e6f087010182))) (q (q (w 0x2d046a185ff1175 0x27be4f786189a87 0xfbc13385db1b55 0x17ac15689f715da) (w 0x27ba156cb630562 0xfbc133826d0bb6 0x17ac15889f708ba 0x1e1c653878893df)) (q (w 0x3692653c7230e12 0x2a3a6d5c0c10f76 0x1cda547ccd50bb2 0x14f41fd87378602) (w 0x186c30f8e178bb2 0x4cc05b8a8f0532 0x320e641812e951f 0x17642e884db0c2d)))) (q (q (q (w 0x4fc22c8cd51092 0x25ac70b861a9c33 0x4cc05b8e190532 0x7b46d54e1788b2) (w 0x1e6414c89c31b57 0x30407847558eaa 0x223c4424e19823a 0x14943938897184e)) (q (w 0x241a292c7250dfe 0x37f20b2c1650256 0x1d4415f82eb023a 0xa6439187090f16) (w 0x7b41558aed0566 0xb1439d488f9386 0x223e4478db905ca 0x23761fd80b711b9))) (q (q (w 0xfea70dc3a10b85 0x357265bc4eb196e 0x357615589c315da 0x1e2270ec4791739) (w 0x170c28683a716f6 0x5640e3858d0b7e 0x117462d806b161a 0x204c2eb85db0bfe)) (q (w 0xac44ba8db91596 0x278c0804e1f8aaa 0x40640485d90562 0x2eba4f1c9c31889) (w 0x117462d4baf859a 0x38866a18c4588aa 0x2fce11b8bf31385 0x320a711c2cb1745)))))))))) (q (q (q (q (q (q (w 0x320e12f8145028e 0x354e22c8b8b1aa5 0x1fa43fe853d194d 0x1cea712c7951bca) (w 0x1e546f28e251b36 0x11842b685129c4b 0x1e2439d8a67128e 0x389e3ca8c451bca)) (q (w 0x389a714c56d1759 0x389e3ca8d971372 0x334a37bc6f71235 0x30412f8d1b027e) (w 0x1fdc14c86210c12 0x18843048c8708b2 0x1e72643c4590ffa 0xb52715c7130ec2))) (q (q (w 0x346c0608d2d0f76 0x33a453384590c12 0x300470584790c42 0x4ca16ac4590ffa) (w 0x38b63ce8d1b8182 0xa644e18dab0e59 0x11642ff861b1012 0x38be3d887650e26)) (q (w 0xac42eb85d9196d 0x15844b586170566 0x11647178af91176 0x270c6d587329c5f) (w 0x116430d88090532 0x388a6d5c7710f7a 0x1fdc4e18e238b2a 0x2c407a4e3188b2)))) (q (q (q (w 0x22c058c119022e 0x270c0958485057e 0x22e1a782b30556 0x3b408e80cd1119) (w 0x158c6c9488d81e2 0x3b2045c08b12d6 0x1ccc0f680c11bf6 0x1ef414c82b11386)) (q (w 0x3044464d938ee2 0x176c399874b1a42 0x1ac6c9896b0ac6 0x223638c84591b56) (w 0x364e613856d1189 0x320a6d5cd310e89 0x334c5938c270a5e 0x7b4698873f0182))) (q (q (w 0x14f43108de51386 0x11643fb82991802 0x11643fe8d310e36 0x334e2b6891a964f) (w 0x18d412d856d15e9 0x37943ea80c10e7e 0x1ff43b7862119d2 0x2c9c705847914ce)) (q (w 0x30043fb87fd0532 0x34c43a54af588b2 0x5542ed82649803 0x32a674c2b11012) (w 0x37740784dfb8156 0x17646a94e338182 0x13742ec8bfe9aa7 0x137622c896b0c36))))) (q (q (q (q (w 0x22ec7058be717fd 0x13744844be788b2 0x30ec52c44dd884e 0x21bc4248a530606) (w 0x2f72484c4c3027e 0x20d454a4a598782 0x8944e14bdd846e 0x1bc63788dcc9c6b)) (q (w 0x1f340fb8a7d16a1 0x7c31f8c27135e 0x97c2e980a30482 0x14f440582991092) (w 0x4fc34d886f09aa 0x2d463108ba90986 0x1bc62cf86f11335 0x24224cdc0870f11))) (q (q (w 0x309c2e983d90af2 0xec433a4dcd8f9a 0xf642bc8659183e 0x1f6c3e68c270342) (w 0x1c3c38c88f3062e 0x38de26183ff0e06 0x37326ffce011bfd 0x167c3048dff08d2)) (q (w 0x1c325d4ce371752 0x9546f08e37810e 0x33744844ba99752 0xd8c182846d0686) (w 0x329c437869b1b9a 0x1e54043837f0f12 0x1e2c3848a8f188a 0x167c3048ba90ea2)))) (q (q (q (w 0x1f5a437c2550de2 0x1f340b380cd134a 0x242623489450fb6 0x21c3cb49458e7a) (w 0x1e1c3d18945134b 0x21be12a86f110de 0x251639989210e95 0x3ba547cbcf12f5)) (q (w 0xb241754ba98242 0x2f3e04387268593 0x187c2ec80c91c21 0x40615888090202) (w 0x149459a823b0d95 0x4744bd4525810e 0x2a3c0804ca7894a 0x17941ff85250852))) (q (q (w 0x1bc4437894508d2 0x2dc08e88ea8203 0x1cec697898f0a4b 0x182408087090e46) (w 0x112c255410190de 0x31fa4a2c3b10de3 0x1c2c3048cd70a4a 0x167c43781010e4a)) (q (w 0x149640c87188203 0x1e2240ccb9d020d 0xc5c5e5486f96a2 0x1c3418088bb1aba) (w 0xacc1588c19196e 0x204c2eb85d90bfe 0x22fa547c5551682 0x11a45478c7f8882)))))) (q (q (q (q (w 0x41a292c1010a4a 0x37fc2aa880b1832 0x2a3c15a8732951f 0x2ac40ac81c6951f) (w 0x1d2c5658db91522 0x2a3e5478b6d0562 0xe54254811d0161 0x22ec6ae83a70732)) (q (w 0x18042ec855511ba 0x18a415c88130bfe 0x2a3c2348b410be2 0x170c44b8bca8163) (w 0x306465b8aed0602 0x204c2aa82b10566 0x2d0430085d90bae 0x17c4312856d0162))) (q (q (w 0x2c654784691682 0x237608e89871385 0x18942b68db90b85 0x155446e89750be2) (w 0x79401148dd88d2 0xe9c46e49878132 0x2c422084a50942 0x4042928a8f08d2)) (q (w 0x40470f888e8163 0x1c32058c0b10e12 0x1c643ea8de51b26 0x2312080c1e70e16) (w 0xedc2d445258faa 0x1e8c292856d111f 0x14f414c8e2b0ec2 0x251c38d452583ce)))) (q (q (w 0x6342d548dd8e66 0x379439388dd0ada 0x149439687250e66 0x2c22080c53d0202) (w 0x48c364852593f2 0x237608e82ab1386 0x270c09185250d95 0x49c04c45258556)) (q (w 0x38aa547c9f90102 0x2c262348299109e 0xaac4e18a8f0d95 0x14f4584872d1112) (w 0x79c2b3837b06da 0x80c10108d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3173137230899041058820),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,657604719426961424),(17,62871669684270893737582734),(31,1026920227353051177),(34,2292174759331785761493245459988488),(47,508960088904769543),(67,139103724535895),(69,139103590686927),(70,113260906021007),(71,1751951388109856789),(73,594278926303732231058777817224),(82,8523702366),(84,6509895702),(88,9335137991963806998615),(115,32989308690452),(126,139103724552318),(128,344405636971358915722375999618375628808224),(131,1148557009375510581),(136,69822218338743175975985174),(137,8191336241416805433486),(151,2150098844208105591415719610859524),(152,70126220951341721758015625),(153,9335043348743948935188),(154,100617462030469),(161,69823804758733514997424190),(163,55528894136325),(164,10773348923201055662084),(165,10773348927599370608644),(178,139104395993308),(182,1324083581899038726),(183,1324114368627269638),(189,8560329705974398263431),(198,4058770141607484596265),(208,10847149439983603220503),(214,563012082607030308),(219,8781695141208258961583),(220,1806001728584532012),(223,13221224527),(225,123709958054071),(226,68727060832288),(227,12483674284),(231,490917101146767368),(232,88255274419400942389723140),(239,8707894651363545030829),(254,105015844151468),(255,140204712976609),(269,311992929939435873002104389698),(281,9335137996364538290321),(290,1819486138784964626),(299,172882219891462709547683604692234089562132),(313,100617059352726),(321,10133774368),(322,56631627014151),(327,8560068465856640852101),(329,124258908332187),(330,563017031214342189),(331,563000534983155748),(342,1139547611097112744),(346,140204713058356),(347,8389533793),(350,2292162378722577750530310229311524),(351,1564844),(356,11812593824),(360,9408924972107942928520),(361,1148539962314195094),(362,631425893043256774429959258199),(366,140204712583328),(375,80273342496835),(376,123314603001751481291939888),(377,123157382332449),(380,108311694327940),(381,109411205955716),(382,116008275722372),(383,124804368744580),(387,1459221259950268420),(391,125358017388676),(400,12027736550504854511622),(404,117661570228358),(405,126457663250566),(406,126458200121478),(417,15053020595190753755202),(419,112709740839044),(421,91816603738182),(422,113809252466820),(424,12281241623),(425,120406322233476),(426,71335183677961894102401192),(427,262474119626695511910847709250),(430,51132458647620),(435,17114833103),(440,139101979844796),(453,38387453479846891496267846),(455,132503903371433),(456,69826572378191),(465,131957436235919),(479,2271892347914856037619194541916176),(487,1080987069898653895),(489,131956429430928),(490,125358822563987),(494,1751949738842415122),(499,999917878961954963),(500,283753167957860360),(522,14966907031),(530,990873288660639780),(535,53332421533776),(536,62127776063527),(538,572007736318550042),(542,139105066508434),(559,76170591758970140002713796),(570,311992929939422362203222278210),(589,1148550411634589886),(595,1004356049392238624),(603,1013430876867526816),(607,8892344074404938490016),(610,213861857525859),(612,15436906723),(614,4501496501875354673202),(621,130298906689572),(622,1139547610292166844),(634,100616656707691),(649,60480052510807),(651,16711999657),(658,5131964669908601860763689257697313),(661,68726725271643),(665,7181320242),(666,563017031214809165),(667,7584096350),(668,1010196855158174857030877593632),(669,8892402629996791070865),(676,539028372989374367974938920555675998560282),(679,13429734148748914294828),(680,13429788193594314162220),(681,307042076661112988414421516332),(685,626468995062080380995743678632),(687,72846562326915467196104877),(691,1080994217999302828),(692,1135039063399170220),(693,76171219038349435975893196),(702,13503521126143398363182),(703,13503584177088541343790),(704,311994441502579288907440308268),(715,1144046262788341966),(716,1080995317645164718),(717,1144046262788145326),(718,1144045712428351662),(728,9408979020804653916343),(730,140203907686577),(731,76775645023141754001875113),(734,1062975421308764293),(750,124809335308436),(758,136904567357609),(764,123315119627687931564097602),(771,1017933926738911410),(796,1751936540138848260),(797,103366375375008),(798,1769950938648330244),(799,1787965337157812228),(800,12617900199),(801,1751958533056086060),(802,1823994134176776196),(803,1842008532686258180),(804,99516138307731),(806,3252503),(807,5369266217),(808,120960709066900),(811,17114300592),(813,3252519),(814,3285287),(816,3350823),(817,1769972931565568044),(818,1787960941393371154),(819,1783483730447679532),(820,14352044320389790793794),(821,1819512527466643500),(822,1842030525603495980),(825,572024229395554336),(826,14499618272979467206722),(827,14794766178158820032578),(831,3350847),(832,17114710241),(834,3252549),(835,3318085),(837,3187015),(839,14942340130748496445506),(840,1787978535861379090),(841,14610298737421724516418),(842,1040435979809554582),(843,7181475876),(844,69826572460119),(845,463926292795170823),(846,3318111),(847,53329065574417),(848,2535563670948496279326199803920428),(850,80273342496875),(851,756685010740740136),(852,1026900988382969956),(853,1134987379439861884),(855,1143994578694602878),(858,1080944183911415920),(861,963850593599782998),(864,100065357119620),(865,1035908187637710950),(866,1008886589873487968),(867,995365344221339735),(871,56631425687559),(872,139104395944152),(877,1842020080779714564),(882,1139534412930949280),(883,508963389251969065),(884,140203907260576),(885,8389484636),(886,810728206269186100),(887,9335097462319832539309),(888,53331683287072),(889,12752224305),(890,59928753053766),(891,77076031227103613777657878),(892,16712081577),(893,2150158270771006118244577354039340),(894,572025879535558743),(898,54429382639636),(904,68726724976693),(911,486444288650321940),(917,67627347927078),(923,887268506998317097),(929,572019281996005414),(935,454900949786730537),(937,1819479540909793286),(938,76472970657158217849020457),(939,2150098844208105591415721020260358),(941,1117012568181407864),(942,563017030409003053),(943,119688342092277903646015520),(944,486444289120182313),(945,9408843893572164288564),(947,9408852910117267865652),(949,1116972980930379896),(951,140204712886445),(953,9335178533160573698252),(958,43985163067409),(966,56631426015279),(973,508950742452011053),(979,62129789599789),(985,62128917299292),(987,16912310364),(989,47831507435527),(991,62128782958640),(998,56631157776466),(999,104465887043734),(1000,69827377741886),(1001,1148550411634589868),(1002,17114325164),(1003,69825297276990),(1004,9408812373322977894598),(1005,56631157776406),(1006,1071984270166614182),(1007,572024230469492798),(1008,140203706269907),(1009,563009333827764284),(1010,2147663889),(1011,51682885394454),(1012,140204713017564),(1013,4026966066),(1014,140204712976573),(1015,8707854093673433104436),(1016,76471790025011701868167220),(1017,138549270642784),(1018,60480052568134),(1019,140204712886460),(1020,136350247354464),(1021,12950091770787864870978),(1022,140204712886453),(1023,140202833838296),(1024,17114808542),(1025,140200014823574),(1026,140200014921878),(1027,140202833797270),(1028,139104999932085),(1029,140204713017532),(1030,139100503220384),(1031,12483698857),(1032,140203907596463),(1033,1139543212245614780),(1034,139104060145843),(1035,262470492037476332793191841836),(1036,9408979025752724586549),(1037,968374537145360519),(1038,12617949331),(1039,109413554888838),(1040,120960776331412),(1041,12282306695),(1042,140202833264782),(1043,104465886789779),(1044,981897982156251268),(1045,1139531664621707438),(1046,549711271242537766875483488391),(1047,572010484829126688),(1048,855784546259771542),(1049,140200551833772),(1050,140204713058493),(1051,69825498669118),(1052,9335065933273479381197),(1053,572019281996005438),(1054,1144045712428294318),(1055,68727664812085),(1056,563012082607030332),(1057,122060287959190),(1058,69827377725500),(1059,1342316552),(1060,454896551270432809),(1061,68725651243059),(1062,572010484829143110),(1063,62128917299232),(1064,572019281593294880),(1065,2271904730338006202848682145497134),(1066,140204713033950),(1067,1013430876934627488),(1068,2150190453584585897409895756611588),(1069,76171182117838041390874820),(1070,139100905971886),(1071,454892702644117542),(1072,115461875015701),(1073,68725986951200),(1074,121503618965536),(1075,563012082606768164),(1076,563003286044237904),(1077,12282380454),(1078,8560081976655388745861),(1079,5172640916112553584628192220979241),(1080,100617461874836),(1081,1126024165750956215),(1082,4686022496006487916625),(1083,9408965508355497320620),(1084,104465417109565),(1085,62128917282848),(1086,1085498367650955437),(1087,140204578291884),(1088,62128917102600),(1089,62128917102633),(1090,5369282601),(1091,10133700616),(1093,136904701436071),(1094,628950012964685999586510094423),(1095,62129789829217),(1096,4698177577),(1097,10133700628),(1098,563017029805252677),(1099,1035926876180766772),(1100,103366375415972),(1101,810727104274112564),(1102,69823804956922690162450582),(1103,139103322169540),(1104,1040433780048076967),(1105,1044961022798503973),(1106,1148542163887808659),(1107,7584096323),(1108,53331616120840),(1109,10804690952),(1110,12685058222),(1111,9194176532),(1112,8560320698774472466596),(1113,103366375415941),(1114,99517749108884),(1115,62127776047141),(1116,11275468809),(1117,125908712800453),(1118,69825297104947),(1119,6510329948),(1120,70126220757660545743331415),(1121,104466222547089),(1122,140204713033918),(1123,508963389318750249),(1124,2147647493),(1125,1044961022799282309),(1126,2751725590),(1127,15101255830),(1128,1148555359906676919),(1129,454892702174330888),(1130,69827377766453),(1131,8117535747723531919430),(1132,563000534983155732),(1133,98410317651988),(1134,626460530994648321387974164513),(1135,8389042226),(1136,572019281593335895),(1137,121502545084448),(1138,6509994006),(1139,572010485164728352),(1140,53332622442513),(1141,2751725588),(1142,999903581619470359),(1143,8117513256110117003314),(1144,55528894308390),(1145,9371909852130196578344),(1146,137454121574547),(1147,2576128492272010149857897312960521),(1148,140203706269883),(1149,508929300431511560),(1150,999887088206897294),(1151,563017031214735452),(1152,131399223705680),(1153,69827377856609),(1154,15101255863),(1155,139102986404000),(1156,824228557710172247),(1157,3221561382),(1158,68010194893611054185111712),(1159,118761685811348),(1160,1139532215585505332),(1161,8855473082259450224692),(1162,1085498367650930864),(1163,2040033),(1164,7674638247921580048417),(1165,495452589698629654),(1166,104465752653969),(1167,140200350318737),(1168,139104395649205),(1169,62127104729096),(1170,572024230469492830),(1171,1044962122512515238),(1172,77077544414117043620905126),(1173,8302007728900404797638),(1174,123709488136340),(1175,8486358058452854882472),(1176,118761685827734),(1177,9150553435095270719608),(1178,103915996954748),(1179,140204511600823),(1180,139103322169477),(1181,60480052568102),(1182,1026924081684324520),(1183,6678387956154769383516),(1184,1144046262788087982),(1185,314470321470415540720478142508),(1186,6510190624),(1187,140204713033911),(1188,572019281996062758),(1189,76775681939149551442460846),(1190,139103322169492),(1191,1139534415280079008),(1192,69827377872990),(1193,16174776480),(1194,1013428677844271264),(1195,8892344072205848141984),(1196,563017031214735420),(1197,7674732831760427630725),(1198,7583858705),(1199,100617260753056),(1200,1482897),(1201,1540241),(1202,139104395649184),(1203,1040435979809603759),(1204,103366375243921),(1205,139104060448956),(1206,140200014921894),(1207,123709958054038),(1208,8486358058453056209064),(1209,105014636109975),(1210,1139548160853319868),(1211,1080981565830127687),(1212,1044962122310688903),(1213,1139536062198382752),(1214,572025879736934494),(1215,9408911461310067622054),(1216,124807187701924),(1217,13221101576),(1218,124806717800596),(1219,62871669742819887916654734),(1220,69827377856604),(1221,1085494519158849702),(1222,43985028849681),(1223,132503433552032),(1224,1040432131183132807),(1225,132503299268768),(1226,9372026932528314458153),(1227,60480052453414),(1228,1031423832416747653),(1229,9335061406576456499287),(1230,100617462079638),(1231,9335183005420965167254),(1232,572019281995628561),(1233,9408852906269715611798),(1234,9335079420974966014039),(1235,6752183940748373975134),(1236,572019282331623472),(1237,62129655119889),(1238,56631627399206),(1239,56631627538470),(1240,138554573168781),(1241,1139531664621674661),(1242,140200014946454),(1243,1148557005885464757),(1244,140204712779966),(1245,15100936364),(1246,855784546460950663),(1247,1139534415280095380),(1248,1148555909729329329),(1249,16980091054),(1250,138551150149807),(1251,99517749076101),(1252,140203706007731),(1253,1071984270167023814),(1254,12282282134),(1255,69827377872958),(1256,140203907596460),(1257,1130533264211607716),(1258,17614319690375608294463698737041571844),(1259,12819284140),(1260,8892344075504718643407),(1261,140202632265888),(1262,62125158727697),(1263,1040457421158686884),(1264,139103321907345),(1265,139104395952302),(1266,4612194980714644938793),(1267,131400163344446),(1268,103366241173637),(1269,563009333827960868),(1270,62128917086216),(1271,9335174029560946008232),(1272,1080994217999442085),(1273,2040023),(1274,140204712902846),(1275,9335079442970970595496),(1276,12483698833),(1277,2150158270771006118243477641109550),(1278,123314603042287727034376258),(1279,1139540462862303411),(1280,508967237811044429),(1281,2147549189),(1282,7584178224),(1283,136904097587350),(1284,968371786755506323),(1285,125355130912784),(1286,12282380438),(1287,14429905074),(1288,14429905077),(1289,69825498669088),(1290,1564798),(1291,1080994217999442092),(1292,76473413554705857147830417),(1293,1139531664151920812),(1294,7674777876553801015436),(1295,17114833111),(1296,138553766846531),(1297,5839020053),(1298,17114710238),(1299,3221561380),(1300,508967235126427693),(1301,140204712763580),(1302,9408979024650863870072),(1303,222655533981702),(1304,572019281996062790),(1305,1117010915222388856),(1306,1144034165945630846),(1307,130299712094288),(1308,140200350449824),(1309,55528558764037),(1310,108312969494662),(1311,140200014946439),(1312,69827176046639),(1313,16912310332),(1314,572025879736918076),(1315,76774722469722402436710526),(1316,120960776290325),(1317,6510116881),(1318,68725651243067),(1319,8389361723),(1320,69825296998447),(1321,59380540940324),(1322,68726255132717),(1323,1026940575633997924),(1324,1085491219751624864),(1325,9297974246605583335548),(1326,140204712927415),(1327,91812442480648),(1328,33853833920188962826453008),(1329,486444287844851717),(1330,103366375415956),(1331,140204712902839),(1332,90712930852872),(1333,548905),(1334,91816603738213),(1335,11252991316006586122306),(1336,1148550411030290613),(1337,9298127387684947132540),(1338,140203907317905),(1339,68726255394893),(1340,123616465476733269268643844),(1341,972895727079120967),(1342,56631426277455),(1343,139100503318676),(1344,9335079425378449006760),(1345,1135029716073300092),(1346,14462706743492684611590),(1347,9408924972660920287408),(1348,59380540940356),(1349,2751774756),(1350,1135044559480275068),(1352,139100503318692),(1353,100067437314064),(1354,140200350507184),(1355,51683154124822),(1356,66498668197759851270840341),(1357,1144011620587798544),(1358,69826370846779),(1359,9298167939327409668244),(1360,1148557009375166637),(1361,252559716803036370987714134020),(1362,2271899778577775274351287710793772),(1363,277332120402588641210264829996),(1364,68725651497020),(1365,8892375605650314944687),(1366,1139537711398051893),(1367,981902380337037398),(1368,103366375375023),(1369,12617965744),(1370,122060220711062),(1371,122060220317767),(1372,91811972677640),(1373,138003475005636),(1374,55530034888709),(1375,56631627382820),(1376,563017029805285453),(1377,132503903371409),(1378,1026939476390346884),(1379,1139511323186798761),(1380,138553499295951),(1381,1139543212245352635),(1382,8412562074958963245224),(1383,1139548160852983981),(1384,9335178533707510620334),(1385,13221019656),(1386,981897982156251301),(1387,68725987065888),(1388,8412697201091672653972),(1389,9408911461862038290630),(1390,122408425186410819356295234),(1391,119688342092277903713206338),(1392,53332622827552),(1393,136903963369620),(1394,140202162446514),(1395,122602056712224),(1396,122603130593312),(1397,9408965499558397796542),(1398,16174760113),(1399,138000857333908),(1400,999917328870326343),(1401,999917328869679127),(1402,77078356066357084118843479),(1403,9372026922630764019744),(1404,1080983771162443888),(1405,972895731106570438),(1406,9408965509455546138830),(1407,9408979020254428250318),(1408,4685981960860659916841),(1409,8523395679932774531204),(1410,9371914346387263750270),(1411,846776247694762153),(1412,39881464730929223188227866933045141536),(1413,127005875388591),(1414,584376917884796147473245946020),(1415,8389402641),(1416,1148557008368713906),(1417,8855400979033330728992),(1418,5838733319),(1419,68726255534157),(1420,130307430326404),(1421,655427),(1422,572025878461669447),(1423,56630218186820),(1424,463924644199129120),(1425,2990405),(1426,56631426162767),(1427,77078356079878328361418839),(1428,14462814868921438027822),(1429,100617260753065),(1430,68725651431484),(1431,1148550411231920273),(1432,131407076188294),(1433,8389402718),(1434,6510329873),(1435,9335083946570597965972),(1436,100616454529047),(1437,104465885880343),(1438,66800826099900788803485832),(1439,563012083211083824),(1440,1139548160853319900),(1441,563012082606833724),(1442,140203907670193),(1443,140204713058494),(1444,508966138030718993),(1445,122602056810576),(1446,62128917282833),(1447,8486475169637499846790),(1448,77078355516860199715905577),(1449,6509740052),(1450,8412530547011919970436),(1451,9335178527112722612397),(1452,172882219891445379294602827415091591757868),(1453,8892375604550803300525),(1454,572025879736918108),(1455,16712081639),(1456,1085497268072390820),(1457,16712081637),(1458,824251100920053800),(1459,815243901531111464),(1460,104465887043719),(1461,56627600588807),(1463,118210252169382),(1464,7010586989207562256392),(1465,97314363261036),(1466,57430728741758966143418408),(1467,16711999717),(1468,262471701406067351385574752260),(1469,56630687957000),(1470,104466222629009),(1471,76773541869103828330864680),(1472,7583875089),(1473,972895730301067399),(1474,454892702778335252),(1475,563003285842878496),(1476,14026326024),(1477,120960776290437),(1478,6510313552),(1479,887312492832915590),(1480,8117513251720191443078),(1481,1148550411030347951),(1482,1040457421158785193),(1483,140203706269879),(1484,8892344075504718184593),(1485,69827377520690),(1486,1148555360108077278),(1487,69825498636355),(1488,5839020054),(1489,1148548761964372158),(1490,1148550411231813822),(1491,44535388880904),(1492,6509740040),(1493,140203706294462),(1494,140203706147006),(1495,17114734799),(1496,140204712960173),(1497,8302034751047723122833),(1498,118761350340756),(1499,131398552535110),(1500,122060287959238),(1501,999917878962176135),(1502,8191327264457945694343),(1503,136904097587335),(1504,1040453574143393927),(1505,9335137996365948010660),(1506,972895731106242695),(1507,119859250946183),(1508,6308945987),(1510,8191322758109539254407),(1511,1139509668617052212),(1512,7969939303528494416004),(1513,2150170654704944627616123445100548),(1514,1130525566757953671),(1515,1148541614803255456),(1516,1085497268139327657),(1517,91818885718148),(1518,1148557009375125673),(1519,6912925715),(1520,140200014921751),(1521,140201759989950),(1522,67103352950441143683924100),(1523,76473007712840831697797300),(1524,139102718140621),(1525,7382818883),(1526,1135039063399170237),(1527,69826572509251),(1528,8892393620597439586480),(1529,76473450484245892605386921),(1530,69521425955105635693084806),(1531,824256599484973119),(1532,999919528296767638),(1533,8523427186985137373320),(1534,13503584177088541343783),(1535,1139534415280095428),(1536,1144053408673898622),(1537,1040432131183288470),(1538,1148555359906701527),(1539,32040297616812779986280454),(1540,10847144905045612494854),(1541,12282282007),(1542,936845489248239752),(1543,1144046262788145329),(1544,128106796458149),(1545,60480052543575),(1546,9408924972660920205478),(1547,1139536064815734952),(1549,10847149439983603220486),(1550,1040457421293019305),(1551,436900846270726167),(1552,1148557009173799084),(1553,1139548159443722414),(1554,8449626711987856973988),(1555,60480052568151),(1556,121504558719036),(1557,1324083581899038729),(1558,51682885648403),(1559,311992929976338370547801489474),(1560,56630687973398),(1561,13503584176538181550119),(1562,88255274414892394825711620),(1563,563012082741321764),(1564,68726724984891),(1565,55531914371117),(1566,17114808545),(1567,1148544910854865065),(1568,999917878961578119),(1569,1040455223477985427),(1570,1139533865859792992),(1571,69826371084375),(1572,2576128491667288936085707345477676),(1573,1013429776952729733),(1574,53332622811168),(1575,56631425810439),(1576,1071983720276615337),(1577,1319590975911280644),(1578,2028404386586195586886435954900998),(1579,32038674249289998237229062),(1580,62129789739056),(1581,1008926177124515936),(1582,262470492037476332790507159556),(1583,10884056434532395089986),(1584,139104060407987),(1585,67103352950438941372235908),(1586,130304879992992),(1587,8707908163811694452869),(1588,572024230469533775),(1589,119687567288493311217205314),(1590,855784546058444950),(1591,990907379897245829),(1592,572025879736934462),(1593,138549606400124),(1594,1080924390957080656),(1595,55528894365737),(1596,2150190453584401461496005454520324),(1597,68723436593188),(1598,104466222415921),(1599,14831853662),(1600,17614319710183555543598510614759227398),(1601,262473816915476627055050080276),(1602,1148550411634647206),(1603,9408979013657022496864),(1604,19949416080169151068422148),(1605,1044962114592628775),(1606,1121522765952377038),(1607,309519165997544756919495245870),(1608,8560329705973257527431),(1609,572024229798355023),(1610,279807395833728110513388732462),(1611,1013430876934635665),(1612,100617260728470),(1613,30225949706249592599789572),(1614,238718270792957957),(1615,10804707336),(1616,180241),(1617,126457663250599),(1618,279808000370424893023302664236),(1619,76472970621166804896825436),(1620,69827377856572),(1621,62129655373895),(1622,255045269358210324930184134660),(1623,4026966052),(1624,6509723656),(1625,572019281996062807),(1626,563012082606710825),(1627,4787215711312213245700121644335272),(1628,7584096348),(1629,126457663250575),(1630,69825095983174),(1631,8389402704),(1632,69825901322327),(1633,12282364064),(1634,25994340330651076257693700),(1635,53331481591816),(1636,4612235519711112831009),(1637,2147647505),(1638,69825297096763),(1639,477416199010238508),(1640,1148550411634647238),(1641,1076416941629423638),(1642,76472675603829178614849577),(1644,307042076661112988413951754284),(1645,29140078370836),(1647,140204511576247),(1648,47833319546887),(1649,1139533862033686580),(1650,1008896484806754356),(1651,490918750682685448),(1652,1139536614571548841),(1653,9335183037310225391812),(1654,1130507972356915350),(1655,1085497268072390852),(1656,54407786769205916978675764),(1657,626467786025566774630070681732),(1658,9408875406123628560544),(1659,8275537589216073184806884866637890),(1660,104465886920839),(1661,69827377356839),(1662,999898081779482676),(1663,119860593524918),(1664,47831507533831),(1665,1035947774888738918),(1666,1148544910854889641),(1667,132503433453728),(1668,140200551882933),(1669,140199880630432),(1670,981897982156111924),(1671,140204712468640),(1672,8892375604550803234985),(1673,1085493419445690537),(1674,140202632208534),(1675,981897982156013608),(1676,1148557008301260840),(1677,1139531658782220329),(1678,1148539962045464616),(1679,1031427681043259561),(1680,12819292332),(1681,14462711280079942778886),(1682,1117016417612955768),(1683,508963388110798895),(1684,1040435979809603753),(1685,6641507992001781465140),(1686,12215132256),(1687,1008905832266432608),(1688,139103321907369),(1689,16980385961),(1690,1819512527668027438),(1691,1842045369547112454),(1692,1008906931979452512),(1693,572024230469156911),(1694,1139543211641372832),(1695,8892344075504718569632),(1696,572024230469533743),(1697,9335137994716076425385),(1698,9298172423682428731504),(1699,103364830945329),(1700,1139543212379906212),(1701,1116993323036344440),(1702,76775645027646455489609894),(1703,8486312982319238668340),(1704,103916131229865),(1705,9335183030162929942732),(1706,8892375605650314879142),(1707,9150598490336890331256),(1708,140204511453359),(1709,1148557009844928632),(1711,122602459422802),(1712,1044962122310926447),(1713,846776247426293908),(1714,15100936357),(1715,9371770231199187894398),(1716,5369282577),(1717,262470492369526738817313333252),(1718,631424986754742959875395158166),(1719,1148557009845280888),(1720,100616858050710),(1721,1135007721545826428),(1722,572019281995948054),(1723,572013784035156050),(1724,1148554259522584696),(1725,16711983273),(1726,12616982561),(1727,74962256302726459201757351),(1728,9150661540731674001528),(1729,9408884439711296618665),(1730,72846340961463739788607638),(1731,76473708499910564254572631),(1732,103366375375020),(1733,9335137999111975264425),(1734,53331011706888),(1735,60480052453383),(1736,9408695222550879985702),(1738,55313042229327396019560530),(1739,140204712960191),(1740,1148557009979482334),(1741,9408979020254427930793),(1742,2292174759330531198236552450867206),(1743,16980041873),(1744,8486358061201969529000),(1745,1076464776828543126),(1746,262463237818372264576912883718),(1747,1080995317645164711),(1748,1044937379474096264),(1749,1139542662220947568),(1750,1139515721367593129),(1751,77077581330138582339649705),(1752,100617260728486),(1753,1139537711600148649),(1754,9335079422628729749600),(1755,626454785534386220669102882822),(1756,1139543212245352625),(1757,8892407130847169839230),(1758,810740295393345556),(1759,1044962122512277637),(1760,596758434119231254397359390888),(1761,76473819441645366543835308),(1762,9408979020254427988142),(1763,140204712583263),(1764,9408979020254427349045),(1765,626468995062080377694524375208),(1767,17114833137),(1768,47830903455763),(1769,21103725760611526509206193100902744108),(1770,6752319061932744146996),(1771,1139532215585407016),(1772,140204712779959),(1773,3557105696),(1774,1139533863308754977),(1775,136901278040116),(1776,6509994025),(1777,139099495997493),(1778,140204712976604),(1779,9335043397681277042833),(1780,54432134520902),(1781,76776124449303496389042229),(1782,8855193813450605527072),(1783,76776124683490677012308021),(1784,2751643668),(1785,1040433780786299047),(1786,88859811116179601865359365),(1787,8301967182756507205777),(1788,1139536614974398628),(1789,98966181159044),(1790,262469584900317699310612717600),(1792,628950011488500571691467317289),(1793,139104395632809),(1794,136349106503689),(1795,8412363878087015538769),(1796,8117513256118170828932),(1797,76473302878761509205950644),(1798,140204712583334),(1799,140204712886463),(1801,91816133959767),(1802,7010587004604886327383),(1803,1139534407561289769),(1804,10804961288),(1805,8892393615649570152624),(1806,9408965510005369086171),(1808,76473450452716297100009568),(1809,140202833731759),(1810,76473413554724550992707680),(1811,9335083948765459775575),(1812,140201625632879),(1814,76473413554722344721096745),(1815,626470203877201505785545097303),(1816,140204712927439),(1817,9335061408225320935432),(1818,139104395698353),(1819,9334863241595782357032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743026,get4 s2743026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149414c87610ea9 0xdec080811d11ba 0x14f40f3856706da 0x1c6466a87328203) (w 0x60419445258f46 0x60629485050a06 0x1c4c49289c30e1a 0x16843ce475587fe)) (q (w 0x12a414c8b0919aa 0x213c396488988d2 0x15b43aa888911bb 0xa6429284690c4a) (w 0x185c2eb85d90be2 0x2a3e2f281010fd2 0x1cf44afc95f1385 0x270a584c29919aa))) (q (q (w 0x47458489130302 0x18942b68755151e 0x17642f8852508d2 0x1fa430b8c610bae) (w 0xa642f283ff0202 0x140a080c0b10562 0x21401183930a52 0x249471b418193f2)) (q (w 0x244a3aac4690e26 0x1d544448a8f810e 0x176429284690c4a 0x1dcc2f885fd0532) (w 0x6043654889868a 0x244c15989c30246 0x1d54444811d1612 0x149423486250ada)))) (q (q (q (w 0x17642eb82990bca 0x17f430085f10bb6 0x40415883450ee6 0x16545d641018162) (w 0x21401141818596 0xe9c364802393f2 0x1294250811d0246 0xacc4e1818111e6)) (q (w 0x11041ff8dd70556 0x1fb4681408588ba 0x295c6868a3516a2 0x1f542ca86348303) (w 0xaf2292c2b31386 0x270c2e8824103da 0x1ccc3e2813f1092 0x60429287a30ee2))) (q (q (w 0x11a423384630532 0x1254292475588c2 0x2c2670087329113 0x21d20c0c1811112) (w 0x343442487610b9a 0x1f9a43aca5715f2 0x4fc424825f01c6 0xaac01189c28fcf)) (q (w 0xef436580238566 0x381a444c3a70e5a 0x22243f3879d0046 0x4741d3818110ea) (w 0xa643aa84a50942 0x115422e80850562 0x8e05881010882 0x2872042c11d1471))))) (q (q (q (q (w 0xe9c1de86c9024e 0x7740f480850956 0xddc2208dd70ace 0x406389880b0fee) (w 0x249438689f7010d 0x1c64389861b0be2 0x1b1c1ff810111e6 0x40638981010e32)) (q (w 0x1cca099ca990265 0x14f42ec813313ee 0x1fdc30f861b0f46 0x159c1668c648303) (w 0x195a0f4c11d1016 0x1b1e405856703ba 0xef43aac9630dc5 0x2862363c6c70f8a))) (q (q (w 0x7a409186e3142a 0x110436384ab023a 0x606080818108ba 0x11a43ce89251349) (w 0x2a3a0f4c61b0be2 0x187c29e81e90266 0x17c423486250bb2 0x60408089f70c36)) (q (w 0x1cb20f4c0b10046 0x134c09f835b16b2 0x2d62363c7d709aa 0x724363879d076a) (w 0x172430c853d0ace 0x18a441b87d70be2 0x35f423480a5173e 0x329c23484a50942)))) (q (q (q (w 0x4040f4844108ba 0x2c4011818108d2 0x213c2308d1c8047 0x40630487130e32) (w 0xac43f68dc90e59 0x261a0c0c0b10f8a 0x15b451241e9824e 0x27e40f446c78b52)) (q (w 0xaac31a83a303d3 0xef450a80fd0d9a 0x17f466f86c7074e 0x1fa429e856108c2) (w 0x1b1c1588b088d8f 0x8c0808181109e 0x149467f41018162 0x1496252846114ce))) (q (q (w 0x1b8c155808303d1 0xe9c1de8525146a 0x110422a845d0956 0x1eca080c1810202) (w 0x484080418188c2 0x15b45b982e88203 0x11843648635024e 0x7a625584a5077a)) (q (w 0x2141068e290b55 0x14f42208dd703d2 0x1c646cb880b0fee 0x1bcc2d540858e26) (w 0x7a616686350ada 0x2be4292cd971371 0x7a422081808d8f 0x17f430d880b0a7a)))))) (q (q (q (q (q (w 0x202c2b080b10d8e 0x17f430d84550046 0x2d2437141818202 0x379a0f4c7c5132a) (w 0x158c15f81e9024e 0x1f14432861f0a7a 0x48c3aa4085810a 0x2c40808181010a)) (q (w 0x88c16440238046 0x214408e81230d92 0x37f2042c7131386 0xa6405289c303da) (w 0xaea080c469173e 0x60641d89250512 0x214234810111b9 0x2c401181210562))) (q (q (w 0x24942e58d94810b 0x24942e587cc8203 0xa262348dec83d3 0x23aa164c3b90db9) (w 0x17642f284291492 0xffc25284410c36 0x8c042828908d2 0x14f427240238162)) (q (w 0xa260c18274810b 0x8a363cabb0c35 0x28dc3f440238242 0x1fb443787228eab) (w 0x8c3c387090562 0x1ece01187951c4e 0x348449289670f11 0x9042a1873b1892)))) (q (q (q (w 0x1d841b1823f0b9a 0x1e2c3a8874f1092 0x149c6e547d783da 0x179427789a90a7a) (w 0x1fb609382ea8fcf 0x83410b86d5057e 0x21c3c487e710cb 0xac439187d70f0e)) (q (w 0xa643d982b31386 0x8c38480b10f1e 0x3140b5864690df 0x4e466d8193017a) (w 0x16b41af83430aa6 0x2f62b789a9188e 0xdfc043878910ca 0x1c8c3eb886f188a))) (q (q (w 0x182415982b11386 0x1e3c384878b0ea2 0x1ecc14c80b10046 0x1e1c060871e8f67) (w 0x202c3848e270a7a 0x1f5e01187b30f2a 0x2c42b381e319c5 0x17f430d880b06ee)) (q (w 0x1f5c71380230f66 0x1c8a3ebc0230f2a 0x14f42ec813313ee 0x1ecc384861f0c36) (w 0x266a099c0230f0e 0x904121801f10b2 0x21243a7825f0a86 0x9543c587510ec2))))) (q (q (q (q (w 0xaf22a1c13f10be 0x15bc2618169188e 0x217c2a1829b1336 0x4fc12a837f0ea2) (w 0x168c1208dd2857b 0x83c3b088490a82 0xaec12b4541842a 0xa6c33186790182)) (q (w 0xaf410782150a82 0xdfc3c58751027e 0x1c8c540873a84af 0x1e1c0998c4504ae) (w 0x1ecc058878f0e12 0x1b52099c0230fae 0x83410b82b91186 0x1e242b787e70c4e))) (q (q (w 0x186c2b185f1010e 0x8c3c787090c3e 0x95e3eb87b30162 0x1cec15ec2c51185) (w 0x2f410682170daa 0x31141bf80870f12 0x1d44304825504ae 0x8c3c787090f16)) (q (w 0x132c3eb87b30162 0x348459d80ea817b 0x56405b8ddd0326 0x1cec6728d2f026e) (w 0x36220c9c7230c12 0x83439d8ce502b2 0x4cc05e87230326 0x8c3d987090c12)))) (q (q (q (w 0x8fc06682768047 0x4ce1da86f0817b 0x280a0c9c56d184d 0x16c323406180c2) (w 0x1b6c07580ef0172 0x1ef212bc34300c2 0x2dc38f4541814a 0x20ec0fa81808a87)) (q (w 0x7e42be41818e86 0x125c011457d8c4a 0x13b426385268b47 0xc0429e813709d6) (w 0x1a44c685af0332 0x6842064069842e 0x198e3e683170b9e 0x2c42378c4450949))) (q (q (w 0x26f44cf474f848e 0x161c4f14761848e 0x12941d384410b8a 0x47417545878952) (w 0x129422289fc8b8b 0x3140a344458952 0x196c6498692818b 0x1f3433185cb07b2)) (q (w 0x309c3d247b3814a 0x14bc63a47d78a5e 0x7dc59447e78a5a 0x1f5c61389af0cea) (w 0xcdc00d83068faf 0x118440c48658676 0x1a1463548198bfa 0x373c6e4486f90ca))))))) (q (q (q (q (q (q (w 0x37bc2d14875810e 0x41e0838d9a9113 0x23762e7840109e5 0x366a43ac84f10e9) (w 0x168c43a871b17ba 0x1ecc6f74875810e 0x31345e485a30316 0x1ecc3e2496790ea)) (q (w 0x31342d1818b12ce 0x19d24b3cbc910ea 0x6042b78679188e 0x49c6f582e28303) (w 0x60450a86e3046a 0x31344b383af077a 0x168c5e485410952 0x31343d9418190ea))) (q (q (w 0x1ccc38e85a30316 0x168a0c0c8750302 0x221a083c73f020e 0x278c161883111ee) (w 0x1cfc2d187590f4a 0x129422084a9189a 0x21c39381070f5e 0x213c3d443af8302)) (q (w 0x21c0c083af0cf3 0xebe2b68c128303 0x1d123d9c16d1275 0x1c140d048759b8e) (w 0x3c420286db0032 0xd0c32d80c101d6 0x4cc231846718d6 0x1c1653387408033)))) (q (q (q (w 0x15b43828beb0031 0x62c40c8875144a 0x1f1240cc4610b46 0x1ef400c48759112) (w 0x206443a84690ee2 0x168c0c5860919fa 0x660c0846908c2 0x206646e8bfd09ed)) (q (w 0x6439381070f5d 0x66043818108d2 0x1d12083c31109f1 0x60600c85a31c06) (w 0x21d61588dad071d 0x1872443c5a30032 0x1ad4261876109b6 0x347c06381370f3a))) (q (q (w 0x29fc5638dad1522 0x129422088870562 0x640c085a3026a 0x28544fa4181909e) (w 0x208c06386ae89b7 0x136c3a5813514fe 0x3546b344db88c2 0x60423484da8ec3)) (q (w 0x161a0c0c0190b46 0x1d1226dc2370a2a 0x168c25484db076e 0x1cfa26dc1810e7e) (w 0x136c234818101fa 0x31c41186c281fb 0x640c0813514fe 0x642d18db30b46))))) (q (q (q (q (w 0x139200cc12101fa 0x22ec005800f05fe 0x1b445f483970022 0x155411b8bd90b7e) (w 0x2c422c816481fb 0x59618b88908163 0x13e20c0c1df196d 0x77e162891b1676)) (q (w 0x1c2c6438cb30e31 0x7a21cbc7130032 0x28dc2ad44db88c2 0x4ac25d84c1074e) (w 0x7a42b784611826 0x1c4c1cb8d190e32 0x179405885270e1a 0x1cb21cbc02308b2))) (q (q (w 0x385c3d1455b9c5a 0x282c25d45878e66 0x161c0f48cb308c2 0x22141d3855b0776) (w 0x116400c8317190e 0x1c9c68d87968ab7 0x8c22c80b10ab6 0x38c416a455b872e)) (q (w 0x22c71742d58032 0xd0c69b8cf28117 0x13e429884c102d6 0xc041ad83911826) (w 0xc5c0b28bdf110a 0x22c2b78c4714d6 0x372a0b5c2d5111a 0x15841be896b03ca)))) (q (q (q (w 0x2f9c45d8d03095e 0xb5622c848508f6 0x270c0f680c11b49 0xc6436c8de70532) (w 0x12ec1d3888500d2 0x4ac3d487a50eb2 0x1c9c22c82c505aa 0x149c2ad816b0e7e)) (q (w 0xe5c01185e50162 0xb5622c8c1682d7 0xae408b43978046 0x22431384610256) (w 0x2d9c50d856f03d2 0x22622c87191a2e 0xac4475811d120d 0x3d404480b70ab7))) (q (q (w 0x15842b1808b018e 0x17c43fe8397166e 0xac44b585ff0c02 0x8c0b584591012) (w 0x34843e740898162 0x2dc076873f019a 0x1ac1cb8b370ac6 0xac44b580890e1a)) (q (w 0x2260b5802308b2 0x38ca045c1290975 0xa8462b873b00ba 0x62c0608c830536) (w 0x26bc0fb878b0ea2 0x380c39184c31826 0x2c600c80890f0e 0x2c60588d330111)))))) (q (q (q (q (q (w 0x38946228dd90e75 0x1e3c18b8a310f2a 0x1d120b5c0190f0e 0x2c9c6008d311966) (w 0x1cf20b5c01902d6 0x22400c816b1b6a 0x18c55e40b18162 0x34418f840c82d7)) (q (w 0xe5e1ed8c2c863f 0x161e18b8bdf1959 0x350a2d1cbef0ec9 0x146c22c881317e6) (w 0x38c457a48878aaa 0xd461a884f89113 0x8dc5ec8bf11c41 0x389a446c51b0aaa))) (q (q (w 0xd4461848f78032 0x15bc08088dd062e 0x22343c7873b11ee 0x6444441018032) (w 0xcea1a8c1011802 0x19d431e83b300c6 0x189c0fa816d0cb2 0x304c27c85c90a62)) (q (w 0x15bc1c88d8f188e 0x2f7c1a885a31b56 0x404443818b062e 0x30aa058c0890162) (w 0xecc351833b0cba 0xf6427b8c2f08e6 0xc5c3ed8c310b9e 0xbd429785730ae2)))) (q (q (q (w 0x40618b8c311236 0x197c31e8a2f1191 0x34c439f42f58cb2 0x2c400c87890112) (w 0x2c611a88c28113 0x8c0438db30e75 0x222011c0190112 0x26cc50d4351810e)) (q (w 0x8c16a835088e7 0x11ce42e84728ae7 0x646d98d2d0dc9 0x15cc1a880230112) (w 0x11641588b368033 0x22600c802306a2 0x2a445ba82c308e5 0x2dc2ad8701048e))) (q (q (w 0xd4422c80890192 0x5742de40898046 0x224674835088e7 0x6600c802308b2) (w 0x7a2011cde30e11 0x1ac719408988d2 0x8e0118de30e76 0x48439983b9105d)) (q (w 0x367c2918b470d96 0x1c8c38d85e9058a 0x8e00c80230e5e 0xd0a1a8c3b10675) (w 0x3c405f86db0de2 0x6448b87148ab7 0x6470b879e8ae7 0x15ce0118573122e))))) (q (q (q (q (w 0x15cc2dec9170e5d 0x3ba011c0190046 0x12a41d483b10ab6 0x1ac09087471b0e) (w 0x1e443b487b50e2a 0x156e01182ad0032 0x4842548d870e8d 0x643c887c1076e)) (q (w 0xb542ad85230bd2 0x156e04380238046 0x156c00c89210e8d 0x197609084a88ae7) (w 0x11a400c85370f81 0x1a8c6b787c88d47 0x643c880230ae6 0xab615680868ae7))) (q (q (w 0x15cc15689ef010d 0x15ce48b82ad8046 0x11640118c17010d 0xe742cc4023855a) (w 0x140c2af81c6855b 0x175c30186051556 0xb1c2c18b450c62 0x1e6409f86968d47)) (q (w 0x1ec41db87e68dcb 0x1f9e06489988de3 0x13ca443c0df1345 0x159a444c5310a5e) (w 0x28ac26f81e30b62 0x17a44db88991016 0x1ee422687b689bf 0x159c24987048acf)))) (q (q (q (w 0x105a2b3c77b0f7a 0x201c3c545b18842 0x104420988868e0b 0x16c61ef85b08827) (w 0x1c143a0847f0826 0x1ef43bd85670f16 0x159e2c289ca8827 0x70e3a081c30ef5)) (q (w 0xb92382c2b90f9d 0x12040e1419b8336 0x38435241c38ef6 0x370c2f1488781b2) (w 0x1e94263850d0dde 0x14c429784f30de2 0x11842a04531848e 0xf7c2988311083e))) (q (q (w 0x14c606f878b0c42 0x1bbe12389c7110d 0x300c13c8a6d0f49 0x1e6401f870f0dde) (w 0x1e2c123852f0a62 0x1c144e745318ef6 0x14bc29887b901be 0x13d44e645318ef6)) (q (w 0x12746ed44f581be 0x2adc3108541110a 0x118406f84f50e1e 0x1ca43c586210a82) (w 0x104c3bd81c30a62 0xd8c2a744138e82 0x2c941c18de889eb 0x150622688408a63)))))))) (q (q (q (q (q (q (q (w 0x254c4dd82a915d9 0x1b441e842a99326 0x4a425a8349069e 0xcea1e8c4530972) (w 0x3312377c0ef15e6 0x3c412d803900c6 0x15c13e470581d6 0x1574159861e8f33)) (q (w 0x11dc21083d09083 0x223623c8cde910f 0x3c402d8db70c35 0x202439080c10e9a) (w 0x17fc2298707023e 0x2784369880d0386 0x268202dc12b110e 0x1b7c3e081c3841a))) (q (q (w 0x34844f0896505d6 0x221e48b87ab0f92 0x221a461c8ed1ae9 0x186c159812b111a) (w 0x17fc2298809010e 0x16e02d801900b6 0x156e2ad880d12f5 0x348417345ff901a)) (q (w 0x221e54882b102b2 0x118425d83991185 0x1eac3e087c903d2 0x34846ec8857084e) (w 0x186c30b82b31c16 0x21c00c84591682 0x17fe02d85ff110e 0x1b7a461c5db12bd)))) (q (q (q (w 0x34846f382e90386 0x158c3d587c90f82 0x230c30f84dd1026 0x21c2fe801908b2) (w 0x20342ad85ff110e 0x6448b87f88387 0x9d20e1c1c3092e 0xb946dc823d0c82)) (q (w 0x91c15881591a42 0x8f616a89e11522 0xacc44f8b1912d5 0x93c00480d91932) (w 0x1c1c70b877685ab 0x8f40e182d50e42 0x24e406589be85ab 0x1dda26ec3df0842))) (q (q (w 0x137439087071a36 0x8f40e182d508b2 0x234c0f7819885ab 0x2f922adc13f00d6) (w 0x2f9c23e85b107ce 0xf9e1ef84211272 0xe9c1e180690da5 0x47469f84bb0efe)) (q (w 0x1c1c22c806b01e2 0x245c39080c1090a 0x6022ffc05b07ce 0x185c4b585d70bb2) (w 0x17fc45d8aaf0ac2 0x8f416a845907ce 0x16e69881c300b6 0x33b20c0c39d0b85))))) (q (q (q (q (w 0x37cc285408d811a 0xbe444f41c3898e 0xf24625800f0022 0xb5623e8bb2847b) (w 0x18aa1e8c47707a1 0xcb21f3c46b0aea 0xc8c281432d8822 0x14fc62a44118b1e)) (q (w 0x5c07545ff8a8e 0xacc15f401781de 0x8ec17589630c83 0x334402b8c84901b) (w 0x221e22b83f480af 0x261446548c39176 0x110c1a148c982ba 0xec01e84f691db))) (q (q (w 0x105a142c28501de 0x253a47bc2fb05fa 0x1a211ec2d5047a 0xed450040698776) (w 0x9bc27e863085ab 0x934576426f8bb6 0x33405b8870876b 0x341a483c0ef01e2)) (q (w 0x22b46b149218256 0x123c2448d0c929f 0x259e00c872092bf 0x25ae18b8d9109f1) (w 0x25ee1ec842d080d 0x11c21aec36106b9 0x110430a47fb8ff6 0x263618084d107fa)))) (q (q (q (w 0x25d24c9cb25163d 0xe1c40b49958bfa 0x1624195841e9337 0x267e31986350bb2) (w 0x15bc6388b391235 0x269611d82ea9343 0x19424d9c9010a15 0x260e05b80e91306)) (q (w 0x12e24dbc12b12a9 0x114425c49bd86d6 0x271e0958bd6937f 0x272e06f82c504f9) (w 0xbec20f80df0d81 0x2ba420f49e185fa 0x18324f7c2fd05f6 0x108462d4a018a8a))) (q (q (w 0x32ac34583209407 0x13ac183853d0d06 0xd846ce81370042 0x1bb44f784a101c6) (w 0x10c20f87cf08c2 0xbe435282ff019a 0x132c1ff82fd05f6 0x286636083b700d6)) (q (w 0x37c2208b4b083d 0x286407680ef1306 0xedc44189ed0d82 0x1ac15c82fd05f6) (w 0x2dc21083f89433 0x334240841e9437 0x286462d8a1b01da 0xbe428886a700d6)))))) (q (q (q (q (q (w 0xd4c1a682fd05f6 0x166a50cc4ef068e 0x286e2838503040a 0xfe250ec17f0d81) (w 0x22b41334a258846 0x75c1724a31848e 0x91c4568acd04ca 0x28dc46986ec946f)) (q (w 0x1b040bc86a700d6 0x1aa415c8167143a 0xd343108a1b1432 0x234e2cf82ff05f6) (w 0x1b0446982b916dd 0x9d40cd889891a7 0x27320cdc2471aa2 0x59c3608a1981be))) (q (q (w 0x1b0c4f084610e86 0x10841fa48d391a6 0x37c09089ee943b 0x227c62d89ef8d82) (w 0xbe423087d10d56 0x234c1a38353069a 0x124c35748d393c2 0x27bc50148d391a6)) (q (w 0xd4c1a68347082e 0x234e17e82fb11a6 0xef61de82170b5d 0x35aa4f0c53f0e3d) (w 0x147442d49ef88c6 0x28de15b86aa9407 0xbfc04486af1622 0x2abc17e85170d86)))) (q (q (q (w 0xd4c1a3834d11a6 0x316a51cc6c1048e 0xd1c1a68a39122e 0x143c50d4a3986a6) (w 0x1b0451b80230e9e 0x28e417d82ff0b3e 0x316c4698aaf05fa 0xd4c1a3834d122e)) (q (w 0x1d3c5bd86c28e9f 0x1ac48b8c5b076e 0xd1c1a688d3155e 0x1d3e51c86a706a6) (w 0x1b0c3608e131005 0x145c3618c31019a 0xd4c1a688d3155e 0xd1c3048a030d52))) (q (q (w 0x28de2cf82ff05f2 0x32cc51cc5170d85 0x280c3548a370d5e 0xbe417f859f0c12) (w 0xd1c1a688d3155e 0x357c57e4a3786a6 0x316c6bb86af0bfa 0x21c361859f122e)) (q (w 0xd344698aaf0e9e 0x28dc3558353068e 0x316c2138bfe946f 0x234c6598aae9493) (w 0x29b61a98347069a 0x2752540c42717a1 0x119c635863f00ba 0xc1418183d907b6))))) (q (q (q (q (w 0xbaa547c5cf09a6 0x4940098235059a 0x2a3c3ed4a99823a 0x12a2547c3b70a7e) (w 0x2a6454784038806 0x234c55782ef0d4a 0x1abc5408c5b076e 0xbfc50186a914da)) (q (w 0x1d3c51b86ab0b3e 0xd1c1a682f905fa 0x1f6a501ca3906a6 0x2bf42308a990806) (w 0xedc04486af0bfa 0x21c3618a370b3e 0x234c557874f1406 0x29241a98347069a))) (q (q (w 0xd3417c83531406 0x1bb2201c2fd068e 0x100c353874f0a86 0xfec22089ea8a87) (w 0x4fc17e82f90a86 0x100c353874f0dda 0x1b9c36145438a7e 0x295c42d850f8a1e)) (q (w 0xbfc2cf86090a86 0x2abc48b8c5b05f2 0xd1c20186a711a6 0x33ca2a1c353069a) (w 0x150c35580230a1e 0x100c353891718b6 0x2abc17c82ff0e9e 0xd4c1a3834d11a6)))) (q (q (q (w 0xbe4214845e8807 0x234c557801905fa 0x1dac1a98347069a 0x30446c445f8806) (w 0x150e220850f854a 0x38223a7c56f1825 0xbe412a8a038a86 0x2abc00c86ab05fa)) (q (w 0xd4c1a3834d11a6 0x1b0251bc4030ed6 0x3340b382b904f6 0x237461884f918e2) (w 0x17cc18b856f124a 0x100c3b580190d56 0xd1c1a688d3155e 0x350440b48dd86a6))) (q (q (w 0x113c223829f054e 0x23fc29f8a3992b2 0x23743618b950d52 0xbbc35285f30722) (w 0x2abc00c86ab05f2 0xd4c1a3834d11a6 0x1b0246ec4030ed6 0x1b0c46e86af1a0a)) (q (w 0x2f840804a498d4e 0xd1c1a688d3155e 0x91c36086af06a6 0x1bb446e8a490d82) (w 0x117c24b86a7146e 0x258465080128203 0x1bb222fc9b5019a 0xbe4360845f1406))))))) (q (q (q (q (q (q (w 0x2abc00c86ab05fa 0xd4c1a3834d11a6 0x1f3a22fc4030ed6 0x2dc06580ed019a) (w 0x406080806b058a 0x2114376829914c9 0x4041fd84410a86 0x117c35782fd05f2)) (q (w 0x100c3b580190d56 0xd1c1a688d3155e 0x14a2080c6c106a6 0x100e285850302f2) (w 0x117e1ec852b080d 0x102a2a1c4771775 0x91c4cc476b8b96 0x19241f1829291a7))) (q (q (w 0x323c153860e8c93 0xf3464b48dd8cda 0x84c673860e9407 0x31a451c4213854e) (w 0x28de29f85f31312 0xa1451cc0bb0c79 0x30441fc4a498986 0x2e46e84a57976a)) (q (w 0x18c02e858694db 0x1d2c3b08d708b0f 0x2a063998153029a 0x2a3e3e581c50f89) (w 0x21c406688cd0e31 0x1e5254cc74b04c6 0x1f2454c8121122e 0x1abc1628b689533)))) (q (q (q (w 0x2ade3a588b3103a 0x2aee13382470e95 0xec455ec4490955 0x159e1918566958f) (w 0x252a55fcabf0f5d 0x252e0dd81d703c6 0x1ccc5408a99156d 0x2a6661b87ca9503)) (q (w 0x30455bc2a504bd 0x1c62579c137159b 0x1f2448b87951bc2 0x252c6dd85be95eb) (w 0x13924a5c1e303ae 0xc5c4404af98aae 0xedc2c38b7a9103 0x1f143ca87850986))) (q (q (w 0x245c4f987af0f46 0x1dc428b8d7b0df2 0x2bd63e48af50316 0x2c12512c3df1449) (w 0x2bd45404b0581ae 0x326412681c69503 0x252c0cf827895eb 0x186422e84550bb6)) (q (w 0x34841618d8b13c6 0xa6415282e50f96 0x221c51a419f846e 0xf7c23e84771176) (w 0x66415f8c7c910f 0x1ac09b88eb023a 0x5540ac82630e32 0xa943994263816e))))) (q (q (q (q (w 0x2c2601880ca9297 0x23ac38c81511931 0x2ac02d87950242 0x8fc4a587cb1612) (w 0x1ccc3a5825d04be 0x98e05b813704c6 0x106c21b839b1175 0x2c124a5c3df1606)) (q (w 0x98c1ef83f9006a 0x167c54d85c09613 0xe741d0841c9537 0x1b8c1e28a9a9623) (w 0xcdc53d84a0963f 0x1f4620809694f7 0x6ec113820918c6 0x2c4456a859d086e))) (q (q (w 0xe9c1db87c51536 0x2ed452586e314f6 0x295c22084e30602 0xfdc01a8b091296) (w 0x82613183df07f2 0x8243ca888712dd 0x27c62e42099612 0x18c1d483b10856)) (q (w 0xcdc56a86af00ba 0xc4419183270672 0xc043b887bd083e 0x2bc419c4227806a) (w 0x317a2cec3df0602 0x2b540f6816d0856 0x15b41ce883d09f2 0xec43e282390b82)))) (q (q (q (w 0xcdc1d383a9076e 0x1dc43de841f0622 0x17438c87af0602 0x1b8c271859d00d6) (w 0xc2411383011496 0xf7c10484210f2a 0x8e4513871882db 0xe8458f4227841a)) (q (w 0x16742458ad48b3b 0x16740908af68b3b 0x11841808a4b09c6 0xc24210816d0f2a) (w 0x176c05a416d8412 0xa9455d8732816b 0x15543e586150532 0x98c32884410a7a))) (q (q (w 0x10407744e382da 0x198460d859d80ba 0x13cc0fb857f0d7e 0x29f420f831109ee) (w 0x62c09084a508c2 0x20f62cf844107be 0x6540b382790e95 0x1ebc41e871900d6)) (q (w 0x139467785df0982 0x98c328813709c6 0x824210879502da 0x138c65c87c489c7) (w 0x98c0b686510882 0x5b610484210f2a 0x82421081210f29 0x7c0508c9a89c7)))))) (q (q (q (q (q (w 0x23ac5b5833901de 0x107c38c831100d6 0xec43e284610a36 0x1dc4255887b094a) (w 0x1e5426583df026e 0x194422082090842 0x138c131816d09c2 0x138603586ee84c7)) (q (w 0x2bdc38c83b708c2 0x20f628685110f8a 0x138c41e82630f5d 0x10843ca83df02da) (w 0x37c3a5416d8412 0x98e06c8a468413 0xfe20b6c20902d9 0x138e01a82098062))) (q (q (w 0x2c1241ec3231255 0x138e1ef842109c6 0x1e5406688e50e65 0xffc01f488789c6) (w 0x1e5438c88871257 0x378439944e389c6 0x221e0b687191256 0x82621083df0411)) (q (w 0x28d4357847d1779 0xfe422b8451018e 0xf7c104816307ea 0x2c0c55f41638842) (w 0x10843d181370902 0x1e540b180350602 0x58e0b684e3110e 0x82601a83df1589)))) (q (q (q (w 0xedc3e282271819 0xc4419c833700b2 0x272113ca4b0dc6 0x286a04bc097021e) (w 0x141a271c1a30472 0x138c04b81a5033a 0x1b8c3d78227083e 0x135c52584c10986)) (q (w 0x1e5418083df026e 0xd141ba8369160a 0x1e8c1048421061e 0x2afc3d1419d806a) (w 0x2bdc28a8bd8834b 0x11843ca83690242 0x6945818c43061e 0x2c6419386af0602))) (q (q (w 0xf7c09b81a50836 0x6741f880350602 0xd4582816d02c6 0x6760d687ca806b) (w 0x1e520d6ca990f89 0x11043e2889f1972 0xfd422087c5033a 0x2ada0cec3df026e)) (q (w 0x206c3a54209816e 0x1ccc06382610d5e 0x58c09b80310412 0x82601a83df07f2) (w 0x1cca113c457097d 0x98c0cf42619c06 0x4dc130825f0e96 0xfe40b18031016e))))) (q (q (q (q (w 0x6741ef82090f96 0x6760b687a3006a 0x12aa0cfc1791431 0x19642208c1b065e) (w 0x97405b8a490ca2 0x1dc411f82470e66 0x8262618285060a 0x128c42784430aa1)) (q (w 0x107c34986b108c2 0xcbc18a86450c7e 0x72427b809f0622 0x206c64c81670d5e) (w 0x1ef4142820904f2 0x130c0c583df0ee2 0x484182830314a6 0x35c20e4c7a3026e))) (q (q (w 0x69406f81c9029e 0x1e5409b819f0f5e 0x2b9c377419f8842 0x6720d2c331065e) (w 0x5b40b18035033e 0x5dc35740358e96 0x54c3b04163903a 0x233408e898e82db)) (q (w 0x33409b87af035a 0x1e1400c816d0e32 0x5b63d18a81006a 0x2c2c3b088ad13d1) (w 0x1d820b6c16d048e 0x34a20b6c16d02ba 0x6760bc8da9049a 0x1e1400c8af30f95)))) (q (q (q (w 0x2a040b6819f8e66 0x59c545416d806a 0x4dc50a827b035b 0x22b40b141c98e32) (w 0x54c690883104f6 0x5b40cf81c9029a 0xd63a580351502 0x58e15385470c29)) (q (w 0x17ba0b6c35b060d 0x11dc5fc419f8a32 0x7340e5825e8393 0x8262408c628397) (w 0xfdc5c58dfb0391 0x9861f284510842 0x3432131c29914e9 0xcc621b839506d6))) (q (q (w 0xf961e483c31a19 0x11f4251c4571a19 0x334636871a897f 0x15cc0438897081a) (w 0x26e423089110ede 0x27cc390873113ea 0x12540c9885489c7 0x21c3938e0f1222)) (q (w 0x1c9439889f30e42 0x3764488419389c6 0x27d44dc876289c7 0x1fbc3b785611066) (w 0x18840c9871b09c6 0x2245e741938e62 0x64c3998b630e5a 0x1be439644e38e62))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc04387270112 0x8a0c9c7310326 0x64e398819309c6 0x64e0c989f30e41) (w 0x23da271c32315f5 0x15ce58180dd01ae 0x1c6a2f7c0070195 0xf1c686476381be)) (q (w 0x64c6ef476f8782 0x1fbe1e689b68327 0x2c023bec77d0d95 0x225c3be481b8a7e) (w 0x12ea3bec3a7079a 0x8d443648319852 0xb1c11d87ec90db 0x176c2538632910f))) (q (q (w 0xb944e2844d125e 0x1b2c09282c716be 0x1c8c0c98609110e 0xed61da82e4894f) (w 0x64a47bc5f516f1 0x109c3918121038a 0x221c44d492b8e5e 0x1be42da871b094e)) (q (w 0x1c8c495872d0bd2 0x1cbc2f5872f084e 0x221e10a85ae894f 0x239a44dc5eb0e5d) (w 0x64c495c44d0242 0x108c39084a70e66 0x2542253c72f1136 0x16f4391489b8ada)))) (q (q (q (w 0x270c6dc44a7894e 0x230c68645bd844a 0x106421d85e29187 0x178a057c0ab015e) (w 0xfe421c894b0166 0x131c1ef80af07ee 0x22ec2ab8cee815f 0x3cc05a843e8873)) (q (w 0xfc41f688bb0916 0x14f448140b587be 0xfc63f884e50e62 0x34aa21fc8a51b5d) (w 0x7242a183f71716 0xf7c41e88c308a2 0x229600480ae8a87 0x178c2cd81c104a5))) (q (q (w 0x10ec4af850b1706 0xf7c5e28bbb064e 0x4846de41c18692 0x2dc01889df0877) (w 0x704376830d07f2 0x1c8c26383df114a 0x144421d41c18a86 0xfd405b837709ca)) (q (w 0x70468688bb176a 0x150c39184c707be 0x6920e0c3df09c6 0x1ac44189ed0242) (w 0x108439183df0dfe 0x166a0d2c72d0382 0x140c0ba83a10926 0x1444263840f0a0e))))) (q (q (q (q (w 0xd643038d0c8743 0x1a0c450886504a2 0x1742b686390a0a 0x1c7419d85a900c6) (w 0x27c39683b70996 0x14f44ef81510622 0x107c19180b509ca 0x1c8c1d080d707be)) (q (w 0x5ec6df86ed0842 0x69428884c70382 0x2d606b80b4834b 0x132c210872307e2) (w 0x1ccc2b3859f09de 0x36fc37683df087e 0x6942868d1102f6 0x22ec1f841c1898e))) (q (q (w 0x7042a180af0e46 0x159c2cf84ef0996 0x1bb41ef843f0e66 0x1434688817b1b7e) (w 0x2292057c4c7034a 0x13a468680b5816a 0x131c1aa815f0aae 0x2bc0d2850d0ace)) (q (w 0x2d445d40098012 0x131c004855909ca 0x260d2850d0ace 0x1ac0ca88a30671) (w 0x33c466881670622 0x131c27784cb0e66 0xfea05ac50d0b3e 0x26240af84410062)))) (q (q (q (w 0x13a4398853d0ab2 0x13bc26587f119de 0x5ee286859f098e 0xc9c4c581830e35) (w 0xf7c0bd830d0dda 0x2bc37f80b50012 0x35c3764009834a 0x2d60668ba8815f)) (q (w 0xc0419c8311083a 0x37c20f41a580d6 0x94602e863e8383 0xe86377835580c6) (w 0xfc666880570651 0x33408c82c50e35 0xf941cc86cb1942 0xcc425984511a1a))) (q (q (w 0xe9c5c6433186d6 0xcc619887230882 0x2ee21ccc7e10fb1 0x1a14432440f8846) (w 0x122c2488d0c8877 0x49c0408986887f 0x9c420f44b38446 0x15dc33542718bc2)) (q (w 0x150e247885489c7 0x18a22acc50d0acd 0xe2419b45678afa 0xe2623583a90c4a) (w 0xcdc19e803d0641 0x11ac1d484a08643 0x166e0f2807c8afb 0x12e625e83310971)))))) (q (q (q (q (q (w 0x2a823f0c1270135 0x3f23f8c9d1106a 0x1c6a07ec72d0a36 0x8ec3f048239046) (w 0xe9c1dc872d0d96 0x1bfc035833b1106 0x12c02883111046 0x93c06c827880a3)) (q (w 0x14ee11d853a8fc3 0x12e2411cae70831 0x8ec04e48a188fe 0x281c05582fa9147) (w 0x129a207c40f177e 0x118463f48a58bca 0x240c25f87229207 0x37405744bf886e))) (q (q (w 0x12fe25f8820815f 0x1cc45c683b701f9 0x14419540fd8882 0x17040578b11083a) (w 0x14639182390a36 0x151423281f10df5 0x244c4be8c5918e2 0x14f40ea80510e5a)) (q (w 0x1b2c07e88451312 0x694525857d0dfe 0x1c74004830d0e4e 0xcc422083010e52) (w 0x49c45140518e46 0xc3c3658029005e 0x23fc39683011496 0x256a017c7250be6)))) (q (q (q (w 0x1cc44888083024e 0x292c18786cb005e 0x1c8c220833100a2 0xf7c1fb8301097e) (w 0x26da017c3df07f2 0xf7c1fb802f0662 0x1062017c3df176a 0x48425284610ec6)) (q (w 0xf7c22084570e46 0x7e466682ba80a3 0x19f42f9862912a2 0x22bc04b40fd8d1e) (w 0x1184427872d0472 0x344758c630dfe 0x292c36580cb0242 0x2e2c180836906ea))) (q (q (w 0x2dc1ef872307ea 0x25e0288345005e 0xcc065800d0411 0x14401783f5068a) (w 0x12da019c3df012e 0x1c7451b872d078e 0x1cc439280510e52 0xf7c1a288c309ba)) (q (w 0xbc01980ab0692 0x14408e80ea80a3 0xbc01980cd016e 0x1445a9872280a3) (w 0xbc05b8033019a 0x14600685ee8067 0x48407580cd1085 0xcc21f802f016e))))) (q (q (q (q (w 0x11dc23e8d0c812f 0x20c59e84b6834b 0x47c02c86cb07ca 0x2dc07580ed023a) (w 0x4a459e890c8413 0xe4c02c80670d96 0x23f4089430f873e 0xe7c18780f1023a)) (q (w 0x2dc10480cd083a 0x1c8c0d2802f1a1a 0x1c8c1308033012e 0x70438d402f812e) (w 0xce1ef83370622 0x2734436880d1afd 0x5e40d54097824e 0xc404b41138a2a))) (q (q (w 0x1c6c26586510196 0x1b2c3988307013e 0x110422686850c7e 0xe456f806700c6) (w 0x12ac25486ff019a 0x23ac075894501e2 0x108c394871d0242 0xc0401784210e46)) (q (w 0xb408940318066 0x1fc04186ed0656 0xce11c809d0136 0x5e428a828f1b09) (w 0x70409380328107 0x18c31f809f0e36 0x1a4c37f803900b2 0x284c47580eb01e2)))) (q (q (q (w 0xf7c394871d0242 0x1cb41d483b1074e 0xc41dc86cb076e 0xc601784210e46) (w 0x284c07782510d25 0xec41d481210172 0xce00a87290e3a 0x251425483a115bd)) (q (w 0x1c7401981210172 0x2bc06683df0e52 0xbc21087230062 0xe609287e48067) (w 0x18fc04bcadf0ebd 0x3bc02e80b9128a 0x1ca438e8121002e 0xbc21087230062))) (q (q (w 0x93c0798a08802f 0x1cc44888650813f 0x1bfc0ca84d11312 0x343404f86ed0106) (w 0x1cb44d687270646 0xedc24c830102da 0x1c6c19d83390382 0x18fc01b859d0086)) (q (w 0x1ca438e8adf0d0a 0x28401980b707be 0x5c07180e5198e 0xbc21087230062) (w 0x10c56986508067 0x12943af84410c7e 0x108439187290e3a 0x10c6c64083805e))))))) (q (q (q (q (q (q (w 0x2b7c019863f0d96 0x1ca438e80bf0106 0x39466380a1016e 0x1c8c018801701c6) (w 0x133200bc02f0842 0x17cc5278989048a 0x1cc422e86508067 0x126418083070066)) (q (w 0x10c56e833b0672 0x18fc02e80ef0106 0x284c04b86850d22 0x2dc09080b9017e) (w 0x1c8c1ff87290e3a 0x5c1ac802f0842 0x203439840178062 0x1b2c3968127089a))) (q (q (w 0xedc00b8461166a 0x22fc01784210e46 0x118401784210e46 0x5c230865d002e) (w 0x5e01784210e46 0x2282017c0290ca1 0xc600b87330842 0x27d2019c11d05e6)) (q (w 0xacc39687d515d2 0x113439887f7106a 0x110401980170e66 0xe9c1888d688067) (w 0x180c57e40838d96 0x12d40968082812f 0x108423f85b10972 0x1c8a041c0170e66)))) (q (q (q (w 0xce22080830066 0x18cc611820710a9 0x103c571409f8bfa 0x2be1ef84231716) (w 0x128a05fc0dd1799 0x20e04180f388a2 0x14c2089c0c31471 0x7640fe41a58702)) (q (w 0x131c29441ab8516 0x65c0b385090a16 0x193c19c85a50622 0x35820ecc06b0316) (w 0x7f60cb85ab02ce 0x19a2104c0c10e41 0x5b429e868308be 0xc0409b802109da))) (q (q (w 0x32a422f86a0848b 0x13d4591816c84a3 0x98601081d309a2 0x682145c4ef0fad) (w 0xa3e20684070b9e 0xbce194839b15d5 0x1de185807706f9 0x9f2185c0190ed9)) (q (w 0x5fc0db830f840e 0xd6606c8328836f 0x178c14680c714c9 0xda612384c707c6) (w 0x79c1bac0c704d5 0x5fc0e3815909ce 0xe061b48247098e 0xe0412380ab04f1))))) (q (q (q (q (w 0x139c0f3826a8743 0xd640db41e782b2 0xe741d081e7038e 0xda41c085070a0a) (w 0xd6612384c7001a 0xf8445d8af9001d 0x15413e82910bc6 0x71c12385010652)) (q (w 0x16142638aab16b6 0x57417e889c8523 0xbe21b4c183098e 0xb921c0c4e91196) (w 0x30742d9836912e6 0x57417e85e3051a 0xa4428381830702 0x2d6c0e3824706b2))) (q (q (w 0x28f427284c71556 0xa4428381830702 0xe02148c359098e 0x140c0c182fb02ba) (w 0xda61ac84c70a0a 0x5741d0c1010d69 0xfac27443e58702 0x20cc2f1815903ce)) (q (w 0x6dc13e89410c5a 0xf940c1850700aa 0xda41ac8247098e 0x262a0f3c3690522) (w 0x57435382fb035a 0xe041f2813702aa 0x32420d6c4c706b2 0x79c0d68291864e)))) (q (q (q (w 0x22ac25d41ad898e 0x21aa0f3c3a7066a 0x846044327848e 0x196434183070002) (w 0xc9a1acc6750cd2 0xc3a193c1ad09fe 0x91c0e381c302fe 0x91c32488b5064e)) (q (w 0x70e06a84c7018e 0x2262187c6051251 0xda669088ad02b2 0x131c0c1850b040e) (w 0x81e1238289064e 0x81c1d080c911a5 0x6b60e181ad0a1a 0x200a0e1c0e11321))) (q (q (w 0x18b413e42078306 0x36c10343278bc6 0x22ec27242078742 0x114422b8d168703) (w 0xfae060884687cb 0x101e0308d010c7d 0x102c188832f1365 0x136426a85cf0982)) (q (w 0x26b45fe87f4881f 0x17245db86368833 0xd7c37a443f8be2 0x254224cc35d1312) (w 0x1d6a251c7d103f2 0x311225ac45108ae 0x15419644b788b2 0x12fe1578b06865b)))))) (q (q (q (q (q (w 0x2322266c1291bed 0x180c44644d58192 0xb0e161836889b3 0xe621b4c05b1a89) (w 0x175c1874399891e 0x13762978aa6861f 0x3f227fc06b0b0d 0x62c03440a5814a)) (q (w 0x3f63018e1c80d3 0x14c614c853d1951 0x1b6c64485330685 0x14122bec0d1019e) (w 0x7ee2eb887f03f6 0x17522c3c00b0741 0x159a1abc53306ae 0x17e435f834308da))) (q (q (w 0xd0c2f988dc8a67 0x17d421686108b4b 0x16841c284dc8b67 0x2544250894303f2) (w 0x11fc5dd45c18fa2 0x12044de89548bdf 0x18a61c38b1c8bf3 0x2112316c3611401)) (q (w 0x2542324c0f901f6 0x13a232ec3850706 0x344c0e3467d8bba 0x1c5a348c5df049a) (w 0x7e427c46a18032 0x5b419c46a783ea 0x11ec4df416d8676 0x1bd648287488d6b)))) (q (q (q (w 0x21fa37dc0670dc1 0x334506475f8b22 0x6762db819c8ec7 0x1236301848d0c65) (w 0x2622dbc0890f59 0x24d444c409986f2 0x111663584448faf 0x2af23f2c24704f1)) (q (w 0x119c231834313fa 0x30ec65445398a72 0x3dc422454d8a9a 0x11a42218435094a) (w 0x1fde23484a2886b 0x2aa2406c2cd0935 0x1cb4365847504c6 0x1ca443d83b10772))) (q (q (w 0x5c39983ff0e3a 0x48425584a50706 0x124c3f842638066 0xcc25583b70e5a) (w 0x1cc409080170e66 0x173c40c426384c6 0x1c6c2f888d09033 0xec419b83630c1a)) (q (w 0x1ca435b86750892 0x118c23384610e3a 0x1c6a410c4690e66 0x1ccc2308835972e) (w 0x1a4437f484388d2 0x59c0b4872504fa 0x210c2b684f9184e 0x1a4618b872d03da))))) (q (q (q (q (w 0x13e40b38ced0c65 0x30c406684610ada 0x1ccc18b871b05b2 0xd2c676484388d2) (w 0x210c41088d10afe 0x1c6c06682d90d22 0xffc4b387311862 0x1ccc2338461062e)) (q (w 0xd541a8434b88d2 0x206435b86b90cea 0x11a423384630696 0x2f7c18b871d0e52) (w 0x23ac24f88be8697 0xce432d801f051e 0xec427f869316f2 0x173c1ec8c1f034a))) (q (q (w 0x1ca41a587cd081a 0x2a921a5c3170e3a 0x5ac65483bf0426 0x18fc052828f0676) (w 0x1a4c068865b06aa 0x1ca424c85790fb6 0xffc4b387310e3a 0x13cc1ed83d90b96)) (q (w 0xcea1a8c5cf062e 0x1ae433a8355174e 0x30aa231c57f0d6e 0x6c02e863d0cb2) (w 0xe144c9833b110a 0x1c74394835108c6 0x13cc0fb83db07b2 0xd462e7831709ee)))) (q (q (q (w 0xf6e11387670971 0x17d42a28ca51825 0x127e30886150b92 0x12e6398826312cd) (w 0x16c32cc2630e45 0x1cc40c9872f12ce 0x297c28441938e36 0x3c2284c3110666)) (q (w 0x256447f81910206 0x30f42eb85f103fa 0xbd439187331812 0x340436d8539146e) (w 0x14a4393871d0e52 0x62c2f2859f0996 0x3bc050853f14c6 0x64c25388eb00d6))) (q (q (w 0x1ccc40387228323 0x644390801704c6 0x64603580ef019a 0xc613180310e45) (w 0x23fa0fec1210321 0x15f4204453991ee 0x33242e585f50bee 0x16bc53b83850a72)) (q (w 0x1c743948a3b167e 0xc439081930a7e 0x30f21c2c191023a 0x247c14c89590be2) (w 0x14e451b87328a73 0x1ca41c282170d96 0x64c0c8811d0e3a 0x28da1c2c1fd0e46)))))))) (q (q (q (q (q (q (w 0x15f60c9871d0e52 0x1b2c2be85390e65 0x64c0c8811d042e 0x9420fec1fd0e46) (w 0x4ec0fb8c330a12 0x132c513890b0a52 0x15b42f2859f0316 0x14fc2d78a77167e)) (q (w 0x1efc53b868f0d7a 0xe1429581fd0b5e 0x64408e80310e42 0x1c9c29f871d0e52) (w 0x2cfa018c193094e 0x317209dc53f031a 0x1a6c18b8bdf08be 0x1c8c2f88c04831b))) (q (q (w 0x1c84019826311fe 0x1c743948303031a 0x50440d87331512 0x15c42b6853f14a6) (w 0xce01881930276 0x327a09dc0170e41 0x1ccc4d183db019a 0x50600b83df0842)) (q (w 0x6362b685831a9d 0x1c840c684871069 0xcc396806b0282 0x153442c418d8e66) (w 0x130c5ef89af02d6 0x1c743948727112e 0x3b432480ee8323 0x126429986db0327)))) (q (q (q (w 0x27520fec71d0e52 0x191c299833f14ee 0xc0c53b833c84a3 0x1b6c05c80ec867f) (w 0xc64182825184a2 0xcfc29988850c9e 0xc140fe438580d6 0x94429941fd865e)) (q (w 0x94638e8729067e 0x28ec520875d0cd9 0xe140fe8ce104a2 0x17cc0c884ef0a66) (w 0xcfc38e8729031a 0xcc39681410e42 0x2cbc399418d80d6 0xcec1d6865d0d96))) (q (q (w 0x6341bf831301e6 0xcc39681410e42 0xc4c454418d80d6 0x7f62338ae08323) (w 0x9462cc887f0c6d 0x2942b385a11951 0x110c23485f30dfa 0x19cc34786bd0892)) (q (w 0x13bc38e87290952 0x112422184690be6 0x11a425280870e62 0x1bfa052c7330242) (w 0x1f7413e4305910a 0x334182851502f2 0x197415c856d081a 0x1cc43e889510c52))))) (q (q (q (q (w 0x1cb2182c46f010e 0x10ac3b7432f9242 0x14f41b285c310a6 0xa0461c8aed108a) (w 0x15b433f82bb04fe 0x159c25189510d7e 0x1cb42f9871d0e52 0x1c94180817a875b)) (q (w 0x1dbc1c2864f07c2 0x13bc38e8729074e 0x21c39887230e5a 0xeb43e8417b8dfe) (w 0x4ac0bd84bb08c2 0x21c398872309de 0x1c8c3968305065e 0x131c2868dc082f7))) (q (q (w 0x6344c487250a7a 0x17cc37f8611053e 0x15aa0c6c0870e62 0x16140c6851518a2) (w 0x1104198845701e6 0x1c8c043872d02f6 0x1444098819c82f7 0x28dc3924131898e)) (q (w 0xffc38e87290262 0x21c398859f0e66 0x4c639980a502f6 0x3b414380a30cc9) (w 0x1004202869306ae 0x254462386270a6a 0x1ca4188850b0ada 0x1cc42f984ef0e3a)))) (q (q (q (w 0x28e39284c7010e 0x224424c8cbd06b1 0x314c61a418d80d6 0x25442b681d90042) (w 0xc42cf871d072e 0x1cc4035819509de 0x64a0cec8a5010e 0x28c0b3819d080a)) (q (w 0x1ac018818d0632 0x1ca41c881310dfe 0x21c39884ef0e3a 0x4ec39980a502f6) (w 0x5e440180318e66 0x1c40148c668147 0x6a45fd822b03ba 0x144402a8d8302a2))) (q (q (w 0x1c8a052c179183a 0x163c22080f3169a 0xcec188840307f6 0x1cb41dd88a50062) (w 0x17842ef80a3014a 0x6a428a8031187e 0xa401286cb0452 0x4c60bc805900de)) (q (w 0x5ee0bc8229034d 0x5ec02381311ba9 0x11c6ea41318146 0x103c29f873082f7) (w 0x2294397872112ce 0x30fc12786ed01c2 0x53c0bd82d10e5a 0x3340bc8131026e)))))) (q (q (q (q (w 0xc405180a50e4a 0x164420a8636814b 0x177c12681c71252 0x2944198d290bb6) (w 0x28e05181790062 0x10a454f80b71961 0x180c03584870e46 0x160c24d86310bb2)) (q (w 0x1bfc01880330e5a 0x229439789670146 0x4c628686a2814b 0x6541d583b30489) (w 0x59c03588851122 0x1ca428185050622 0x1cb426386ff0e3a 0x29439289670e62))) (q (q (w 0x28c45287210e5e 0x340038206829f 0x1e01881310652 0x22ec376860311e9) (w 0x65409b84e91196 0x1c49381670306 0x1bfc0a7858f00d6 0x1c940188131098e)) (q (w 0xc9a0a7c0a3014a 0x1bb412783e301aa 0xc20bdc031098e 0x13f40bd800d040e) (w 0x1c940188131029e 0x3094686417b814a 0x40c475418d9176 0x14f4306860f01fe)))) (q (q (w 0x120c41a419d8e62 0x13ac18089ed0e46 0x180c43f818d033a 0x1bb409b88f50be2) (w 0x59c0bf8183032a 0x1ac263817b0a16 0x4c439789670e5a 0x29439288a50062)) (w 0xbdc0a30dfe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3173137230899041058820),(3,571997517049152939008263094324),(4,1040457422433845300),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,657604719426961424),(11,118209580621876),(12,16979533911),(17,139103523110999),(23,990910125454729349),(24,1144041311227510836),(25,810710062112079913),(26,17047003262),(28,6509740049),(31,1026920227353051177),(34,2292174759331785761493245459988488),(40,12080816263),(43,1148550411634647175),(45,16980385975),(47,508960088904769543),(48,2751725573),(52,9150666050372171538449),(59,8707854109071897665669),(65,1013428127484248116),(66,1044961022799544429),(67,139103724535895),(68,572019281996030039),(69,1013431976714698897),(70,75867696095160893629923471),(71,1751951388109856789),(73,594278926303732231058777817224),(75,9408920467961177399502),(76,66800826302577616448790670),(79,140204712902876),(81,1040432131317506100),(82,69823362144992929122132020),(84,6509895702),(87,136904097628375),(88,104466222489745),(90,10134233096),(94,104465885978647),(95,999917328870793351),(98,6778429445),(115,32989308690452),(121,1013431426019131444),(126,1148550411634614491),(128,80273342496881),(131,109408789782566),(136,69822218338743175975985174),(137,1769950940997263366),(151,2150098844208105591415719610859524),(152,1148550411634647223),(153,62128917159968),(154,100617462030469),(157,98964570030132),(160,8892344071653742247944),(161,69823804758733514997424190),(163,55528894136325),(164,10773348923201055662084),(165,10773348927599370608644),(167,70126220897285332090126388),(177,68727060791341),(178,56630687858729),(181,6778568709),(182,1459221259547115524),(183,1324114368627269638),(189,571992982986961507399819624500),(192,8892393607403165769904),(200,53332153065480),(201,69827377152008),(205,104465887043753),(206,9298226465225535029289),(207,136905372770520),(208,10847149439983603220503),(210,56630687965263),(213,12819341489),(214,127008962437301),(219,70126220964835477874401430),(220,1806001728584532012),(223,13221224527),(224,999917328870719671),(225,1040449723704950919),(226,68727060832288),(227,12483674284),(228,1013430327178879126),(229,29140346839060),(231,490917101146767368),(232,88255274419400942389723140),(239,824219211861254214),(243,8302034753238289915924),(244,572019281996005463),(253,77078282337941882249027756),(254,53332153065504),(255,140204712976609),(260,117659824472085),(265,4612235482323690332168),(269,311992929939435873002104389698),(275,1085491219751608480),(281,9335137996364538290321),(286,76472860107361945050677393),(296,631421964071223004235155488940),(299,262470492369526738817313480736),(304,504463087085592613),(305,118209580376116),(311,9408888943310924046503),(312,8191322751510859112615),(313,100617059352726),(321,10133774368),(322,463926293533294599),(324,1040435979809603719),(325,2555860939762476901350322098241602),(327,10847149437785721061416),(328,8560329705974398378119),(329,124258908332187),(330,563017031214342189),(331,563000534983155748),(340,132506252124320),(342,1080995317645107374),(346,140204713058356),(347,8389533793),(350,103366375374993),(351,1564844),(353,125906900672693),(356,1080943082923106385),(361,1148539962314195094),(362,508967237811183693),(366,140204712583328),(375,80273342496835),(376,123314603001751481291939888),(377,9408965495159814340742),(378,1328598176105644038),(380,108311694327940),(381,109411205955716),(382,116008275722372),(383,124804368744580),(387,1459221259950268420),(389,68177841807427),(391,9408970008105223291046),(399,56631157776391),(400,12027736550504988786756),(404,117661570228358),(405,126457663250566),(406,126458401448087),(415,68726255362056),(417,15053020595190753755202),(419,112709740839044),(421,54406126499183940197867572),(422,113809252466820),(424,3651133344000531149223078992175156),(425,120406322233476),(426,218257487446025),(430,6241755206),(435,17114833103),(436,1013410532814717040),(440,139101979844796),(442,846776247694688403),(448,8707908163813708087502),(452,572024229395554372),(453,38387453479846891496267846),(455,132503903371433),(456,69826572378191),(460,9408911453064871403718),(464,131951194325124),(465,131957436235919),(471,131398552535127),(474,1085471976418894003),(478,508966138030661649),(479,2271892347914856037619194541916176),(487,1080987069898653895),(488,1139534415481471191),(489,131956429430928),(490,125358822563987),(494,1751949738842415122),(498,1013431426019033128),(499,572019281593229374),(500,283753167957860360),(501,3556909064),(504,9408924972111030304974),(515,14647106643979600658450),(520,9408884439714182652111),(521,876630),(524,110621361578704934185582662),(530,990873288660639780),(535,53332421533776),(536,62127776063527),(538,572025878663094359),(540,8892371100950639263949),(541,1787984033016807494),(542,139105066508434),(543,9408839381171007447110),(546,8276203600957061104902096953032736),(559,563009333156831302),(561,20937612838342762561661904518285475858),(569,1062975421308903557),(570,311992929939422362203222278210),(582,17114554558),(588,69827377602630),(589,1148550411634589886),(591,2535581006038571746771252910964780),(593,69827377741871),(601,936860885364105361),(602,1117016417478754424),(603,139103053660256),(604,810716110768578612),(607,99517749108905),(610,213861857525859),(612,15436906723),(614,1013423728363749521),(618,127558718234757),(620,140202833830071),(621,1004372543476129879),(622,33854018585804027250196524),(623,1148557009911996597),(624,8191322758101015535648),(625,122106193763040056773656620),(634,13429734148748914237484),(639,463924643527933961),(647,8389361717),(649,60480052510807),(651,16711999657),(658,140204712960207),(661,68726725271643),(664,130304812507261),(665,8275537588913694137928542201675842),(666,563017031214809165),(667,7584096350),(669,1085498367919530129),(672,563012082607071292),(673,1148557009174061263),(676,539028372989374367974938920555675998560282),(678,572025878931587117),(679,13429734148748914294828),(680,13429788193594314162220),(681,307042076661112988414421516332),(684,1085494519158989007),(685,55528894357545),(687,72846562326915467196104877),(692,1135039063399170220),(697,1040453574210543748),(703,13503584177088541343790),(704,311994441502579288907440308268),(707,8855419053362740609158),(715,1144046262788341966),(716,1080995317645164718),(717,112162870763652),(718,2617507847),(721,131949919002691),(722,21104030014092484674631916113218715694),(728,123709958054086),(729,68725852823612),(730,140203907686577),(731,76170812710020874381303895),(734,139104396026033),(736,172884213794293714328713229763336450031660),(738,12752125985),(750,124809335308436),(758,136904567357609),(759,9408852906269715611783),(764,1013428677844246688),(767,20771479616315401206964439781539463174),(771,1017933926738911410),(788,69827377619015),(790,563017031214538821),(796,1751936540138848260),(797,103366375375008),(798,1769950938648330244),(799,1787965337157812228),(800,16980107453),(801,1751958533056086060),(802,1823994134176776196),(803,1842008532686258180),(804,69827377242133),(806,3252503),(807,5369266217),(808,120960709066900),(811,17114300592),(812,123159732191284),(813,3252519),(814,69827377635407),(816,3350823),(817,1324114921604702248),(819,1783483730447679532),(820,14352044320389790793794),(821,1819512527466643500),(822,1842030525603495980),(825,572024229395554336),(826,14499618272979467206722),(827,14794766178158820032578),(828,8855473039376483336224),(830,8560320695475333529748),(831,3350847),(832,17114710241),(834,3252549),(835,3318085),(837,3187015),(839,14942340130748496445506),(841,14610298737421724516418),(842,1040435979809554582),(843,7181475876),(844,69826572460119),(845,463926292795170823),(846,3318111),(847,53329065574417),(848,756672915240050728),(849,1148550411701772471),(850,80273342496875),(851,56629546967087),(852,1026900988382969956),(853,1134987379439861884),(855,1143994578694602878),(858,123709756735648),(861,963850593599782998),(864,100065357119620),(865,1035908187637710950),(866,1008886589873487968),(867,1139531666500911292),(871,56631425687559),(872,139104395944152),(877,1842020080779714564),(882,125351506649129),(883,508963389251969065),(884,140203907260576),(885,8389484636),(887,8191322758101015461896),(888,16107004001),(889,12752224305),(890,138553566355580),(891,77076031227103613777657878),(892,16712081577),(893,138548129792009),(894,572025879535558743),(898,3173137251242355195924),(904,68726724976693),(911,486444288650321940),(917,67627347927078),(923,887268506998317097),(929,572019281996005414),(935,572019281996038231),(937,1819479540909793286),(938,9408979009251459317840),(939,2150098844208105591415721020260358),(941,1117012568181407864),(943,1148555909729673388),(944,1144014920800567422),(945,12282380311),(949,67625804152854),(953,9335178533160573698252),(958,596756620472157318132227538985),(966,56631426015279),(972,7342659925882862485639),(973,508950742452011053),(979,62129789599789),(985,88860106489297750485958662),(987,16912310364),(989,47831507435527),(991,62128782958640),(998,56631157776466),(999,104465887043734),(1000,69827377741886),(1001,1148550411634589868),(1002,17114325164),(1003,824258249289400444),(1004,9408812373322977894598),(1005,56631157776406),(1006,1071984270166614182),(1007,572024230469492798),(1008,118209782268051),(1009,563009333827764284),(1010,100617462005910),(1011,125906229543045),(1012,140204713017564),(1013,4026966066),(1014,12752126097),(1015,1085491219751690385),(1016,140204713058526),(1017,138549270642784),(1018,60480052568134),(1019,572025878663061551),(1020,136350247354464),(1021,262472306053458114634320543810),(1022,140204712886453),(1023,140202833838296),(1024,17114808542),(1025,140200014823574),(1026,140200014921878),(1027,140202833797270),(1028,139104999932085),(1029,140204713017532),(1030,140203907670238),(1031,12483698857),(1032,140203907596463),(1033,1139543212245614780),(1034,139104060145843),(1035,262470492037476332793191841836),(1038,12617949331),(1039,109413554888838),(1041,65289927304980062171430944),(1042,140202833264782),(1043,104465886789779),(1044,981897982156251268),(1045,1139531664621707438),(1046,549711271242537766875483488391),(1047,572010484829126688),(1048,68010268644528310065274940),(1049,140200551833772),(1051,69825498669118),(1052,9335065933273479381197),(1053,572019281996005438),(1054,8523409190731657134287),(1055,68727664812085),(1056,139104395952301),(1058,69827377725500),(1059,1342316552),(1060,454896551270432809),(1061,68725651243059),(1062,572010484829143110),(1063,62128917299232),(1064,572019281593294880),(1065,2271904730338006202848682145497134),(1066,140204713033950),(1067,1013430876934627488),(1068,2150190453584585897409895756611588),(1069,76171182117838041390874820),(1070,139100905971886),(1071,454892702644117542),(1072,115461875015701),(1073,68725986951200),(1074,1459221260218761286),(1075,563012082606768164),(1076,563003286044237904),(1079,2150183035314890539879303909785666),(1080,100617461874836),(1081,1126024165750956215),(1082,1139543209158287529),(1083,9408965508355497320620),(1084,104465417109565),(1085,62128917282848),(1086,1085498367650955437),(1088,508963389251969032),(1089,62128917102633),(1090,5369282601),(1091,508966136889843753),(1092,7181492294),(1093,136904701436071),(1095,62129789829217),(1096,4698177577),(1097,10133700628),(1098,563017029805252677),(1099,1035926876180766772),(1100,103366375415972),(1101,131400163369054),(1103,139103322169540),(1106,16711581748),(1107,7584096323),(1110,12685058222),(1112,8560320698774472466596),(1113,103366375415941),(1114,99517749108884),(1115,62127776047141),(1116,11275468809),(1117,125908712800453),(1118,69825297104947),(1120,70126220757660545743331415),(1122,140204713033918),(1123,508963389318750249),(1125,1044961022799282309),(1126,2751725590),(1127,15101255830),(1130,69827377766453),(1131,8117535747723531919430),(1132,563000534983155732),(1133,98410317651988),(1135,8389042226),(1136,572019281593335895),(1137,121502545084448),(1138,6509994006),(1139,572010485164728352),(1140,53332622442513),(1141,2751725588),(1142,1010196854899879905402200621122),(1143,8117513256110117003314),(1144,55528894308390),(1145,9371909852130196578344),(1148,140203706269883),(1149,508929300431511560),(1151,563017031214735452),(1152,131399223705680),(1154,15101255863),(1155,100617460908040),(1156,824228557710172247),(1157,3221561382),(1158,68010194893611054185111712),(1159,118761685811348),(1161,8855473082259450224692),(1162,1085498367650930864),(1163,2040033),(1164,7674638247921580048417),(1165,495452589698629654),(1166,104465752653969),(1167,140200350318737),(1168,132506252140713),(1169,62127104729096),(1170,572024230469492830),(1172,77077544414117043620905126),(1173,69827377766487),(1174,123709488136340),(1176,118761685827734),(1177,9150553435095270719608),(1179,140204511600823),(1180,139103322169477),(1181,60480052568102),(1182,1026924081684324520),(1183,6678387956154769383516),(1185,314470321470415540720478142508),(1186,6510190624),(1187,140204713033911),(1188,572019281996062758),(1190,139103322169492),(1191,99517480640660),(1192,69827377872990),(1193,16174776480),(1195,8892344072205848141984),(1196,563017031214735420),(1198,7583858705),(1200,1482897),(1201,1540241),(1202,139104395649184),(1203,1139528365549494324),(1204,103366375243921),(1205,1148522365497040934),(1206,140200014921894),(1207,123709958054038),(1208,8486358058453056209064),(1210,1139548160853319868),(1211,1080981565830127687),(1212,1044962122310688903),(1213,51133398310982),(1215,9408911461310067622054),(1216,124807187701924),(1217,990910120890474517),(1218,124806717800596),(1220,69827377856604),(1221,1085494519158849702),(1222,65287455058441276850929701),(1223,132503433552032),(1224,1040432131183132807),(1226,1148557009375502524),(1227,60480052453414),(1228,1031423832416747653),(1229,2150170653798176453410861072367660),(1230,100617462079638),(1231,631422266302677912840251293830),(1232,453136229485999194528797089862),(1234,132503903142033),(1235,6752183940748373975134),(1236,572019282331623472),(1237,62129655119889),(1239,56631627538470),(1240,138554573168781),(1242,140200014946454),(1244,140204712779966),(1245,15100936364),(1248,1148555909729329329),(1249,16980091054),(1250,138551150149807),(1251,140202833838288),(1252,140203706007731),(1253,118209782366374),(1255,69827377872958),(1256,140203907596460),(1257,1130533264211607716),(1259,12819284140),(1260,8892344075504718643407),(1261,140202632265888),(1262,62125158727697),(1264,4612194980714175078420),(1265,139104395952302),(1266,4612194980714644938793),(1267,131400163344446),(1268,103366241173637),(1269,563009333827960868),(1270,62128917086216),(1271,2150175607069896729350564233797636),(1272,1080994217999442085),(1273,2040023),(1274,140204712902846),(1275,9335079442970970595496),(1276,12483698833),(1277,2150158270771006118243477641109550),(1279,1139540462862303411),(1281,1085491220020134033),(1282,7584178224),(1285,125355130912784),(1287,14429905074),(1288,14429905077),(1289,69825498669088),(1290,1564798),(1291,1080994217999442092),(1294,1013430876867543236),(1295,17114833111),(1296,138553766846531),(1297,5839020053),(1298,136903627669652),(1299,3221561380),(1300,508967235126427693),(1301,140204712763580),(1302,9408979024650863870072),(1303,222655533981702),(1304,100617462071444),(1305,1117010915222388856),(1307,4686036006805168758850),(1311,140200014946439),(1312,69827176046639),(1313,16912310332),(1314,572025879736918076),(1318,68725651243067),(1319,8389361723),(1320,69825296998447),(1322,68726255132717),(1323,1049457474527338644),(1324,1085491219751624864),(1325,9297974246605583335548),(1326,140204712927415),(1328,33853833920188962826453008),(1331,140204712902839),(1332,90712930852872),(1333,548905),(1334,5838733331),(1335,11252991316006586122306),(1336,1148550411030290613),(1337,9298127387684947132540),(1338,140203907317905),(1340,123616465476733269268643844),(1343,139100503318676),(1345,1135029716073300092),(1346,14462706743492684611590),(1347,9408924972660920287408),(1349,2751774756),(1350,1135044559480275068),(1351,9372081028500401430560),(1352,139100503318692),(1353,100067437314064),(1354,140200350507184),(1355,51683154124822),(1358,69826370846779),(1361,252559716803036370987714134020),(1362,2271899778577775274351287710793772),(1366,1139537711398051893),(1367,981902380337037398),(1368,103366375375023),(1369,12617965744),(1370,122060220711062),(1372,91811972677640),(1376,563017029805285453),(1377,132503903371409),(1379,68725986926624),(1380,138553499295951),(1381,1139543212245352635),(1382,8389042212),(1383,1139548160852983981),(1384,9335178533707510620334),(1387,68725987065888),(1388,8412697201091672653972),(1389,9408911461862038290630),(1390,122408425186410819356295234),(1391,119688342092277903713206338),(1392,53332622827552),(1393,136903963369620),(1394,140202162446514),(1395,122602056712224),(1398,16174760113),(1399,138000857333908),(1402,100616992293014),(1406,9408965509455546138830),(1407,9408979020254428250318),(1413,127005875388591),(1414,584376917884796147473245946020),(1415,8389402641),(1417,8855400979033330728992),(1418,5838733319),(1419,68726255534157),(1421,655427),(1424,463924644199129120),(1426,56631426162767),(1429,100617260753065),(1430,68725651431484),(1431,1148550411231920273),(1432,131407076188294),(1433,8389402718),(1434,6510329873),(1439,563012083211083824),(1441,563012082606833724),(1442,140203907670193),(1447,8486475169637499846790),(1450,8412530547011919970436),(1451,9335178527112722612397),(1453,8892375604550803300525),(1454,572025879736918108),(1455,16712081639),(1456,1085497268072390820),(1457,16712081637),(1458,824251100920053800),(1459,815243901531111464),(1460,104465887043719),(1464,7010586989207562256392),(1467,16711999717),(1468,262471701406067351385574752260),(1469,56630687957000),(1470,104466222629009),(1471,76773541869103828330864680),(1472,7583875089),(1474,454892702778335252),(1475,563003285842878496),(1476,14026326024),(1477,120960776290437),(1478,6510313552),(1479,887312492832915590),(1480,8117513251720191443078),(1481,1148550411030347951),(1484,8892344075504718184593),(1485,69827377520690),(1486,1148555360108077278),(1488,5839020054),(1489,1148548761964372158),(1490,1148550411231813822),(1493,140203706294462),(1495,17114734799),(1496,140204712960173),(1498,118761350340756),(1501,999917878962176135),(1504,1040453574143393927),(1505,9335137996365948010660),(1507,119859250946183),(1513,2150170654704944627616123445100548),(1514,1130525566757953671),(1515,1148541614803255456),(1517,91818885718148),(1519,6912925715),(1520,140200014921751),(1521,140201759989950),(1524,139102718140621),(1526,1135039063399170237),(1530,69521425955105635693084806),(1531,824256599484973119),(1539,32040297616812779986280454),(1540,10847144905045612494854),(1541,12282282007),(1543,1144046262788145329),(1545,60480052543575),(1546,9408924972660920205478),(1552,1148557009173799084),(1555,60480052568151),(1559,311992929976338370547801489474),(1560,56630687973398),(1562,88255274414892394825711620),(1564,68726724984891),(1565,55531914371117),(1566,17114808545),(1571,69826371084375),(1572,2576128491667288936085707345477676),(1574,53332622811168),(1575,56631425810439),(1578,2028404386586195586886435954900998),(1579,32038674249289998237229062),(1580,62129789739056),(1581,1008926177124515936),(1585,67103352950438941372235908),(1586,130304879992992),(1588,572024230469533775),(1589,119687567288493311217205314),(1591,990907379897245829),(1592,572025879736934462),(1593,138549606400124),(1595,55528894365737),(1596,2150190453584401461496005454520324),(1597,68723436593188),(1600,17614319710183555543598510614759227398),(1602,1148550411634647206),(1605,1044962114592628775),(1606,1121522765952377038),(1607,309519165997544756919495245870),(1609,572024229798355023),(1610,279807395833728110513388732462),(1612,100617260728470),(1614,238718270792957957),(1616,180241),(1617,126457663250599),(1618,279808000370424893023302664236),(1620,69827377856572),(1623,4026966052),(1624,6509723656),(1625,572019281996062807),(1626,563012082606710825),(1628,7584096348),(1629,126457663250575),(1631,8389402704),(1632,69825901322327),(1633,12282364064),(1635,53331481591816),(1637,2147647505),(1639,477416199010238508),(1641,1076416941629423638),(1644,307042076661112988413951754284),(1645,29140078370836),(1647,140204511576247),(1653,9335183037310225391812),(1654,1130507972356915350),(1655,1085497268072390852),(1658,9408875406123628560544),(1659,8275537589216073184806884866637890),(1660,104465886920839),(1661,69827377356839),(1664,47831507533831),(1668,140200551882933),(1669,140199880630432),(1670,981897982156111924),(1671,140204712468640),(1674,140202632208534),(1675,981897982156013608),(1679,1031427681043259561),(1680,12819292332),(1681,14462711280079942778886),(1682,1117016417612955768),(1683,508963388110798895),(1684,1040435979809603753),(1686,12215132256),(1687,1008905832266432608),(1690,1819512527668027438),(1692,1008906931979452512),(1693,572024230469156911),(1694,1139543211641372832),(1699,103364830945329),(1700,1139543212379906212),(1701,1116993323036344440),(1702,76775645027646455489609894),(1704,103916131229865),(1705,9335183030162929942732),(1706,8892375605650314879142),(1707,9150598490336890331256),(1708,140204511453359),(1709,1148557009844928632),(1714,15100936357),(1716,5369282577),(1718,631424986754742959875395158166),(1721,1135007721545826428),(1724,1148554259522584696),(1725,16711983273),(1728,9150661540731674001528),(1735,60480052453383),(1739,140204712960191),(1740,1148557009979482334),(1743,16980041873),(1744,8486358061201969529000),(1745,1076464776828543126),(1746,262463237818372264576912883718),(1747,1080995317645164711),(1752,100617260728486),(1762,9408979020254427988142),(1772,140204712779959),(1773,3557105696),(1776,6509994025),(1778,140204712976604),(1784,2751643668),(1786,88859811116179601865359365),(1788,1139536614974398628),(1789,98966181159044),(1793,139104395632809),(1794,136349106503689),(1798,140204712583334),(1802,7010587004604886327383),(1804,10804961288),(1805,8892393615649570152624),(1809,140202833731759),(1818,139104395698353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ac32185f70339 0x4dc10782150ca6 0x59c0ca890b186a 0x131c394858f0a16) (w 0x5403587310e5a 0x30f200ac725061a 0xff41fd84290bb2 0x9448c80f082ff)) (q (w 0x25fa0bfc17f016e 0x242c2d581670ada 0xddc1b6817f041a 0x5fe03588a50a7a) (w 0x21cc13f83d70089 0x6540b3830f1252 0x131c277813702b6 0x30f415b8722808b))) (q (q (w 0x26c40bf8d0d0c06 0xc3400a804509d6 0x1ac263872902f6 0x1cc439680690d96) (w 0x4c4390872f12ce 0x29439288a50062 0x18d200ac0a30dfe 0x5427d80070736)) (q (w 0xc40528725029e 0x1ac0a08658800f 0x2439280330e5a 0x140431b40098dfe) (w 0x28c0044015883e 0x1e01882d9000e 0xc4444b85b10e41 0x112456084a08013)))) (q (q (q (w 0xce13187208063 0x2294397844d0971 0x22941a5872e808b 0xcc051c0070e4e) (w 0xce02284ab076e 0x1c9c25083b70695 0x1cbc1318721000e 0x18b443740a5914a)) (q (w 0xcdc399843f11fe 0x118424e84690146 0x259c44b8731014a 0x1c7439482630e42) (w 0x1c9c452872f058a 0xce0228033000e 0x11601989210e45 0x121c5d780f30975))) (q (q (w 0x1c8c003812b0efa 0x28e02286ff0066 0xba4130820d144d 0x20c422082990c1a) (w 0x1f32052c5f30976 0x2214052846106a2 0x1df42cf831702ca 0x4ac16280a30e66)) (q (w 0x1bfc02d87310e4e 0x1c0198723008a 0x4ec022c8a50e5e 0x18d42c480828147) (w 0x28c39982c708fe 0xcc39180450e42 0x13e40b3896c808b 0x337c004856d0bb6))))) (q (q (q (q (w 0x1c39382c70c6a 0x77a004c0330e46 0x5c4898721112e 0x1e0038727008a) (w 0x1c39984870011 0x149a003c0330e46 0x2627284eb02ae 0x5e00d80210331)) (q (w 0xfc200dc547110d 0x1c38d4033975e 0x1160248188800f 0x32ea041c34f012d) (w 0x24f45764097873e 0x28e11b82b10b7a 0x1a052c81313ed 0x22b400340f38dd2))) (q (q (w 0x4ee15880068263 0x2aba0a0c3611129 0x296a0a7c4790906 0x56e456894f103a) (w 0x12fc6908d7304f5 0x1d2400c8247026a 0x5dc0ad41358032 0x6409a874902e2)) (q (w 0x4dc5458716826b 0x31ca0adc1670fae 0x27a40ad87491ae6 0x56e3a48247115a) (w 0x5ee3a482471b61 0x4dc55c806b0e2d 0x31c52d417f8e2e 0x6340bf8268831b)))) (q (q (q (w 0x6ec0bd824702fa 0x2d6a0adc74902b6 0xba20bdc4c70a1a 0x18ca0bfc2af045e) (w 0xa340e3419d8c06 0x205c69d8aa483b3 0x77e3e88627071a 0xe82103c9f90fd9)) (q (w 0x20a122c0c901b6 0x4fc56640838912 0x9fe14e8a4c84c7 0x1104305873707f9) (w 0x1ff44f8826c85a3 0x212a182c2b11016 0xc3e46f82a5089a 0x1f0a193c92b0f89))) (q (q (w 0xc3c3e1432f8032 0xd2e2e988de8663 0xd3e07080d90741 0x36821a8c0d50741) (w 0xa946544357876a 0xdde4c7800686b3 0x14ea1c2ca71000d 0x236a1cbcac30a62)) (q (w 0x5c42c439b8532 0xeb65688006873f 0x29643a82b10149 0x32a4158c1d304bd) (w 0x4d40ad43b58546 0xc42e041358f06 0xa9c14f84351312 0x56e22685f3108a)))))) (q (q (q (q (q (w 0x1dd21ebc0190ef1 0x1941f543db8032 0x2ec62a40658da6 0x245c3c943e184b6) (w 0x100e23c819c8803 0x27ac38f80b705a1 0xe62168c9e5027e 0x1d221ccc58f0646)) (q (w 0x1ce4011840d856e 0x145c39d85eb0846 0x103e48b8b770e8a 0x2642168c53f05a1) (w 0x31c06483a1048a 0x9161238b0b1462 0x25b420ac16711e1 0x914003878f064e))) (q (q (w 0x1c4c3ce840f122e 0x2ddc28b80230f86 0x11a440087c4864f 0x2cd436e443588c2) (w 0xb1412c829916fa 0x1e74389813f086a 0xc9c12685db047e 0x245c12280070f1e)) (q (w 0x9165bb8517081e 0x1dfa193c4611665 0x208a122c24513e6 0x106a141c3b70506) (w 0xb1413d85e11116 0x17a220dc0df141e 0xb1c13b827b04de 0x103c211841a84df)))) (q (q (q (w 0xfe01f80068837 0x91c4598b0b1159 0x9bc49587a2886b 0x2ab43d080a9019a) (w 0x95420d840f0eee 0x44c54240a996ee 0x1ac09f88830632 0xedc2778b1b01da)) (q (w 0x8246f8426f80d6 0x95420d80a904de 0x8fc5c24209848a 0x103c10480c10ec6) (w 0xb1467c40a98152 0x9be01187068413 0x9bc38b82a50a81 0x2a438582450836))) (q (q (w 0x822054c51716ee 0x60e06381010306 0x1c123843516aa 0x103c28b8b770152) (w 0x10d40c140a9848a 0x60e1238b0b1462 0x60c0038cb50e11 0x1e1c1228517081e)) (q (w 0x9be48b8b770152 0x1e4c04389f30ee9 0x914207818304de 0x21e5af89170152) (w 0x193a054c24b06e9 0x49c08c41838b4e 0x9be2c78ba2848b 0xdd648f8d091239))))) (q (q (q (q (w 0x14fc3f1898d10cd 0x106e00582fc881f 0x26c04a81db00f9 0x44007858680fb) (w 0x26e2c78542812b 0x1c1a0edc8670f0d 0x10fe2f584358846 0x119e3bf82b70f05)) (q (w 0x25223cc575191d 0x17f4515861b086e 0x115422e80948907 0x8f2250cde50913) (w 0x2ebc646423d825a 0x3852253c0870926 0xebc16386310bb6 0x1c2c043870d0986))) (q (q (w 0x129c383870116c6 0x48c4d286c8875f 0x1f4415c84a5023a 0x11341d7871911e6) (w 0x10fa091c70913e6 0xebe26587170046 0x48c1d78b630e15 0x89c52c8d168247)) (q (w 0x109c113c12b0d6a 0x22ec1fa41238246 0x1c340448434875f 0x1c4c48b8709010e) (w 0x12243aa43f58246 0x365c31889b90ada 0xfd438c85fd0046 0x1c241db84230e0e)))) (q (q (q (w 0xfd60918713122e 0x1c4c1fa82b70e2d 0x48e48b87090246 0xfd60ac82af04c9) (w 0x2152091c1230bd5 0x10d624787d9073a 0x1c1a21fc44d0e2d 0x48c38a8a1f0032)) (q (w 0x1a21fc43f0913 0x24fc385448f93d2 0x2d9c5b287131332 0x28fc12389b514e2) (w 0x118438b830f000e 0x1c0409084a50912 0x17641fc443f887e 0x10fe21f871887f3))) (q (q (w 0x122603180c301d9 0x1c2423f84210979 0x216a253c719087e 0x14fc609870b0982) (w 0x9bc2d5870d0a4e 0x12ec22b83e507da 0x1a84304859f097a 0x121c38c43ed8e2a)) (q (w 0x127a25cc43f0e12 0xfb4386820d10f2 0x15b40b18a4f04de 0x12ec31a844107ca) (w 0x1a8438c87030972 0x10fc38484a70e0e 0x1c6416681230e2a 0x16b410682ea87db))))))) (q (q (q (q (q (q (w 0xe9c38c86350ada 0x10fc38483ed095e 0x1ffa24fc719059a 0x1c241668be307ca) (w 0x1c6424f83ed087e 0xfb621f87090256 0x1c3425d83171711 0xb345d7849b07ca)) (q (w 0x1c4c38c812b090e 0x1c24210870707da 0x2cba24fc43f1172 0x1c041638ba507ca) (w 0x1c6421f8709093e 0x1c2411383ed0e26 0x89e1f68713087e 0xf961758e3505cd))) (q (q (w 0x325440b830309a5 0x1c240038837028a 0x1c3c381805b1522 0x4dc11385750aee) (w 0x134c1b08816828b 0x2d7429f854d085a 0x1c3c38181450e2e 0x89c31185750aee)) (q (w 0x15dc52885ac828b 0xfb62e4862686c3 0x133c26881450b51 0x90c382825d0536) (w 0xd54060833710ca 0x70437780070622 0x2b7c34287011422 0x1c3c38181210266)))) (q (q (q (w 0xf7c2348461076e 0x516113862111e6 0x12a219bcb330d41 0x5161db8121028a) (w 0x1a21fc3c71071 0x92c003449f8f9e 0x129e22184a48497 0x256467b829d09c5)) (q (w 0xd0a257c5f3052a 0x128c2bb846d0a6a 0x12bc0a48c7b0cd6 0x33c36d86450caa) (w 0x12be2f9829501a2 0x101419c80211599 0x312225cc0630946 0xaec3e884050932))) (q (q (w 0x17fa0dcc1b90cf6 0x6e414e8c390482 0xe4414a84af0972 0x1c06880cf0be6) (w 0x33438082c50f9e 0x6e6113870f0e06 0x12be2bb8a410b59 0xa741208a4507c1)) (q (w 0x1ee225cc5f3052a 0x74c4d444bd8032 0x5041d9833c83a7 0x5360a680068283) (w 0x1a129c25504a5 0x9a4003426584ca 0x99e133800684d3 0x1a157c2af000d))))) (q (q (q (q (w 0x9b4003426b84d6 0x32e12a80ca84db 0x1a063c0c7000d 0x54c00340c98192) (w 0x91e123800682a7 0x1a124c249000d 0x564003415582aa 0x5760ae800682b3)) (q (w 0x1a0afc25502bd 0x21c4003433d9132 0x138e4da800689a7 0x1a27cc8b5000d) (w 0x267400344fb90ba 0x140648e800689fb 0x1a281c981000d 0x9544e24509930a))) (q (q (w 0x145e49e80068a17 0x1a298ca7f000d 0xf5400345399522 0x150e508800687ab) (w 0x1a2b3c7fd000d 0x2da4003456b92c2 0x15f65c880068ae3 0x1a2c2cb8f000d)) (q (w 0x2024003458796fe 0x172e40f80068b83 0x1a2fbc971000d 0x24fc00345ff98de) (w 0x188e69780068c17 0x1a316ccf5000d 0x347c003464f9aa2 0x199668580068cb3)))) (q (q (q (w 0x1a348c2551559 0x12fc00346b7961a 0x1ae67018006897f 0x1a239c473000d) (w 0x135400346bd920e 0xaa6154800689ab 0x37ea26fc4df000d 0x66c00346cb84aa)) (q (w 0x1ba640e80068337 0x1a376ca3f000d 0xb0c00341ad835a 0x14612a80508587) (w 0x1a12ac7e7000d 0x2bbc00346ff8fca 0x4d609a80068e1b 0x1a0bfc17f000d))) (q (q (w 0x63400340a98152 0x28e0518006831b 0x1a052c0a5000d 0xc14003417b82f6) (w 0xdd61ba8006860b 0x1fea003c3f5000d 0x17cc31387d1071a 0x1974314833a87eb)) (q (w 0x167c2f280688c53 0x1c6e09c825e8e33 0x1b4c38ec06707d5 0x1e12391c3cd0e43) (w 0x11840a7853b1136 0x183c09684bb0a7a 0x23642e686d30882 0x1c8c06088df0e3a)))))) (q (q (q (q (q (w 0x53e02d8783054a 0x15b44a88bd70f09 0x14f425d853b08c2 0x1734369860f025a) (w 0x1e0c15288df0e3a 0x53c22b83c700b6 0x3345b8414f8efe 0x9a46508d21026e)) (q (w 0x91c47580b709f2 0x34840cd453b80ce 0x1b4c29d8707097e 0x91c1bb811d025a) (w 0x1ce40a7c77f029e 0x146467589748337 0x14660618c9c897f 0x14ac1408a4113f5))) (q (q (w 0x273c6548c690b56 0x14d62f9853512a2 0xebe21083df075d 0x82a259c4b30261) (w 0x1d6a165c2cb05c2 0x233a1b5c43706d6 0x2e2c3654437819a 0x18fc62686928a77)) (q (w 0x1e0a391c0c301c6 0x20a237ac7930dea 0x270c1e8885706e2 0x227c22c89390256) (w 0x1c9602d87390842 0x1c241dd80b10da9 0x1b52393c90b0b5a 0x1c9c3c78ac30e3a)))) (q (q (q (w 0x1cec4e180df093e 0x1c9637a87250eea 0x1faa393c90b0d41 0x1eb414c8d29047e) (w 0x154c3708cb30162 0x16ac2d6835f0776 0xe441ff8135188e 0x643a4830b0e4e)) (q (w 0xda439340b18e4a 0x643a487930162 0x7c40fa81f90e4a 0x2c615c81ed0366) (w 0x73a0d9c1ad007d 0xcd421841cf8272 0x1d3463c8c0709ae 0x30ec3bd803b0482))) (q (q (w 0x4fc5c285d104be 0x15420f6c70710be 0x191c35981ed054a 0x66442f80170076) (w 0x97c61d82430e9a 0x2e142e884d706c6 0x5e383871f027e 0x1dfa01dc2371529)) (q (w 0x2d820ccc5e500d2 0xd942a741ed8a7a 0xf94320895283e3 0x1c4409f81f083eb) (w 0xd5a0f8c1b518f6 0xabc32b41f9871e 0xd5e1878782866b 0x270c1ab4369932a))))) (q (q (q (q (w 0x5a1b4c36906af 0x24ec06080f1031e 0xba408e83690eee 0x160c3bc85f706ae) (w 0x5e38382c70ada 0x63e163830f0bed 0x1e0c0c7830f0365 0x1c1c1638017118a)) (q (w 0x8ec03285f6802f 0x1dd41638017168a 0xc9c3ba40178e0e 0x1dfc0a780171726) (w 0x162c4a38783058e 0x1ce40a7877f002e 0x162c4e48b2a802f 0x5c01d864f06ae))) (q (q (w 0x1ce40a782c70eea 0x4ac15440178efe 0x1962e6860e8077 0x1d220a7c25b0e92) (w 0x231c097418f854a 0x96c09c813d0ba2 0x83c693412f84be 0x6ce1ac87c88273)) (q (w 0x1e12154c0550f31 0x20cc3184017802e 0xd5e3ea8630864f 0x12cc11180810131) (w 0x9ea04cc1270262 0xd3c24f42238586 0x56e234815a86d3 0xb0c12a8b65093d)))) (q (q (q (w 0x1c2c38083e5848e 0x4ac1bb87008967 0xe5c26bc6c90e3a 0x25443e8856d0572) (w 0x1a845998709044e 0x153e4828700872f 0x135c65081b90e25 0x145c5be44d78d92)) (q (w 0xb1426b82a507ca 0x153c38386a10e02 0x19fc15d43e58532 0x2a5c2d245178a66) (w 0x1a8411385170372 0xc5c189870f0e06 0x135c5cc87128a2f 0x145c23085b30b4a))) (q (q (w 0x18441b2812b0882 0x89c1f28ca90be6 0xc4c38787030d42 0xdda28bc54f0e0e) (w 0x12ca299c7130fd6 0x1c0429984b9148a 0x89c1f2812b050e 0x1c1c18c87030d42)) (q (w 0x30407642878a9e 0x291425784b30666 0xf942f984a3080a 0x153c38386a1044e) (w 0x1c4c1e688308a67 0x128c23084d70a66 0xf9409582870a2e 0x153c38386a1044e)))))))) (q (q (q (q (q (q (q (w 0x12ec1e684d6850f 0x12ca26bc44108c2 0x6e4522840b0696 0x1c1c350822707ca) (w 0x135c1cb41b98a9e 0x4ac14381b90e26 0x89c1f285f30c22 0xa1e2a787070d42)) (q (w 0x12cc33583190971 0x29142a385770372 0x11bc26b868f0e26 0xa1c3e886270b66) (w 0x32a430883650256 0x1a8411385f307ca 0x1c0c387854f0e0e 0x89c23483368373))) (q (q (w 0x1c22143c1b90e12 0x1c0218cc1b9061e 0x89c3108b330b0e 0x89e18c81b90e12) (w 0xc6659a84610ddd 0x1b2409381f50e25 0x150c38041f58e3a 0xa1c383814503ea)) (q (w 0x6e438482270e2e 0x3040908704828b 0x51409187148373 0x71c0ac833c8247) (w 0x22a0a2c4fd09f6 0x1a34190408b879a 0x12bc218872a83eb 0x7bc39542278ade)))) (q (q (q (w 0x19d40fa41ef9482 0x5644e9861883eb 0xa1e09d82bf0ac6 0x189c315843308e1) (w 0xd2e2b683a4866f 0x1b1c30d83711aa5 0x163c6e2436588b2 0xdc661088330b2a)) (q (w 0xe5e30c8a170c35 0xe9634983bf0875 0x19742bc846f0715 0xf9632c81228717) (w 0x4f40978859189d 0x97c2e882410486 0x348439c412f84b6 0x278c112884105ca))) (q (q (w 0x102e4758122844b 0x4ec06081210df2 0x89648b8775044a 0x1ce2205c0c10815) (w 0x102c2f583ef0a62 0x89448b87750242 0x258c36942258df2 0x1dfc30f853d077a)) (q (w 0x1a7c36943bd844a 0x1ce2205c2bf040e 0x30420544319c1a 0xef4159813b0556) (w 0x1ce21dec1230eea 0x894589440b80b6 0xef422087750242 0x81421843bd8816))))) (q (q (q (q (w 0x21c6e285fd0c62 0x2bf424182df044a 0x8940438d0f06ce 0x1dd21b3c5fd077a) (w 0x8943bf89171972 0x223c3ba44318882 0x10c430b853d122e 0x1dfc1b387850ade)) (q (w 0x10c60438779044a 0x1dfc1b387df0f09 0xae40438779044a 0xe5a1b3c4310be2) (w 0xb94114880f0c02 0x8941b3813b1af6 0xd4424f4225877a 0xafc10343518ae2))) (q (q (w 0xacc38e86d306cf 0x1c821cbc2250556 0x8961cb822512c6 0xc121cbc9e70b85) (w 0x6c409142b5856a 0xc1616183688363 0xb220aac1550245 0x348424f42c9876e)) (q (w 0x99e2ed8266877b 0x18b2218c5ed0245 0x2d8c3c344338cca 0x120e04487c28877) (w 0x12ce1728b0b0261 0xcc25cc4931019 0x2a1c5f18c5a8067 0x18c43018b45122a)))) (q (q (q (w 0x25fa26bc583059a 0xa242598329082a 0x1cec09186310bb6 0x160c1668b45175e) (w 0x145425c80330f0e 0xa0454e403389ae 0x12442458c5a8503 0x122e1c684dc882b)) (q (w 0x702058c0b11a75 0x106e20d800b05f6 0x1b02248c0190e71 0x16cc25344b380b6) (w 0x118420d86c0894f 0x32c1fd8441094a 0xd4c1a682fd05f2 0xb9220dc121068e))) (q (q (w 0xe3c091803f0b7a 0x4ec25986c50742 0xfc091438f8d56 0x106c1c786b9050e) (w 0x12cc36282f90742 0xa1e35580190d76 0x2d8c011c6f90045 0xbe41d08a250d76)) (q (w 0xd341a982870eb6 0x1aea1c7c6ab068e 0x4ec25f89f30046 0xa1c3ad838f0196) (w 0xd1c1a9834d05f2 0xdaa011c3a10d56 0x120420a4287872a 0xd4e1a28438869b)))))) (q (q (q (q (q (w 0x36c21b5c5fd1b31 0x14bc2c0438f848e 0x10562978852872b 0x8f220dc52d1549) (w 0x7cc0f7423d87a2 0x7ce2bb847883df 0xa1218ec31d0715 0x76413342858986)) (q (w 0x48a0ecc5db09f2 0x8a409142678a3e 0x8ae11581228453 0x48a116c22d0245) (w 0x874091414d829a 0x8d611a8122843b 0x48a11bc2370245 0x146c091438b8a3a))) (q (q (w 0x11e628881228873 0x48a259c5150245 0x88409142398472 0x87e10f81228443) (w 0x48a0d1c1a30245 0x1b4091406f80de 0x54e0a9812280db 0x48a0b8c1710245)) (q (w 0x5d4091417382e6 0x5e60bc812282eb 0x48a0a8c1510245 0x5dc091415782ae) (w 0x6a60d4812282ef 0x48a0d3c1a70245 0x62c0c24123835e 0x61e0c58186830b)))) (q (q (q (w 0x57a0b0c18b02c1 0x62c294415f8316 0x12e60c58526835f 0x1a20c5c18b0a45) (w 0x14bc23140698b3e 0x77e29681de88c7 0x32a225fc2c3093d 0xd320e7c2a3039e)) (q (w 0x1b040e084611666 0x8c1a382fd05f6 0xd1e0aa84e885fb 0x139427481e302bd) (w 0x137611b812289af 0x7e2272c1790a0d 0x218412f41f9858e 0x17344774297852e))) (q (q (w 0x14f430a860f0882 0xa5e14b813709d6 0xd1a0c2c2010309 0x5e413d44f98872) (w 0x8a283c2c509fb 0x121c3574511861e 0x110401182a5108a 0x145617c80cb07fa)) (q (w 0x21143578cdf0d81 0xff41fc82a50882 0xbe401185150196 0xfe611b82ea8197) (w 0x97c360813f058a 0xb1436043fd8742 0x83463b82368a2b 0xe841fe829905d2))))) (q (q (q (q (w 0x16ec27543fd8a2a 0x8dc11884d702be 0x32a44e386ae8463 0x13a4275853d0b72) (w 0xba414c825f026e 0x14541fe86a90462 0xe8401182ff05f2 0x274a118c0c10256)) (q (w 0x337c30986a90a7a 0x1b042e6813707fa 0x211435788df159a 0x12c425680c1054a) (w 0xbe406582310882 0x144436240cb8046 0x99c2f440cb8196 0x99e21b80ee8463))) (q (q (w 0xff6166849b133d 0xbb404e83790b35 0xf3402c812d0976 0x1ac03380130472) (w 0x8e624083a104ce 0x108408f87ef0025 0x1392009c3a10472 0xe8425982ff05f6)) (q (w 0x1afa133c6c10473 0xa2c20c83d914f2 0x3282145cbdf062e 0x33041df83430db6) (w 0xcec592828b1212 0x2c5c0b586c109fe 0x40435282ef062e 0x8c13386c30986)))) (q (q (q (w 0x134a011c2fd0d76 0x23ac07780b7019a 0x1b04011806b0196 0x40608e83768047) (w 0x32c36083a10046 0x99e6608c808047 0x2622011c0230d51 0xbee2a582ef889e)) (q (w 0x1ac080c1010d79 0xbfc065802309f2 0x8e36083a105f2 0xbe601387e105f9) (w 0x1d4115806f0139 0x4a60948cc280eb 0x8861168221038d 0x2872115c17912d9))) (q (q (w 0x15434a422d87be 0x1562728d210652 0xbf611b84390b8d 0x304c3e4856d06ad) (w 0x175c3c082ff8e9e 0x381449143298982 0x54417f43578dbe 0xe0427685d70982)) (q (w 0x1e043d58349068a 0x1f0422b8309045a 0x109c1bd836f05fa 0x1b7c702884685ff) (w 0x177405b832900f2 0x1f0422b8309045a 0x109c1bd836f05fa 0x68c0a889ba8653))))))) (q (q (q (q (q (q (w 0xc243d5832909d6 0x68e17f842706f6 0xafc3e484db0229 0x2ae05680ab138e) (w 0x8c3e083e307f6 0x1bc03685570aca 0x8d41e4809d06fa 0xc241168781025a)) (q (w 0xbf217fc42708ae 0xdf217ec3c70aae 0x68e18484570346 0xd240d18d5706ad) (w 0x8b43c087ab062e 0xbf43e084570612 0xc5c1ab41a3884e 0x15844d882ff0f56))) (q (q (w 0x1e0417e87c10346 0x1eac22b8309045a 0x4b428041a3884e 0x4b4055802285fb) (w 0x1e0426b85dd00a2 0x9433e40ab845a 0x26a43e44027804e 0x9c04e89c7041a)) (q (w 0x348409682fd0156 0xd5c21387ab0e8e 0x26c42b287c10972 0xc5c29e855706da) (w 0x1eac0d1874700b6 0x115c184822d0f02 0xb403d4027884e 0x1774015807a813b)))) (q (q (q (w 0xcf2015c09d09d6 0xac0f081e50e3a 0xd5c3e083c706fa 0x1eac3a383170dbe) (w 0x115c184822d0f02 0x61a015c027084e 0xba4028827d0a16 0x177411d83770d96)) (q (w 0x13b427584b90bbe 0x1ee096805b084e 0x348403d815f05f9 0xf2403b837d00f2) (w 0x68c3a380270056 0x9e21384570612 0x2192015c68902d9 0x191c34986890756))) (q (q (w 0x1de031805d06aa 0x1d1a03ccd4b04f5 0x1d7c319407b835a 0x1543a3409d8c6a) (w 0xd1423c83810aca 0x6ca055c4c70692 0x14f421381a3938e 0x1e0434887c706fa)) (q (w 0x109c22b8309045a 0x7840af41b3804e 0x131c0d9837b09d6 0x8b421380270156) (w 0x13aa0d9c4570612 0x68a0f2c37b005a 0x6cc0f2837d0a7a 0x1e0434887c7098e))))) (q (q (q (q (w 0x109c22b8309045a 0x85c53441a3804e 0x355c1b686df09d6 0xd4c3e084c70346) (w 0x8b4055806b0692 0x109c01384570612 0x784016815e8157 0x1ea016c4eb06fa)) (q (w 0x9e21380270156 0x9e415c85df0285 0x5e408880cd04f6 0x4460ab81a88157) (w 0x9ea0a1c4510129 0x2a8a0afc17701c2 0x3b41218c790082 0x1ac09f8b85028e))) (q (q (w 0x85406081a391e2 0x1e3c3c58751144e 0x10c07641b3827e 0xb1c175403d807a) (w 0x1e1c5a1878e83c3 0x131c0ab88ca83cb 0xb1c1b4415788f2 0x8b6186890e842b)) (q (w 0x24c217ec3df169d 0x71a17fc0470096 0xa740734309843a 0x9d40d581a881cf) (w 0x25443c6899a8357 0x130c4a186270fea 0x11a418f43298be6 0x6061c98180863f)))) (q (q (q (w 0x9da1a4ce1b083d 0x304163825b047e 0x5c21abc0df0532 0xe3c08e80cd119a) (w 0xabc1bb84e30262 0x7e21abc73b06ae 0x7e61ab873b0066 0xabc0988171071d)) (q (w 0x18144168ab486af 0x2a0c166848d01ba 0xff2006c00d151a 0xda606680dd9506) (w 0x3763a480df01b9 0x5cc1f782ff034d 0x924011861b075a 0x9b413280c90bb6))) (q (q (w 0xbfe11b813b0152 0xd221b6c71d0dc5 0x5d46aa43498302 0x4ec30c436f8966) (w 0x26e04d84a086f3 0x2c00780110025 0x2762009c45b08a6 0x554276437b88fa)) (q (w 0x17bc5fa437d8872 0x694145438188fe 0x13fc58b816b0676 0xe621c7c4c3062e) (w 0x21f40fd43938842 0xdd20fdc583150e 0x5444584375825a 0x181404a8591038e)))))) (q (q (q (q (q (w 0x131c319819d0c6a 0x5fe096817e82a3 0x172c71181d90c5d 0x16c41c085ef073a) (w 0x67623f83df0842 0x16c431a839d0701 0x76623f83df0842 0x50a1c0c23505d5)) (q (w 0x17bc2e583f7176a 0xf7c21085b10726 0x9bc20180948287 0x8ac2ed8c3c812b) (w 0x1c60b980708727 0x44007800b0045 0x2a007c3c10017 0x462fc86b512ae))) (q (q (w 0x420b9c4210256 0x14645bc40118842 0xe663e685d307b2 0xeb638e81290dc1) (w 0x78c0d843e38e92 0x54c13441dd83ba 0x5dc07086fe83c7 0xff60e6879a87f7)) (q (w 0x69c09181550a41 0x2f5459884168247 0x100e31986350bb2 0x2a20bc167132d) (w 0x27a20ccba5091a 0x7dc62b40138026 0xc261148308886f 0x114e31982e90c0a)))) (q (q (q (w 0x14940418a2b0015 0x2f407540838276 0xf1c00540bd84b6 0x2e742eb81fb0822) (w 0x4a0fdc0fd08fe 0x11e40a8401388fe 0x8842af415184de 0x121c47c87d315b6)) (q (w 0x3f607e84b30b06 0xb6c040821f0415 0x21da0bac59102ea 0x87e0dd82d71b46) (w 0x9dc31b82ad04e1 0x17a10fc21f04f6 0x176c10f405f8636 0x80e1018186843f))) (q (q (w 0x176c40185e10029 0x27200acae501be 0x924303409d859a 0x16b40d78c8a8443) (w 0xeec38c890b110a 0x80a0d7c5e5042e 0x2e42034203809e 0x85e16c87488173)) (q (w 0x15e64280570309 0x61630881d50c19 0xe820eac3850d99 0x1da036c06d00de) (w 0x1154005406f8a7e 0x328c029841e80ef 0xd3c12381e28493 0x874166825083c7))))) (q (q (q (q (w 0x12c09142518452 0x48a156c32b1946 0xab420f8249008e 0x31641e9834a8493) (w 0x11c091820d046a 0xc9420f8053009a 0x852023c3df0bca 0x1361238357091e)) (q (w 0x19c37081270125 0x25c195833b0096 0x12e3c983b70622 0x12c20f80cd11c9) (w 0x94457f83df0f26 0x14e187873a8097 0xcc43c7404b8096 0x12e57f804b042b))) (q (q (w 0x178c20f80b304a5 0x215426482c1073a 0xf7c2fe852513ea 0x213c10d887a8167) (w 0x1e4c3dc81210266 0xdfc39a862107fe 0x854029804b0166 0x100a025c04b0166)) (q (w 0x18840258421142a 0x37c10f82768097 0x12e0258215858e 0x27c15a83ef0869) (w 0x20e1ef808315fe 0xa6409b815503b5 0x31c12586e904d2 0x48c040818883b7)))) (q (q (q (w 0x8d409382490126 0x19c23a86e106fe 0x1bbc216844b00b2 0xedc090884f0956) (w 0xffc2f287930f72 0x20c0ce83df0c42 0x1482049c04b0e6a 0x6a429e80290012)) (q (w 0x15b410285a9034e 0x1c3428481310c6e 0xe84064815304da 0xab4124841f01ae) (w 0xb341ef85e504a2 0xc442e588d68013 0x1c346ac81308053 0xe8406481530afa))) (q (q (w 0x2b24014841f01ae 0xf7c1db8009008e 0xa60258083033a 0x241dd856b0da9) (w 0xa640f24009833a 0x3241808585061a 0x2fc56483a10bfe 0x24c01481db0012)) (q (w 0x12c041819d07be 0x49c43c84a68013 0x1b741c18475046a 0x2c3c599894510c6) (w 0x1e3c3e182cd0242 0x18841ff80090f62 0x13439a8083033a 0x49466540098096))))))))) (q (q (q (q (q (q (q (q (w 0x26c02987488053 0x111c03740478012 0x23640a7824306ba 0x63c06088df01da) (w 0xffc3a284130e92 0xc4440380cd0e6a 0x108441e80130b62 0x4e023800907be)) (q (w 0x52023c3550671 0x4e0098009058e 0x112c32881bf08e9 0x213c255842d0882) (w 0xffc3dc818d0242 0x32fc1db87350c42 0x2f0404d8013076e 0xb8a00ac3df0012))) (q (q (w 0x8d409381750262 0xeec377404b859a 0x5436a8067023e 0x24009804b07be) (w 0x1e3c58787c2802b 0x26c02580150dba 0x78a00ac0130012 0x1f8437f82390192)) (q (w 0x52025c17907f6 0x24009804b0286 0x341b488e48013 0x2f1c08d40138c42) (w 0x5604b832d0656 0x18cc2f8883f0025 0x7e400487f1059a 0xcd44e8404b8012)))) (q (q (q (w 0x12e0258009046e 0x7ea026c10b03b1 0x201c008804d0966 0x2bfa004c0090096) (w 0x19aa025c7490166 0x2ec220864504fe 0x33424480ed1306 0x6c2708139083e)) (q (w 0x17c1db806b0622 0xf7c3a2873f1106 0x1cec00486f10e6a 0x484270401b8096) (w 0x241ef804b876e 0x13404d87c2809b 0x26c3c9404d8036 0x1cec187801b009a))) (q (q (w 0x220c18881c08037 0x136004801b07be 0x6c0268a670f85 0x1345338792809b) (w 0x131c14b404d8036 0x1be187804c80bf 0x1e1a041c2150035 0xc0415289e500be)) (q (w 0xf7c20f83111122 0x1bc004878f009a 0x6e00d80df0106 0xc3c00d87f10025) (w 0x3600680dc8027 0x27440de80150381 0x126c2018cdf0c06 0x5616386350b12))))) (q (q (q (q (w 0x4e00d801303f1 0xdac1ef804b0f85 0x3400483ff007e 0x18841ff803f06d6) (w 0x1d12006c0130012 0x52a00dc00d056e 0x2c3c0ea404b8caa 0x4c4e882af14ea)) (q (w 0x4c2a1801b001a 0x1674002400d8e76 0x4c2a1800c8037 0x3b405b892c801b) (w 0x24448806b0602 0x16c41888807019a 0x32a004c493001a 0x3052006c34f104e))) (q (q (w 0x2b74427401382f2 0x17e162815e809b 0x270a037c3c50015 0x2fdc45e408382e2) (w 0xc1c1c44093847e 0x1ac409e841b0d0e 0xa740f88c7b1092 0x17cc0da82410e22)) (q (w 0xbf204dc4430892 0x139a059c6cb00a2 0x11343e340bf88f2 0x35e1c585e88197) (w 0x108c5718b8b0165 0x2a059c08707be 0x2ca06ec3c30792 0x24143a340b38882)))) (q (q (q (w 0xf441bd800a8217 0x14ec1fb411b887e 0x4e60db8d4c8247 0x18c20a1c2a30e35) (w 0x9dc13d85db1b4e 0x2cc6f087908297 0x5d6010830682bf 0x5c40e389c316ad)) (q (w 0x283c13d85db049a 0x1d1c0c4c2c501be 0x94017418d8882 0x270c57a89ff03ba) (w 0x340bc81710a42 0x37c507805f04f6 0x11043a3800d858a 0x96059815f031a))) (q (q (w 0xbe36f8e0507d5 0x34840b8889304f5 0x3043c881210e8e 0x944f1884102be) (w 0x1e4406580b30882 0x16c3a340258166 0x318c3fc890c8167 0xfdc0918051083a)) (q (w 0xf7c24b84411716 0xeba028c0250842 0x142091c47708fa 0x442028c0250902) (w 0x14141918023181e 0x5e427282910fc2 0x2ba088c479098e 0x9402884810882)))))) (q (q (q (q (q (w 0x963e0812110f6 0x1e42006c1890019 0x20c1724025804a 0x37c162805184f6) (w 0x52057c2370107 0x178446a87c90926 0x1d1c05787c7141e 0x48447580250f22)) (q (w 0x5608580c10f22 0x7042f0820304f9 0x48c08d4025812e 0x462085c42108b2) (w 0x7bc0cb4025804a 0x5a4667411b82d2 0x108c00a415f9076 0x179a00ac0150bd6))) (q (q (w 0x241439f41698316 0x24143a541898f12 0x6764828744831b 0x11f409184570015) (w 0x6a402281b08247 0x1eac34880ca808b 0x1e043e487c10112 0x105c4d040cb802a)) (q (w 0x11a0d3c3170ade 0x237c566824302ea 0x11e22786930d0a 0x543c081a70f55) (w 0x5e403c41b58f92 0x1f1c16281b502ae 0x15203cc7910166 0x353428281bb0b26)))) (q (q (q (w 0x156263847902f2 0x1e63e080cb00f1 0x9d40dac23f11bd 0x2cc3e382c5036f) (w 0x1e7c65987ab02f2 0x32c3c8874700f2 0x543c087c90f82 0x1eac044879080f3)) (q (w 0x543c086910166 0x6ee0608df08197 0x6ec36d813d1599 0x111c2278343027b) (w 0x1f043e48391037b 0x1da43da80150f02 0x1f043e480cb0f8e 0x32c3e3407980f2))) (q (q (w 0xaea065c7c90f82 0x1f445bc80c301ce 0x6fe33b867b0946 0x32a0eac40501d9) (w 0x1e603c87c9108a 0x1e603c82a50195 0x11b43e884a3199d 0x1d1c48089468197)) (q (w 0xedc22087e90a7a 0x48443d80b30f22 0x1f043e380b30f22 0x9c6bc41d980f2) (w 0x2541c989e50f3e 0x7643e0844d0f22 0x1d1c1528079058e 0x7620edc7ab03b2))))) (q (q (q (q (w 0x1e420edc1db0a1e 0x3d20eec7c1056e 0x1fe4412811701aa 0x18cc30284d9092e) (w 0x13bc31a83a3058e 0x7640ed81dd058e 0x774243874700f2 0x2fa03cc07903b2)) (q (w 0x6ec1fc40bf898e 0x23943fc8747058a 0x8dc02840f580f2 0x1f240da8be0822f) (w 0x1f1c226812111ce 0xb140668079022e 0x543c080f50e8e 0x133401741179bc2))) (q (q (w 0x30442386de805f 0x9c131879e8377 0x6ec0458a031a4a 0xfe4035802f096a) (w 0x1e443fc80b30f8e 0xb140668079022e 0x6a2013c0f50e8e 0x2fa46c0402f82f2)) (q (w 0x1e636885bf0b8e 0xbca07ac1791181 0x14143ee82a90bae 0x45e0bc82d9182a) (w 0x20aa0ddc9b91459 0x270a0ecc21d05c2 0x76e17382eb043a 0xb6449b826f0119)))) (q (q (q (w 0x61e0c38cec811b 0x1f2a0eec0b30f8d 0x1e0c3e187ad0112 0x8a42b441e3810e) (w 0x78a0f2c1b109ce 0x9c00a82c910c6 0x7be08e8d2d03c7 0x9c00a882f0449)) (q (w 0x34b408e82c90e96 0x22436a41ef83de 0x1b4c36e86d90dc6 0x176c1a2877283f3) (w 0x5c410582750b2e 0xb9402889c30212 0x35c47182c503b2 0x4746ed811d010e))) (q (q (w 0x2202084c2c9004e 0x4240f141d980ce 0xeec5bd4109823a 0x1e3c3c4877500ce) (w 0x21c0fc81ef0212 0x1e12084c015004e 0x49c08441e391aa 0x78e0f187828213)) (q (w 0x11a456b85b70f85 0x540f18027010e 0x69c39d41e3951e 0x54428822483df) (w 0x23a40fc41fb804e 0x21c0fd87451b3e 0x9c00a822508d2 0x76a0fcc74b0242))))))) (q (q (q (q (q (q (w 0x7e40edc2c511d6 0x7e608480c10242 0x76e06081db0e75 0x47c36a8d9f0e75) (w 0x42608481f903b6 0x10020edc12103c6 0x1e543c4877503de 0x5408481db0f1e)) (q (w 0x27a084c027010e 0xedc57383b711c6 0x4340a5409f8e8a 0x337c1638dd905ba) (w 0x42404f85fd010e 0x52a04fc121004e 0x21c1638dd91126 0x47416e414b804e))) (q (q (w 0x27c060873b0296 0x54233409f8212 0x27c20687448297 0x21c0e287ac83b7) (w 0x49c37d833a83c7 0xc5c254846113b6 0x78c1db82b7058e 0x9c08483310242)) (q (w 0x52e04f814b03b6 0xc9a0edc2cd0701 0x1254117828d0b32 0x276c17582070a16) (w 0x33466941e392d2 0xc5c1638d150c6a 0x1cec043878908c2 0x9c08480150eea)))) (q (q (q (w 0x1ac14741ef8296 0x2c5453680f105ea 0x1e2418b80c10ea2 0x543ba81ef010e) (w 0x78a0f7c14b004e 0x47408f86d5058e 0x27c0a5873b03de 0x27e01380870212)) (q (w 0x33c36d863f0889 0x9a084c13301a2 0x1e0a04fc09f122e 0x5dc1044133844a) (w 0x8a0f1c0230297 0xb246b440db81b6 0xe8c5d541ef8dba 0x7e63a58a15104a))) (q (q (w 0x9c00a830f0265 0x7ec48b877483f7 0x27a00ac027002a 0x23ac0fdc0270462) (w 0x1cea101c1210182 0x80c0138205922e 0x245c1018788840f 0x2b3a105c027010e)) (q (w 0x9ec2ed8d2105be 0x282c4d7816704f2 0x47407788e9019a 0x1ac1038b6312ca) (w 0x27c013801503f6 0x856105801508d2 0x3ba10dcb330f41 0x1ac4d781671816))))) (q (q (q (q (w 0x9c5b1821b0242 0x7ec2348207013e 0x8561058215002a 0x59c0608c0b01d9) (w 0x245c5b18787135e 0x541058207013e 0x9c10a81fb00d6 0x3bc57685c48417)) (q (w 0x9ec13a80cd049a 0x245c3c44215942a 0x245c21d421b810e 0x81c10a809e843b) (w 0x1ac4d781670416 0x86c10e801503f6 0x56013809f0406 0x13da013c6db0055))) (q (q (w 0x21f4419402b83ee 0x13204fcba50b12 0x734514404d928a 0xcec01e80d2839b) (w 0x22f41aa846901da 0xedc453825b0486 0x864178403d8c9a 0xd5466389ed024a)) (q (w 0xf9c347803d0176 0x190c667866f106e 0x229c333866b0cda 0xe410c85ae807b) (w 0xedc190800509a2 0x34e31e868d0ce2 0x11a43a480ab0f59 0xf82055c0150032)))) (q (q (q (w 0x96400e88a701a6 0xf72069c25b0176 0x194c26285d5085e 0x10bc53741fb8292) (w 0x133c2d785d50432 0x10c01c830309a2 0x34c02e89ed0676 0x7405d81fb114e)) (q (w 0x17ec120825904b6 0x189201cc3b7007a 0x6fa069c57508d6 0x238405588690892) (w 0x17ec069803908d2 0xe61db88a7007a 0x191c1f082d50685 0x96c05d8259003a))) (q (q (w 0x27b42688cd8803b 0x17cc12c801d00ba 0x223c232846b0b9a 0xe42bb8361095e) (w 0x1dda01cc3b7114e 0x2ee3bc873900aa 0xedc01c88b7195d 0x19ac090804c8073)) (q (w 0x844f6404d914e 0xa6c02640d380c6 0x15dc1db803907fa 0x194c345832083f7) (w 0x80e2a9814906c6 0x80c16a84d103e9 0x11ac2e6825d01a6 0x1341b084af08ca)))))) (q (q (q (q (q (w 0xedc1fe88a70156 0x333a069c281111e 0x34c2f989cf095e 0xe41fe81fb0502) (w 0x141a01cc0c1076e 0x2ac3bf80d381be 0xe43d4874511aa 0x15608880548073)) (q (w 0x1e1201cc6f10071 0xc3c3e5869101a6 0xe601c874b0f5e 0x2ae18d805d0675) (w 0x249464984650039 0x89c01e85fb0482 0xedc055856f0f4e 0x74140804c803b))) (q (q (w 0xedc2b782270f4e 0x342208b8c803b 0xfb201ec0150bca 0x34d44a184f30d4e) (w 0x1a3c14d82a10666 0x48450981b901e2 0xf41d883a90182 0x235448487c30efe)) (q (w 0x168c378801d0e8a 0x21ec220800c803b 0x543e285e50242 0x643c2400d8f96) (w 0xc3c00a87cb001a 0x3601c801d0e96 0x7600a80d307b5 0x1e1c00e8a370f25)))) (q (q (q (w 0x1e543a8878b00aa 0x1e24006873b0f1e 0x41c138401d801a 0x269c13d846102ce) (w 0x15bc1628a0f01be 0x1e3c00a83db0073 0x69c01c8774807b 0xe401e87928073)) (q (w 0x1cec3ca801d0f1e 0xacc1b3400d801a 0x70200ec9630556 0x3784006403987be) (w 0x1944056843c807b 0x270c0e3830116ae 0xa4c0408891096e 0x45408c83110646))) (q (q (w 0xf7c26382c50072 0x59c049403987b6 0x37e409b825d032a 0xf6c01c8461069a) (w 0x304076873b019a 0x1e1c263801500d6 0x1e240d786d50366 0x546ed811d0f1e)) (q (w 0xf43ca800d0f26 0x11840af87428073 0x33414d82c5004a 0x336c076812f023a) (w 0x13bc03580c111d6 0xf6c535878b0e76 0x1e543c98039002a 0x96006803d0f1e))))) (q (q (q (q (w 0x77c667820f07d1 0x143c1ac80e7088e 0xa5453580c1196a 0xe603585f30282) (w 0x34ea026c78f0f16 0x92049c20f07d2 0x3401e8795009a 0x3c40318108801b)) (q (w 0x9645380c111ca 0x1ce201ec3d70f59 0x1e0c53380150012 0x244278461004a) (w 0x48400a86f1001a 0x94197877e804b 0xc3c00a800d0012 0x1e4c0da822a804b))) (q (q (w 0x1cec00a800907b6 0x1360128789001a 0x2ae18983ab1109 0x1e2c056c1bd0a1d) (w 0x2ac1ed87930ea2 0x340048775009a 0x13600a80250f1e 0xb1c06082a50179)) (q (w 0x5400483db0f26 0x2f8461840bd8e76 0x183a083c23f0ba6 0x246c3b5833b0b42) (w 0x41c12d80e301d2 0x1b5411a82ed0532 0x1e4c39d83171702 0x1e3c004877507b6)))) (q (q (q (w 0x1f6a071c11d002a 0x2f2074c3170dee 0x94006804d01c6 0x143c2238046817b) (w 0xc5c05e82d10156 0x1dd41ed8793009a 0x943c7878b0ea2 0x179400680090852)) (q (w 0x8f4366400d802a 0x2572012c42100b6 0x13644f80250602 0x2f600684970dea) (w 0x2f4071c40b0f05 0xc4449840bd801a 0xc040768891019a 0x10844a6889f016e))) (q (q (w 0xa94382410980d6 0x15451041118182 0x29043df87fa80ab 0xfd40f98ccf12a2) (w 0x143c0738545088e 0xa542f980c106b2 0x50624b81158be6 0x6240a080d30e95)) (q (w 0xd3c09c40d3892e 0x55c2638479047e 0x1dc451081791736 0x182406987350eb2) (w 0x1d3451b80ba81a7 0x2f400680d30f0a 0x63405e80390177 0xe43c240d3801a)))))))) (q (q (q (q (q (q (q (w 0xe605e80bb01a6 0x2ee29683590f79 0x97a01cc0bd0072 0x1bd205ec1cb03a6) (w 0x38c38e8497004a 0x73405e4025801a 0x34e02d874a817b 0x44208ac5a30229)) (q (w 0x44624b81150ee2 0x9ec13b809704e1 0x1d2c50a80df0232 0x444240811d09de) (w 0x125c01281150f0a 0x2f2012c039001a 0x104c01240398ade 0x240ff8782804b))) (q (q (w 0xe4c39c4097802a 0xb205ec0150012 0x22ec06e8c6508ae 0x131c26c809d012a) (w 0x1ce416c84cd005b 0x1ddc06681990da6 0x23ac4f080ed023a 0x25c00480bd00d6)) (q (w 0x940068487002a 0x9400487790182 0x297439c4095802a 0x25e00a80090f06) (w 0x3b403383810da5 0x2eac1d18825019a 0x54004812b059a 0xa9409740bd89de)))) (q (q (q (w 0x3404b80bd0286 0x94004874d0ef6 0x960608015012a 0x19c14c8b7d0dc1) (w 0x8fc12680ed04b6 0xb1427e8275019a 0xffc01e874902f2 0x25600a80250032)) (q (w 0x96c6d285cd0161 0x37d431f4097802a 0xa6c2a440bd8cb6 0x12f404b80ff01ee) (w 0x33c05e80150616 0x1ac47587bb01da 0x643e58391012a 0x94185800d092e))) (q (q (w 0x643e54097802a 0x189c1408cce81bb 0x17442e4825b0162 0x3742b7874f0072) (w 0x3424b84bd012e 0x75201cc015004a 0x1a4c0df804706aa 0x291412d85450486)) (q (w 0xa941c888451952 0x1d64023c3b50196 0xc2204bc0e70f5e 0xb1413a82e3049a) (w 0x11e07380468163 0xb14058839b04e9 0x1d2c06fc1790256 0x11c02a873481ef))))) (q (q (q (q (w 0x11e304809701ee 0x5e409582990161 0x11c3d287411486 0x29ac05640478c12) (w 0x11c05d80558156 0xed43538cce808f 0x329204bc0e718e2 0x174414a8c130ee2)) (q (w 0x143c22784470b9a 0x2224073809711be 0x3401c8047062e 0xb201cc0c1004a) (w 0x51c5514047890e 0x133402387a1027e 0x1b8406680cf042e 0x6bc076811d0e92))) (q (q (w 0x25403588eb0f76 0x641ff800d007a 0x54012830b0072 0x125c3f981da808f) (w 0x1a0204ac0150032 0x25437040978ada 0x5400c83171702 0x20403f8186812b)) (q (w 0x85c23081191ada 0x4741d980cd0732 0x23ac3a4888501da 0x1b8404a806b0156) (w 0x11c27783171702 0x12f401c8019001a 0x30400a80250616 0x20638e86cc808f)))) (q (q (q (w 0xe4c04ac71d0db1 0xb340a840ad8102 0x14fc39f873d090e 0x8d40f0818f029e) (w 0x11c00c80ad025a 0x3401c8015004a 0x196032825a815b 0x290a056c0c10159)) (q (w 0x23ac02a86eb01fe 0x6402380ad0182 0x237a02ac025002a 0x2c636680ad820e) (w 0xb340fc80cd01d1 0x9402a84ef0c42 0x7e2074c00d0072 0x78407440f7819a))) (q (q (w 0xe4058812d046a 0xc5c5c0800d008e 0x9a058c02500aa 0xe7c4cb402781ca) (w 0xa542d085a704fe 0x30bc2fa845f12f6 0x2ac44283b30732 0x22240588a6b02ca)) (q (w 0x11c02a831717be 0x125c01280390c42 0x16c3a24025801a 0x1f4424589ce8073) (w 0x6740064047999e 0x37c3a24055804a 0x9400680c10f52 0x101424c86928163)))))) (q (q (q (q (q (w 0x199c06584a308de 0x9bc016808c81bf 0x37c3e28825090e 0x33c3ce80bd058a) (w 0x3b408e81a3019a 0x23ac3dd80e70286 0x1f0c3a2806b0f52 0x1d943d880150032)) (q (w 0x1543bf80b10182 0x1dfa016c025001a 0x36012800d033a 0x250c40b86a7139d) (w 0xc746608499076a 0x1d1202ac0e7062e 0x5400c87c3015a 0x2b60608054811b))) (q (q (w 0x1f0c056808d0f89 0x1ec43b2800d0032 0x3600a802d004a 0xafc22a806f0465) (w 0x960938ac31a7a 0xb609283b90631 0xa400ec01d0d99 0x1be39d87490182)) (q (w 0x2362cf81730335 0x1de2037c00d00de 0x1d2a058c7af0012 0x1eb205ec7390012) (w 0x177c0e140df815e 0x13740d482f90522 0x3960bc84b3046e 0x37e037800d01be)))) (q (q (q (w 0x13744b280591c31 0x5e400684b30f06 0x5403780df007a 0x1be02d87ac80b3) (w 0x2a06fc9050f09 0x243c140e986a6 0x3d43a440ff8f96 0x3d600a83ff007a)) (q (w 0x41e3a482370759 0x12cc00c80f50f26 0x16400683ff007a 0xaa417940f5802a) (w 0x14143ee85d7042e 0x160c3a481790026 0xffc01e84b30f96 0x16400c80f5002a))) (q (q (w 0x3784009c015001a 0x1e24037873e80b3 0xc444c5405980b2 0xc040ca889102ce) (w 0x15546a48cef026e 0x336c0d1406f80d6 0x1e1c07aca6b0182 0x3403786e51bc2)) (q (w 0x38a02cc0590026 0x16600980590212 0x1640098de10f25 0x3402c878302e6) (w 0x1be6f0879480b3 0x1c74370823b07c5 0x640068de10f26 0x4e00a80590026))))) (q (q (q (q (w 0x3943ba405980a6 0x3402c88d50f12 0x31ec02341098026 0x1ac0e7813f0ab6) (w 0x290467d81968223 0x26c13f41158be6 0x4540e78a6b008e 0x4dc0f6409b80d6)) (q (w 0x11c3c38c7b0e22 0x1ac08a81cf0222 0x4c2cf809b0f12 0x26e0848413001a) (w 0x426006859f0335 0x1ce408cc1730019 0x4a404a41258136 0x34084823701ca))) (q (q (w 0x175204dc1250136 0x7c435684c5011e 0x11c12080e704fe 0x4540e785f30222) (w 0x342cf841300d6 0x11a047c09b0026 0x22a023c3b501ce 0xa9404088450882)) (q (w 0x30402384a308c2 0x342cf80590e82 0x5e40db40598026 0x20616287f70f12) (w 0x26e29786fd0f15 0x204023c0c1008d 0x23c009809b0b3e 0x6a2040c059001a)))) (q (q (q (w 0x25425981791aca 0x204047c2370252 0x11a02cc00d00b2 0x16405d806b022a) (w 0x342cf86210026 0x1a8c0728784808f 0x19c01640598966 0x5402c80bc805b)) (q (w 0x4643ca40599bc2 0x167c00b800900b2 0x5402380b1001a 0x1dd4004879480b3) (w 0x1d2c01a802e80cf 0x1ebc25982370f5e 0x2061878788805f 0x12cc2c1811700a5))) (q (q (w 0xffc009800d0102 0x23c39f405380b2 0x34017805301fa 0x37843c4402f808e) (w 0x1bc6f0803280a7 0x34017804700a6 0x25422b8b2e8067 0x1cfc5d784d90016)) (q (w 0x7b43d140538f5e 0x30415280f500ca 0x1a0202cc0350f7a 0xcc02980590b06) (w 0xbc0238013001a 0x1c1414c80248027 0x48439a86cd0796 0x8dc2aa80830b8e))))))) (q (q (w 0x21e438240258872 0x1b8409082c5024e 0x94017c76d0e92 0x9606082370052) (w 0x192c22080730209 0xa8433480a71a7a 0x1c1459080050532 0x49c26180c5050a)) (q (w 0x48447289451426 0x20c39a86cd0e7a 0xa40178029046e 0x160608025046e) (w 0x1ce438e8d9f0da5 0x4c00680050f06 0xb 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,38387970042729648852738088),(3,125906028175412),(4,17114521721),(5,14631420108),(6,1966133),(7,1085491219885859020),(8,132506252402848),(9,835637),(10,983093),(11,117656200806486),(12,16979533911),(13,25994340267590236114141188),(14,16980033552),(17,9798992004),(19,30226355539122814172962820),(20,6509723665),(21,499956190064197679),(22,118211593642001),(24,563017030140936269),(26,17047003262),(28,139104328884336),(29,16175079476),(30,1035945570361876582),(31,1026874047126208553),(34,70126183859674299409661992),(37,14905419600110310170628),(38,139103322169457),(40,9334908285843359842344),(42,314474552821523209207316652052),(43,77077913371533558714646569),(45,16980385975),(47,118209782013992),(48,2751725573),(50,563009331076177940),(51,1008875593884500054),(52,1117018609252900881),(54,1080944184649654312),(56,6457112606110146134056),(58,7674624745369370665000),(59,139103053660364),(60,626472622171612146705697734776),(61,1117019716549804084),(62,62871669612198455084646532),(66,1044961022799544429),(67,2040039),(68,572019281996030039),(69,1085491220154384529),(70,16175079510),(73,4686022496002326732808),(75,17114603631),(76,995409879542931508),(77,1008876143908839511),(78,140203236507820),(79,77077913376034960459817143),(81,139104395599924),(82,1139543211641331764),(84,103365100068916),(85,62128246087721),(86,38388006936221094873940021),(87,1139543211305787432),(89,139104865755256),(90,10134233096),(92,14647106643979600658453),(94,100064014835798),(95,1062976521021718568),(99,10000425012),(100,10000310324),(101,38388006936214497804107820),(105,139654957113470),(107,16711983144),(109,100615448576132),(110,1143983582907146327),(111,1144038012692185174),(113,123709420437590),(115,68723436593172),(116,1085494519159013582),(121,140203907088436),(123,8855473107002152960023),(127,1134976383652405334),(128,132503432495112),(131,9298244504363190362152),(133,1139543212245655767),(137,1769950940997263366),(141,572013780679335944),(145,1031448024693031127),(148,123707340488849),(152,12685000756),(153,136903559970902),(154,1135024762164027444),(157,16980090932),(158,15089999650081019961385),(162,9335083927878564495412),(164,10773348923201055662084),(165,12282028072),(166,95118829191208),(169,90718635196456),(170,125905154768936),(171,127008962027560),(172,125905692565556),(173,572025878663061570),(174,125905155432500),(176,1026915284114505769),(177,68727060791341),(178,56630687858729),(180,9187559539077065408553),(181,6778568709),(182,1459221259547115524),(183,1324114368627269638),(184,100617059360808),(186,1459221259950268453),(187,100616522227752),(189,1085494519158644788),(191,1013414381374021684),(192,1085497266461532336),(193,508966685840384041),(194,68727664771117),(197,1080992019110461481),(200,53332153065480),(201,69827377152008),(204,72543998749500355939475473),(207,136905372770520),(208,10847149439983603220503),(209,32040260759357277876854804),(210,56630687965263),(211,6752080356857432825943),(212,1044931881714614312),(213,70124671231164953828556840),(214,127008962437172),(216,1044931881580167208),(218,12013510709),(221,9408979024649790128248),(225,1040449723704950919),(226,68727060832288),(227,12483674284),(228,1013430327178879126),(232,88255274419400942389723140),(236,508963389251969041),(238,136354542354552),(241,100615112917032),(242,5111761501465225093726586990034984),(243,8302034753238289915924),(244,572019281996005463),(247,1080943082923106374),(254,53332153065504),(258,16711598176),(260,12282282119),(265,4612235482323690332168),(267,140204645539964),(272,1017933926738911284),(273,1031424931123085364),(275,572019281995890735),(278,1031443076353261701),(280,16712081448),(283,16174686248),(290,999903580948406414),(291,12282388532),(293,12013690932),(298,125906027847732),(299,262470492369526738817313480736),(304,504463087085592613),(306,103366039732276),(307,1416241616946128259159331978041594020624482310),(308,97867541938228),(309,846774597487591476),(310,103365100077108),(311,1148544913673674942),(313,100617059352726),(321,65289927304959721205997600),(323,1117015317967151224),(324,1040435979809603719),(325,2555860939762476887834575279505412),(343,12684992564),(344,490925348289355796),(346,1148557008502423604),(347,8389533793),(350,103366375374993),(351,1564844),(353,125906900672564),(357,77077802501888243615932558),(361,1148539962314195094),(375,69827377856589),(381,69827377799245),(383,9335137987015735672872),(386,8855468597905034608692),(389,68177841807427),(391,8389402677),(398,572025879065714767),(399,572013784035155975),(404,21104029996760417836154294109888528428),(407,1080932088410931287),(411,105785695184723516353790014),(414,103366375276596),(415,68726255362056),(417,15053020595190753755202),(419,8560320698773867495464),(420,596758433491956377602642804886),(424,1080968376455561268),(427,103916130172968),(434,1139536065151566012),(438,139647641436213),(439,1085494518957334568),(440,9408979020252884426924),(442,140202833223732),(443,132503433379892),(444,139105000063028),(446,8892393618947298459688),(450,1148550411030290484),(453,136904835899432),(455,38085775508339036284182594),(456,69826572378191),(458,38085258954455229361668140),(459,72846488431829686724542526),(460,2150190462048136699010205729857577),(466,18611342124023834695230299157373141008),(474,572025875709927444),(478,100616857894964),(479,2271892347914856037619194541916176),(487,1080987069898653895),(490,125358822285364),(498,1031427681042202664),(501,3556909064),(504,9408924972111030304974),(512,138555176222816),(519,7969660041314437996604),(521,876630),(522,277332120254960645426268094510),(524,1148550411231789246),(525,277331515718263861816842534956),(530,990873288660639780),(536,136904567357480),(537,1148544361098903604),(539,33551602465282556351012870),(540,132506789388328),(553,9408839381175369990184),(559,563009333156831302),(561,2555860942179922658157416654684178),(569,1062975421308510260),(572,128108608659496),(577,76171181644902347901247575),(583,103366039478324),(584,139102583701625),(588,69827377602630),(591,104465886789684),(604,1117024664621465641),(607,125906363531316),(617,100615381483572),(618,127558717841460),(623,1148557009911996468),(625,140200014692404),(634,13429734148748914237484),(636,8892362092100639424552),(637,139100905914420),(639,463924643527933961),(641,124807187562548),(649,60480052510807),(661,68726725271643),(664,139100503048244),(666,38388006967750141965844546),(667,7584096350),(668,139100503179316),(672,563012082607071292),(673,14429904948),(678,572025878931587117),(684,1085494519158989007),(691,140204712886324),(693,1187892),(696,104465886666804),(697,1040453574210543748),(702,8117513251717976735796),(703,13503584177088541343790),(722,21104030014092484674631916113218715694),(730,140203907686577),(734,139104396026033),(736,139104999931956),(773,5460799257900634308660),(785,1008887688713732148),(788,69827377618952),(796,1751936540138848260),(797,103366375375008),(802,1823994134176776196),(803,1842008532686258180),(804,69827377242133),(816,3350823),(817,1324114921604702248),(820,14352044320389790793794),(821,1819512527466643500),(825,572024229395554336),(828,8855473039376483336224),(832,17114710241),(835,3318085),(839,14942340130748496445506),(841,14610298737421724516418),(843,7181475876),(844,69826572460119),(845,463926292795170823),(846,3318111),(851,56629546967087),(859,584376917884796147473044504628),(862,100608803864584),(871,56631425687559),(883,508963389251969065),(884,12617670708),(886,140200014569524),(888,16107004001),(889,12752224305),(894,572025879535558743),(910,434193),(913,144295842370696156140246871918623695454214),(935,572019281996038231),(937,1819479540909793286),(939,2150098844208105591415721020260358),(944,1144014920800567422),(966,56631426015279),(985,88860106489297750485958662),(987,16912310364),(989,47831507435527),(1000,69827377741886),(1005,56631157776406),(1019,572025878663061551),(1020,136350247354464),(1021,262472306053458114634320543810),(1026,140200014921878),(1032,140203907596463),(1033,1139543212245614780),(1034,139104060145843),(1054,8523409190731657134287),(1056,139104395952301),(1058,69827377725500),(1062,572010484829143110),(1063,62128917299232),(1085,62128917282848),(1089,62128917102633),(1090,5369282601),(1092,7181492294),(1096,4698177577),(1117,125908712800453),(1126,2751725590),(1135,8389042226),(1140,53332622442513),(1141,2751725588),(1142,1010196854899879905402200621122),(1149,508929300431511560),(1157,3221561382),(1163,2040033),(1165,495452589698629654),(1170,572024230469492830),(1173,69827377766487),(1177,9150553435095270719608),(1186,6510190624),(1188,572019281996062758),(1202,139104395649184),(1205,1148522365497040934),(1206,140200014921894),(1207,123709958054038),(1210,1139548160853319868),(1211,1080981565830127687),(1212,1044962122310688903),(1220,69827377856604),(1227,60480052453414),(1235,6752183940748373975134),(1236,572019282331623472),(1237,62129655119889),(1244,140204712779966),(1248,1148555909729329329),(1253,118209782366374),(1255,69827377872958),(1259,12819284140),(1262,62125158727697),(1271,2150175607069896729350564233797636),(1273,2040023),(1282,7584178224),(1287,14429905074),(1289,69825498669088),(1290,1564798),(1296,138553766846531),(1297,5839020053),(1299,3221561380),(1302,9408979024650863870072),(1303,222655533981702),(1305,1117010915222388856),(1307,4686036006805168758850),(1314,572025879736918076),(1319,8389361723),(1322,68726255132717),(1323,1049457474527338644),(1328,33853833920188962826453008),(1333,548905),(1337,9298127387684947132540),(1340,123616465476733269268643844),(1353,100067437314064),(1361,252559716803036370987714134020),(1368,103366375375023),(1369,12617965744),(1377,132503903371409),(1379,68725986926624),(1381,1139543212245352635),(1388,8412697201091672653972),(1390,122408425186410819356295234),(1392,53332622827552),(1413,127005875388591),(1415,8389402641),(1430,68725651431484),(1433,8389402718),(1439,563012083211083824),(1457,16712081637),(1472,7583875089),(1475,563003285842878496),(1477,120960776290437),(1488,5839020054),(1496,140204712960173),(1501,999917878962176135),(1504,1040453574143393927),(1505,9335137996365948010660),(1513,2150170654704944627616123445100548),(1517,91818885718148),(1519,6912925715),(1520,140200014921751),(1526,1135039063399170237),(1540,10847144905045612494854),(1545,60480052543575),(1555,60480052568151),(1559,311992929976338370547801489474),(1560,56630687973398),(1562,88255274414892394825711620),(1564,68726724984891),(1566,17114808545),(1579,32038674249289998237229062),(1589,119687567288493311217205314),(1592,572025879736934462),(1609,572024229798355023),(1612,100617260728470),(1616,180241),(1620,69827377856572),(1624,6509723656),(1631,8389402704),(1632,69825901322327),(1639,477416199010238508),(1645,29140078370836),(1660,104465886920839),(1664,47831507533831),(1680,12819292332),(1681,14462711280079942778886),(1686,12215132256),(1690,1819512527668027438),(1692,1008906931979452512),(1699,103364830945329),(1701,1116993323036344440),(1709,1148557009844928632),(1721,1135007721545826428),(1735,60480052453383),(1739,140204712960191),(1776,6509994025),(1788,1139536614974398628),(1802,7010587004604886327383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743026 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e4c3ba80af0e75 0x16209800d000a 0x32012cd2100a1 0x2a002c005011a) (w 0x117422a80910692 0xb7c2ae884103d6 0x2f4028802512ca 0xa407586e3019a)) (q (w 0xf7c0608121006a 0x8dc00480d30f2a 0x167c00280ff002e 0xc3c002c015001a) (w 0x1cec0da8a0e8017 0x2e002800b0eea 0x14f41cb83c7001d 0x15e4238842b0a56))) (q (q (w 0x19ac4e787d10d3a 0x104c24b85f3199e 0x1e342e888de801f 0x39c007857b139e) (w 0x2c0608237076a 0x2e0028013001a 0xdb2007c0110f29 0x2f418787950252)) (q (w 0x167c00b8009046e 0x34002800b002a 0x173c27f8cb0800b 0x1e4a005c317109a) (w 0x6408340258032 0x1540058029804a 0x2e00a83171112 0x144c3ed85790e45)))) (q (q (q (w 0x22245ef8469063e 0x52017ccc1062e 0xbc05680298052 0x2e18b88890016) (w 0x742017c4910e91 0x19142e884c30caa 0x3c4068806309fe 0x5b2019cbdf01d6)) (q (w 0x195431c868700ba 0x10421b40478ca6 0x174c60984f71862 0x22240a4825d0ba2) (w 0x4840194041862e 0x304c21b84f68067 0x97c12e82a30ba2 0x403183390042))) (q (q (w 0x607383171112 0x10415182b100c9 0x39c1c78001008e 0xa2000cbdf062e) (w 0x2c2cf80010066 0xe3401584628003 0x30c448d85cf07b2 0x865ef83170fb6)) (q (w 0x34401381131a45 0x2c00080c30042 0x15fa000c3170b3e 0x198462b86bf076a) (w 0x13dc0d080e703ee 0xc2c5d08a231826 0x41a0800305ee 0x167c00283171112))))) (q (q (q (q (w 0x600a8013001a 0x1a740cb84f1066d 0xa6c69a8a61199e 0x1d5c18a8de10e3a) (w 0x1ac08d8cdb0636 0x1b3a001ca6b0826 0x163ab825b0ba2 0x29843438175144d)) (q (w 0x1438e829b1a6a 0x29ac03580ed19b6 0x68c448888506b6 0x1ac66d84130236) (w 0x3a001c00314d6 0x47400b80091bc2 0x542cf800311d6 0x3040008013001a))) (q (q (w 0x11a41f583be8007 0xe64035859f1982 0x694535816506b6 0x1618b8889110a) (w 0x6422b82170831 0x2e01280dd03ce 0x117c27a813d0d65 0x54535859f0016)) (q (w 0x12740d18c2f19b6 0xe6423088eb19b6 0x22140d2816506b6 0x29ac00283171112) (w 0x30c14580268017 0xd6c00280210016 0xc5c0b28885034a 0x4c0008a6b0006)))) (q (q (q (w 0x1a3a000c00d0b3e 0x25145098add15c2 0x3641278c988007 0x2e22e8076800b) (w 0xf04137809f00ad 0x1e82006c3f10a1a 0x1dd2007c78700b6 0x34c3ca401381c6)) (q (w 0x5607f80130012 0x863d180090eed 0xa63bf80090f89 0x23b2015c0190025) (w 0x30bc20440338892 0x71c00082208083 0x15641b784f91176 0x11e00084c702f6))) (q (q (w 0x91c40282551ae5 0x7c01340518002 0x594475831701de 0x25e4011401f80d6) (w 0xdcc5f681e50dd2 0x11e405f8157068e 0x40aa8027898e 0x1561ab83e480a7)) (q (w 0x91c25f825514e5 0x15e00087830e92 0xf3404580991585 0x1761ff813480b3) (w 0x17402b40638002 0xfcc13540578002 0x177c09d80010c3a 0xdf421c8bc30bae)))))) (q (q (q (q (q (w 0x17600081550aaa 0x107a02ac00100a9 0x33403e8461079e 0x49c03f884f00da) (w 0x48436680eb0046 0x37e401680b70192 0x1cec054850304da 0x1543a2804d0276)) (q (w 0x55402b83df00ba 0x14e4017405d8002 0x402b815500ba 0x196064830480bb) (w 0x4ec172406d8a62 0x1b32037c2c50b7a 0x163455885c3078a 0xb435b8159038e))) (q (q (w 0x205430f85d70016 0x16f409d8acb12ea 0x15c000855507be 0x28400d8c34805b) (w 0xc47588cd0caa 0x64265812100c2 0x43788a6b00d6 0x10c1c38bd28037)) (q (w 0x23ac466884f10f6 0x220c0908061128a 0xb4378801b0052 0x17453580570032) (w 0x42c037873a8037 0xb600080570036 0x439d80650c45 0x10c02680388087)))) (q (q (q (w 0x6e01680570036 0x6c02b806f005d 0x1184122402d8002 0x33411189a7009e) (w 0x8c09086d301d6 0x57405b80c713ba 0x14e429882c3026e 0xb43bf81ad007a)) (q (w 0x15c00c801b00ba 0xb600d802f0002 0x159c6cb89b90015 0x15c00c802d0f0a) (w 0x6c00980010036 0xbfa00dc0570032 0x484141402d8002 0x10041ef819f0f86))) (q (q (w 0x6c3e384230862 0xf6064822c8073 0x170c1438a33083d 0x1adc0ac81c70b1a) (w 0x2c2eb818108e6 0x204c5658379102a 0x4ec1ef85550b7a 0x4036400b8002)) (q (w 0x6c01c800b0e8e 0xf943a3400b93e6 0x295a01cc0010276 0x48435b88eb016e) (w 0x205403c85d70bb2 0x15542de881306f2 0x405987910276 0x22403d87aa8087))))) (q (q (q (q (w 0xdc43a3404d8002 0x1343e48a2d1762 0x10a401c80430f82 0x1e0409d80b30f22) (w 0x4005801b0f8e 0xe602887488037 0xe43e58b630905 0x4cc04384010f5a)) (q (w 0x6aa01cc00b0036 0xf941a884fb0402 0x41c58155048e 0x11a40f487448087) (w 0x1cec23481210cf2 0xe2c5b184d50086 0x245c0058133010e 0x10e00080390036))) (q (q (w 0x7a43a281210d79 0x136000846900d6 0x11a402685370f51 0xb3c0a2404d810e) (w 0x91c12a8d39093e 0x10c5b1804d0e76 0x6c48b800b0266 0x1f12021c0010072)) (q (w 0x1b9c3a2404d9106 0x2d8c06b804d09be 0x4cc01c8043062e 0x2e000801b0016) (w 0x2c3ca84df0e75 0x6c01c8043122e 0x137c39f400b8002 0xe4021800b0f5e)))) (q (q (q (w 0x2e000801b010e 0x1140d8812d00e1 0x8dc00884d50352 0x40aa80470872) (w 0x6e000803a8023 0xe6242847b01d1 0x10e12580c704d1 0xf2022c4990749)) (q (w 0x1824013403d8002 0x42cf81550016 0x10e0008042804f 0x26240c2835f0835) (w 0x19cc2268cbf1426 0x72409140478be6 0xbba026c42112de 0x41ba404f8a8a))) (q (q (w 0x1984331841480a3 0x1fdc04d80330886 0x1bf401884a503fa 0xc62f9849708d2) (w 0x1134090887b008d 0x1cd400584cb017a 0x213c01840338e76 0x49c079403188d2)) (q (w 0x11e3a286cd0e96 0x48443d83b90062 0x2c019844d197e 0xc6000873b0e6a) (w 0xec403089ef1199 0x64465f81211666 0x1cec018803300d6 0xc63a087350016))))))) (q (q (q (q (q (q (w 0x4639c80110e89 0x8c49284611775 0x167c02980430e7e 0x17cc0aa86090022) (w 0x1ce4210803d07be 0x405e800b0062 0x135402480228023 0x8dc02181b10352)) (q (w 0xce00081550872 0x1a9c6c78753132d 0xc5c638856f0d1e 0x13c013873f1982) (w 0x1cd401987450722 0x2f6a019c00b0e82 0x1440d881a909aa 0x1d2c0aa8439046e))) (q (q (w 0x1b3201ec0010066 0x9c02880f71942 0xcc3a5803d0e8a 0x333a008c0310022) (w 0x1fec2a38447149e 0x31c42b789250a6a 0x64a013c04f0be6 0x1ce4035804d019a)) (q (w 0x44018800b017a 0x330408f80448067 0x1ac314801f062e 0x28bc0258aa2807b) (w 0x23ac0308d01019e 0x1ac08f8ca10426 0x16436640458002 0x5ec01c89d7008a)))) (q (q (q (w 0x132c2f9803d0e7e 0x2c24b87410e6a 0x2b0a01cc0010b3e 0x47c3668a150262) (w 0x121c408873f003e 0x132c01c874b001a 0x3600083ff0e6a 0xc0429a84c10109)) (q (w 0x5942b7874f0972 0x2e4475403989de 0x242c0ba8182808b 0x19243dd816f1812) (w 0x1a0c14f8c39008a 0x19a434985a50cbe 0x24c02780ab0d1e 0x333a024c06b0be6))) (q (q (w 0x111c3e88a4f030a 0x24c01c804908da 0x1d0439a84cb0be6 0xc4006874500d6) (w 0x12e00580110066 0x2cb42fa85450081 0x3e407d86110c2a 0xb4c06680ed01de)) (q (w 0x1d2c50a848702fe 0x2ac36681270096 0x1ac006874500d2 0xc424b87410e6a) (w 0x400580330022 0x4602181e2801b 0x1412a80e10045 0x12fa002c007077a))))) (q (q (q (q (w 0x409088cd019a 0x412380048063 0x1401d8774800b 0x9a019c0010062) (w 0x1443c286290236 0x1dfc0cc87750da6 0xcc01880050ef2 0x2c209806b14d6)) (q (w 0x40068055035a 0x25143db8c6a800b 0x11345998121008a 0x14013ca6b0c12) (w 0xc6005800d00aa 0x403581010f1d 0x1f1201dc01b0067 0x1ec401e812b0866))) (q (q (w 0x132c019803b0f52 0x4535800b035a 0x1e5469c84e28067 0x1e243c5803904aa) (w 0xcc2cf8a6b048e 0x3402a81ad0062 0xe6000800b000a 0x111c52781630195)) (q (w 0x29ac0d387a50092 0x132c0d680310066 0x2c0068055000a 0x1d8425f403b8002) (w 0x132c00f811d0866 0x7e0008a6b035a 0x7c36c80510f5d 0x1a401c803b04aa)))) (q (q (q (w 0x6b400280310066 0x40068055048e 0xadc5878046800b 0x36000873502b6) (w 0x7e00280550e8d 0x1c64c82551265 0x143a382470f02 0x2b1c12b40078002)) (q (w 0x17cc0908c93170e 0x6c0d387c08063 0x1ed400580310f22 0x1eac003801f0ed2) (w 0x40028747035a 0x1f246a584e2800f 0x1d1c1238255000e 0x27cc002c001000a))) (q (q (w 0x2d8c00240078e72 0xc5c44180d68017 0x1cfc003800b0e8a 0x141028005010e) (w 0x3542b88022800b 0x91c12a82c3097e 0x1b82002c001000a 0x992003c0010ad6)) (q (w 0x4134400b8002 0xc600082ae803f 0x31a019c00104d9 0x406440398002) (w 0xf600082468077 0xcf2020c0010275 0x426940438002 0x11e0008130808b)))))) (q (q (q (q (q (w 0xdda024c00109c5 0x4298404b8002 0x13e00083d4809b 0x159a029c0010709) (w 0x401f40558002 0x15e00080f2807f 0x15f202cc001091d 0x42e0405d8002)) (q (w 0x196000860a80c3 0x1ba2034c0010c45 0x4376406d8002 0x1c6000813480df) (w 0x292039c0010145 0x42a140778002 0x1ee000856a80f3 0x54a03ec0010569))) (q (q (w 0x40a6407f8002 0x600083568103 0x1e42041c4010f8d 0x164011406780ce) (w 0xec011408580da 0x1fc00f40898072 0x364022408b8076 0x17c04580230072)) (q (w 0x8dc1724039807a 0x20415f405f8082 0xca016c02d00be 0x17e011803b00fe) (w 0x1cfc113856f0f65 0x1439e80371782 0x8c01d805c80ff 0x1104001865f00fe)))) (q (q (q (w 0x213c1db84610956 0xb403687450242 0x1cd43a087490082 0x8a001c3df0072) (w 0x1cfc15f8bc100ea 0x49c036832905c6 0xa9c14f83a70762 0x1b3423084650532)) (q (w 0x21142558a371526 0x1cf43a08b0f1666 0xe439a8121089a 0xe001800507be) (w 0x17a016c07b0da9 0xe439d403b80da 0xe002803f0006 0xe00180790e75))) (q (q (w 0x211436982990579 0xfc3bf8237161e 0x1d3451b8005089a 0xe6002877b0eee) (w 0x176020814b0075 0x1401f80390f06 0xe00187750e72 0x11413c81770111)) (q (w 0x1160eb81608073 0x33e202fc17104e5 0x1c43e3406d82ee 0xbe017874680eb) (w 0x1ce02080731565 0x1d203fc32f0f81 0xffc03f802f00e6 0x22c0f140738006))))) (q (q (q (q (w 0x24ac0394081807a 0xb1470a40738006 0x1f0c02e8744811b 0xfbc026405d8462) (w 0x23a400e404d80ee 0x7623487490242 0x47423488e9000d 0x742f5804b009a)) (q (w 0x12e0c585e8803b 0x14043805d003a 0xc495800300e6 0x7434c8002803b) (w 0x17ac1f78076803b 0x1e4c3c7873b00d2 0x7400180250f22 0x21c3c484c30e9e))) (q (q (w 0xc3c380250f22 0xe2012c005003a 0x2f7c1334039807a 0x1e2c3a8869b0986) (w 0x1400e87870006 0x1760238084809b 0x1e24034cb0b0512 0x18a419f82c5009a)) (q (w 0x10a4027808100d6 0xc1ff873b007a 0x1400e8787004a 0x740468786804b) (w 0x1cec002803d0006 0x7401280870f12 0x1e7400ec01b0007 0x11c01d4025800a)))) (q (q (q (w 0x2e2c2288ad8809b 0x2f042b9883d0112 0x1421083df0902 0x1dfc03c874480e7) (w 0xac03a4077803a 0x2361ff84970103 0x23e261854d0651 0x125c04680b30105)) (q (w 0xdc04484248107 0x29e432382610882 0xd0c14f8c39149e 0x5ac19c833b011e) (w 0x13fc18e8cc117be 0x1dc17d84c3062e 0x1a43d44025804a 0x1d1401e82c5004a))) (q (q (w 0x1ec43b2807700fe 0x13c06d401d803a 0xc213808b0072 0x245c0014025807a) (w 0x1cc001401d803a 0x125c007873c806f 0x10841b2400f800a 0x143a4804101c6)) (q (w 0x13e4a4801c8073 0x272a01cc0390005 0xe401e804f02ce 0x3e001800f01c6) (w 0x1eb458581c300b9 0xe401e800f00b6 0x1cf2007c00301c6 0xa643794039800a)))))))) (q (q (q (q (q (q (w 0xe429f8a451352 0x3c00e8c710572 0x1401b8796809f 0x1e9451b405b809e) (w 0x13c02d8037003a 0xde03c800f0e6a 0x1ddc3bd874d146d 0x14007801d006e)) (q (w 0x125c0158070801f 0xae00783ff0006 0x2814313812b1a8d 0x17cc00e80030a5e) (w 0x32a414c8a370056 0xac00e80390a7e 0x35402f40378e6a 0x1b401d8023008e))) (q (q (w 0xdc01e808b058a 0x2c022863a8047 0x116002803d00b2 0x11c58581a70f2d) (w 0xf4001812b008a 0x8c015800f006e 0x28da007c005003a 0xac00786091442)) (q (w 0x10a011c005003a 0xa640118697026e 0x7401b800f148a 0x109c0b4400f8056) (w 0x125c10287468047 0xa015c00f0006 0xea01bc00f03ba 0x17c02640018002)))) (q (q (q (w 0x3c1628d4b00da 0xee015803d0116 0x291414c87f90089 0xdc0158003092e) (w 0x7401d800f0f3e 0xac012800f800a 0x8c0014025800a 0x3c043801d0b3e)) (q (w 0x1d2c001c005004a 0xd40458010801f 0x46001800f007a 0x443e380411ab5) (w 0x640068070803b 0xc0088009002e 0x15403a40258e8e 0x4842558441089a))) (q (q (w 0x941db80110012 0xac15b801c8057 0x6c39d401d804a 0x103a012c01d0e8a) (w 0xae05b80650206 0x16a2009c0830025 0x14436983bb012e 0x2401087750a7e)) (q (w 0x1b5a010c0050006 0xa7c61c40379942 0xbac4e084528077 0x121c1668681187a) (w 0xc5c1898394809b 0x2e042d48a550422 0x14436683bb1356 0xe429f873b0076))))) (q (q (q (q (w 0x4400480810042 0x860018025003a 0x443c887f90099 0x200ec01d0042) (w 0x6008801d00de 0x176c03040118462 0xcc00585eb07de 0xd400087cb0082)) (q (w 0x443e281c50006 0xc3ca80030242 0x1541f7807c8017 0x4600280010bd6) (w 0x27cc4bb807b03dd 0x8c404387a90f1e 0x764003401d8002 0x27cc04387830f5a))) (q (q (w 0xadc00580110002 0xc5c5c0802c800f 0x21c3c489f30eea 0x245c00e80070002) (w 0x1401f40018002 0x43402b40078002 0x822005c04900a6 0x7c023808902fa)) (q (w 0x3c01e80118086 0x1d22007c003006a 0x1cec0008019004e 0x5e0018009002e) (w 0xb2c0b3896b0e7d 0x11c2c58811021e 0x17a416685b505ca 0x1c3a3808700ae)))) (q (q (q (w 0x2c007873b002e 0x2d40244007801e 0x1f143c7874500d6 0x1e0008003000e) (w 0x21c011400b8036 0x1d12007c001000a 0x1ea404e8031008a 0x1a04095856d184e)) (q (w 0x3c3e08029090e 0x1c00587c50f3a 0x1e0008003000a 0x14001803f00cd) (w 0xffc017400b8002 0x3439d400f8016 0x6ea006c00b001e 0xc3e487c70082))) (q (q (w 0xffc00c8074801f 0x1c15b80178016 0x33401580ec8037 0x6c3ca87870092) (w 0x5c00583ff0852 0x14006806b000e 0x1502005c0010006 0xb1c042800f0532)) (q (w 0x1f243c8879f00de 0x1c006803d0016 0x18a005c003000a 0x2c24b80150032) (w 0xc05e400d8006 0x164402382e8801f 0x309c59f873f041a 0x1a046968a150ada)))))) (q (q (q (w 0x3400780390e96 0xc0058497000e 0x3e24b8012801b 0x1e8c0288be1006d) (w 0x4e0018005007a 0x4601e80350021 0xc00680df0015 0x33465086d2802b)) (q (w 0x54024800900a2 0x42004c00b001a 0x3ec03240118006 0x2f8404480ef01da) (w 0x3c009801100de 0xf4035800907fe 0x40058007001a 0x23ea006c7470013))) (q (w 0x1444b686df02ce 0x1f24035800d007a 0x4003800b0012 0x167c02540038006) (w 0x140018087000e 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h27 h28 h36 h44 h52 h58 h59 h64 h78 h79 h81 h92 h96 h100 h106 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743026 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1166 85),Z2181,(R u121 Z3138 121)⟩,⟨(R u79 Z334 79),(R u21 Z1449 21),(R u79 Z2415 79),Z3613⟩,⟨(R u14 Z689 14),Z1712,Z2639,(R Z4018 u27 27)⟩,⟨Z981,(R u37 Z1959 37),Z2832,Z4130⟩⟩,⟨⟨(R u1 Z45 1),Z1215,(R u106 Z2250 106),Z3211⟩,⟨(R u1 Z408 1),(R u14 Z1517 14),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u14 (R u12 Z790 12) 14),Z1791,(R Z2694 u100 100),Z4040⟩,⟨Z1022,(R u101 Z1998 101),Z2862,Z4146⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1242 57),Z2329,Z3322⟩,⟨(R u14 (R u12 Z471 12) 14),(R u96 Z1583 96),Z2488,Z3854⟩,⟨Z899,(R u37 Z1878 37),Z2765,(R Z4059 u27 27)⟩,⟨(R u85 Z1066 85),Z2045,Z2908,Z4162⟩⟩,⟨⟨(R u12 Z155 12),Z1322,Z2382,Z3506⟩,⟨Z558,(R u96 Z1646 96),Z2583,Z3916⟩,⟨(R Z932 u81 81),(R u37 Z1910 37),Z2796,Z4093⟩,⟨(R u85 Z1108 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z2944 121),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158⟩,⟨Z345,(R u21 Z1462 21),Z2420,Z3641⟩,⟨(R u79 Z755 79),(R u106 Z1755 106),(R Z2645 u123 123),Z4025⟩,⟨(R Z988 u81 81),(R u37 Z1970 37),Z2840,Z4134⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1219 96),(R (R Z2274 u76 76) u100 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z429 u137 137),(R u96 Z1527 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3765⟩,⟨(R u79 Z812 79),(R Z1813 u100 100),(R Z2699 u100 100),Z4044⟩,⟨(R Z1037 u92 92),(R u36 Z2016 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4150⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1268 121),Z2343,Z3328⟩,⟨(R u106 Z505 106),(R u96 (R u79 Z1587 79) 96),(R Z2537 u81 81),Z3900⟩,⟨Z906,(R u101 Z1891 101),Z2769,(R Z4063 u27 27)⟩,⟨Z1076,Z2052,(R u57 Z2923 57),Z4166⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1338 u92 92) u122 122),Z2388,Z3522⟩,⟨(R u12 Z576 12),(R (R u96 Z1656 96) u128 128),(R Z2591 u122 122),(R Z3985 u27 27)⟩,⟨Z943,(R u101 Z1932 101),Z2803,Z4097⟩,⟨(R u85 Z1112 85),(R u106 Z2144 106),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1192,Z2205,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z394,(R u85 Z1488 85),(R u79 Z2426 79),Z3663⟩,⟨(R u79 Z771 79),Z1765,Z2677,Z4029⟩,⟨Z1001,(R Z1983 u167 167),Z2850,Z4138⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1223 96),(R u37 Z2287 37),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u65 Z443 65),(R u96 Z1539 96),Z2474,Z3816⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1822 36),(R u37 (R u21 Z2719 21) 37),Z4048⟩,⟨(R Z1041 u92 92),(R u36 Z2022 36),Z2886,Z4154⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1280 121),(R u106 Z2356 106),Z3430⟩,⟨(R u12 Z521 12),Z1592,Z2560,Z3905⟩,⟨Z922,(R u101 Z1896 101),Z2777,Z4085⟩,⟨(R u21 Z1081 21),(R Z2060 u100 100),(R u57 Z2927 57),(R u21 Z1081 21)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1381,(R Z2404 u15 15),Z3546⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2613,Z3999⟩,⟨Z967,(R u101 Z1936 101),Z2812,Z4101⟩,⟨(R u21 Z1131 21),(R u106 Z2158 106),Z3105,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1203 u32 32),(R Z2219 u123 123),(R (R Z3206 u122 122) u128 128)⟩,⟨Z403,Z1500,Z2437,Z3670⟩,⟨(R u79 Z775 79),(R u36 Z1774 36),Z2684,Z4033⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1988 101),Z2855,Z4142⟩⟩,⟨⟨(R u1 Z90 1),Z1227,(R u101 Z2310 101),Z3317⟩,⟨(R u14 (R u12 Z460 12) 14),Z1553,(R Z2484 u128 128),Z3821⟩,⟨Z894,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101),(R Z4055 u27 27)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2029 36),Z2897,Z4158⟩⟩,⟨⟨Z141,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2367 106),Z3500⟩,⟨Z554,(R u79 Z1598 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3911⟩,⟨Z927,Z1905,Z2792,Z4089⟩,⟨(R u85 Z1104 85),(R u57 Z2076 57),(R u121 Z2940 121),(R u85 Z1104 85)⟩⟩,⟨⟨Z289,(R (R Z1391 u92 92) u123 123),Z2411,Z3608⟩,⟨(R u14 Z683 14),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4009⟩,⟨Z971,(R u101 Z1940 101),Z2823,Z4126⟩,⟨(R u21 Z1144 21),(R (R u106 Z2167 106) u122 122),(R u57 Z3117 57),(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1167 85),Z2183,(R u121 Z3143 121)⟩,⟨(R u79 Z335 79),(R u21 Z1452 21),Z2416,Z3632⟩,⟨(R u14 Z690 14),(R u36 Z1724 36),(R Z2641 u123 123),Z4020⟩,⟨Z982,(R u37 Z1960 37),Z2837,Z4131⟩⟩,⟨⟨(R u65 Z62 65),(R u96 Z1216 96),(R u106 Z2252 106),Z3231⟩,⟨(R u1 Z414 1),Z1518,(R (R Z2457 u44 44) u176 176),Z3754⟩,⟨(R u14 Z792 14),Z1808,(R Z2696 u100 100),Z4041⟩,⟨Z1028,(R u101 Z2000 101),Z2863,Z4147⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1245 57),Z2332,Z3323⟩,⟨(R u12 Z473 12),(R u96 Z1584 96),(R u57 Z2490 57),Z3866⟩,⟨Z900,(R u37 (R Z1888 u5 5) 37),Z2766,(R Z4060 u27 27)⟩,⟨(R u85 Z1068 85),Z2046,(R Z2909 u128 128),Z4163⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1331,Z2383,Z3517⟩,⟨(R u12 Z566 12),(R u96 (R Z1653 u92 92) 96),Z2586,Z3917⟩,⟨(R Z933 u81 81),(R u37 Z1911 37),Z2797,Z4094⟩,⟨(R u85 Z1109 85),(R u121 (R u106 Z2100 106) 121),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1180,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3178⟩,⟨(R u79 Z346 79),(R u85 Z1475 85),(R u79 Z2421 79),Z3642⟩,⟨(R u79 Z756 79),(R u106 Z1756 106),(R Z2646 u123 123),Z4026⟩,⟨Z989,(R u37 Z1971 37),Z2841,Z4135⟩⟩,⟨⟨(R u65 Z66 65),Z1220,Z2276,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z434 65),(R u96 Z1530 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3773⟩,⟨(R u96 (R u79 Z813 79) 96),(R Z1814 u100 100),Z2700,Z4045⟩,⟨Z1038,(R u36 Z2017 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4151⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1271 121),(R u14 Z2344 14),Z3372⟩,⟨(R (R Z506 u76 76) u78 78),(R u96 Z1588 96),Z2541,Z3901⟩,⟨Z908,(R u101 Z1892 101),Z2770,(R Z4064 u27 27)⟩,⟨(R u21 Z1077 21),Z2053,(R u57 Z2924 57),Z4167⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1339 u122 122),Z2390,Z3524⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z2592 u122 122),Z3989⟩,⟨Z946,(R u101 Z1933 101),Z2804,Z4098⟩,⟨Z1128,(R u106 Z2152 106),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z1128⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1194,Z2211,(R (R Z3183 u58 58) u190 190)⟩,⟨Z400,(R u85 Z1490 85),(R u79 Z2427 79),Z3665⟩,⟨(R u79 Z772 79),(R u36 Z1770 36),Z2678,Z4030⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z2851,Z4139⟩⟩,⟨⟨(R u65 Z70 65),Z1224,(R u37 Z2290 37),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u65 Z446 65),(R u96 Z1541 96),Z2476,Z3817⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1825 36),(R u37 (R u21 Z2720 21) 37),Z4049⟩,⟨(R u21 Z1044 21),(R u36 Z2023 36),Z2889,Z4155⟩⟩,⟨⟨(R u65 Z128 65),(R Z1282 u81 81),Z2358,Z3488⟩,⟨(R (R Z538 u15 15) u27 27),(R u79 Z1595 79),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3908⟩,⟨Z923,(R u101 Z1898 101),Z2778,Z4086⟩,⟨(R u21 Z1083 21),(R Z2062 u100 100),(R u57 Z2928 57),(R u21 Z1083 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1384,(R Z2406 u15 15),Z3551⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4001⟩,⟨Z968,(R u101 Z1937 101),Z2813,Z4102⟩,⟨(R u21 Z1133 21),(R u106 Z2161 106),(R u57 Z3106 57),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1206 u32 32),(R Z2220 u123 123),(R (R Z3207 u122 122) u128 128)⟩,⟨Z404,(R u14 Z1506 14),Z2439,Z3689⟩,⟨(R u79 Z776 79),(R u36 Z1775 36),Z2686,(R Z4034 u27 27)⟩,⟨Z1016,(R u101 Z1995 101),Z2856,Z4143⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1228 96),(R u101 Z2316 101),Z3318⟩,⟨(R u12 Z462 12),(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z2485 u128 128),Z3823⟩,⟨Z896,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101),(R Z4056 u27 27)⟩,⟨(R u85 Z1060 85),(R u36 Z2030 36),Z2898,Z4159⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2369,Z3501⟩,⟨(R u79 Z555 79),(R u79 Z1599 79),Z2571,Z3913⟩,⟨Z928,(R u37 Z1906 37),Z2793,Z4090⟩,⟨(R u85 Z1105 85),(R u57 Z2080 57),(R u121 Z2941 121),(R u85 Z1105 85)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z1392 u92 92) u123 123),(R u79 Z2412 79),Z3610⟩,⟨(R u14 Z684 14),(R u101 (R u65 Z1698 65) 101),Z2626,Z4013⟩,⟨Z972,(R u101 Z1941 101),Z2824,Z4127⟩,⟨(R u85 Z1156 85),(R (R u106 Z2168 106) u122 122),(R u57 Z3118 57),(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1168 85),Z2188,(R u121 Z3144 121)⟩,⟨Z336,(R u21 Z1456 21),(R u79 Z2417 79),Z3635⟩,⟨(R (R u14 Z693 14) u142 142),(R u36 Z1728 36),(R Z2642 u123 123),Z4021⟩,⟨(R Z983 u81 81),(R u37 Z1961 37),Z2838,Z4132⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1217 96),Z2255,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z415 1),(R u14 Z1519 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3755⟩,⟨(R u12 Z795 12),Z1809,(R Z2697 u100 100),Z4042⟩,⟨Z1031,Z2009,Z2869,Z4148⟩⟩,⟨⟨(R u1 Z104 1),(R Z1256 u27 27),(R u14 Z2333 14),Z3325⟩,⟨(R u14 Z476 14),(R u96 (R u79 Z1585 79) 96),Z2511,Z3868⟩,⟨Z901,(R u101 Z1889 101),Z2767,(R Z4061 u27 27)⟩,⟨(R u85 Z1073 85),Z2047,(R Z2910 u128 128),Z4164⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1336 u92 92) u122 122),Z2385,Z3519⟩,⟨(R u12 Z567 12),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z2588 u122 122),Z3981⟩,⟨(R Z934 u81 81),(R u37 Z1913 37),Z2798,Z4095⟩,⟨(R u85 Z1110 85),(R u121 Z2102 121),Z3052,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z349 u69 69),(R u85 Z1482 85),(R u79 Z2424 79),Z3644⟩,⟨(R u79 Z757 79),(R u106 Z1758 106),Z2674,Z4027⟩,⟨Z990,(R u37 Z1972 37),Z2842,Z4136⟩⟩,⟨⟨(R u65 Z67 65),Z1221,(R u37 Z2278 37),Z3252⟩,⟨(R u65 Z437 65),Z1533,Z2462,Z3810⟩,⟨(R u96 Z823 96),(R Z1815 u100 100),(R u37 (R u21 Z2710 21) 37),Z4046⟩,⟨(R Z1039 u92 92),(R u36 Z2018 36),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4152⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1274 121),(R u14 Z2345 14),Z3425⟩,⟨Z512,(R u96 (R u79 Z1589 79) 96),Z2547,(R Z3902 u27 27)⟩,⟨Z920,(R u101 Z1894 101),Z2771,Z4083⟩,⟨(R u21 Z1078 21),Z2057,(R u57 Z2925 57),(R u21 Z1078 21)⟩⟩,⟨⟨Z173,(R (R Z1340 u92 92) u122 122),Z2394,Z3525⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R Z2593 u122 122),Z3990⟩,⟨(R Z957 u27 27),(R u101 Z1934 101),Z2806,Z4099⟩,⟨Z1129,(R u106 Z2154 106),(R (R (R Z3102 u92 92) u122 122) u123 123),Z1129⟩⟩⟩,⟨⟨⟨Z35,Z1195,Z2214,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z401,(R u85 Z1493 85),(R u79 Z2428 79),Z3666⟩,⟨(R u79 Z773 79),(R u36 Z1771 36),Z2680,Z4031⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1986 101),Z2852,Z4140⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1225 96),(R Z2299 u173 173),(R (R Z3262 u123 123) u128 128)⟩,⟨Z455,Z1544,(R Z2482 u128 128),Z3818⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1831 36),(R u101 (R u85 Z2736 85) 101),(R Z4051 u27 27)⟩,⟨(R u21 Z1046 21),Z2025,Z2892,Z4156⟩⟩,⟨⟨(R u65 Z129 65),Z1288,(R u106 Z2361 106),Z3495⟩,⟨(R u79 Z550 79),(R u79 Z1596 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3909⟩,⟨Z924,(R u101 Z1901 101),Z2790,Z4087⟩,⟨(R u21 Z1085 21),(R Z2063 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1085 21)⟩⟩,⟨⟨Z285,(R (R Z1389 u92 92) u123 123),(R Z2408 u15 15),Z3557⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4003⟩,⟨Z969,(R u101 Z1938 101),Z2814,Z4124⟩,⟨(R u21 Z1140 21),(R (R u106 Z2164 106) u122 122),(R u57 Z3111 57),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1213 96),(R Z2221 u123 123),(R Z3209 u122 122)⟩,⟨Z405,Z1507,Z2444,Z3697⟩,⟨Z777,Z1782,Z2688,Z4036⟩,⟨Z1018,(R u101 Z1996 101),Z2858,Z4144⟩⟩,⟨⟨(R u1 Z92 1),Z1231,(R u101 Z2322 101),Z3319⟩,⟨(R u14 Z465 14),(R u96 Z1580 96),(R Z2486 u128 128),Z3824⟩,⟨Z897,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2753,(R Z4057 u27 27)⟩,⟨(R u85 Z1062 85),Z2031,(R Z2906 u128 128),Z4160⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2372 106),Z3503⟩,⟨(R u79 Z556 79),(R u96 Z1634 96),Z2579,Z3914⟩,⟨Z929,(R u37 Z1907 37),Z2794,Z4091⟩,⟨(R u85 Z1106 85),(R Z2086 u42 42),(R u121 Z2942 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1393 u123 123),Z2413,Z3611⟩,⟨(R u14 Z685 14),(R u101 (R u65 Z1703 65) 101),Z2627,Z4015⟩,⟨Z979,Z1957,Z2829,Z4128⟩,⟨(R u85 Z1157 85),(R (R u106 Z2169 106) u122 122),(R u121 Z3132 121),(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R u79 Z343 79),(R u21 Z1458 21),(R u79 Z2418 79),Z3639⟩,⟨(R u79 Z751 79),(R Z1737 u42 42),(R Z2644 u123 123),Z4024⟩,⟨(R Z985 u81 81),(R u37 Z1969 37),Z2839,Z4133⟩⟩,⟨⟨(R u65 Z64 65),Z1218,(R u106 Z2261 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z417 1),(R u14 Z1520 14),(R (R Z2459 u64 64) u176 176),Z3756⟩,⟨(R u96 (R u79 Z811 79) 96),Z1811,(R Z2698 u100 100),Z4043⟩,⟨(R Z1036 u92 92),Z2011,Z2875,Z4149⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1265 121),(R u14 Z2339 14),Z3327⟩,⟨(R u106 Z495 106),(R u96 Z1586 96),(R u121 Z2516 121),Z3898⟩,⟨Z903,(R u101 Z1890 101),Z2768,(R Z4062 u27 27)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2051,(R Z2911 u128 128),Z4165⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1337 u92 92) u122 122),Z2387,Z3521⟩,⟨(R u12 Z570 12),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z2589 u122 122),Z3983⟩,⟨Z936,(R Z1931 u166 166),Z2802,Z4096⟩,⟨(R u85 Z1111 85),(R u121 Z2106 121),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1189,Z2201,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z375 u136 136),(R u85 Z1487 85),Z2425,Z3661⟩,⟨(R u79 Z759 79),(R Z1761 u100 100),Z2675,Z4028⟩,⟨Z995,(R u37 Z1974 37),Z2849,Z4137⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1222 96),(R u37 Z2281 37),(R (R Z3258 u123 123) u128 128)⟩,⟨(R u65 Z440 65),(R u96 Z1537 96),Z2466,Z3811⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1819 36),(R u37 (R u21 Z2716 21) 37),Z4047⟩,⟨(R Z1040 u92 92),Z2019,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4153⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1277 121),(R u14 Z2349 14),Z3427⟩,⟨(R u12 Z516 12),(R u79 Z1591 79),Z2551,Z3904⟩,⟨Z921,(R u101 Z1895 101),Z2776,Z4084⟩,⟨(R u21 Z1080 21),(R Z2058 u100 100),(R u57 Z2926 57),(R u21 Z1080 21)⟩⟩,⟨⟨Z179,Z1378,Z2399,Z3545⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1659,Z2594,Z3997⟩,⟨(R Z962 u27 27),(R u101 Z1935 101),Z2811,Z4100⟩,⟨(R u21 Z1130 21),(R u106 Z2156 106),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1201,(R Z2217 u123 123),(R (R Z3205 u122 122) u128 128)⟩,⟨Z402,Z1496,Z2435,Z3668⟩,⟨(R u79 Z774 79),(R u36 Z1773 36),Z2682,Z4032⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1987 101),Z2853,Z4141⟩⟩,⟨⟨Z88,(R u96 Z1226 96),(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨Z459,(R Z1551 u78 78),Z2483,Z3820⟩,⟨Z883,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2742 85) 101),(R Z4052 u27 27)⟩,⟨(R u21 Z1049 21),(R u36 Z2028 36),Z2895,Z4157⟩⟩,⟨⟨(R u65 Z130 65),Z1293,(R u106 Z2366 106),Z3496⟩,⟨(R u79 Z551 79),Z1597,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3910⟩,⟨Z925,(R u101 (R Z1904 u69 69) 101),Z2791,Z4088⟩,⟨(R u85 Z1103 85),Z2064,(R u121 Z2939 121),(R u85 Z1103 85)⟩⟩,⟨⟨Z286,(R (R Z1390 u92 92) u123 123),Z2409,Z3560⟩,⟨(R u14 Z674 14),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4006⟩,⟨Z970,(R u101 Z1939 101),Z2815,Z4125⟩,⟨(R u21 Z1142 21),(R (R u106 Z2166 106) u122 122),(R u57 Z3112 57),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1214,(R Z2222 u123 123),(R (R Z3210 u122 122) u128 128)⟩,⟨Z406,(R u14 Z1510 14),Z2450,Z3701⟩,⟨(R u14 (R u12 Z788 12) 14),Z1785,Z2691,Z4037⟩,⟨Z1019,(R u101 Z1997 101),Z2859,Z4145⟩⟩,⟨⟨(R u1 Z99 1),Z1235,Z2325,Z3321⟩,⟨(R u14 (R u12 Z470 12) 14),(R u96 (R u79 Z1582 79) 96),(R Z2487 u128 128),Z3825⟩,⟨Z898,(R u37 Z1875 37),Z2764,(R Z4058 u27 27)⟩,⟨(R u85 Z1064 85),Z2035,(R Z2907 u128 128),Z4161⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2379 u78 78),Z3505⟩,⟨(R u79 Z557 79),(R u96 Z1635 96),Z2580,Z3915⟩,⟨(R Z930 u81 81),(R u37 Z1908 37),Z2795,Z4092⟩,⟨(R u85 Z1107 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z2943 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1447,Z2414,Z3612⟩,⟨(R u14 Z687 14),(R u101 (R u65 Z1704 65) 101),Z2630,Z4017⟩,⟨Z980,Z1958,Z2830,Z4129⟩,⟨(R u85 Z1159 85),Z2170,(R u121 Z3137 121),(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
