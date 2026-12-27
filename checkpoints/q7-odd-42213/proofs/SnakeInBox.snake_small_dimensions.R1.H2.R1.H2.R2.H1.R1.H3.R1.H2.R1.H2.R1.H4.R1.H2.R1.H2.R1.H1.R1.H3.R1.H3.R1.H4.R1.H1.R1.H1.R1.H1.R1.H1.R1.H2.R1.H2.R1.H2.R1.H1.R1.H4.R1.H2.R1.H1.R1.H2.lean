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
private def s2743026 : Store4 := (node (node (node (node (node (lf 155653) (lf 4228259887) (lf 14832672917) (lf 8523833435)) (node (lf 112161729912964) (lf 103366241058964) (lf 12913288357382577635406) (lf 3260721)) (node (lf 1270064576834265106) (lf 1630403) (lf 131407277777095) (lf 1597475)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 110621361578709332567834702) (lf 125359358771296))) (node (node (lf 4630683653) (lf 16040452239) (lf 999917878962176198) (lf 139105000063196)) (node (lf 7674638247921714299016) (lf 12819341499) (lf 17114587343) (lf 3244363)) (node (lf 999887088542466190) (lf 6912925767) (lf 136905372803241) (lf 126455112319016)) (node (lf 26391030824968) (lf 14027448519) (lf 9372026984762365821102) (lf 15772467302))) (node (node (lf 4764917767) (lf 11879686313) (lf 4501428942933745877018) (lf 140203706269886)) (node (lf 1220629) (lf 16980091067) (lf 1013431976714698912) (lf 3195245)) (node (lf 417827) (lf 5436383241) (lf 68727060930661) (lf 136351522422836)) (node (lf 385059) (lf 62128917192781) (lf 132507057660081) (lf 138555109113976))) (node (node (lf 2751537159) (lf 12550840499) (lf 16980353243) (lf 3178789)) (node (lf 712727) (lf 12819341489) (lf 125909316706469) (lf 98965710602256)) (node (lf 125906229469349) (lf 1794243) (lf 132507057627309) (lf 16107724912)) (node (lf 4094009381) (lf 1080987069898670224) (lf 2056403) (lf 4094009381)))) (node (node (node (lf 1106053) (lf 7449468967) (lf 120960373522580) (lf 16980599003)) (node (lf 11745239183) (lf 4161159206) (lf 123710025162959) (lf 3277119)) (node (lf 2214813717) (lf 6778626117) (lf 1044962122311188646) (lf 15435874339)) (node (lf 127005338427527) (lf 15906480269) (lf 140203907735783) (lf 131956428636256))) (node (node (lf 11074084997) (lf 62125695688721) (lf 999917328870719638) (lf 139104060407996)) (node (lf 1204243) (lf 12550824091) (lf 53332622934096) (lf 3178833)) (node (lf 999903581216882830) (lf 56630687883271) (lf 1117024664621465768) (lf 136350717116456)) (node (lf 128104984289447) (lf 14966972615) (lf 62129856946225) (lf 139653412798566))) (node (node (lf 11208302727) (lf 132503030833297) (lf 16846151899) (lf 3195139)) (node (lf 172037) (lf 16980091053) (lf 6913040483) (lf 3211631)) (node (lf 55528357437477) (lf 5369266184) (lf 68727060930605) (lf 14362894422)) (node (lf 1433773) (lf 62128917192721) (lf 8892402629997261095088) (lf 1433773))) (node (node (lf 2751602697) (lf 1482805) (lf 16980353229) (lf 3227943)) (node (lf 14429642887) (lf 104466222547104) (lf 1062977070778040516) (lf 123154966773776)) (node (lf 810742502202318980) (lf 5436448837) (lf 139104127393965) (lf 16913031292)) (node (lf 12685025453) (lf 5839151123) (lf 1728691) (lf 12685025453)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 52232641470487) (lf 16846119099)) (node (lf 113811198697607) (lf 1531963) (lf 15101321423) (lf 3227973)) (node (lf 4093911053) (lf 15369609413) (lf 136904835916005) (lf 16912449571)) (node (lf 26940786663461) (lf 6376005711) (lf 140203907735727) (lf 126459138850916))) (node (node (lf 13221601413) (lf 11216124826914795126800) (lf 16711950553) (lf 69826438225983)) (node (lf 3025491222364862709779) (lf 4094124085) (lf 123710025212121) (lf 3244383)) (node (lf 6509830161) (lf 127007486173319) (lf 909419) (lf 13087703092)) (node (lf 1044931881915957412) (lf 16040714383) (lf 62129789829168) (lf 16644923512))) (node (node (lf 13355835527) (lf 16174686353) (lf 6510321755) (lf 3293443)) (node (lf 12147925139) (lf 8523341871) (lf 1876069) (lf 3309935)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 110016382146554406048989228) (lf 15302418532)) (node (lf 1925295) (lf 132505178595473) (lf 1007715) (lf 1925295))) (node (node (lf 92918464454791) (lf 29140413874196) (lf 69825498701915) (lf 3195179)) (node (lf 2214764553) (lf 12752126112) (lf 1062977070777794724) (lf 15771762704)) (node (lf 1368103) (lf 7315497029) (lf 1957999) (lf 125358687682646)) (node (lf 11611185293) (lf 1794259) (lf 2040040) (lf 11611185293)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 47834259308566) (lf 68727664902236)) (node (lf 44533509529617) (lf 4228341811) (lf 17114587355) (lf 3227975)) (node (lf 414364153214615564) (lf 1026932878448541828) (lf 136904835915945) (lf 13087604776)) (node (lf 26391030841380) (lf 5302181903) (lf 131407143362735) (lf 136354743648356))) (node (node (lf 1105927) (lf 132503030849705) (lf 6241869907) (lf 69826371108926)) (node (lf 10403111059) (lf 68723570810925) (lf 123709890896033) (lf 3195235)) (node (lf 1843361) (lf 1035945575395639430) (lf 1958123) (lf 126455917625396)) (node (lf 1044931881915941000) (lf 7583965263) (lf 132507192107217) (lf 17047576702))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 8389402717) (lf 3244301)) (node (lf 188435) (lf 1564847) (lf 59380406698052) (lf 3219847)) (node (lf 88255274414894044026257412) (lf 1925325) (lf 132507057823949) (lf 1925187)) (node (lf 3288703013) (lf 132506252353681) (lf 811059) (lf 3288703013))) (node (node (lf 9887797121270329483268) (lf 103366241173668) (lf 69825364451415) (lf 3326251)) (node (lf 2147663880) (lf 581699) (lf 60480052543558) (lf 139647641436176)) (node (lf 6912548903) (lf 14832771277) (lf 69826572574799) (lf 131955757547606)) (node (lf 15906218125) (lf 14832836819) (lf 2056315) (lf 15906218125))))) (node (node (node (node (lf 155655) (lf 7449485359) (lf 120960776290500) (lf 8523833403)) (node (lf 1216014781417381894) (lf 4228276247) (lf 123710025195735) (lf 3326257)) (node (lf 12550627475) (lf 1728707) (lf 128108608413863) (lf 14362001443)) (node (lf 96218610196615) (lf 13758931085) (lf 110620845065368920025317422) (lf 126458870415456))) (node (node (lf 4630814725) (lf 8781505959783715618958) (lf 999917878962176150) (lf 139105000063164)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 1843297) (lf 3260747)) (node (lf 999903581619568790) (lf 5839052807) (lf 1117024664621465828) (lf 11275165736)) (node (lf 97318121824421) (lf 14966989007) (lf 9372022478413690945710) (lf 131956831289446))) (node (node (lf 4765048839) (lf 132503030833321) (lf 14967087323) (lf 1148555359906676926)) (node (lf 172051) (lf 139100906021045) (lf 1013431976446263456) (lf 3244397)) (node (lf 811043) (lf 5369282628) (lf 62129722662989) (lf 138550545711156)) (node (lf 876591) (lf 7584096337) (lf 132506789224625) (lf 139654620758136))) (node (node (lf 2751537157) (lf 12148170899) (lf 15101305037) (lf 3227941)) (node (lf 5838659603) (lf 12819341473) (lf 130307766132901) (lf 9664225296)) (node (lf 125905424130181) (lf 1925339) (lf 139104127590605) (lf 16643981379)) (node (lf 7315234853) (lf 1080987069898653840) (lf 2056371) (lf 7315234853)))) (node (node (node (lf 1204357) (lf 4228243471) (lf 120960776175764) (lf 16980598971)) (node (lf 13892722831) (lf 4161159190) (lf 140202833862871) (lf 3309887)) (node (lf 4093911067) (lf 5167947781) (lf 1071984270166769830) (lf 876579)) (node (lf 95668787273862) (lf 8707854109071898083468) (lf 132507192058063) (lf 136354475212896))) (node (node (lf 13221568645) (lf 62125695672361) (lf 15101272279) (lf 2089087)) (node (lf 1543675923) (lf 16845856923) (lf 53332622934048) (lf 3211601)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 1117024664621449384) (lf 138549740404776)) (node (lf 128104984289445) (lf 16040714439) (lf 62129856716849) (lf 16107044971))) (node (node (lf 13355786375) (lf 11879653521) (lf 9224371956933029675162) (lf 3227907)) (node (lf 434197) (lf 139100905971885) (lf 106993846205060452603936802) (lf 3244399)) (node (lf 29139809902597) (lf 647245) (lf 62129722466349) (lf 15033172035)) (node (lf 1532077) (lf 101553901350691461298487312) (lf 1085498367919390896) (lf 1532077))) (node (node (lf 139273) (lf 33538661720085) (lf 1135030266232520908) (lf 3309863)) (node (lf 117657878806662) (lf 12752224432) (lf 1062977070778040484) (lf 125353990062096)) (node (lf 1026915284316102788) (lf 6241787981) (lf 8855504637150434525356) (lf 17046683715)) (node (lf 11879686285) (lf 6107586579) (lf 137454121795762) (lf 11879686285)))) (node (node (node (lf 1597587) (lf 12819243183) (lf 52232641372183) (lf 9372081034554964132026)) (node (lf 13892968591) (lf 4228358203) (lf 17114603743) (lf 3293509)) (node (lf 6241624097) (lf 13758931077) (lf 128108608659625) (lf 17046683683)) (node (lf 22542605918217) (lf 7449747535) (lf 132507191861423) (lf 15301697636))) (node (node (lf 11074183301) (lf 11216124826914660876304) (lf 136354476007638) (lf 69827176546398)) (node (lf 10134659219) (lf 68723570860085) (lf 123710025179345) (lf 3277151)) (node (lf 6509830161) (lf 127008023044231) (lf 876643) (lf 117659824472116)) (node (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 62129789599792) (lf 16912449643))) (node (node (lf 11208417415) (lf 8855234388183685070992) (lf 8389369947) (lf 3326211)) (node (lf 12147925125) (lf 1432213954964701230) (lf 59930162520101) (lf 3342703)) (node (lf 55528894275589) (lf 1695949) (lf 110016824881924623630434348) (lf 15435874371)) (node (lf 1925307) (lf 132506252353741) (lf 1007699) (lf 1925307))) (node (node (lf 92918464454789) (lf 32988905898004) (lf 53332690001999) (lf 3244331)) (node (lf 17593662603272) (lf 12617908384) (lf 1892455) (lf 131951059927056)) (node (lf 3154452519) (lf 7315628109) (lf 69826572574823) (lf 126458199326806)) (node (lf 15906218149) (lf 1728659) (lf 2040024) (lf 15906218149)))) (node (node (node (lf 2483101701) (lf 11745419407) (lf 51682885550102) (lf 68727664902204)) (node (lf 2951623176328392572936) (lf 4228341787) (lf 140202699579599) (lf 3342663)) (node (lf 12819112087) (lf 1630279) (lf 136905372803301) (lf 117659019165736)) (node (lf 216195324652584968) (lf 7449862223) (lf 140203773255855) (lf 138553766936676))) (node (node (lf 2617319431) (lf 11879702673) (lf 6376087635) (lf 140204511707358)) (node (lf 12013723795) (lf 8389107765) (lf 1013431976714764496) (lf 3228003)) (node (lf 15100813457) (lf 5436399685) (lf 1925347) (lf 12080472116)) (node (lf 385069) (lf 62128917192783) (lf 132507192107185) (lf 136355548954736))) (node (node (lf 1122313) (lf 3557187603) (lf 8389369933) (lf 3211535)) (node (lf 5838659603) (lf 17114325167) (lf 59380406698020) (lf 3342715)) (node (lf 99517413531813) (lf 1695939) (lf 132507057823917) (lf 1597547)) (node (lf 4094042157) (lf 1080987069898670284) (lf 679987) (lf 4094042157))) (node (node (lf 112711552868493) (lf 103366241173652) (lf 69825364418639) (lf 3178801)) (node (lf 2147647496) (lf 680003) (lf 60480052543526) (lf 11274616867)) (node (lf 56627600613383) (lf 15906513101) (lf 69826572574767) (lf 136353804124246)) (node (lf 8707709976289488437388) (lf 14832836805) (lf 8523849851) (lf 8707709976289488437388))))) (node (node (node (node (lf 286739) (lf 4228243495) (lf 120960776290452) (lf 114248139091603012690067514)) (node (lf 1216014783430647814) (lf 3422871575) (lf 140202833862875) (lf 3211583)) (node (lf 14698111123) (lf 1859779) (lf 1071984270166999238) (lf 15033172003)) (node (lf 127005338443943) (lf 15906611405) (lf 110621361578709332567638062) (lf 15033262176))) (node (node (lf 9463472261) (lf 1450033) (lf 972895731106496662) (lf 139104999932092)) (node (lf 7674638256168252850312) (lf 16845873339) (lf 53332690051153) (lf 3293515)) (node (lf 999903581619568782) (lf 6912794631) (lf 1080992019110461608) (lf 15771959336)) (node (lf 92919941079177) (lf 16040730831) (lf 1974385) (lf 136354877866086))) (node (node (lf 9597689991) (lf 11879686289) (lf 16846135515) (lf 3162371)) (node (lf 3556941843) (lf 12685058221) (lf 1013430876934635680) (lf 3309933)) (node (lf 1351717) (lf 4698177544) (lf 62129722662957) (lf 139650057355316)) (node (lf 876603) (lf 6510223377) (lf 1085498367919587536) (lf 139654889193596))) (node (node (lf 73733) (lf 12550824083) (lf 16980386013) (lf 3309861)) (node (lf 5838659591) (lf 12819243169) (lf 128108474179749) (lf 13087408144)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 139104127590573) (lf 16644595832)) (node (lf 7315365933) (lf 1728595) (lf 1859795) (lf 7315365933)))) (node (node (node (lf 1597573) (lf 7449600047) (lf 1761367) (lf 17114816731)) (node (lf 113811198713999) (lf 3355754518) (lf 15101321431) (lf 3350935)) (node (lf 4093911061) (lf 6778560517) (lf 1071983720075411622) (lf 1925155)) (node (lf 126455515504774) (lf 1695823) (lf 132507192058031) (lf 138553498501216))) (node (node (lf 10000375941) (lf 62125695639569) (lf 16711885015) (lf 69827243663455)) (node (lf 3422724115) (lf 9224227824150620029082) (lf 53332622835744) (lf 3277139)) (node (lf 270353) (lf 127008023109831) (lf 1925227) (lf 139649252048936)) (node (lf 128104447385737) (lf 13893165199) (lf 62129722499121) (lf 16108052592))) (node (node (lf 10134610055) (lf 16174686377) (lf 1810525) (lf 3252619)) (node (lf 3556941829) (lf 1564735) (lf 15504023779) (lf 3260783)) (node (lf 55528894308389) (lf 745549) (lf 68726792429645) (lf 15033983072)) (node (lf 1925293) (lf 132506252353743) (lf 1085498367650955440) (lf 1925293))) (node (node (lf 2751602697) (lf 32988906012708) (lf 1826911) (lf 3326247)) (node (lf 2214780949) (lf 12752224416) (lf 1044961022799544484) (lf 126453501706256)) (node (lf 1026919682362613892) (lf 7315529805) (lf 9298240007368015970476) (lf 17047249022)) (node (lf 15906250925) (lf 12470404365078690807826) (lf 2039929) (lf 15906250925)))) (node (node (node (lf 106662426886276) (lf 11879702671) (lf 51682885648454) (lf 2072701)) (node (lf 1187857) (lf 4094124083) (lf 140202699612375) (lf 3342661)) (node (lf 6241296397) (lf 125907840311429) (lf 136905372803303) (lf 98967321215016)) (node (lf 26940786663433) (lf 6375989319) (lf 140203773452495) (lf 15772450916))) (node (node (lf 13221666949) (lf 11879702697) (lf 1794139) (lf 69827176546366)) (node (lf 10403094675) (lf 8389107771) (lf 123709890961617) (lf 3293535)) (node (lf 1319057) (lf 963883583311200390) (lf 1007723) (lf 123157382692916)) (node (lf 1044928033423917192) (lf 1712209) (lf 62129655382064) (lf 16913358972))) (node (node (lf 13355901063) (lf 1466419) (lf 68725987057741) (lf 3350935)) (node (lf 98966046916740) (lf 1564859) (lf 55531981545509) (lf 3252619)) (node (lf 88253503491431971867082756) (lf 1679555) (lf 110016824868412175078228012) (lf 15436636262)) (node (lf 128655344124076) (lf 123709085556881) (lf 1007667) (lf 128655344124076))) (node (node (lf 79174032212100) (lf 99517816152213) (lf 69825498701911) (lf 3260715)) (node (lf 2147663892) (lf 1597507) (lf 56631493189671) (lf 136349106503696)) (node (lf 56628003282983) (lf 3984911095072614285324) (lf 62129856897103) (lf 14362173526)) (node (lf 12684992653) (lf 14698602707) (lf 16712007896) (lf 12684992653)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 122610110881991) (lf 68727664771132)) (node (lf 6493974569610265067656) (lf 8254906427) (lf 14967038159) (lf 3162443)) (node (lf 14966595727) (lf 5839118407) (lf 132506789388457) (lf 123156577386536)) (node (lf 22542538801160) (lf 7449731087) (lf 9372026984762366017710) (lf 139653278580836))) (node (node (lf 4764803079) (lf 16174686383) (lf 8255168603) (lf 140204511707326)) (node (lf 14161240211) (lf 8389107757) (lf 8302034753247350751392) (lf 3309923)) (node (lf 303139) (lf 4765294601) (lf 2056427) (lf 15772057652)) (node (lf 483373) (lf 6510223437) (lf 132507192074417) (lf 138554572243056))) (node (node (lf 2751537159) (lf 483379) (lf 15101305051) (lf 3244303)) (node (lf 188423) (lf 2089151) (lf 55531914428452) (lf 9663963152)) (node (lf 125905692598437) (lf 1794255) (lf 139104396091597) (lf 1925315)) (node (lf 3288702989) (lf 1008921229322190992) (lf 67076786634802) (lf 3288702989))) (node (node (lf 94567664820356) (lf 99517749035156) (lf 12913153249393756520526) (lf 3211569)) (node (lf 1269787) (lf 811075) (lf 56631426072614) (lf 12080021539)) (node (lf 6912598055) (lf 14027432077) (lf 69826438291535) (lf 138552827412566)) (node (lf 1433647) (lf 14832836757) (lf 8389615707) (lf 1433647))))) (node (node (node (node (lf 9518817198302440767492) (lf 3154436111) (lf 118761350267028) (lf 17114833147)) (node (lf 9731956871) (lf 4228177943) (lf 15101321435) (lf 3244351)) (node (lf 119859250946194) (lf 1613893) (lf 1071984270166999206) (lf 15301640227)) (node (lf 127004935774343) (lf 14832738445) (lf 110621361574202983892762670) (lf 15772418144))) (node (node (lf 10000343173) (lf 62125695688745) (lf 999917878962077846) (lf 1139548160517701820)) (node (lf 7674638256168252833928) (lf 12819325083) (lf 53332690051105) (lf 3342667)) (node (lf 999903581619536014) (lf 56630687948871) (lf 1117020816129425576) (lf 131952670539816)) (node (lf 128104447402149) (lf 14027448463) (lf 62129856946257) (lf 138553901154406))) (node (node (lf 10134560903) (lf 16174686381) (lf 14832853147) (lf 3187075)) (node (lf 3556941843) (lf 16980091061) (lf 1859683) (lf 3342701)) (node (lf 29140078370853) (lf 5369282568) (lf 68727060930637) (lf 14362001475)) (node (lf 10994736881380318609442) (lf 7583965201) (lf 1085498367919587504) (lf 10994736881380318609442))) (node (node (lf 2751537157) (lf 102266662445202) (lf 139103322218701) (lf 3211559)) (node (lf 14429642899) (lf 12685025441) (lf 130307497435301) (lf 117657408552976)) (node (lf 125906229436549) (lf 1679437) (lf 130307497500845) (lf 16912449603)) (node (lf 11879686309) (lf 6107619411) (lf 1859763) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 4058562945784431820814) (lf 52232641470535) (lf 17114816699)) (node (lf 11745222791) (lf 4161060886) (lf 140202833862863) (lf 3178821)) (node (lf 6241394709) (lf 11953940561512599404548) (lf 132506789404901) (lf 16107044899)) (node (lf 1384489) (lf 5436465223) (lf 140203907735759) (lf 139653010145376))) (node (node (lf 11074117765) (lf 11215841098488869093392) (lf 136904298930391) (lf 69827243532351)) (node (lf 5570207763) (lf 1548349) (lf 53332488618016) (lf 3211615)) (node (lf 794657) (lf 118211393151111) (lf 893035) (lf 12080144436)) (node (lf 792726454291169416) (lf 16040845519) (lf 62129789829200) (lf 16643981419))) (node (node (lf 11208351879) (lf 132503030800529) (lf 68725987057755) (lf 3260675)) (node (lf 3556941829) (lf 8523341883) (lf 1053968771944571074) (lf 3285391)) (node (lf 55528088969221) (lf 876635) (lf 68726792429613) (lf 15301640259)) (node (lf 1532079) (lf 123709085573265) (lf 1085497268139327664) (lf 1532079))) (node (node (lf 335881) (lf 32988906012692) (lf 53332690034775) (lf 3162411)) (node (lf 1543675913) (lf 104466222547104) (lf 1062975421309026468) (lf 9664552976)) (node (lf 1026919682631049348) (lf 6241755205) (lf 9298226494919463764140) (lf 123159664394326)) (node (lf 12684992677) (lf 1761491) (lf 16712007896) (lf 12684992677)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 51682885648406) (lf 68727732019293)) (node (lf 26940249612297) (lf 8254890043) (lf 14967070935) (lf 3211591)) (node (lf 270233571573268492) (lf 15369543813) (lf 132506789404841) (lf 11274838056)) (node (lf 26940786647049) (lf 7449731143) (lf 140203773452463) (lf 131956697071716))) (node (node (lf 13221798021) (lf 97318524493969) (lf 6376104027) (lf 69827176415294)) (node (lf 12013707411) (lf 4094074925) (lf 123709890961569) (lf 3318163)) (node (lf 15100813457) (lf 1035941177349128326) (lf 1941739) (lf 125356405981236)) (node (lf 1044931881915957384) (lf 6510223439) (lf 132507192107241) (lf 17046683755))) (node (node (lf 13356032135) (lf 434227) (lf 6510321741) (lf 3178765)) (node (lf 1237015) (lf 17114325179) (lf 59930162274341) (lf 3187075)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 139104396091621) (lf 876611)) (node (lf 1417261) (lf 132505178579089) (lf 811091) (lf 1417261))) (node (node (lf 92368171745412) (lf 103915996881045) (lf 69825498701903) (lf 3309867)) (node (lf 1476558856) (lf 565315) (lf 61029808136231) (lf 138548129792016)) (node (lf 2751782919) (lf 14027432133) (lf 62129856897071) (lf 15772336214)) (node (lf 15906349229) (lf 14430134419) (lf 16712007896) (lf 15906349229)))) (node (node (node (lf 2483200005) (lf 16040583343) (lf 119311441649815) (lf 68726725247036)) (node (lf 7674566190327676371080) (lf 4501284810151336230938) (lf 17114587351) (lf 3195211)) (node (lf 855771900466610318) (lf 6912860231) (lf 136904835899561) (lf 125355600674856)) (node (lf 26391030841352) (lf 4058707078566841466894) (lf 8855513644349823500462) (lf 15435915366))) (node (node (lf 2617434119) (lf 132503030849681) (lf 6376087579) (lf 140204511576254)) (node (lf 7748434236364146507923) (lf 12685107381) (lf 1013431976714764448) (lf 3178861)) (node (lf 319523) (lf 5436399625) (lf 1941613) (lf 131953475846196)) (node (lf 876589) (lf 7583965261) (lf 132507191877809) (lf 139654083887216))) (node (node (lf 73735) (lf 417811) (lf 139103322218715) (lf 3277083)) (node (lf 5838659591) (lf 17114325167) (lf 59380406452260) (lf 92368640737296)) (node (lf 99517145063557) (lf 1925327) (lf 139104396091565) (lf 16107044931)) (node (lf 7315267629) (lf 1080978823360118928) (lf 2056419) (lf 7315267629))) (node (node (lf 112159850864772) (lf 846776247694688404) (lf 12913288357932669026382) (lf 3244337)) (node (lf 6107389979) (lf 1614019) (lf 60480052314150) (lf 548899)) (node (lf 6912532487) (lf 14832738501) (lf 69826438291503) (lf 139652339056726)) (node (lf 3288719399) (lf 14564237461) (lf 8389615675) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1052302c5350c09 0x17ec31b47c78642 0xb5c16d81d48f93 0x1f362e986368f97) (w 0xa323e7c49b0841 0x106a3e8c4fd0bb2 0x5cc14447d38642 0x19cc0ab81c705a2)) (q (w 0x192c323864d0cc2 0x18d23eac0070c8a 0x178431d47d78ae6 0x155c01a83188fb3) (w 0x18243108403080a 0x1ac07c47db87e2 0x1f7e2ea828a8fbb 0x1f86248848706c9))) (q (q (w 0xa2a3f1c5db082d 0x181c31047e584ae 0x1fa6065826e8fcf 0x1cfc3a185570e6d) (w 0x1fb609c878c8fd7 0x1fbe16a82d903a9 0x18923f8c4c909f1 0x4e43c547f38c0e)) (q (w 0x1fde36c869e8feb 0x12fa3fcc2c70fe5 0x108a3fdc1390926 0x1ccc3a283ef093e) (w 0x1ffe16e863e8ffb 0x18ca400c48d0845 0x201620a88038ba6 0x752403c6070c45)))) (q (q (q (w 0x20260ad81610f2a 0x752405c18700b1 0x81c144480d8482 0x93417942078416) (w 0x203e12b82708417 0x188a408c5570c51 0x5c414448138bc6 0x19dc35b86a4902b)) (q (w 0x75240bc1c706a2 0xb0416485390b22 0x344131827a9033 0x207606880149037) (w 0xe761cc839d1009 0x1892402c24d05d5 0x195433c481f858e 0xfbc2024679838e))) (q (q (w 0x208e16e81269043 0xb1c0ad87cb05d5 0x209e2ec84dc904b 0x904414c60b03a9) (w 0x79c0ea482b846a 0x1d963b28014905b 0x18a2417c55d0c51 0x180431b48318a7e)) (q (w 0x20d6304844a9067 0x71a41bc4670975 0x11943f946778cee 0x20ee2b986389073) (w 0x208e09c84931045 0x20f622c82bb0c39 0x9ba40ec0d31039 0xfbc211483f84ae))))) (q (q (q (q (w 0x210e2fd861c9083 0x17aa422c14d04d9 0x175430e46118c22 0x21261668288908f) (w 0x12b2425c4750829 0x213e23a884d8786 0x160c1a887f70d91 0x214e12b828890a3)) (q (w 0x192a42ac6070c75 0x1c33988578daa 0x13b40f9856c90b3 0x7cc0dc485b89d2) (w 0x75242ec56d03da 0x1134204485f8596 0x217e161885e90c3 0x1a82431c31b0685))) (q (q (w 0x215e1a8800710ae 0x12ba432c0230339 0x41c094486788b2 0x21a60b8828c8253) (w 0x136a435c25704d9 0x53426e486d8ba2 0x194e32a865290df 0x18ca32ac263017d)) (q (w 0xabc17748718b4e 0x21d61e184ae90e7 0x171c1d0856106c9 0x171243bc3010b9a) (w 0x75243cc5cd03da 0xf0c1a3487b8c1e 0xd1a43fc06f10fb 0x38420d488180de)))) (q (q (q (w 0x221612b828c9107 0x186a443c4751105 0x35c07c48898a92 0x22361e484ac9117) (w 0x1a281c5030be1 0x15ba325c64d0c96 0x19362e385cd06f6 0x3e2447c3b50b99)) (q (w 0xfd4308489180d2 0x224e03783448c23 0x75244ac3710c31 0x21640e34897830a) (w 0x22661e284ae90b3 0x226e0a2830709d9 0x227630782650bd5 0x71a44fc3c30685))) (q (q (w 0x176414446738ce6 0x228e2e884d89143 0x752350c6a106a1 0x16c07d48a5857e) (w 0x22a60148076914f 0x9fa455c1ef04f5 0x1ac36f48ad84aa 0x159427548af80de)) (q (w 0x22ce2ea86369163 0x19163238645000d 0x1062323c12f0955 0x14f443d48b581c2) (w 0x22de03486e690f7 0xba245cc0dd01f1 0x30407a48bb826a 0x22fe303863c917b)))))) (q (q (q (q (q (w 0x1b9a460c2cd051d 0x33407d48c3826a 0x231e03280fa918b 0x2326060844d0809) (w 0xa32465c0e10519 0x384466c4190bb6 0x234618b84ec919f 0x3e2469c1070249)) (q (w 0x116430c48d580de 0x23660a6819c91af 0x227a46dc5fb1079 0x211c13748dd860e) (w 0x17ac12a826e91bf 0x238e15d826e91c3 0x239e12b88e58196 0x3d2474c4750951))) (q (q (w 0x11d425548eb8196 0x23be1e284ac91db 0x49a478c06f01f5 0x30420448f381ae) (w 0x23de03788d891eb 0x23e638d84750e59 0x29404e837d07b5 0x23f605a812091f7)) (q (w 0x17aa47fc5410c31 0x186a154c2ab0552 0x1aba155c5490572 0x12043fbc3510fee) (w 0x229616288a49203 0x18ca481c4590951 0x1a437449058af6 0x2426037819e920f)))) (q (q (q (w 0x13aa485c3a10979 0xfbc203490d8a7e 0x24462ec84da921f 0xdec2e3491384e2) (w 0x10c42f949158b9a 0x10642eb84f8922f 0xbb411d88a49233 0x9143e5491b85e2)) (q (w 0x17ca48ec2ed05e6 0x79c13c491f885e 0x79e0f686230bc6 0x292490c3c7068d) (w 0x15cc31949238112 0x249e2cb81d4924b 0x243a494c4890841 0x120c210492b8856))) (q (q (w 0xfbc212492d87ea 0x24c61f88106925f 0x24ce16387b51149 0x13ba49ac4930c7d) (w 0x132427d4937860e 0x9840b582789273 0x15fc40b493b8396 0x175c27e457d8afa)) (q (w 0x2076180881c927b 0x13ea49fc17909fd 0x8f417849418ae6 0x25162e884f89287) (w 0x1f824a3c5fb0c65 0x1fba3f0c7310e7a 0x252617682f3048e 0x130a4a5c48d0985))))) (q (q (q (q (w 0x186a4a6c3cd0912 0xc6c286494f8a82 0x254e28885f492a3 0xd224aac5150bed) (w 0x8441784957878e 0x256616288a50fde 0xbb417982450fdd 0x8ec044822292b7)) (q (w 0xb1445289590fde 0x178c13d495992b6 0x257e49e841892bb 0x21024b0c4650c51) (w 0xa414049638856 0x155c3114965804e 0x25a631187b492cf 0x20b24b5c3210ef1))) (q (q (w 0x12c284482d8426 0xa04130882c92db 0x251a416c2f304f6 0xac276496f8ae6) (w 0x25ce2f3827892e3 0x13124bac5e704f9 0xe24040497786f6 0x194e329800692f3)) (q (w 0x8f4178821f0b95 0x25f62fd861892f7 0x25fe266850f0a11 0x1be24c0c06d0691) (w 0x49a4c1c7bf045a 0x21c05249858112 0x26260b3827c930f 0x9f24c5c5710c79)))) (q (q (q (w 0x15cc2d848ab9156 0x263e1e385b4931b 0xc844c8c4c909f9 0x265643d863c9327) (w 0x265e09c87ef05e1 0x21ea4ccc4650809 0xb040ea499b842e 0x1334282499d8592)) (q (w 0x26862fd8634933f 0x190431f859110f5 0xa2c166863e9347 0xbca4d2c5d50bf2) (w 0x13ba4d3c2c5048e 0x26ae31089a98bbe 0x20b42f185370c45 0x20b616382ed04f6))) (q (q (w 0x26b601781f102d5 0x168a309c53d0c25 0x14e42cf45a38a72 0x167629c859c8b3f) (w 0x133a19bc301066d 0xc0419a44cf860a 0xc6617f8318866b 0x168219cc3010671)) (q (w 0x14dc2b545a18a72 0x15b629b856c8ad7 0x15522b7c5370add 0x14bc2a945558a5e) (w 0x154629785508aa7 0xfb20c0c13f0301 0xbdc18743ed85f6 0xcae17c832a861f))))))) (q (q (q (q (q (q (w 0x16120aac13d02a9 0x14c42c345858a62 0x160629885808b0f 0x132a2c1c5310b05) (w 0x4f40ab44cb8a66 0x56609e815882af 0x21da0f3c2cb03cd 0x14dc42e4877839a)) (q (w 0x256e09a895a90bb 0xe723edc3610fb5 0x14c42be439d88f6 0x256609a89588afb) (w 0x1a3eac13d0fa9 0x192400346518ca2 0x1e32780068c93 0x71a327c66f038d))) (q (q (w 0x19d40e3466f8ce2 0x19c634e8350838f 0xd4233ac69f06a1 0x1a941a8469d8d46) (w 0xd4635383508d3f 0x132a1f6c6ad07d9 0x1ae426546a38d76 0x132e35e84ca8d4b)) (q (w 0x193a302c6db0c09 0x1b5c338464f8dae 0x1a9e36c86c08ce3 0x19ba324c6d90c91) (w 0x1b6433a466f8db2 0x1a9636c86a48ceb 0x19a2331c6d50cc5 0x1b5434846698daa)))) (q (q (q (w 0x1a6636a86988d23 0x1b32351c6d50d45 0x1b3c34046ad8d9e 0x1e36780068d03) (w 0x1a720e3c6cf038d 0x1adc349469d8d9e 0x1ad635b86b48d27 0x1a7a328c6b70ca1)) (q (w 0x1a34336469f8d6e 0x1a0e34686828cdb 0x52346c75d0029 0xc0c00a435b86b6) (w 0xbfe17f80148607 0x5235bc7010029 0xbd400a46b98eb6 0xc06180801485eb))) (q (q (w 0x52182c3050029 0xd8400a435586aa 0x1aee38c801486c3 0x5235ec7510029) (w 0x1db400a46c18ed2 0x1b3e3b080148d9b 0x5236ac7490029 0x1d3400a46d78eaa)) (q (w 0x1b6e39880148db3 0xd9200ac6e50029 0x341b240138026 0x460088364801b) (w 0x1a921b2c1430995 0x50c35144cb8286 0x1a961ab87da8d47 0x13ba372c14d1225))))) (q (q (q (q (w 0x53426f47018a7e 0x534413826c8e33 0x96c12c88588e63 0x9cc137814b0e93) (w 0x22ac014816a8e9b 0x4c3b2475184fa 0x1d563d8800d0022 0x18923adc91104d9)) (q (w 0x1d862b5875d83ee 0x1da60b0826304f9 0x205a3b6c541131d 0x137429781df06e2) (w 0xc8439c47b189b6 0xfa4191864a8fb7 0x1ce2488c4170836 0x9f2489c73f0ae6))) (q (q (w 0x1d8431049af82be 0x26c61e684ba8ec3 0x266a4d9c0690341 0x18fc32081e983d2) (w 0x127c16e82f105da 0x26ce11689b29337 0x21124dac3070811 0x18d24dbc94f0baa)) (q (w 0x95414549b98ae2 0x98401982789377 0x84c0ea893b9276 0x20b417982ed03ce) (w 0x136c2e88618905b 0x26fe1e18348937b 0xe144e0c1f30ad5 0x18940f688289387)))) (q (q (q (w 0x10b42f948298c52 0x5d40bd8858938b 0x2726303863e938f 0x5aa416c2c71059) (w 0x9e413d803303e6 0x272e31486250bc6 0x24ee130893b04f5 0x2736122823b03a9)) (q (w 0xba24e7c0d90c95 0x5e427d49d1859a 0x20ca4e9c4c90ae6 0xf041a8483388e2) (w 0x180422043bb8776 0x275630086328883 0x16ba4ebc5e30c4d 0x178421249d98a86))) (q (q (w 0xeec23889d493b7 0x27641a849d58b56 0x12b423b84710c62 0x2766167867913aa) (w 0xeec31a86030cf1 0x3ea4eec8330b56 0x278632589df8192 0x67a4f1c1791271)) (q (w 0x215a4f2c0f9050e 0x14ac283485781b2 0x14bc29885b093cf 0x4fc09e819893d3) (w 0xfdc07380be93d7 0x27be09a86ea93db 0x27c634f86c50aa9 0x194a4f9c0dd0ca5)))))) (q (q (q (q (q (w 0xa2a4fac06300ba 0x19e4329825d01b2 0x53c0a4817702e6 0xa2a4fbc1a1033e) (w 0x27ee06c89f984be 0x27d64fd89f513ed 0x15aa4fbc4710955 0x27fe31189fd870a)) (q (w 0xa2a500c4950ea9 0x182c3124a038bb6 0x281e04580a2940b 0x127c504c2dd1391) (w 0x27de22889f69417 0x2792506c3830101 0x18c3294a0f80de 0x78c0cc81a102ee))) (q (q (w 0xe6c1a889f513e2 0x12bc256845108ae 0x27ec1e185b50b66 0x27a44f58615141e) (w 0xdc18c49f5825e 0x36406180f49423 0x28560bc84fc9427 0xbe443f4a178992)) (q (w 0x34406982f49433 0x27d650c89f49437 0x68250cc2dd0c81 0x287e0a28a1d80de) (w 0x1d52510c3850c49 0x201c312838508c2 0x125c3aa4a238c0e 0x30c3284a25893a)))) (q (q (q (w 0x13242b984f8944f 0x68426b85b49453 0x28ae03783c30692 0xa32516c5d50511) (w 0x443664a2f82ee 0x16ba518c7b9001a 0xb741774a338a7e 0x14bc29885ae946b)) (q (w 0x50c26d8706946f 0x3744e74a39827a 0x18cc14e8678939f 0x12b42d589d513ba) (w 0xc1c06088608b57 0xf0c1a480fb095e 0x5dc4f04a3b80de 0x19e412e8289032a))) (q (q (w 0x278622b83510d42 0x27544ee82cf0cf1 0x27761f78a3a93ab 0x27544ec89e1095d) (w 0x16ac4fb84771426 0x1d1c381822b044e 0x28d43bf45ab8eea 0x8944ee87710b56)) (q (w 0x230a2d5c12f13ea 0x8b409785ab13ba 0x27ca2d5c2c713ea 0x3ec50980f90192) (w 0x27562a084d89187 0xbdc17e874f0ece 0x14d430d87b293b3 0x17ec4a749dd8a5e))))) (q (q (q (q (w 0xa5c33c83ba93c3 0x187c30c84af0bfa 0xb4c0e3868893e7 0x30420249f58526) (w 0xfbc0978a3a947b 0x28fe29a86189477 0x17f448049f393e6 0x12ba520c8430c3a)) (q (w 0x4bc22c89f30b5a 0x290e12e85dc93e7 0x291615a85ff0c39 0x1c0c113822b13e5) (w 0x28ec3b8877d1456 0x190a2d5c5ab13b2 0x5d427d49f385ba 0x3a43b24a2b8aee))) (q (q (w 0x80c31a4a3b81ce 0x70c1184a478402 0x30407d41bf837e 0x3e401f819c8387) (w 0x1a9c33e4a4980ba 0x77c1b682310aa6 0x19c435f85528d4f 0x2936031819c9497)) (q (w 0xbba525c52f1495 0x77c5254a4f8fde 0x7fc5168a469497 0x10c1954a2d8402) (w 0x7643d8819d0992 0x1a5c5168231037a 0xe5423886750cfa 0x8c4327867a8f63)))) (q (q (q (w 0x294e01084de94a3 0xa22354c6710d51 0x77c2a94a55859e 0x295612e8a5494af) (w 0x296607c81950519 0x8c252dc02101f5 0xc340ec86450cf6 0x297626c84db05ee)) (q (w 0x1ec4329830d1125 0x297429982fd06a2 0x3ec07c80ab01ba 0x1a9c238839100de) (w 0x28e43d8c3bd145a 0x29761e28a2d0d4e 0x1dac0ce814f0ca5 0x201c0e081ff0d8e))) (q (q (w 0x14fc0ef86a70aa6 0xbe417b889294bf 0x1acc34081be94c3 0x22b20dfc4811202) (w 0x1a0626d85dd028a 0x8c40ee81db0231 0x19f426a819d03fe 0x1a6a0eec30d0c92)) (q (w 0x224c0a7832b0ca6 0x1a0426481dd09be 0x6fc21d843f087a 0x37452f8a3914c2) (w 0x3ec07c80c10156 0xef4163839100de 0x12ac2578a5d078a 0x77629984da837f)))))))) (q (q (q (q (q (q (q (w 0x1abc26c830d0c91 0x1ace48084810a66 0x6fe09785ab037d 0x1c443d8c3c50f61) (w 0x268c1628a3494bb 0xf1437b82dd026a 0x1ef452e87c5044a 0x12bc255846d037e)) (q (w 0xd420dfc5ab025e 0x14bc2a682310d06 0x11dc30c8a4703b6 0x1a0e2fd884308e2) (w 0x297610081ff051d 0xbf452882950bb9 0x76c17d86ff0eae 0x17ec4218683148e))) (q (q (w 0x1d5e2978a3e8d07 0x28fe09f813d0339 0x12bc2d583c50d05 0x153c0ed861e8d07) (w 0x1d5c5228a5094bf 0xcac4494a5f94be 0x3744f186530d36 0x67406c814f09ae)) (q (w 0x17f430c806f01f2 0x1a6e1c887571202 0x2294531c1351469 0x1a6c3ac86e30ed6) (w 0x228c30c469b895e 0x1a6a532c54d06d2 0x297c0fe820303fe 0x4bc2578a65044a)))) (q (q (q (w 0x299e0378a3e8d37 0x12bc34183c50d36 0x191c0df85ab025e 0x1a6e02084fc837f) (w 0x97432480dd14b1 0x29a61188a510cfa 0x13e2535c4c909b5 0x296a536c3950736)) (q (w 0x2ac3294a5b80c6 0x65c0a780fb01f2 0x1a6e01f869a94df 0x65c2ec86a709b5) (w 0x29c607c8a5914ba 0x8c410088ad0511 0x6440a7864b0cfe 0x1f12456c14503b2))) (q (q (w 0x4d45274a73893e 0x28e2527c7b90df2 0x17320e0c1c10d4e 0x132426c4a758b12) (w 0x29e6037819c94ef 0x2932529c14f14a5 0x1afc363864514de 0x29be1db86a0949b)) (q (w 0x29ee1b7837309bd 0x29f635080c30c95 0x192253fc1150135 0x3e433e80dd01b2) (w 0x7640cb814f0462 0x215c52c4a81827a 0x137c2ec853314b6 0x29ec5258a3909b6))))) (q (q (q (q (w 0x21453f48579492 0x37406c86490cb6 0x53c54080f901f6 0x11dc42b813d032e) (w 0x21625384a5086e 0x18cc36583930b05 0x3642e88a5b0c96 0x29ac26d84df1492)) (q (w 0x1a9c0e08a8114e2 0x28b404241c1945a 0x7060e084ac810b 0x129e13f85e30c49) (w 0xf140e0465b858e 0x6fc2d58085095a 0xb1c4184085825e 0xbdc17e876709b2))) (q (q (w 0x6fc22680850383 0x14d42988632810b 0x215e30186368d4f 0x292e3d987f90f6d) (w 0x3ec0558a7f14d1 0x10dc4804a5981f2 0x29fe1b984d894e3 0x194c228845706a1)) (q (w 0x2a0607c80d901ba 0x29cc541c5890c81 0x2a163de87c50f4e 0x2a14320857113c5) (w 0x196c3e28a7305ba 0x5140cb80fb0182 0x3245404197889a 0x1f2c5424a8781f6)))) (q (q (q (w 0x293a542c7b50f8a 0x75c54282c70fe6 0x4541cc809b14b2 0x292c11283b7068e) (w 0x5e40ff80fb089a 0x3ec54380c9033a 0x29a204dc44d1496 0xa2410082d3037a)) (q (w 0x1a2452b84db0bb2 0x1a40ca8007149a 0x235406c809b00c6 0x4bc0cb8a4914f6) (w 0x6fc042844d1496 0x1fe4389409b8b56 0x1fe43b541158e22 0x113408a809b0ece))) (q (q (w 0x1a6a042c085037e 0xfbc204409b8992 0x12b41c98632822b 0x14bc0ee419588ee) (w 0x153c0ed861a832f 0x776451861a837b 0xbfa1ccc3b7068d 0xf141a44689806e)) (q (w 0x153c43681bc9147 0x6fc22c8084837b 0x6fe03188c2810b 0x37435083510c96) (w 0x115c46a8a13032a 0x18943ce85f908a2 0x1c1c3c982c70fe6 0x22e2524c44d0e9e)))))) (q (q (q (q (q (w 0x29243cd4a4d80ba 0x29260428459025e 0xef41a28a5b061d 0xfbc214831b00de) (w 0x296606b88d494af 0x295a52dc01f0339 0x29a62368a578d2a 0x1d3c38381bf0ca5)) (q (w 0xd420dfc0d9149a 0x6fc52b4a7b877a 0x23540dfc46d01ae 0x1af252bc4ab095e) (w 0x2a1600680130022 0x214524812f14ad 0x53c03181a0810b 0x64e0c9828c9493))) (q (q (w 0x67a543c0d30d81 0x5140d04a8982e2 0x2a3623687c89517 0xcaa4c3c135130d) (w 0xc1c1a48345076e 0x67c0608179022a 0x192434b806f01f6 0x292422c8a130382)) (q (w 0x11340428a4d13d6 0x35c21341c1825e 0x2a4602b8428951f 0x462549c46d084d) (w 0xd4432c843f00f2 0xedc1e2864b0ca6 0xfc0558149077a 0x6840cf84af0956)))) (q (q (q (w 0x1bc07c80fb1492 0x2a560a284de887f 0x1ffa549c31b1525 0x160a54bc7c514e6) (w 0x9443df4a998d96 0x180c31a4a9b8df2 0x29140b98676953b 0x2a7e0cf89eb0eae)) (q (w 0xabc14b843b0d01 0xe4421f83510ce6 0x30425783bd0956 0x192c32981a10292) (w 0x3e401f80fb0156 0x2924530806f033e 0x18d4359429793d6 0x135414b8535069e))) (q (q (w 0x5cc19585831126 0x1b2434b89e502f2 0x194454f85530c92 0x191435f84ab0722) (w 0x3e401f80fb0156 0x29244f58a61033e 0x6840a484af077a 0x2142d5829780de)) (q (w 0x40408c41c18382 0x101c1bf846a8203 0x10fe2af8806869f 0xcb41d944d58596) (w 0x127404583d10b16 0x70609781c08d03 0x11642578a690955 0x293406c801f0ca6))))) (q (q (q (q (w 0x35c03780fb0342 0x1c1c3fc879b11aa 0x113452b46b38e9e 0x12aa359c6b314af) (w 0x235422c84af037e 0x1a7c3628550837f 0x2a7e369858294d3 0x67c461863502f2)) (q (w 0x1d3c383806f13ca 0x182c0ca81d503fa 0x18a4312855f0bf2 0x295c16387970f2a) (w 0x1acc3ce81bf0f36 0x16ac04281c1025e 0x6fe2fe861c810b 0x15c42c489e30ee5))) (q (q (w 0x11643be41c190aa 0x22b2359c44d0ff2 0x7fc452819d149a 0x297c06080ab03fa) (w 0x1bc1e280f901f6 0x12bc3a387030eee 0xa5a456c7710d66 0x1ace3b888ad0d66)) (q (w 0x4c00680110da9 0x110c25088ad8eee 0x1fe440383850382 0x1de4359877d058e) (w 0x30447841c18ee2 0x2934509864a8d67 0x1a0c53286a11492 0x116425584af08e2)))) (q (q (q (w 0x1d1c38185fb032a 0x16ac0e0877f0eea 0x2a02341c0850ee2 0x65403780fb14a6) (w 0x18a4312853f0bf2 0x1dd43a38703089a 0x1ec2461c2c70ee2 0x230c25584af0e06)) (q (w 0x7043bf87710efa 0x1a0c3be88c3052e 0x1dc42d581c10efe 0xd22042c12f010a) (w 0x177c32141c180de 0x16ae1f78428852f 0x2652341c7cb1345 0x1ec6123823d0f96))) (q (q (w 0x1372461c30d0689 0x11a43aa49958992 0x27961b686189347 0x109a52bc2511175) (w 0xc6252fc0d70636 0x2a06202840706fe 0x11aa550c00b01a2 0x182c3114aa386ba)) (q (w 0x217c2af8622954b 0xc1c1a24aa783aa 0x2aae00886889553 0xc62556c4590955) (w 0x101c1bf8aaf801a 0x11c43504ab1880a 0xedc2564ab388ee 0x1ee40098a30956b))))))) (q (q (q (q (q (q (w 0xfbc21684049463 0x2ae624f876a956f 0xf0c55dc46d0959 0x2afe1d083da957b) (w 0x256448d821f1149 0x7524acc13512b6 0x1f2a560c247047a 0x178c13e44d589aa)) (q (w 0x1a5e34b832a9587 0x35c562c31b0851 0x2b2614185dc958f 0x1a0a565c84d0f7d) (w 0x25643794acd893e 0x25643754acf8f5a 0x443674ad18f2a 0x1082569c7ad0026))) (q (q (w 0x8740c54ad5893a 0x133a56bc5090a0a 0x87c2cf44cf8a76 0x2b6e4e4885515b3) (w 0x184a510ca21100d 0x6442d84613888a 0xc0a56ec4db1272 0x3a436643f787ee)) (q (w 0x157423487e695bf 0x2b8e04480a295c3 0x9fa572c1790b0d 0xf144334ae78802) (w 0x235a575c13315d3 0x15cc56e4aed8a82 0x21d43bc4add8992 0x228e03588a295df)))) (q (q (q (w 0x2bc6184854d09b1 0xc62579c31b0841 0xbdc1a14af58702 0xe541a14af785f2) (w 0x2bee53684ac95f3 0xa2257ec6930d89 0x5fc1464aff82fa 0x19dc3398651139e)) (q (w 0xe4c1c784f89603 0x9542ee4afb95f6 0x2c1636485849607 0x2c1e05280250145) (w 0x1744321857109f5 0x1872584c61d0bf2 0x140c2834b0b8ba6 0xeac19b45038a0a))) (q (q (w 0xc02280c501161b 0x118c22e80b3001a 0x2c3e02a8403080e 0x23ba588c12f1559) (w 0x139c20448ef8266 0x29401280809627 0xe1c04040258146 0x27c05281eb005a)) (q (w 0x7ae2a085b0805b 0x77258ac5570c41 0x16243d841dd8a82 0xa8e1518106962f) (w 0x13624b6c04912d9 0x16ec4034b198a7e 0x22fc2c8899d05d6 0x2c6e1e485b48b77))))) (q (q (q (q (w 0xcda58ec3c9095d 0x2c7e21284230752 0xc7e2ba831f09f1 0x2c864d387cb05d9) (w 0x2c8e01b84e502d5 0x2c9613e88ab02d5 0xe5c2bd8603102d 0x2c9e20a86390c6e)) (q (w 0x1f1a594c3f10811 0x594275493d927a 0x15044be4b2b8ab6 0x2cbe28a85f0965b) (w 0x17c2598c4cd09d5 0x34435d4b338a36 0x13542dd4b3581a6 0x2ce611285b0966f))) (q (q (w 0x18ca59dc5110be1 0x37c3294b3d8af2 0x1a841a8891101b6 0xc741ce839e967f) (w 0x13244ea439d8af2 0x27561908346873f 0x2d0609a89cd05d1 0x24824abc06b12ad)) (q (w 0x11bc2554b4380d6 0x5041444b45889e 0xbe445a4b47827e 0x13342f54b4985f6) (w 0x2d3621684229697 0x2d3e20180350809 0x1a225a8c12f095d 0x2d4e140827b04c6)))) (q (q (q (w 0x10225aac12f11d5 0x2d243a34b5796a6 0xbec12b85dc96b3 0x16443204b5b85fa) (w 0x2d662158b5896bb 0x227e17b82f9113d 0x18945afc2af0fd1 0x17ec3ff876a96c3)) (q (w 0x2d9609b84bc96c7 0x18ea5b3c1610501 0xbe44254b698b12 0x1224485484b85f6) (w 0xbec17c84189217 0x68e0d1850696d7 0x163c5b6c48f0c81 0x4c00682f496df))) (q (q (w 0xd125b9c3cd16e3 0x21ba5bac2f705f2 0x28525bbc2fd05ee 0x2dca5bcc2fd05f2) (w 0xcb456b4b7387a6 0x2df6249864096f7 0x163c5bfc4a10c81 0x2e0e45a87469703)) (q (w 0x181c5c2c2c90c45 0x23943b34b878aca 0x1fa612b87e89713 0x130a400c0d71001) (w 0xea42124b8b879e 0xdfc2034b8d8846 0xd3c2024b8f880a 0x226644c86e2869f)))))) (q (q (q (q (q (w 0x2e463a98b790e2d 0x2dca5c1c3ef1705 0xfbc2104b738eb2 0x108402a84229727) (w 0x2e5e1c0856a972b 0x3a45ccc32f084d 0xfbc2168b949737 0x2e7e0748428973b)) (q (w 0x10925d0c55709d5 0xbe420a4ba380a6 0xed41a14ba585f6 0x18ec56c863e974f) (w 0x2ea6070828a95b3 0x10a25d5c0e101f1 0xf1403c4bad865e 0x113409584aa975f))) (q (q (w 0x2ece12a85ea9763 0x18a25dac5e11729 0xed457b497792ee 0x238e12b88e2976f) (w 0x173a5dcc4930981 0x70c2024bbb849a 0x1ac5a4874707de 0x2d6409581370dc6)) (q (w 0x2dce0088b728387 0x2d640e18bb70989 0x143c28e8b908387 0x2dc60088b709723) (w 0x2dca552c5571549 0x2dce1bc83cd0eb2 0x10543a3894d16e1 0x118c5b984c308da)))) (q (q (q (w 0x1d6417c813908ba 0x2dce0e18b5905f6 0x130a5b8c75916e1 0x7e42b64bbd8922) (w 0x2f0626684ec977f 0xbec17c8b831331 0xcb43a94b8396b2 0x169c3b584f90f9e)) (q (w 0xbf417c861f1086 0x2f0c1578b669787 0x2e3c226845d16e2 0x1c5c57b83ef080a) (w 0x2d2453089d90e8e 0x1d7c5ac8b830ece 0x13c0524af796e6 0x2edc09d824b035e))) (q (q (w 0x1ac38b86e302c2 0x27645ba8a6100b6 0x92c179404f8c2a 0x1ac37182c70276) (w 0x1d9c5308717068a 0xbdc17c8a1b009e 0x13e5b9875f15ee 0x1b8e1d183a50c81)) (q (w 0x95c0e184651711 0x1882027c04f0e5e 0xdec20181c38bc2 0x7dc2b649d986ee) (w 0x2bde28c85f49437 0x172a4ecc37913b1 0x14fc38b8571049a 0xbe426c8b7909f2))))) (q (q (q (q (w 0x22625acc2fd05ee 0x2b042e74b738d02 0x1d3c5c88557154a 0xed45b9875316b2) (w 0x11845b8812f095e 0x1d1c3ac844d08d2 0x1d4e027874b1692 0x20443148b190e9d)) (q (w 0xbde17e82f70ea6 0x1cba3a9c3a50b8d 0xabc1638b198fd2 0x1a0a17bc76705ee) (w 0x1dac3ac81c91572 0x2ae44528b189573 0x2d243a38759055e 0x17e42368b629573))) (q (q (w 0x1164097861d0956 0x226258cc04f0e96 0x1a0c1238ab914c6 0x4bc22c84ab08da) (w 0x13c3a5876b0eb2 0x4bc3a5424785ee 0xabc13d4899809e 0xbec2ee82551632)) (q (w 0x17ec5ad872f05fa 0x1c5a55cc2f7048e 0x17141268b91010a 0x15c41da853f0b96) (w 0x11644d084af0c32 0x2ae406080f50506 0x2d6c2ee872f1132 0xbf417d82470bf6)))) (q (q (q (w 0xbdc027874b1692 0x91c44f875e848f 0x171a027c04f0e96 0xcdc21042478b26) (w 0x22661fa842285ef 0x100a55cc2090b09 0x11943f34b1988ca 0x2d6e245863a96b3)) (q (w 0x13b2156c1030559 0x4d40534b6387fe 0x2dce3f1828c96e3 0x109c211833307ed) (w 0xccc043880a87ef 0x85e10b85a09017 0x2dd60b0826104f1 0x6da406c2351019))) (q (q (w 0xd425bcc1850472 0x142a5c1c373086e 0xb4440b4b898b12 0xdc0b44b91859e) (w 0x2f0e27481ef176f 0xefc30c836f0685 0x4e44cd4bc58a8e 0xfcc06886549337)) (q (w 0x23f605988fc8cab 0xa2a153c2a7020d 0x2f260708bc78fc6 0x18840fb82a103a9) (w 0x3456942a18c4a 0x1d241374ad38f5a 0x48615381208e93 0x55a153c56709dd))))))))) (q (q (q (q (q (q (q (q (w 0x194433180e5145e 0x167a5e5c6770ce6 0x1ada5e6c2210762 0x34435b4bcf84c6) (w 0x2f4e2fe85dc97a3 0x25060a1813f1281 0x2f5638385411471 0x26ba5ebc44d1085)) (q (w 0x15044de49af81a6 0x2f6e29f84da97b3 0x3ea401c803082d 0x11943104bdd80d2) (w 0x2f862f4827c97bf 0x2f8e0a0813f0519 0x119c5f2c56b0c45 0x4400986b697cf))) (q (q (w 0xb345a34be9801a 0x50409f88ca97d7 0x2fb62c488be9197 0x2dd44068beb05d5) (w 0x188a5f7c2c70e1a 0xb3429f82eb1056 0x2fbc3838b4709b6 0xb1c0a1813d0e1a)) (q (w 0x2fbe11282ea9057 0x1bec5a389eb059a 0x202a415c2c71056 0xdc41a1480b80e2) (w 0x1a7634e83ec97e3 0x15c45f9c46d0c81 0x20ac5ea871097eb 0x2fde29085f097ab)))) (q (q (q (w 0x2fe632185e10851 0x1c3424b849d17d1 0x17ec23a892497d3 0x17ec23a863297f7) (w 0x2ba657486dc97fb 0x7525ffc49f12c5 0x6c40c288a516ea 0x13ac386824d0ab6)) (q (w 0x300628984cd02c2 0x25b40158b4100e9 0x15b442e81cb058a 0x13ac27683811802) (w 0x1c34266851302c2 0x299c37d8b47059a 0x25945e7485d9056 0x61c0c288a504f2))) (q (q (w 0x259638681b10372 0x4e409a8ae90e09 0x20ac38882e90256 0x12c044807495d3) (w 0x16345bc850b0446 0x57c57488a5030a 0x1c3c126851712ca 0x21743838a390a82)) (q (w 0x2d1c53382cd0df6 0x217641587110e1a 0x2dd24b2c0d70851 0x4b407d4a39857e) (w 0x2c2422c870496eb 0x1c4c157899b093e 0x232c381894115d2 0x1c244158711027e))))) (q (q (q (q (w 0xf0c481470590ba 0x20345f587049283 0x1ada382c70d1472 0x1243b4897512e2) (w 0x1c3c28e81b10372 0x1c3451c880d0e0a 0x9c5e846b782c2 0x6e40d880490d6e)) (q (w 0x2034382870f0a3a 0x1ade38681611472 0x1a417481350db9 0x1c164f58a3f044a) (w 0x274052837d17d1 0x1b7409a8089024e 0x28fc112805b00d2 0x1c1406b88a513d6))) (q (q (w 0x232c381870d17c6 0x1ade5f586b70df6 0x1a7236ec70d1599 0x17ec42185dd0872) (w 0xabc16286dd0e26 0x1bec1cb824d15d2 0x299c27d84fd059a 0x4fc535854d168e)) (q (w 0x50c09e80050282 0x20ac388870b0dfe 0x1c2438388cb0e06 0x1adc5ea870f10ba) (w 0x22943e58942800b 0x9c209fcb21134e 0x1437e813d0196 0x3845b940058282)))) (q (q (q (w 0x5061578830827b 0x10220a1c32110fd 0x16444ce46b78bc2 0x1bee11b89228dbb) (w 0x2aca37ec3a30989 0xf4c2e746ff8d22 0x119c4bb47038aba 0xfbc21589988e0b)) (q (w 0x1c2646e81148e0f 0xd92385c44d169d 0xbf4351436585fa 0x132e17e84ca8d47) (w 0x2d32386c389177d 0x944531470f87de 0x1c4e074880a8e23 0x2e0a3b4c51716f1))) (q (q (w 0x1184352480b8a5e 0x20ae3038a208d4b 0x6f2418c52f13e1 0xd4c55141bd83b2) (w 0xe7623d839c90bb 0xf861f1835307c1 0x29921f1c3f31541 0xee41ce48cb86d6)) (q (w 0x23760a6880e873b 0x289a437c4c910dd 0x2c4a491c0050192 0x189431484a70bc2) (w 0x25c60098aaa9287 0xa4c055869b10b1 0x664138826d0402 0x5e412b8853051a)))))) (q (q (q (q (q (w 0x76c136469b800a 0x5e412b869b0332 0x1a6c00c82708d37 0x5e40ce804f04ae) (w 0x278c298814d0992 0x19cc2a285848d37 0x216600286cb0a62 0x6724bbc15304e1)) (q (w 0x173a4cdc17b00ba 0x18a24f5c55f0492 0xed41a349f18702 0x289e0bc89929443) (w 0x1062447c571111d 0xc8451fc3e901b6 0xa4c14a828894c7 0x228645084fa94cb))) (q (q (w 0xc62533c2030402 0x13e2550c03709ca 0x2aae2648aa38642 0x2a12566c0e101ed) (w 0xb2c3144a858f2a 0x1abc23f42cb8abe 0xc8420c4ae98cea 0xc242a184d89613)) (q (w 0xa32590c5d71627 0x161a5a3c0e304be 0x7640ac4b4d8412 0x2e0e22c884296f3) (w 0x29aa5dfc4590c3d 0x21b44a74bcf8a82 0x14e4493486d8a82 0x4c00a49278a1a)))) (q (q (q (w 0x2f463788011001a 0x16ca37ec6fd097d 0x2cf25eac1ff0412 0x10ac58c4b3d8ba6) (w 0x24d616e893497c7 0x109a5f4c43b07d9 0x109a5f5c05300ae 0xfda600c0470096)) (q (w 0x300e005848d01ce 0x136c1b88545102d 0x18ca602c00509ba 0x18d2603c60108f2) (w 0x11ec40b4c098fbe 0x1022605c00508f2 0xdac25545e58bca 0x142be4c0d895a))) (q (q (w 0x1d36002874c8afb 0x19124e3c005138d 0x140034645800a 0x19260028648800f) (w 0x192a329c0050ca5 0x14328464b800a 0x19de00286768ca3 0x19ca33cc0050cf1)) (q (w 0x143274673800a 0x19be002866e8c9f 0x24420e3c005038d 0x1440b4911800a) (w 0x29460028a50902f 0x27d253ec00514f9 0x144e749f5800a 0x2c060028b00939f))))) (q (q (q (q (w 0x2cfa593c005164d 0x145c84b3f800a 0x1d2600287489723 0x17d2002c0051795) (w 0x19ac0c04bcb8a3e 0x194433b4c0f8ca2 0x304e19284fc9823 0x55c60ac6510cc9)) (q (w 0x30661e185b2982f 0x4c00680110db1 0x194c1a84c1b8f0e 0xa342ec84fa983b) (w 0x5f41688852983f 0xdfe1bf89f09843 0x22fa4f8c14d04e1 0xa40d846dd8dba))) (q (q (w 0x2f44984c23836e 0xfdc19b8426817b 0x9bc00f8c169263 0x7b41774c1784da) (w 0xe442d74c2583ee 0x1052613c5790c66 0x9b2614c47b063a 0xccc2844c2b82a2)) (q (w 0x11bc3504c2d830e 0x34c2044c2f88e6 0x30ce2fd87d69863 0x250261ac17112a1) (w 0x245c3bb8c1b08ea 0xd8c1af8359138a 0x14dc29e86230f6a 0xb842f885150f5a)))) (q (q (q (w 0x10bc0428c1a986f 0xd8c1af8359081a 0x30ee16e87b89873 0x95c5d44c37986e) (w 0x30fe0a681a0987b 0x310629b853d0c45 0x2422621c1710a19 0x14ec29c8881186a)) (q (w 0x1ee423a87c8988b 0x1eb2623c2cd05ba 0xf0c624c6f104a2 0x11b42548c4b878a) (w 0x95c14580d70846 0x311c456845907de 0xd641af8c1b059a 0xb8462087b506c6))) (q (q (w 0x31360258334988f 0x99a627c2cd1879 0xfbc2f581d31806 0xd6429e8c4f115a) (w 0x9a429d836306be 0xc1c4314c47988e 0xa240b884e90a16 0x95c4c785410f2a)) (q (w 0xf1c29d85370a72 0x144c3b68a8490c7 0x2f44166822510c6 0xd641b1835f0496) (w 0x14f44b4824d0f5a 0x31023b6c2e10a6e 0x2a343dc486385c2 0xc6c3c389270982))))))) (q (q (q (q (q (q (w 0xd241a283b50786 0x1e54277830707f6 0x5c40d08145029a 0x74c0e6890900de) (w 0x2a36166853b0a6e 0x1e54628c50f0a0d 0x6840cf814d02e2 0x2f44036853b0a72)) (q (w 0x1ed454687ad04a2 0x311c3b6872510c6 0xd8c1af8359044a 0xccc219476d85ca) (w 0x98c069850d0d1a 0x5140b882790502 0x14ec29c81a1033e 0x9e412a8ba890c7))) (q (q (w 0x1ddc0d08145151b 0x1c9403688630856 0x894128824d17a2 0xb341b1835f06b2) (w 0x30dc170876d0e7a 0x1bc0d5872490c7 0x30418d80f70a16 0x176c0b8827b116a)) (q (w 0x384145828f04aa 0x10ac3bb8a8d0a72 0x202428984ea986f 0x16d439285410f2a) (w 0x74411283c3188a 0x306c29d853703a6 0xd641af82cd186e 0x1eb43b6873d06c6)))) (q (q (q (w 0xb8462087b510c6 0x14e40d581a290c7 0x15c28241a38a76 0x1a240d18b230a0e) (w 0x9ec2f48263080e 0x14ec29c81cd0502 0x205616688148d13 0x2a361998a8d0eed)) (q (w 0x9d454688150a19 0xb3429d853904aa 0x20560378acc84eb 0x17ac39283ef0eee) (w 0x9e429d853d0346 0x34c34680c104ea 0xb84431868901a2 0x62a0d1c76d0e7a))) (q (q (w 0xccc5cf42758352 0x15cc0348c488d13 0x1ee40bc89a1033e 0x1e84166822505ba) (w 0x1eb412687250346 0x68c3d082cd1866 0x14f44b482dd0f72 0x67a0d1c2e10a6e)) (q (w 0x51449b42e182f2 0x14dc0d083490edb 0x242439248638a76 0x25a60378724926f) (w 0x2a365ce83ef05ed 0x14ec29b852909d5 0x14e429e863c9647 0x30de2a48816973f))))) (q (q (q (q (w 0x384623c1791109 0x314e48b87869893 0x2f7e29e853717bd 0xb8262ac1790279) (w 0x25a6392822512d2 0x7443da89331881 0x3166318828e98af 0x16ca385c70b1085)) (q (w 0x68c5cf4c5b878e 0x14f41f785ea973f 0x89462d4c5d8a76 0xd8c1af824b17a2) (w 0x9343d6857306b2 0x25a65cf87b912d2 0xd8c17382a3023d 0x4ac07c42a38346))) (q (q (w 0x15402882a305da 0x1ddc19a80e1001e 0x534286873d1872 0x17cc0cf81a102e2) (w 0x1464542872500de 0xd7c1ac82250a22 0x25a43d0853b06c6 0x14e428185390346)) (q (w 0xa8e4b487a10a76 0x1bc2173c31b0a15 0xd1c392806b0496 0x5c428345039102) (w 0x1bc412587251212 0xed42e287ad078e 0x14ec29b82250a06 0xc6c29c89690f42)))) (q (q (q (w 0x25a43d0853b0a0a 0x4b407c45c58a72 0x24da61cc06b173f 0x143449bc1710352) (w 0x25a43d0853b044a 0x24da62dc5c50a72 0x3845cf4937844a 0x2f44035842b0eee)) (q (w 0xd8c1af835904a2 0x6843b6834498bf 0x1c943b6c52b00de 0x1eb41e386f10496) (w 0x312c3c38c5f18c3 0x89462d831b0a06 0xa8c2e2853b0a6e 0x14dc1128c6098b7))) (q (q (w 0xa8c2e285030a76 0x11944be87b498bf 0x10543bb4c61889a 0x12ec1f283ef08da) (w 0xc1c26b8c610806 0x2a1403588930342 0x9342878bd10e4a 0x140c1da8c5f04a2)) (q (w 0x1e8431e87b9044a 0x14f429c81a312d2 0xd641af83630b8a 0x318e18d8c5f98b6) (w 0x319633c8547153d 0x210c40181e51722 0x3184232844d0f6a 0xb3c16883e7098a)))))) (q (q (q (q (q (w 0x11b45e484170272 0x3843dc87590a5a 0x3e40358bd098c3 0xd7c1ac812b0276) (w 0x31842614bd186c6 0x218a5e8c0e117a2 0x1c94295886380de 0xed42e183df0496)) (q (w 0xd64112831d17a2 0x68c4b4863d06be 0x68e151853d0a72 0x12342868beb04e9) (w 0x318c62f81a3115a 0x25a43d0853b03a2 0xd7c1b185c50a72 0x140a0d1cc5b06b2))) (q (q (w 0x14e4286831b1896 0x24dc4b487a10a76 0xd7c1b181a31836 0x1db20d1c5c506b2) (w 0x2544392853b0a6e 0x13ac5db84e884eb 0xd8e31785dc8547 0x105a281c31709dd)) (q (w 0x14409445c381c6 0xd405a83008253 0x18be45982888b8b 0x3843b6ca031169) (w 0x24de1f78be29167 0x254623283ef169d 0x14e429e848b0c85 0x55600f815492d3)))) (q (q (q (w 0x136a5dbc3e70829 0x2d6a5e8c1e103ca 0x21d25f1c5390a7a 0x10b43bb486190c2) (w 0x24f6190893c9897 0x257e19480e512bd 0x2e8a331c6630ce5 0x19e43694ba380ae)) (q (w 0x317e02b833698b7 0x186a630c577102d 0x38448c4c638bf6 0x2202633c3210ae6) (w 0xfe44704c698642 0x17cc065853b0a7a 0x3104163873d055e 0xfe629e85370c42))) (q (q (w 0x28a2470c14504e5 0x30ec31e4c6b8642 0x30ee29c853d0f72 0x21461d84751205) (w 0x1ed428c872509a2 0x14543d683c307f2 0xaec4db49038be2 0x146439289030e7a)) (q (w 0x1ed42f885150f5a 0xed4440490387f2 0x14842e583210e4a 0x68c29b85390f5a) (w 0x17ec23a89250be2 0x1ed42f98c4b1876 0x240e48187a107f2 0x30ca4dbc5fb11ad))))) (q (q (q (q (w 0x240c6294c6d859a 0x1e845fd8c3a9207 0x1e5428d87ad0a22 0xfe43da85f11206) (w 0xfe662985f31896 0x23a2481c293102d 0x11ac2014bfb8786 0x53c18684dc88d7)) (q (w 0x312e350864b1877 0x314e2a28543102d 0xcda637c12f10e9 0xb7431e4c7180a2) (w 0x3102639c5390a7a 0x4bc4334c4196be 0x315c1da878718eb 0x5c446c873d18ef))) (q (q (w 0x143c3ca853b0a1a 0xed4440831b00de 0x171c28b87250b96 0x1eb429b85390346) (w 0x1234215842698f3 0x2e7c06b80e10eee 0xed44408c7b8636 0xf64378872500de)) (q (w 0x68c29b85390b96 0x14e42e3851718f2 0x31e60d185370f5a 0xd1c63ec065139d) (w 0x1f3414584f71566 0x1d6429688531342 0x3145804c7f84ae 0xabc1378c2b019a)))) (q (q (q (w 0x31fc16682cf05de 0x2bc461085dd026a 0x95c62087b50bf6 0x1e542648c770e7a) (w 0xed43ac852d0a3a 0x1e1c63987b907ba 0x172c1af85c70f42 0xd640d185370a72)) (q (w 0xb3c4fd86489843 0x8c40118a510cfa 0xd2419281d914ce 0x1bc440819f033a) (w 0x254610872502f2 0x14b41af835907ba 0x1e842e583b50eb2 0x1ee429b85390346))) (q (q (w 0xd1a04ac7ad18e6 0x1bc403583b518f6 0x14e40d185cb07b2 0x273c33942318a6e) (w 0xd7e019816886b3 0x1eb463c82310129 0x8c602d81b6812b 0x1f521eec0d901e9)) (q (w 0x29423d6c0dd01b2 0x1a541874a5594aa 0x10ac25e4c218ca6 0x11e420a4c2b891a) (w 0xf2a620c32107ce 0xca44c846a98d52 0xdbc2574c7382f6 0x12ba63bc3bd0692)))))))) (q (q (q (q (q (q (q (w 0x29fe1de830914fe 0x186463cc113129d 0x2f7c3da85410bf6 0x29aa63dc0950f0e) (w 0x186a0c8c9390322 0x13aa63fc6190226 0x5c40d0814504ea 0x14e43d0890900de)) (q (w 0xfe42d2853b0a6e 0x31ec3ca8725012a 0x13cc50f8b2284eb 0x2541fc85a504ea) (w 0x9d663d87950e4a 0x210a50fc3951101 0x304204844d021a 0x514621819c9903))) (q (q (w 0xd2418d830709de 0x320e3d0806f1102 0x1e5429d85370a72 0x321e0bc8a78990b) (w 0x2c8c3928c89828a 0xfe42d28c8509e6 0x2543928c7b0f2a 0xfe42d68c7e87f3)) (q (w 0x2f7c3da85fb04ea 0x16ca13ac0950f0e 0x1e521fcc3910af2 0x2542a085a710c6) (w 0x14b4229881690c7 0xa4c1b582bd0eb2 0x218c30c861b0b6a 0x1f24319857b0af2)))) (q (q (q (w 0x2545ef87b50bf6 0x283c4d04b238e4a 0x9d45ef87b510c6 0x205a13ac7250f0e) (w 0x15ec1b582b5057a 0x186c2d885b5086e 0x2c8c1fc82750c32 0x1ed42fd87590a5a)) (q (w 0x9d604a878717be 0xd942ee840f1101 0x1abc14c847d18d2 0x10dc34f8675102e) (w 0x89c3ac852d1086 0x15042a385ad0456 0x9d42d486331342 0x1e1c5ef87b50bf6))) (q (q (w 0x68c43980950e4a 0xb3411686f10276 0x1ed413a85a91342 0x1c9404a878717be) (w 0x16a42d68633143e 0x1e1c5ef87b50bf6 0xfe63928275012a 0x4ec0d189d10f91)) (q (w 0x186c157822d0de2 0x2545ef87b50bf6 0xad440b46f18e4a 0x287e3ac852d141f) (w 0x287c1b7836b0381 0x186430d86f1086e 0x89c11583f9184e 0x2f7c3da85fb04ea))))) (q (q (q (q (w 0x9d63c380950e4a 0x192a1fcc205033d 0x1cf2378c67302ee 0x18cc49985d516be) (w 0x12b422685a70c4e 0x14dc0e8853d0956 0x287e3da812f012a 0x16cc2b98c450f41)) (q (w 0x2c8e04a83c3012a 0x2a7439e829916bd 0xdcc31388171266 0x16a42d684af089a) (w 0x11dc59182270456 0x14f40978a1f08e2 0x1d6429b852d03a2 0x1ed404a872504ea))) (q (q (w 0x16bc2b98c828533 0x25429d85370a72 0x24140a38678943f 0x175412c83bb04e6) (w 0x1cf45af89f70196 0x113431382af1266 0x74429e84ab095a 0x2543ac85370a5a)) (q (w 0x2d7a482c7b5025e 0x214313873d1766 0x14f42578a1f089a 0xfbc1e1853b0a6e) (w 0x4bc48284750eee 0x1c9413a87b50532 0x16a44314299812a 0x24162fd80950c66)))) (q (q (q (w 0x218e04a88631831 0x16a440b82cf1341 0x11c423b8863044e 0x14b42a48547120a) (w 0x17ec46b80950eb2 0x9d639282750532 0x1ddc5e482cd0c79 0x1ee429c853d17c6)) (q (w 0x186214cc78704ea 0x18ea392c5fd086e 0x218e3dc85390a7a 0xa6614c846d04ea) (w 0xb7417548d7825e 0x1cf412b8b5f120b 0x9d43dc81a318ae 0x36c06f8652943f))) (q (q (w 0x287c46b8aac9647 0x11b44f942998532 0x1ee429c853d0532 0x2f7c3c3427584ea) (w 0x15ec33942998f6a 0x27ce246896291af 0x1e5250fc1db102d 0x199c28986751642)) (q (w 0x2cf43d081810a16 0x1d642968539124a 0x5c413a818f012a 0x1f4c3d04b3d8ba6) (w 0xf9c59e87b9124e 0x5c410280430636 0x3845b9841b082e 0x2f2429d81d3039a)))))) (q (q (q (q (q (w 0x1a34439870a839b 0xfbc2158c03172a 0x123409c82cd0346 0x1e1c2fd89250f42) (w 0xa6404a81cd0eee 0x1e1c16689690f72 0xa2a346c1cd0eee 0xfbc4b180d71766)) (q (w 0x122c385c53b0a7a 0xa643c387c90f72 0x73634681cd0eee 0x734346c12f1099) (w 0x77c2d741cd812a 0xabc44447a18b66 0x2cf6191864a9113 0x23325d9c3090685))) (q (q (w 0x2f7e070803d0076 0x189c622c44d10e9 0x31ee07088ea98d3 0x320e39e812f0eee) (w 0x317412a8b5f18d1 0x4bc04a85370a7a 0xa6462b873d1906 0x19bc33342998f6a)) (q (w 0x2e4444482e88a7b 0x68c3ac852d059a 0x1ed614c85fb012a 0xa3c2bd80430301) (w 0x1ed44598c331342 0x1d6429683510cda 0x25414c8275031e 0x1ed60e6847908f6)))) (q (q (q (w 0xba413d82cd1375 0x1ed42a38c7e9113 0x4ac04a82990bf6 0x28643dc49bb81c2) (w 0x73423685391376 0xabc2a3861a9377 0x17ec09c88890f6a 0x38404a82990346)) (q (w 0x38407a80c110c6 0x734236873d1376 0x16ba3dac7770f0e 0x218e2a3861906d6) (w 0x18c443182ab1721 0x14b42fd847b08f2 0x25414c81cd0eb2 0x19043dc4889987a))) (q (q (w 0x1ed461e82cd1112 0x73423685390eee 0xc1c1c88af88a73 0x10dc27788170eef) (w 0x18743ca88090a92 0xba4157894f0c36 0xb3c31888630272 0x74c0e882cd05a2)) (q (w 0x1d6429d85370a5a 0x17ec04a81cd0346 0x11b438582750532 0x68e29c8787039a) (w 0x1ee44b482cd0e15 0x1e1c0e6846d0346 0x14f40c041a38a72 0x1874464826e839b))))) (q (q (q (q (w 0xfbc12b82bb0532 0x1e1c14c85fb0856 0x68e0d1873d0a72 0x14e40d18be30f71) (w 0x116443a41a38f0e 0x68c0e9c12f03a3 0xa3a04ac0950532 0xf642e541a382e2)) (q (w 0xa6616e8b7c84eb 0x13ea296c44d17f5 0x15cc49285378ba2 0x160a580048a73) (w 0x192a29dc20d0b65 0x5fc4af453d81ca 0x81410684fa8e17 0x1d660f285b48e7b))) (q (q (w 0x3da3c3c3c30951 0x16ca3cac05d01be 0x10623dac39b0722 0x1ee659186530652) (w 0x29f2404c397128d 0x153c30d4889886e 0x257e34282d29193 0x186a4b4c2c71395)) (q (w 0x16bc3d549bb8bfe 0x2f8e11282ee95f3 0x2de60ce8b79033d 0x2a525fdc2c705e5) (w 0x129e31484a70a7e 0x143252dc01914b5 0x51c3ea4a958b1a 0x15942774c5784ae)))) (q (q (q (w 0x315e0a68c5698bb 0x18da02cc08700b1 0x267a634c6030526 0xd9263fc50f0b12) (w 0x320e18e83210d3e 0x19ca1b2c3650bb9 0x19ca642c22b044e 0x9741418285041e)) (q (w 0x1cd43fc878c9917 0xa742ee4c8d8f1e 0x292c39d429d8512 0x323e2ea86189497) (w 0x204415788e11355 0xadc13948e18aae 0x38c05849ab828e 0x13342c48c508163))) (q (q (w 0x18b42b9836498a3 0x18b6349866486cb 0x2152332c5df09d1 0x143c2744c918b2e) (w 0x27e607189f89927 0x1d1439c8c510e7d 0x15940b44c958e6e 0x324e2668c92992f)) (q (w 0x1cdc39c87eb0e7e 0x1f2e04a87ca8fd7 0x1fba0eac09503a9 0x25441247ef812a) (w 0x193604a864c904b 0x229242dc09510b5 0x2544a448a5812a 0x256e04a895a9293))))))) (q (q (q (q (q (q (w 0x26724cbc095132d 0x25442f499d812a 0x246e04a891a90bf 0x20b2006c0950019) (w 0x25448e482d812a 0x20a604a8828923b 0x424e6c0951399 0x2540094011812a)) (q (w 0x1ec604a87b08027 0x2ac2553c095154d 0x2543414ab1812a 0x2abe04a8aae8d07) (w 0x16ea59bc095166d 0x2544ac45bb812a 0x2b0604a8ac092b3 0x4fa587c095161d))) (q (q (w 0x25426a413f812a 0x2c5e04a8b1689ab 0xa825a0c0951681 0x25440642a1812a) (w 0x25c604a8970901b 0x1b7244bc095112d 0x97414e4095812a 0x1b765048744853b)) (q (w 0x56264cc7570f65 0x165c499415983c6 0x326e16e864105da 0x1b6a521c5ff1485) (w 0x2e445744c9d801a 0x328600986c0993f 0x3400980110dad 0x9344d389969947)))) (q (q (q (w 0x329e16287ca994b 0x327600980111939 0xbb417982410f95 0x5742ad84ea9953) (w 0x2094130880c9957 0x2096163828104f6 0x1aea26ac4d51009 0xbc2656c00d0026)) (q (w 0xb2416087cb101a 0xb1c26a4ca99952 0x28e43058be689ab 0x8d40f3880d1052) (w 0x79e1638bfb0416 0x49a105c2df16b9 0x144c5e041218242 0x340088ca096bb))) (q (q (w 0x2f9e19184189783 0x2f9a5fdc5710c81 0x5845ae4be781ca 0x32be3e582f09943) (w 0x752658c0890139 0x18a2659c2390486 0x217c3124cb583de 0xf3c1ea8bc0996f)) (q (w 0x32b60088cac9783 0x27e465cc2050301 0x2cc36d4cbb968e 0xb1c4ae881e997b) (w 0x32fe02d81ae92bb 0x265a660c2410fdd 0x330e16482c1101a 0x18d2662c0170ca5))))) (q (q (q (q (w 0x16e42854cc78af6 0x332e1e684c09993 0x1992666c57b0b61 0x2c5428e86658aae) (w 0x334633486a0999f 0xd0a669c2cd17c5 0x2b04177436b86d6 0x1ce43ed87f099ab)) (q (w 0x336628c85f099af 0x1d5266dc58d0a0d 0x3d266ec3cf07aa 0x12443aa4cdf81c2) (w 0x338e2488cca99c3 0x1d92672c5930b95 0xdb41a14ce78092 0x25162b9894499d3))) (q (q (w 0x3332675c5710a0d 0x15ec6074ced948e 0x16c2677c63500ca 0x56c0ea4cf183b2) (w 0x33ce13d828104c2 0x33d62bb817d09f5 0x5ba61bc547186d 0x153c605416f8012)) (q (w 0x33e65ea8c0e99ef 0x190a67dc50b0f49 0x1ac1a34cfd8b36 0x340602f80f699ff) (w 0x15c42854d0381be 0x49c5e686429a0b 0x342610289f49a0f 0x131258ec1331639)))) (q (q (q (w 0x183449a4d0b87a6 0x130c1bc86e30eaa 0xb742498139097e 0x343e28f85f09a1b) (w 0xbb2684c2b91a11 0x3072688c2cd0256 0x3412193c329064e 0x198c0ab43298636)) (q (w 0x117c233875482af 0x341611a882888cf 0x13b2689c3c5068d 0x1fbc1764d15828a) (w 0x3466305880c9a2f 0x330c1798cc105d9 0x52c62b4cc18272 0x84e109882898af))) (q (q (w 0x1f2a661c0510669 0x346e31f8b87970e 0x27222dec5bd0f61 0x3476303863d075e) (w 0x20a268fc1331121 0x8ec122860b13fe 0x2f724ffc2ef139a 0x1fbc1774bdd8266)) (q (w 0x1d364d5874c9a43 0x50613981410dc9 0x1f2a68bc1391a2d 0x157c3f74d238abe) (w 0x201a692c62305d6 0x13b25f6cbed1a46 0x142264bc4e9192e 0x20340db4d2380a6)))))) (q (q (q (q (q (w 0x34a62cb88be9a4f 0x34a2695c5970a0d 0x34a64ce82c90f96 0xbba66ac7ef19a9) (w 0x4ac4e84d059a0a 0x34be5528ac09a5b 0x34ae0ea88971a55 0x28c2698c55d0b9d)) (q (w 0x752699c5890b16 0x5c41944d358abe 0x2cc62878b308653 0x34de31085df0545) (w 0x3e269ccc5704d9 0x32d4458405d80ba 0x7bc27748b18aca 0x31862ba8c60996b))) (q (q (w 0x67a69dc14704d9 0xc4506406180c2 0x25462158950941b 0x1faa546c42d1519) (w 0x97c05847eb8c2a 0xbf617e8c828163 0x314a61bc52f186d 0xbe41934c538a5e)) (q (w 0xc9e2988c6085f3 0x326a533c17d14cd 0xc65d4c618272 0x30160cb8c048007) (w 0xbf2058c3e90161 0x4e465242fd8a66 0x31862498c609907 0x32464e48c910541)))) (q (q (q (w 0x307264dc3a10a09 0x34d2652c3bf00ce 0x32ee31286290c16 0x338269ac06b01f5) (w 0x7942d84ce1890e 0xd0c65283449a7b 0x34fe0a58270994b 0x33f2161c2c31275)) (q (w 0x130267ec4a105be 0x217c6794d41879e 0x13345e18b309a87 0x32cc43b8d2a9787) (w 0x217c50281d490ef 0x28162ef862490bf 0x32ce07d806f0e29 0x9c20a0c14d0281))) (q (q (w 0x11a46564d4584b6 0x4bc4784d4788c2 0x11b423a86dc9a93 0x353648b87349a97) (w 0x20a26a7cd290fe5 0x1bd2414c2ef0476 0x1d743f34d51825a 0x353c3a2475d8c0e)) (q (w 0x355642687269aa7 0x49a6abc06f01ed 0x356e2488d598116 0x35762b1831109dd) (w 0x84e176821305e5 0x16ba4d1c4611345 0x58c4684d5f877e 0xf9c2204d61899a))))) (q (q (q (q (w 0xadc33b444188f2 0xc344134d638562 0x1a820a9c15312ee 0x24441f388279642) (w 0x4bc07a4b21882e 0x181c2498c909acb 0x359e12c826e9923 0xa3c4fc8cef1599)) (q (w 0x1f7c02788b30646 0xb9c4594cef81c2 0x68c0708c090ae2 0x1cfc28b81a381c2) (w 0x119464842e799de 0x303c08580b09923 0x20fc102805f00ca 0x30f41468acd01ea))) (q (q (w 0x33be070804f04ae 0x49c005800901d5 0x2741ea87e10102 0xb244ce80890df6) (w 0xb9a37dc24b1052 0xb9e279818f19de 0x303a37dc4650df5 0x2dcc20b8d6987d2)) (q (w 0xb4437d87351a96 0x4ac37082e7059a 0x16c02f806500d6 0x13c2068acd01ea) (w 0x13cc0c78cef01c2 0x1bee097873485cf 0x1d1407a8d4f08ca 0x3842798cef05ce)))) (q (q (q (w 0xca440142e7831e 0x35b64438b731ad7 0x33ba6b7c2dd1a39 0x38412b880f0326) (w 0x64c40a87148327 0x64e27982e7159a 0x2dcc20b82d11ad1 0xb9e070804f1792)) (q (w 0x35a623a80e11ad9 0xa346b6c0430835 0x22c469b4d7181ca 0x35ce2cc850c9163) (w 0x16e40d98c4d0a15 0x145c2608ccb0b82 0x6cc0b783348367 0x145c2608cc91996))) (q (q (w 0x6ce0a6875a82df 0xc44008801305fd 0xe5c54c45b9862e 0x170620d88031222) (w 0xc3a3adc0cb0325 0xda41a249118d1e 0x17606f805c9533 0x200c20b820d0f99)) (q (w 0x10c44345c18b82 0x11d40708b7305ce 0x2dcc6b682e6989b 0x644df42e781c2) (w 0x63c2798c4d0042 0x313639f8cc10e6a 0x225c3108b1502dd 0x327416482c10c12)))))))))) (q (q (q (q (q (w 0xb3409c8ce31a0a 0x103417381a308da 0x1c0c232818f09e6 0x1cd40648517049a) (w 0x5be62685171ad2 0x265c4e6812d0dc1 0x1bc16482c101f2 0x1c5423281390426)) (q (w 0x332609788d4989b 0x2b044cb4ccb81c2 0x1cd2671c2c90582 0x5bc38a8ccb189a) (w 0x5be0c980e10eb6 0x21a20c9c12f109d 0xe3c53e486984ae 0x1d6c0b78d52989b))) (q (q (w 0x327425086dc9a0b 0x1d14682846108d2 0x32720b7c75b02de 0x27a36ec46108d2) (w 0x105a682c0310056 0x35b623c8d5387ce 0x16d42d9854b11ad 0x152e3508c85077e)) (q (w 0x29ba2e1c3e90b85 0x235e60684ad13ee 0x214a537c10d1089 0x235a6bac2d102e6) (w 0x1704072864b14de 0x31c067825708ea 0x27e043809e9aef 0x26d2517c0e5145d)))) (q (q (q (w 0x5043988d798182 0x2a7e33c8a9e8e63 0x18a4305855f19a9 0x33c3284cd58c4a) (w 0x155c5984d7b818e 0x35fe18c8b189afb 0x21126bdcd7b1ac5 0x35bc5114d8184ae)) (q (w 0x27d26c2cd291b07 0x2fec48c4d87856e 0x362e0978c7a9b13 0x19025f6cd2917d9) (w 0x351c24c87f31032 0xb745c08ae1195a 0x259c2308a849033 0x363657086070fe6))) (q (q (w 0x23c204ac2dd0129 0x36460978d8f8196 0x2f0e2ab850f1785 0x364e06580df0e99) (w 0x337a6cac0cb01ea 0x29ac6514d97825e 0x3634230853f029a 0x2b8404a87f3100e)) (q (w 0x366640c82dd1702 0x26740fe812f1b29 0x366e3b587b7055e 0x2eca6bccd790e31) (w 0x2a5442f4bb3877a 0x2a5616382cb140a 0x82a6cec2cd178d 0xb0464e81d50932))))) (q (q (q (q (w 0xb745c082c70592 0x135451388188417 0x36342308ca3193a 0x2fb45c0820b0fe6) (w 0x2b4a105c2dd15c2 0x1fe423084691a3a 0x135616e820b0e7e 0x13ba40cc15b04f1)) (q (w 0x178c40c4ae795ce 0x9344028d250fde 0x332c3964d8d858e 0x367e26a87451b1a) (w 0x1baa6d0c06b0de9 0x3542044da38792 0x3400883031b4b 0x369e2b185b90026))) (q (q (w 0x17ac20480b704cd 0x181c16f82a09b53 0x36b657a84029b57 0x1e446d7c0cb13e1) (w 0x29460ff8a509b63 0x2c5466786090b71 0x36ce0358d12999f 0x34924e0c9c10c45)) (q (w 0x2b041fe827b0bc6 0xb1c2f982c31396 0x178c4e042c39666 0x11a41fe827b0502) (w 0x27062f982c71396 0x20340ea82d905d5 0x207c2f1860b1032 0x178c5f24d25858e)))) (q (q (w 0xff46a1827b0392 0xb1c69285f308d2 0x32c3ca874c97cb 0x102418387188e9b) (w 0x35ea38cc5e10a7e 0x95c6ba880f145e 0x340e68187488f2b 0x17842ec8bdb0c41)) (q (w 0x5342328731108a 0x258438c862497b7 0x5040608bdb055e 0x7f43a6471988ca) (w 0x1e4c157899d0e9b 0x223c4404bdb8e9e 0x149c39c87db1556 0x293c7370e2a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1324114371378741267),(2,1182075622925584638698644215465821036920217618),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(18,62871669684270893737582734),(22,66800826099900788803485832),(39,67),(44,7305658333200229924999),(46,47831507533831),(48,26391030841351),(66,1026920227353051177),(74,140204713058493),(77,56631627014151),(79,7674566190327542120583),(88,47830500802579),(94,14161494171),(128,698225990771489792647470661644),(138,120960709066900),(144,8191336241416805433486),(148,549711271242537766875483488391),(158,6308945958),(159,140203907260576),(160,9335043348743948935188),(161,508963389251969065),(169,55528894136325),(170,10773132750418941878293),(171,262473513614020486333089488900),(172,10773389486384832880644),(183,139103724535895),(192,10847144907794660253702),(200,4058770141607484596265),(201,69826572460119),(202,572024229395554336),(203,7181475876),(209,1044962115666501694),(217,486444289120182313),(222,68726255132717),(223,68725651497020),(224,5369266217),(225,139104060408019),(227,1806001728584532012),(230,262474118076930293647676858374),(232,68727060832288),(233,8389533793),(234,12483674284),(238,563012082606833724),(243,1139534412930949280),(244,1148555909729329329),(245,563012083211083824),(259,3355828239),(261,1148557009374339124),(265,139102986404000),(267,1144046262788145329),(280,1044931881915957257),(291,8892393620597305114799),(314,8892402629996791070865),(331,1148548762098712766),(332,17114710241),(334,53881573171238),(336,1139548159443722414),(337,71335183677961894102401192),(339,8449626711987856973988),(340,124258908332187),(341,563017031214342189),(342,9224227824150620029075),(353,1139547611097112744),(357,1139543211641315501),(368,56628070391816),(371,4685932413567103205380),(378,80273342496835),(379,69521425955105635693084806),(380,262474421489161483201370275844),(382,3689794720588882346055),(383,108311694327940),(384,109411205955716),(385,116008275722372),(386,124804368744580),(391,1459221259950268420),(396,125358017388676),(399,62129319985231),(403,279808000370424893023302664236),(404,1044962114592628775),(405,12027736550504854511622),(410,117661570228358),(411,126457663250566),(412,126458200121478),(423,9298167939327409668244),(424,15053020595190753755202),(426,112709740839044),(428,32038969451239472898433028),(429,113809252466820),(431,810742502202318997),(432,120406322233476),(433,4685914399718014181426),(434,1000293939306824141793743487026),(437,51132458647620),(447,139101979844796),(460,53331616120840),(462,69826572378191),(463,563012082741321796),(477,123314603042287727034376258),(494,2147647507),(496,131956429430928),(497,125358822563987),(502,1801489334743490578),(507,8523395679932774531204),(508,283753167957860360),(543,1148557009375166637),(544,572007736318550042),(563,9335169517714511872120),(565,76170591758970140002713796),(595,76472675504793973183782980),(613,216060880781411),(615,15436906723),(618,1148557000717295668),(640,131407277514886),(641,1062975421308764293),(659,5030634338326196972314910022885428),(662,995365344221339735),(667,67627347927078),(668,572019281996005414),(669,508950742586228783),(670,14647106643978392584196),(677,8032148673972105493696688343695401),(680,13429734148748914294828),(681,13429788193594314162220),(682,13429788191944442740780),(693,1080994217999302828),(694,1135039063399170220),(695,1135037413527748780),(702,314470321470415540720478142508),(704,13503584177088541540430),(705,13503521126143398363182),(706,13503584177088541343790),(707,13503584176538181550126),(718,1144046262788341934),(719,1080995317645164718),(720,1144046262788145326),(721,1144045712428351662),(725,122060220711062),(732,125908712800453),(733,140204713058494),(734,140203907686577),(736,314470623664994976676175855620),(737,6308945939),(738,896324638145159302),(754,124809335308436),(770,15053110685878018850874),(776,1017933926738911410),(777,1144052860663341242),(790,2662693),(791,69825297104934),(802,1751936540138848260),(803,6510329948),(804,1769950938648330244),(805,1787965337157812228),(806,76171219038349435975631020),(807,1751958533056086060),(808,1823994134176776196),(809,1842008532686258180),(810,99516138307731),(813,1139531664151838868),(817,1319612968828518444),(818,9335183037310225391812),(820,3252519),(822,3350823),(823,1769972931565568044),(824,14352044320389790793794),(825,1783483730447679532),(826,14499618272979467206722),(827,1819512527466643500),(828,1842030525603495980),(832,1085494518219399313),(833,140203907596460),(836,1040453574143393927),(838,7584096350),(840,3252549),(841,3318085),(843,14462706768234515324934),(844,3252551),(845,56631627259945),(846,262470492332655769768214151186),(847,14942340130748496445506),(848,14610298737421724516418),(849,218259904036963),(850,139104395944152),(851,8523702366),(852,2271892347914856037619194541916176),(854,3285359),(857,9999556640),(858,3318111),(859,138003474841748),(860,80273342496875),(861,756685010740740136),(862,1026900988382969956),(864,1134987379439861884),(870,1143994578694602878),(871,1080944183911415920),(874,963850593599782998),(875,1035908187637710950),(876,1008886589873487968),(877,810728206269186100),(878,1139532215585505332),(881,140201759989950),(882,486444288650321940),(888,2150098843603384418182525842767876),(893,123157382332449),(894,1013430876934627488),(895,98229908794118235862171714),(896,1031448572636463213),(897,9335137996365679403184),(898,9335065929974206136480),(899,139103322169492),(900,8117535747723531919430),(901,6912925703),(902,138554573168781),(903,136904097587350),(904,140203907317905),(905,1040449722765156487),(908,1139534407561289769),(914,68726725271643),(920,76472675603829178614849577),(926,56631426015279),(932,2150098844208105591415719610859524),(934,52894415709733108310253609),(936,8412530547011919970441),(937,8892393620597439586480),(938,1117012568181407864),(939,8389484636),(940,508950742452011053),(941,1139537711398051893),(942,140204712886445),(944,9335178533160573698252),(946,1116972980930379896),(948,1085494515534733448),(950,47833453936662),(955,13221224527),(963,62128917299292),(970,314468809722737117437037453348),(976,62129789599789),(982,21103644616111483832560088575209824260),(984,140203907727537),(986,62128782958640),(988,123616465476733269268643844),(995,56631157776466),(996,69827377741886),(997,17114325164),(998,69825297276990),(999,9408812373322977894598),(1000,56629546762262),(1001,56631157776406),(1002,172881056695185275556332245608118544809988),(1003,572024230469492798),(1004,140203706269907),(1005,1035926876180766772),(1006,2147663889),(1007,8254898198),(1008,1013432525396541492),(1009,51682885394454),(1010,4161183766),(1011,140204713017564),(1012,491573),(1013,76471790025011701868167220),(1014,138549270642784),(1015,1564844),(1016,60480052568134),(1017,140204712886460),(1018,136350247354464),(1019,12950091770787864870978),(1020,140204712886453),(1021,140202833838296),(1022,7969804170247281492020),(1023,17114808542),(1024,1013428677844287511),(1025,572017632124526614),(1026,132503903371433),(1027,140204713017532),(1028,572025878461669447),(1029,15053034108739421585474),(1030,12483698857),(1031,3557064724),(1032,1139543212245614780),(1033,139104060145843),(1034,5838807060),(1035,262470492037476332793191841836),(1036,846776247694762153),(1037,12617949331),(1038,109413554888838),(1039,139104999932085),(1040,120960776331412),(1041,140202833264782),(1042,1148557005348479124),(1043,980482667179589947666675122242),(1044,9335043397681277042833),(1045,140204712763580),(1046,1139536062198382752),(1047,1139543211641512124),(1048,307042076661112988414421516332),(1049,69825498669118),(1050,9335052421375286984858),(1051,9335065933273479381197),(1052,140204712927420),(1053,572019281996005438),(1054,68727664812085),(1055,4026966036),(1056,122060287959190),(1057,69827377725500),(1058,454896551270432809),(1059,68725651243059),(1060,12818202662),(1061,69825498636355),(1062,62128917299232),(1063,572019281593294880),(1064,2271904730338006202848682145497134),(1065,4161183782),(1066,140204713033950),(1067,69825297104955),(1068,980486596373007170792585642030),(1069,76171182117838041390874820),(1070,138553499295951),(1071,1139531664151920812),(1072,7748515297856420847648),(1073,563017031214809165),(1074,310770916827136005),(1075,68725986951200),(1076,11207614486),(1077,4026966052),(1078,563012082606768164),(1079,463926291520200745),(1080,4686022496006487916625),(1081,104465417109565),(1082,62128917282848),(1083,42374031015688258422173376107834196137),(1084,1085498367650955437),(1085,140204578291884),(1086,62128917102600),(1087,62128917102633),(1088,5369282601),(1089,6308945990),(1090,3557081110),(1091,69825498636358),(1092,2150170654704944627616123445100548),(1093,10133700616),(1094,508960090515308561),(1096,22542136033297),(1097,4698177577),(1098,563017029805252677),(1099,1040433780048076967),(1100,999919528296767638),(1101,1044961022798503973),(1102,1148542163887808659),(1103,7584096323),(1104,60480052248614),(1105,6510116881),(1106,12685058222),(1107,9194176532),(1108,92370050818182),(1109,99517749108884),(1110,981902380337037398),(1111,11275468809),(1112,626468995062080380995743678632),(1113,5839044670),(1114,5839142982),(1115,963849490866184201),(1116,2147549191),(1117,104466222547089),(1118,9999482902),(1119,140204713033918),(1120,12818104342),(1121,55530034888709),(1122,29139205685253),(1123,2147647493),(1124,563017030409093165),(1125,68726255394893),(1126,47833453740054),(1127,5839044646),(1128,1044961022799282309),(1129,67103426624814251081089166),(1130,2751725590),(1131,119688342092277903646015520),(1132,454892702174330888),(1133,69827377766453),(1134,55528894308372),(1135,563000534983155732),(1136,76473450452714097404715028),(1137,8389042196),(1138,8389042226),(1139,1024053),(1140,572010485164728400),(1141,3557031958),(1142,572010485164728352),(1143,6510329873),(1144,2751725588),(1145,999903581619470359),(1146,120960373522453),(1147,55528894308390),(1148,9371909852130196578344),(1149,594278926303732231058777817224),(1150,999887088206897294),(1151,563017031214735452),(1152,311992929939422362203222278210),(1153,2150158270771006118244577354039340),(1154,17114300592),(1155,1008885487810977801),(1156,3221561382),(1157,68010194893611054185111712),(1158,1044961022799282285),(1159,118761685811348),(1160,1747451636101980164),(1161,8855473082259450224692),(1162,1085498367650930864),(1163,2040033),(1164,495452589698629654),(1165,104465752653969),(1166,140200350318737),(1167,16711950551),(1168,62127104729096),(1169,222655533981702),(1170,572024230469492830),(1171,77077544414117043620905126),(1172,8302007728900404797638),(1173,123709488136340),(1174,1013430327178879174),(1175,118761685827734),(1176,67103352950438941372235908),(1177,103915996954748),(1178,17114808545),(1179,139103322169540),(1180,60480052568102),(1181,1026924081684324520),(1182,56631157776422),(1183,60480052314153),(1184,68727060832350),(1185,9335083946570597965972),(1186,572024780225306694),(1187,69827377872990),(1188,16174776480),(1189,1013428677844271264),(1190,8892344072205848141984),(1191,563017031214735420),(1192,139103322169477),(1193,136904701681880),(1194,136905372786904),(1195,7583858705),(1196,1482897),(1197,1540241),(1198,139102986346644),(1199,1765480327390117934),(1200,139104060448956),(1201,123709958054038),(1202,999917328870719511),(1203,1139548160853319868),(1204,1139536064815734952),(1205,1080981565830127687),(1206,1044962122310688903),(1207,572025879736934494),(1208,981897982156251301),(1209,124807187701924),(1210,124806717800596),(1211,454892702778163205),(1212,130303671771268),(1213,1085497266528444576),(1214,69827377856604),(1215,1085494519158849702),(1216,43985028849681),(1217,9372026932528314458153),(1218,8191210148874247389329),(1219,936845489248206983),(1220,1031423832416747653),(1221,140204511314031),(1222,572019282331623472),(1223,62129655119889),(1224,56631627399206),(1225,56631627538470),(1226,56631627382820),(1227,15100936364),(1228,1139534415280095380),(1229,56627600588807),(1230,16980091054),(1231,1071984270167023814),(1232,69827377872958),(1233,1139547059999326328),(1234,140202631716886),(1235,132503299268768),(1236,1130533264211607716),(1237,29140078370836),(1238,125355601207437),(1239,99517749076101),(1240,8892344075504718643407),(1241,62125158727697),(1242,120960373129285),(1243,69827377856609),(1244,131400163344446),(1245,68726724984891),(1246,563009333827960868),(1247,62128917086216),(1248,9335174029560946008232),(1249,1080994217999442085),(1250,2040023),(1251,2150190453584585897409895756611588),(1252,140204712902846),(1253,9335079442970970595496),(1254,12483698833),(1255,218257487486980),(1256,103365905481791),(1257,572019281996062761),(1258,56630687957000),(1259,1139540462862303411),(1260,139102718140621),(1261,1130522268155822230),(1262,16912310332),(1263,2147549189),(1264,572025879736918076),(1265,60480052568105),(1266,563017029805285453),(1267,614090803816416130059610685606),(1268,7584178224),(1269,9335137996364538290321),(1270,968371786755506323),(1271,125355130912784),(1272,454892702778335252),(1273,15101255830),(1274,4649056922774018572332),(1275,69825498669088),(1276,5838979091),(1277,507923),(1278,1080994217999442092),(1279,76473413554705857147830417),(1280,77078171589914098054824056),(1281,5570543638),(1282,139103456428220),(1283,7674777876553801015436),(1284,17114833118),(1285,17114833111),(1286,13221855373),(1287,2535563670948496279326199803920428),(1288,125358017388709),(1289,262163),(1290,56631426072617),(1291,56631627399209),(1292,17114710238),(1293,1135039063399170237),(1294,3221561380),(1295,2150158270771006118243477641109550),(1296,14026326024),(1297,9408979024650863870072),(1298,1117015317564457080),(1299,56631627538473),(1300,572019281996062790),(1301,508963389318750249),(1302,8523227183),(1303,47832111587335),(1304,1144034165945630846),(1305,130299712094288),(1306,140200350449824),(1307,7584178256),(1308,125906632220841),(1309,1117010915222388856),(1310,120960776290325),(1311,5839044627),(1312,2535563672460170107721144490016828),(1313,68726054076475),(1314,8389361723),(1315,69827176046639),(1316,55528558764037),(1317,990861195576434740),(1318,2751725575),(1319,9371792762942964875280),(1320,33853833920188962692194320),(1321,486444287844851717),(1322,314470623812366244741155962896),(1323,132503903371409),(1324,10133774368),(1325,22542538678277),(1326,3288719382),(1327,999917878961037335),(1328,548905),(1329,6912925715),(1330,4094124070),(1331,6912614447),(1332,2271899778577775274351287710793772),(1333,59380540940324),(1334,56631426277455),(1335,3726481021160122490901),(1336,311992929939435873002104389698),(1337,1135029716073300092),(1338,9408924972660920287408),(1339,59380540940356),(1340,2751774756),(1341,123314344747334449559617602),(1342,262470492037476332790708486148),(1343,454917444944371744),(1344,1026939476390346884),(1345,1148550411634589886),(1346,1026940575633997924),(1347,9297974246605583335548),(1348,91812442480648),(1349,90712930852872),(1350,1121522765952377038),(1351,999917878962077719),(1352,8191322758106854899847),(1353,972895727079120967),(1354,76473450461721296794722470),(1355,1135044559480275068),(1356,44535388880904),(1357,1144011620587798544),(1358,69826370846779),(1359,277332120402588641210264829996),(1360,128106796458149),(1361,60480052543575),(1362,1139543212245352635),(1363,9335178533707510620334),(1364,13221019656),(1365,60480052568151),(1366,68725987065888),(1367,1026940575633998021),(1368,8412697201091672653972),(1369,119688342092277903713206338),(1370,53332622827552),(1371,136903963369620),(1372,13503584177088541343783),(1373,122602056712224),(1374,122603130593312),(1375,1080987069898653895),(1376,16174760113),(1377,138000857333908),(1378,999917328870326343),(1379,999917328869679127),(1380,549493036112404503),(1381,9372026922630764019744),(1382,5838635016),(1383,131953542955024),(1384,125356473090064),(1385,1080983771162443888),(1386,972895731106570438),(1387,8560329705973257404550),(1388,9408965509455546138830),(1389,9408979020254428250318),(1390,4685981960860659916841),(1391,9371914346387263750270),(1392,140204713058509),(1393,7674638264415596716172),(1394,110621361574187586971574311),(1395,584376917884796147473245946020),(1396,311992929976338370547801489474),(1397,8389402641),(1398,563017031214735457),(1399,8855400979033330728992),(1400,68726255534157),(1401,999917878962176071),(1402,130307430326404),(1403,136904701575337),(1404,1080924390957080656),(1405,463924644199129120),(1406,2990405),(1407,56629009989679),(1408,2150190453584585924434242635448324),(1409,98414478770258),(1410,14462814868921438027822),(1411,7674638256168252850309),(1412,56630687973398),(1413,68725651431484),(1414,131407076188294),(1415,68010047292631918405255319),(1416,8389402718),(1417,62129185767501),(1418,1139548160853319900),(1419,140203907670193),(1420,1139534415280095428),(1421,508966138030718993),(1422,62128917282833),(1423,8486475169637499846790),(1424,2292174759029812583535615030771716),(1425,1842020080779714564),(1426,8412530547011919970436),(1427,172882219891445379294602827415091591757868),(1428,120960977502356),(1429,8892375604550803300525),(1430,572025879736918108),(1431,16712081639),(1432,1085497268072390820),(1433,16712081637),(1434,815243901531111464),(1435,140204713058485),(1436,97314363261036),(1437,16711999717),(1438,14647106646730057334788),(1439,262471701406067351385574752260),(1440,104466222629009),(1441,7583875089),(1442,563003285842878496),(1443,5838782483),(1444,712771),(1445,1126026915805282482),(1446,13503584176538181550119),(1447,120960776290437),(1448,6510313552),(1449,887312492832915590),(1450,6509994006),(1451,8117513251720191443078),(1452,140204713017569),(1453,1148555359906701527),(1454,1040457421158686884),(1455,12684009522),(1456,1139548159442591794),(1457,8560320698775277699221),(1458,8302034753247350751377),(1459,1031427680908943508),(1460,1148555360108077278),(1461,5839020054),(1462,1148548761964372158),(1463,1148550411231813822),(1464,936845489248239752),(1465,51682885287958),(1466,1342316552),(1467,55529833930793),(1468,88255274414892394825711620),(1469,70126220951342273124434054),(1470,140203706294462),(1471,140203706147006),(1472,140203907473598),(1473,69827377766460),(1474,139105000063149),(1475,140204712960191),(1476,9408924972660920205478),(1477,8302034751047723122833),(1478,972895731106570390),(1479,118761350340756),(1480,314468809833471633322033012780),(1481,122060287959238),(1482,999917878962176135),(1483,1080994217999245484),(1484,8191327264457945694343),(1485,999917878962151559),(1486,136904097587335),(1487,1476534280),(1488,9335137996365948010660),(1489,972895731106242695),(1490,6308945987),(1491,14026326084),(1492,5838979122),(1493,5838733320),(1494,8191322758109539254407),(1495,81001608947363808570089476),(1496,121506840191070),(1497,55531847393350),(1498,1130525566757953671),(1499,51683154124870),(1500,1148541614803255456),(1501,1085497268139327657),(1502,1013428677374501024),(1503,68726725287996),(1504,9298172442926566744188),(1505,76473450461726243993059496),(1506,563017031214538822),(1507,51682885484566),(1508,6308945982),(1509,136904567357609),(1510,131957436235919),(1511,563012082741321764),(1512,55531914371117),(1513,563003835598651442),(1514,62127776063527),(1515,121504558719036),(1516,563012082607030308),(1517,76472970657158217849020457),(1518,53329065574417),(1519,5838544903),(1520,116010624778388),(1521,104466222415921),(1522,9335174029560946008233),(1523,5839142919),(1524,1801492083522560018),(1525,999917878961823879),(1526,140204713058535),(1527,12752224305),(1528,59928753053766),(1529,140203706007647),(1530,140200484135007),(1531,16712081577),(1532,77077802650529023699435670),(1533,140202632265839),(1534,572025879535558743),(1535,140202833797270),(1536,999917878961578119),(1537,1040455223477985427),(1538,2292162378722577750530310229311524),(1539,69826371084375),(1540,69826370846742),(1541,2576128491667288936085707345477676),(1542,53332622811168),(1543,252559716987521837668862312452),(1544,262463237744553761983627837444),(1545,56631425810439),(1546,1319590975911280644),(1547,2028404386586195586886435954900998),(1548,62129789739056),(1549,1008926177124515936),(1550,262470492037476332790507159556),(1551,60480052051990),(1552,30225949706249592599789572),(1553,1044931881915957381),(1554,130304879992992),(1555,572024230469533775),(1556,69824827506767),(1557,1013430876867526816),(1558,8560329705974398263431),(1559,119687567288493311217205314),(1560,990907379897245829),(1561,572025879736934462),(1562,1071983720074371111),(1563,309519165997544756919495245870),(1564,180241),(1565,55531914207237),(1566,5838979125),(1567,454892702644117512),(1568,69825901322327),(1569,1071983720075411495),(1570,121503618965536),(1571,56628405936150),(1572,56630687735849),(1573,17614319710183555543598510614759227398),(1574,2150158271677700505475193954680836),(1575,12818505781),(1576,1148550411634647206),(1577,279807395833728110513388732462),(1578,56631157776425),(1579,2576128482901506729126833940480006),(1580,572018181947047958),(1581,1652879341253935148),(1582,9335083949869669654692),(1583,126457663250599),(1584,1148544913673461884),(1585,69827377856572),(1586,20771439051508284711458845205685714988),(1587,69826572509271),(1588,69825297096763),(1589,572019281996062807),(1590,860257356205662311),(1591,7584096348),(1592,126457663250575),(1593,463926292795170823),(1594,8389402704),(1595,53331481591816),(1596,4612235519711112831009),(1597,5838905376),(1598,218257487486985),(1599,1148550411634647238),(1600,7748515286312353538069),(1601,132506252124329),(1602,14610330271413866733609),(1603,6912548900),(1604,11073806377),(1605,980481760485000033621063688206),(1606,8265132206217455468596),(1607,68726725247027),(1608,140204712976609),(1609,1085497268072390852),(1610,54407786769205916978675764),(1611,626467786025566774630070681732),(1612,16912310364),(1613,8781695141208057848015),(1614,981897982156111924),(1615,2150173131189928839054456693186604),(1616,1040457421158785193),(1617,1035947774888738918),(1618,18777495598732707489532599266479063046),(1619,140200551882933),(1620,140204712468640),(1621,8892375604550803234985),(1622,981897982156013608),(1623,140199545110688),(1624,6494042131851214160008),(1625,810740295393345556),(1626,8707894651363545030829),(1627,1139548159443640494),(1628,10847144917140509089798),(1629,1139543211641372846),(1630,6641507992001781465140),(1631,792726454291169289),(1632,16980385961),(1633,117661570228367),(1634,1842045369547112454),(1635,572024230469156911),(1636,6509895702),(1637,6510272553),(1638,572019282331172911),(1639,9335137994716076425385),(1640,10884056434532395089986),(1641,103364830945329),(1642,1139543211641372832),(1643,8486312982319238668340),(1644,16711999657),(1645,8892375605650314879142),(1646,9150598490336890331256),(1647,5838733332),(1648,1117016417612955768),(1649,139104395993277),(1650,8892393607403165581487),(1651,9150337241971252297848),(1652,59928551669828),(1653,1044962122310926447),(1654,572024230469533743),(1655,459414994304696340),(1656,508967238280519717),(1657,846776247426293908),(1658,62129319985199),(1659,172884213794315999365151217887529065201710),(1660,2292164849161604518157858751168516),(1661,74962182511230070920511590),(1662,140204511453359),(1663,5369282577),(1664,1476558855),(1665,2150150839503402592752539583807492),(1666,7674732831760427630725),(1667,631424986754742959875395158166),(1668,38085775481295445602770983),(1669,8892344074404938490016),(1670,1148554259522584696),(1671,16711983273),(1672,12616982561),(1673,53331011706888),(1674,1044961022799544357),(1675,15101034668),(1676,139105066688681),(1677,1148557009979482334),(1678,140204712779966),(1679,53329065590801),(1680,103365905580192),(1681,8560329705973257265287),(1683,1044937379474096264),(1684,140204712976573),(1685,77077581330138582339649705),(1686,103365904687137),(1687,1139543212245352625),(1688,9335137996364538552496),(1689,8892407130847169839230),(1690,2147647505),(1691,626468995062080377694524375208),(1692,21103644531929747772438322035992707078),(1693,270245118056177705),(1694,508967235126427693),(1695,238718270792957957),(1696,8302034753246746378385),(1697,1139510223205376148),(1698,29139474219027),(1699,1139532215585407016),(1700,6509895700),(1701,9334863202562649808948),(1702,136901278040116),(1703,140204712976604),(1704,136349106503713),(1705,51683154124822),(1706,8855193813450605527072),(1707,2751643668),(1708,8191286718314249896081),(1709,8301967182756507205777),(1710,1139536614974398628),(1711,62129789829197),(1712,1044962122512277637),(1713,1819512527668027438),(1714,6509740052),(1715,32989308690452),(1716,1044962115666583639),(1717,574473998380395573308752715798),(1718,69825095983126),(1719,17114833103),(1720,51682885386247),(1721,8523413689382341042342),(1722,69822545518633),(1723,172882053737965716545662241857811570302997),(1724,66498668197759851270840341),(1726,1139543212379906212),(1727,76472970819351584364396676),(1728,55529364168745),(1729,1148557009844928632),(1730,1148557009845280888),(1731,4649056922774018629678),(1732,77077212210541896816705558),(1733,6510272565),(1734,139104395632809),(1735,3557105696),(1736,6509994025),(1737,262469584900317699310612717591),(1738,262469584900317699310612717600),(1739,6510272532),(1740,9408979020804183621685),(1741,628950011488500571691467317289),(1742,105009669398550),(1743,76473449988783955514155060),(1744,136349106503689),(1745,8412363878087015538769),(1746,8117513256118170828932),(1747,76473302878761509205950644),(1748,75566202645143020033753268),(1749,140204712886463),(1750,8744783632614144229508),(1751,55528894382121),(1752,8486529150700084412457),(1753,6510133265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743026,get4 s2743026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223e67181390425 0x1fbc178812b1b29 0x1cd438e87850e96 0xb0456082c9055e) (w 0xbaa671c99d03fa 0x338c6978c4f989e 0x3044704ce38e6a 0xd7c20448e18812)) (q (w 0x2b04672435f89de 0x2da2672c2c1133a 0x1fbc52b4d25890a 0x1e0a6bdc12d0dd2) (w 0x172c28783b513aa 0x5940ea85930b8e 0x11a460d806f15ce 0x20442ef85e30c12))) (q (q (w 0xb1c4b38d2f154a 0x4ac45e49d58aae 0xb1c4da84a6917b 0x32ea253c81f0bc2) (w 0xb745c04cbb933a 0x30f469680f49703 0x11a460d4d2d81c2 0x36de6678db588c2)) (q (w 0x91e12682471339 0x340a6dcc2db16d9 0x54e139815102a6 0xa32681cb5f05dd) (w 0x2d3c6bf4dbb981e 0xabc3f44d7f88ca 0x30426dfc7f31b7b 0x2d1c3858cf504ba)))) (q (q (q (w 0x1324535814f051a 0x11b45e34dc182f2 0x15d44da8ca49b87 0x20fc49f8b470182) (w 0xc8412b8179145e 0x353c3c187850e96 0xfc421a87f3055e 0x32343f385631836)) (q (w 0x1c743c786151b6a 0x32362b88b7e936b 0x2e1c3c48d1d1369 0x11946df49b58f1e) (w 0x37060708dc0994b 0x353c39c8a6b0292 0x1cbc38a87370e7e 0x2d6429f8ca50e76))) (q (q (w 0x1e5a6e2c4650ff2 0x233a6e3c7270366 0x1ce43ed8dc982f2 0x1fe465287151a9e) (w 0xc844674ca588ca 0x5026e6c1791b97 0x37463cb8dcf8196 0xabc4ce874d0e7d)) (q (w 0x11943048625103e 0x1d363d5875f0e4e 0xb1c2ef85e106bd 0x158c4b086210592) (w 0x11943a68ad30b72 0x36e62cd8db88e9b 0x374e23287f3133a 0x49c09280b9020d))))) (q (q (q (q (w 0x12443f780930173 0xb24160899d0272 0x159468b4dd586ba 0xcc42864d1792c2) (w 0x345a198c5990312 0x364c07b45999baa 0x26743a281fd0196 0x1dac3db82af058e)) (q (w 0x30f468880f89a2f 0x1bc68b874501c2 0x15c445f4d178e5a 0x1fa439f4d939556) (w 0xc7c1f38c1c9bab 0x8c6ebcb0914c6 0x1324535870b09b2 0x1cdc5258d4f0e72))) (q (q (w 0x3840278dd50fd2 0xabc29f862b0c2a 0x1d841b387f90fe6 0x292e5ac860708ca) (w 0x1f2c39c87db1b11 0x1d7407087e91a9e 0x292c6d384850ff2 0x2d643f987f9055e)) (q (w 0x22f44ae4b5988ca 0x9e24aec74503ce 0xb1c40f81610bc6 0x24641668bfa9b13) (w 0x3526eac0e11166 0x70c58c4dd98166 0x70e23285b91b4e 0x172a58cc3cd1779)))) (q (q (q (w 0xb2c42f4bbd8abe 0x3754236841a9b4f 0x8f44ce4dd581c2 0x36665f68d989bb7) (w 0x1f1c1048a6d10b1 0x843258aab1326 0x9cc2ed80ad04b2 0x14fc40382af108a)) (q (w 0x534639886f09b6 0x2b63158b770992 0x13562d28d9909a9 0x1f3242cc2cd17e9) (w 0x24f43e987c7050e 0x1c74206872d11f2 0x35dc46e469b8d36 0x2d24390879f0f52))) (q (q (w 0xedc1a8486f8b4a 0x43c22084a9077a 0x194c32588d70212 0x2d2441f826d003e) (w 0x24f612b8d710b86 0x21be134816f10dd 0x1a6c437816f0f05 0x5bc390469b84d2)) (q (w 0x1a6e26a869a90df 0x1e5463482b70009 0x95c6ba85c3127a 0x1623a874f0f26) (w 0x1e723a7c16f0f21 0x1a6c3c0871f000a 0x82440b400589aa 0x1a6e2d28d9e89ab)))))) (q (q (q (q (q (w 0x3e23cacbb11059 0xb64178493d825e 0x2ec665d823d16ef 0x925fac16f0e71) (w 0x36b26b8c1c9047e 0x129c31485e101a6 0x1b826bac2c7103e 0x5bc29388ef04a2)) (q (w 0x12ac095882c8a4f 0x10cc3ca8d74905b 0x11d42f6840d0a4e 0x2ef2293c0050d36) (w 0x35ec2c583d104a2 0x30e407c8db50dd2 0x10cc03780e11aea 0x17b42068a270f06))) (q (q (w 0x1439a82c70e3a 0x115c25740058a4e 0x1c7a5dec3bd0a4f 0x1600287811996) (w 0x1e0a6bac08b0049 0x11343234d77815a 0x362c10587449af7 0x82c134869a8417)) (q (w 0x170c1678d388417 0x2e234dc257145e 0xe9c1d184ad0256 0x23842dc8ce5076a) (w 0x182430585e10aae 0x17e431b82cd1022 0x23861058475162a 0xc1c2e587db174d)))) (q (q (q (w 0xb245e1835f1582 0x177c4088557058e 0x238458a860b0bc2 0x2c542fc86330ae2) (w 0x315a470c20b08ea 0x1a6c1368a2f10ae 0x1a6e35382570b86 0x215e095897b1339)) (q (w 0x18cc2b88d2f0b95 0x155c42b89670bf2 0x7d4012485788ea 0xed442b497b8146) (w 0x238422684ab0952 0x82e002820b08ea 0x1c7400289d519c5 0x8fc0ea40058416))) (q (q (w 0x353c6c987208417 0x7dc38f872d0f96 0x22fe3e588be90af 0x15c4470c3c30b5d) (w 0x371c0d9879d117e 0x22fe0fb853f055e 0x1d146a78a270e71 0x215e42b88bf0e6e)) (q (w 0x1b7c45fc9cd15c5 0x4ac160899d0262 0x4c445f86e093ab 0x28a45fc2c1133a) (w 0x289e4e68089026a 0x11d4157884d1b8d 0x267451386e0974f 0x2e9c39f888d0582))))) (q (q (q (q (w 0x15ac1c4837b0a7e 0x215e42b847503ee 0x22fc15781b317b5 0xe2442b812b13aa) (w 0x14fc0fb856b06f6 0x1cb4398874483ef 0x62419a48578f3a 0x62629585070a0a)) (q (w 0x1c9c492899d0e42 0x169c3cb488d881a 0x12b41578ba70e62 0x213439f473188ea) (w 0x1a6e157869a917f 0x1a6c48981891339 0x212c3198571111a 0x17842fc885708ea))) (q (q (w 0x7dc3f386210bbe 0xb1c15785ed081a 0x14ac2824189800a 0x273404680250742) (w 0x1c9c492886e83ef 0x5bc489486f88ea 0x18cc4378731111b 0xabc2f0885708ea)) (q (w 0xd4c3b085f90c0e 0x4c40fb86e08e63 0x1a6c48982c9133a 0x15c443787310256) (w 0x215c23a884b0c66 0x17842ef82af0bda 0x1d84303860b0bf2 0x140c482c706a6)))) (q (q (q (w 0xb6c2cd8b7e8313 0x2734046802483ef 0x4c41da86df004b 0x23e425584a90256) (w 0xb04164899d03ee 0x11a4226840d1a8e 0x2b46948ca2811b 0x2b65428c9d1462)) (q (w 0x26743e5859b0c81 0x7f460241f78592 0x21144ce85d904b2 0x1dac3a287bf029a) (w 0xabc05681f70f3a 0x11b423a847308de 0x1a6e25081f68b37 0x1a6c398cd9b0e89))) (q (q (w 0x175443840ad815a 0x2b4c64e88450366 0x3b43f141b3950a 0x1a6e0a6884504e6) (w 0xb2416080251339 0x1cfc1e486e1004b 0x946d14845876a 0x6cc422869b0f2e)) (q (w 0x12a409583b5015a 0xb1c157859b0956 0x11342308469011a 0x28d2012c0050312) (w 0x4d450340ad8256 0x12bc1da83c90dbe 0x15ac0f681f9015a 0x1fcc1c2844d1a8e))))))) (q (q (q (q (q (q (w 0x5ba0c4c727100e 0x17e449287211396 0x23e439687270c4a 0x1cb4296840d0312) (w 0x5020c4c7270312 0x272c3a241419af2 0x1e7429f85e10282 0x6ce3f986290c4a)) (q (w 0x201c2b582dd1849 0x7b4482452d8256 0x1be20f6c8070ad6 0x1efc1e4859b92b6) (w 0x29bc46e41ed83da 0x14b43ce874504ae 0x11a422681ed095e 0x28220f6c1890366))) (q (q (w 0x6cc0f6879508da 0x324325452d8312 0x30bc4fc8a4d1b2e 0x4d44ff83c1059a) (w 0x2c7409786f9095e 0x14b43db876b0f7e 0x6cc0f68795089a 0x24943a741b38312)) (q (w 0x18942fc84750f2e 0x7b40a0888c83db 0x18cc2f086290a7e 0x272c31285f908ea) (w 0x1401281b30312 0x14b6612856a83db 0x5341b48b270e7d 0x1a6e3e684db09b2)))) (q (q (q (w 0x1a6c3cb83c1164d 0x188c29f856b03ae 0x20cc3e685f90ba2 0x11d4353884b0c6e) (w 0x11d425584a91a22 0x7b42268469105a 0x940d984750312 0x33c460b4025800a)) (q (w 0x1c2c2b8826d018e 0x11b43208257107e 0x2343f3853f109a 0x2e1c69487150e42) (w 0x1c5c393872d058e 0x1cfa046c2af09a2 0x62600282c71b16 0x28620d9c13512f5))) (q (q (w 0x4020f6c5af0ae2 0x197c1dd8079038a 0x191400386530cae 0x28bc06780c7028e) (w 0xf0412b883f04da 0x27340d941018792 0x7b425281008367 0x11b4027846f055e)) (q (w 0x1f9c29f82c71a96 0x7141638730838b 0x940468189109a 0x2d2408041c5800a) (w 0x12ac23784af055e 0xb1c0fb8c9c8203 0x406255846d0202 0x1be4160808b0365))))) (q (q (q (q (w 0xed41e481011462 0x11342308469095e 0x140468189038a 0x11b43c3408d804a) (w 0x236097808c8203 0x4d42b88b3905dd 0xf2423686df0c82 0x16c20c4c4af0956)) (q (w 0x6240568225191a 0x1fcc29f844d1a8e 0x1c9c3968b87100e 0x15c45f785b0815b) (w 0x34720c4c2dd0c82 0x71656981b3970e 0x14fc0c4844d0201 0x7143038625100e))) (q (q (w 0x944038563000a 0x234303862508c2 0x260c58d86f88203 0x4d441441898f7e) (w 0x14fc2b287ef0312 0x2b43df8c450c52 0x2b4098859a815b 0x94002808d0202)) (q (w 0x1b7c11d8b76804b 0x2674427812b0262 0x7f46ca408d8e4e 0x212c15786a7133a) (w 0x23423a88bf08ea 0x14012812f058e 0x24942e987c6811b 0x40623a8d54815b)))) (q (q (q (w 0x23c20c4c3c50de5 0x17842f68433147a 0x1034255844d0c4a 0x94046810108ea) (w 0x5e429c4025800a 0x960978024811b 0x1f9a080c179183d 0xcc465641c59466)) (q (w 0x250c42f8609166a 0x1cd20f6c4cd0c4a 0x1c741638d291aee 0x1e3c4da80250f02) (w 0x34da0fbc005004a 0x13cc4c6853f0a52 0x4d4178426d8bda 0x8b437487ef094b))) (q (q (w 0x1e0c1368539844a 0x1cd46c0878102de 0xabc0fb82c9058e 0x9438e80050f12) (w 0x33c0bd865284db 0x51c4d58199018e 0x16cc1b683511062 0x14e42b9898d180e)) (q (w 0x36d41c6816f0f06 0xb1c39a8d8104da 0x1e143a586150592 0x1401287890e3a) (w 0x370a063c1f7055e 0x165431e8855059a 0x1d2c0708dc10f06 0x15ac0eb86070f0a)))))) (q (q (q (q (q (w 0x143c4871d0f02 0x36d440383850a7e 0x9406386070c4a 0x943c78005136a) (w 0x5044e58734819f 0x18a4312853f0bc2 0x943c080c70e3a 0x4d448380f88283)) (q (w 0x14ac0d141f78256 0x7dc296826d859a 0x14fc56e878301c2 0x1e043c4871d0bda) (w 0x14e62ef89e68a5b 0x5c42cdcc590279 0x17b42b885390caf 0x15145c8453981c2))) (q (q (w 0x301c2d886350a86 0x1d2c4e987830a72 0x1e043c4871d0f0a 0x188a29cc5f9071a) (w 0xbba296c5390a5a 0x7dc296822504da 0x36d44e980e10f06 0x17b43c0814108d2)) (q (w 0x31c00287890e3a 0x1e0a0a0c025019e 0x1c74134816f1892 0x26343c1426d804a) (w 0x217c60d86d90662 0x158c30480d101a6 0x28144a1853f0aca 0x402198c6290c4a)))) (q (q (q (w 0x30440a452d8ae6 0x106a32fc27f0a73 0x13340708b73186a 0x138c12a865e8d37) (w 0x1a6c31881a30516 0x1e0c29f85b10ae2 0x1ba232fc0e10a5a 0x75403482ef0476)) (q (w 0x5140b281a10fde 0x188c2f1860b15ce 0x14b43c184cd0cbe 0x1cd419880e103ee) (w 0x95457386288663 0x1fbc145856502ca 0x7dc26682ef059a 0x894070852d0f06))) (q (q (w 0x50413687350662 0x31c00287890e3a 0x149a012c025019e 0x15c455540c78782) (w 0x5060318b22819f 0x1eda031c06313bd 0x30437241f78d4e 0xcc60448d7084db)) (q (w 0xf06319820d0b05 0x92293c5d30f9a 0x1334294465f8946 0x14fc0a284ef09e2) (w 0x26042da81a1060e 0x1a3a036c22d00da 0x5c4460469b8c8a 0x1b9609582f08d4f))))) (q (q (q (q (w 0x12b425584510775 0x1cc618e8b208777 0x1732071c0e30a79 0x2aac3cf453d9a66) (w 0x14c457c474f8a62 0x82458247878a5e 0x1d3c55589930cea 0xd0c00e830e8e9f)) (q (w 0x177c2864795868e 0x1f361908dd48f8f 0x20b6256833f0835 0x20b2412c8250e75) (w 0x20b63258bbd185e 0x2094418c0190186 0x3d407c80c117be 0x362c09780e1009e))) (q (q (w 0xf9c626465f8cbe 0x106c20b84ad181a 0x1edc41841f783ee 0x2f7c00c81f708ea) (w 0x13c07080f501f2 0x13e20fbc12f0cbe 0x1e8a32fc5d7081e 0x7426f4825909a)) (q (w 0xc1427444df8036 0x4c2dc800d0022 0x171c35289d9074a 0x171e2ab824d1776) (w 0x160028465111d 0xd7a418c3211125 0x31ac396435f996a 0x2116393871f1b8a)))) (q (q (q (w 0x22c2425c46d0159 0x130426383b51466 0x15cc2368aa30272 0x21146ea872d015a) (w 0x14a439087270642 0x9423285ed000a 0x213e6e8873e908b 0x215e3a287190f39)) (q (w 0x31ac23689ef0981 0x213c1e38857015a 0xc846e28881076a 0x373c3c8484f88ca) (w 0x1194002884f0e72 0x1d32427c845004a 0x331464b45998b32 0x14cc263817b06a2))) (q (q (w 0xda41ce8aa309fe 0x20c45318881060e 0x15cc6038a610642 0x5ee6528d170b32) (w 0x1ce43a6c0cb1029 0x14294884f02f6 0x5ee42280250bda 0x94418c46512d1)) (q (w 0x4e41668124908b 0x2b4048863508da 0x32b459a885f0ae6 0x84a048c4650e5a) (w 0x30416388f10256 0x166406881070122 0x21144a185630aca 0x182430585f90ff2)))))))) (q (q (q (q (q (q (q (w 0x119440f82c712c2 0x16002802502f6 0x1c8442285391285 0x9423282c7000a) (w 0xabc696400582f6 0x1e143a580cb02a6 0x132455189930412 0x1e041268d8d0e6a)) (q (w 0x313a048c1f7000a 0x37520a9c25716be 0x3304002417b8fb6 0x37543c740918122) (w 0x1e043c483211452 0x34645b0459983ee 0x54e12b846502a6 0x129a422cc6b0e7d))) (q (q (w 0x257442281e7117a 0x54c525846501c2 0x319c3ce48458b32 0x166452588450f2e) (w 0x32c6c3883e8b33 0x30f40fb87850c56 0x2442cc8004908b 0x16665018b088123)) (q (w 0x230a427c1d91319 0x91c667485780ca 0x155c28e84651022 0x217e6e98b58848f) (w 0x13fa437c30f0689 0x36da438c919050e 0x155c1268bbb0ea6 0x103c1b147538a3a)))) (q (q (q (w 0x15cc438880309ea 0xa340be88450f1e 0x7dc0708c3d04ae 0xd8e0fb87530f12) (w 0x233c5668171197d 0x20345b380c10642 0x1cd40b08a39058e 0x54c1b1c1f706c6)) (q (w 0x1f4c318891882a7 0x217c6c487448ea7 0x54c1b1824708ca 0x22ca048c0050122) (w 0xc840a9c0e10ea6 0xd12048c091048f 0x1abc324830b00ca 0x14c41cd847f15d2))) (q (q (w 0x13c48c841b07ce 0xc84070870b116a 0x32c677436394c6 0x337a422c18f0ea7) (w 0x129c42fc12b0182 0x14422873903ce 0x1e440fb878308ca 0x211439c44a78122)) (q (w 0x1e0c25384651b12 0x1600281f70122 0x14341d883af0249 0xa2c0838171059a) (w 0x179c1318261051a 0x95440c409184aa 0x129e16687ef0516 0x1ba240cc24b1175))))) (q (q (q (q (w 0x129c40c88459872 0x940b782c701c2 0x106a012c1f7000a 0x5bc00241f78e62) (w 0x15ac1bf8408894f 0x207c31481f30bc2 0x7ce23282c70cb6 0xdfe0128831094d)) (q (w 0x15ae49188c70ca1 0x1d232dc1cf1b4d 0x2a5409d8c230096 0x225c0f3824d1a4e) (w 0x1428b82cb0cb6 0xdfc253802508ca 0x79c42f81f28597 0xb2c1bf84a7004a))) (q (q (w 0x1194163894283e7 0xb2e0f98025094e 0x158c2b2881503d9 0xb2c06082c70c52) (w 0x7cc01284a708ca 0x59c2814005800a 0x146c484a683db 0x160f9802508ca)) (q (w 0x36c2012cd8b0e39 0x9601282571b9a 0x1ce40f9cdcd0e29 0x2b2012c0250597) (w 0x193c33d40ad88ea 0x1448b872886ff 0x1438c8798894f 0x129e01284a7122e)))) (q (q (q (w 0x9425389170e81 0x37243944025800a 0xb0c253c321000a 0x15c432f4503804a) (w 0x106c23688551612 0x17c4253465b81c2 0x2eaa253c5030a4a 0x1bc3c18503825e)) (q (w 0x9441884a70e42 0x3844ef85c0804b 0x1f0c23a806f025e 0x1ca43b184f317da) (w 0x129e01280050b4a 0x1eea2e0c12f0959 0x1c6623a80050d1a 0x129c38c8d850f85))) (q (q (w 0x129e002878b004a 0x5ba38cc06f1755 0x27040b742c38586 0xb0e01284a70586) (w 0x1194012896902dd 0xb3c31b40258586 0x5340cb44a78c06 0xf0c3c341978f26)) (q (w 0x34c4c447318f56 0x14cc29884f88f0f 0xfbc21584209063 0x14cc29884fa90bf) (w 0x162e2c5899e911b 0x1bc2447c0cd0c95 0x43c30f46f182e6 0x121c22e84bc9163)))))) (q (q (q (q (q (w 0xdc61b88550917b 0x33437889cf0519 0x24e245fc257018a 0xafc56048c182fa) (w 0x230e4d38949132e 0xd5c1ae86a507bd 0x117c25f81370976 0x3e4563834687bf)) (q (w 0x1a96164862888bf 0x8b448448c78abe 0x254406a8998920f 0x6824a1c3ef0856) (w 0x53403788d903fe 0x308c03a81b691b3 0x25a61d585ca92bb 0xcda4c0c8af01f5))) (q (q (w 0x1f524c1c3a10022 0x12245c549898562 0xf7e24183de9327 0x2ef24cfc9db0c41) (w 0xaf44fa49a7825e 0x16541968504936b 0x3e400c80f49383 0x275609d80a48033)) (q (w 0x256c4edc2c90fdd 0x182c16082ac93cf 0x72c0e78252855b 0x31fc02b8c508397) (w 0x27be231840280af 0xae469d49ff8b72 0x281e2f48b8e9407 0x28260b3897511a1)))) (q (q (q (w 0x10e43518ac9082d 0x15e41068c370ce6 0x251c3e48925094e 0xa2a50cc5490bf6) (w 0x19dc12e8a430822 0x1a7c6638c330d46 0x11ec21b8b910d42 0x15241b985fb1432)) (q (w 0xec01e84fc9433 0x108201dc09b01f2 0x1b201ec3010606 0x1b1c2aa406d878e) (w 0x2294679409b8cf2 0x28d6042871a944f 0x292e24d84951939 0x662537c0050e65))) (q (q (w 0x2a560a48a6b03be 0x11f21b5c36f06d5 0x181c4b347f78fee 0x2b4e1ca88169593) (w 0x49c1d683b117f1 0x5fc19284fe8763 0x163c19b842882ff 0x2be631f86410bc2)) (q (w 0xbc2582c3a1066d 0x31f407d4b1b84a2 0xc7420d4b2181ea 0xdfe1bf822e964f) (w 0x1b6a54ec2cf1539 0x4e44a54b39907e 0x2c162108b0516b3 0x12fa5b0c379097d))))) (q (q (q (q (w 0x122c5824b6788ba 0x2dde29f897c960b 0x10825bfc1391771 0x143436b442f885e) (w 0xa3c2b8857302e2 0xc1421480d71812 0x10a25c5c3030602 0x2e9e1818301157a)) (q (w 0x202a5e1c42b1835 0x2f6e4778b1d08ee 0x1bc0e08865139d 0x2f6c117852d02f2) (w 0x19cc33786790cfa 0xf0c60c85af03be 0x123442f48658ae6 0x1ae44328bed9836))) (q (q (w 0xd841ad830105ea 0x301616882cf06aa 0xd841ad830117d9 0x8c3ea4bed86aa) (w 0x364484819d0456 0x24f4141828701ba 0x134417a86b9059e 0x101a3eac06f137e)) (q (w 0x10a260bc0c10856 0x305c07b80d7091a 0x1aec03787d51836 0xc0c18082ff0a26) (w 0x1f561aa836106b6 0x1424282821d0b41 0x1234217852a982f 0x8ac45f8c84885f)))) (q (q (q (w 0x1b6c0a688dd0332 0xb3c2178c1b010a 0xbd435c81850d76 0x1034181835506c2) (w 0x18ac60b87d50d7a 0x1694182830106b6 0x3b45d3419982e2 0x10be12b828d01ae)) (q (w 0x10bc36d88a50501 0x34d400a442f8182 0x22fe17488190256 0x22fc15788a51671) (w 0x69c0d48bed085e 0x18ac60b82cd0316 0x1694182830106b6 0x101a0ccc19902e2))) (q (q (w 0x2f6c11741a7885a 0x77c33786790cfa 0xf0c60c81a98b5e 0xbd435c818f17da) (w 0x14342d081fd0ae2 0xd6c31582cf0332 0x10be2d283050602 0x10bc35d80cb11b9)) (q (w 0x18ac60b87d50d7a 0x1694182830106b6 0x306416781a8885f 0xbd435c80850786) (w 0x16840fe8571081a 0x66421786db0a1a 0xc043158c170faa 0x2fb41ad85a5060a))))))) (q (q (q (q (q (q (w 0x66460286d68333 0x6a621584028333 0x10be0cc846d1715 0x15c428681710c5d) (w 0x10bc41d86390dae 0x6660cc8301060a 0x6660cc849f0d99 0x30418182ff10c1)) (q (w 0x66421480d701ea 0x2f0c09783030602 0xd841ad83550842 0x66618183010332) (w 0xf261e4822d0b69 0x375a217c2dd1031 0xc3418480e10e16 0x18be2a084c909b2))) (q (q (w 0xbd42f8851f0d7a 0x6644568cd90dae 0x1ae41b0835506b6 0x11b456c47d58d82) (w 0x2b436687d30c0e 0x3843ea89171836 0x22b466c86d70b4a 0xd841aa835b0332)) (q (w 0x347c4ac80148fab 0x22b43ea86bb01c2 0xd6c48b8c1b0332 0x1b6a430c36106aa) (w 0x1f5435d886104da 0x102422689bc84db 0x53418182ff04da 0x1f5435d88610db6)))) (q (q (q (w 0x50c36b426d8a82 0x2a1442d81438a22 0xc142d2861504da 0x22b448b8c1b05fe) (w 0xd543ea86bb0332 0x325a136c36106b6 0x9b436080250286 0x1f5435d89171836)) (q (w 0x22b417f830510c2 0xd841aa835b0332 0xbfc219846a8287 0x66445680050606) (w 0x1d941b0835506b6 0x32c46f426d8286 0x1f56226846b8576 0x3692430c5731545))) (q (q (w 0xc0c17f82690faa 0x66445680050d82 0x1d941b0835506b6 0x91c45647d58286) (w 0xd841aa835b0332 0xaf46768816917f 0x253c22d8453056a 0x1af447f854111bf)) (q (w 0xe7445f86d71942 0xbfc17a86b90bf6 0x66445680050d82 0x1d941b0835506b6) (w 0x44c66f48bf8286 0x253c22684090182 0x14360830311fe 0xd541ad8199115a))))) (q (q (q (q (w 0x1af40a1876506c2 0x602542c2ff1942 0xa34102831d19a2 0x3843ef8be7116a) (w 0x17442e985fd15e2 0x328435e8a850baa 0xbfc17a86b90dae 0x66445680050d82)) (q (w 0x1d941b0835506b6 0xd8a0c0c6bb0286 0x1b6c45f81810946 0x66445686bb0faa) (w 0x9b41b0835506b6 0x1756086861c8303 0x102422684b1134a 0x205407c80c1080e))) (q (q (w 0x1bc00286c101c2 0x664456830305fe 0x1d941b0835506b6 0x9b60c0826d0286) (w 0x38440a8c8101f1 0x604037826d0d9a 0x14360830305fe 0xd541ad8199115a)) (q (w 0x50e0a1876506c2 0x6061f387250829 0x14120ccc4831729 0x177c306860f10ee) (w 0x9b65b485890a2e 0x251a35dc5d30831 0x186a3eac7b50af2 0x21de33c8c37057a)))) (q (q (q (w 0x17ec4be8c2711bd 0x31432448bf8a82 0x2e3c550840691bf 0xf3c1ea8a30950b) (w 0x3cc42b882c9543 0x384190876b0f6e 0x20b63bf8a63025e 0x1efc5f281d10f89)) (q (w 0x10c43c7812f0a42 0x1e7401c882c9673 0x20b6218878f085a 0x193410e895912b9) (w 0x1f1422c88750f7e 0x2ce451382c7046a 0x9ec218878f025e 0x20b436680d104c6))) (q (q (w 0x256437c464d8e8a 0x2ce4693482d878a 0xc8402d88cf02e2 0x289c0e7842d0efe) (w 0x1d1441683470182 0x1dfc19084310f1e 0x2c4c6eb482d885a 0x19324aec0e10992)) (q (w 0x33643e1464d905a 0x56c2f9864d0f52 0x1f0c3a2816102be 0x10b438c877e8c9b) (w 0x1efa416c7c312a6 0x14544a9c7c503a2 0x17c43bf878f0586 0x1cb441689c5122e)))))) (q (q (q (q (q (w 0x245c3c742c38f86 0xb0e3e182c3025e 0x1dfc28acdcd0f51 0x1cb43e182c3138a) (w 0xef422a84ae8587 0x162e196858a905b 0xb0a589c9950f51 0x2f3c3e242c38c9a)) (q (w 0x2ce615d82728c9b 0x36443964b8b8196 0x2e9e3e189170f1e 0x226243ec32110f9) (w 0x5144074bc3892e 0x1dfc385895c979f 0x1efc3ce87a9138a 0x1edc290851f0a32))) (q (q (w 0x2f3c06685f10ed6 0xbc40f787ee8a33 0x7be09a895b0496 0x14663e18519174d) (w 0x2b7a0d3c3ef034d 0x1464161495d81ce 0x1efc436879c8587 0x27bc51845198f8a)) (q (w 0xfbc24484830b72 0x6843f78be293df 0x1bc0a288f10256 0x5840b282770e5a) (w 0x203c3a24adf8182 0x2b7e060814515be 0x109422183a90b71 0x25721d4c3ef07ee)))) (q (q (q (w 0x2b7c1f78407006e 0x169454d85c8974f 0xeac1d78426979f 0x1be41e88bce97b7) (w 0xd0c54984a897c7 0x20460080a09527 0x72411f82211262 0x2f6c4b885a30886)) (q (w 0xed41e187bf179e 0x2e3c45186f91526 0x2a1422684e7060e 0x101401b8ba70752) (w 0x8fe56f83ef080e 0x8fc3c789ef12c5 0x2b141a2423f974e 0x203a2d1c3ef060e))) (q (q (w 0x5843a289ef8196 0x5142d1806f0e5a 0x93c50e872c8b47 0xebc5f14a93844a) (w 0x2e9c24b8970974f 0x25c40978aca92e3 0x11b418388a309ce 0xc4421585a30f1e)) (q (w 0x178c05f44e7847e 0x1cb40b98a78817f 0x1d141c88161102e 0x2ef415e84ab095e) (w 0x1dac3db812f0576 0x187c2fe85ff028a 0x14fc2ab87c50c32 0x139c56f8115089a))))) (q (q (q (q (w 0x168e11f842b0f1e 0x25c602f803f01f1 0x203c447c0c5111d 0x8242c286cb12e2) (w 0x10a418d84fd09f2 0x4bc255846d14da 0x5143b581610e8a 0x13e62d2844d07de)) (q (w 0x1ea427c8c870e59 0x168c2748c93098e 0x139c56f8115028a 0x13e611f842b0f1e) (w 0x113427c8c6f0f7d 0x1e3c56f84e7022a 0x1e3a273c23f0856 0x8fc21584f9825e))) (q (q (w 0x840558c208b47 0x23c44cd834501f2 0x10a4396831b00de 0xef43df846d0a3a) (w 0x1dac25788750956 0x1e3c26883ef028a 0x454226823f0856 0x168c56f84e709ca)) (q (w 0x266e037845e92e3 0x2b2c39683c308da 0x29e628785130f7e 0x168c53c89710f51) (w 0x10ac3c783ef09ce 0x311c39644e7847e 0x25740b381630e8a 0x14222d1c4e701ae)))) (q (q (q (w 0x584289874510d2 0x8fc273841f01ae 0x21a62d187a9099a 0x29e24b8cd2315ad) (w 0x1e3c1f78971025e 0x168c3d48869099a 0x8fc21584e7083e 0x107e0198406847f)) (q (w 0xcb449444e7806e 0x10ac273895c8b47 0x2d543a244e787de 0x21a6273878f01ae) (w 0x21a4494c40d0109 0x139e273878f0e5a 0x1cb44948d910e89 0xfbc20f4869847e))) (q (q (w 0x12245cc441f8856 0x11740688a310d9a 0x5b4201840708c6 0x5b621583ef083e) (w 0x51424683f71625 0xdc183842b0f3a 0x139c434878f02da 0xfbc540416d847e)) (q (w 0x2a4c5b8441f806e 0xd0c02d83c30f7e 0x228c37c831b068a 0x28408e80a689cf) (w 0x6ac1278c168143 0x6b40d28508823b 0x139c214811d0142 0x131c26486f90f52))))))))) (q (q (q (q (q (q (q (q (w 0xfbc0a284dd1146 0xddc4ae878f060e 0x10ac18c83530706 0x47601b879d083e) (w 0x2eea0d2cb130f39 0xddc0978acb0a2e 0x300c18c846d0f1e 0x1b3418381a507ee)) (q (w 0x6942128af50666 0xdc18383ef028a 0x8fc0b6811d07fe 0x1f1208ec03712ba) (w 0x19343df41ad97b2 0x24dc637878e883f 0x1efc0d6844d0f7e 0xfbc0a28403089a))) (q (q (w 0x139e0608b38835b 0xcf407d812b1a41 0x6da326c17d09fa 0xccc0c38425008e) (w 0x19343d488698a2e 0xc34328824d0cee 0x1edc2ec825f09ba 0x153c52280390ed6)) (q (w 0xb4c4fd4971937a 0x19343378b010d0a 0x1dac3db84dd061a 0x93443487a90992) (w 0x26f4522854f12e2 0x34413b844d0d9a 0x139c3a2815b0806 0xfbc0a280c10066)))) (q (q (q (w 0x1e740b6811d035a 0x4741f78407047e 0x19362318d0a89cf 0x5144078d8d0e89) (w 0x1f14203816d0182 0x4740d683ef09ce 0x154a0d6c23f0f3a 0x117a273c84d089e)) (q (w 0x1a1619e833b1576 0x10e65f484390955 0x13f2273c4e70955 0xd0419d80f9050a) (w 0x202c21e84af0bba 0x194c350843909ce 0x284c57d864b000e 0xec0d28a7f061a))) (q (q (w 0x1edc27984c914d6 0x1e3c20681450ed6 0x8fc3ce81ad0856 0x7f4513403b8d8a) (w 0x97406087450cee 0x1edc14680f504ae 0x10e621c8bd289cf 0xedc2ee8617095d)) (q (w 0xfb621c86a107da 0x10dc2ee829d0c09 0x154c426887517d2 0xa0c003865307da) (w 0x32e427380d9139e 0x19ac0c7876b0f6e 0x17c45c429d8d8a 0x12bc226811487db))))) (q (q (q (q (w 0x303a273c4dd0682 0xa3410284fd8186 0x30427385d90992 0x1dac00c80f501f2) (w 0x45a302c3ed031e 0x1e432a82af01fa 0x57c5de86cd1032 0x9c438986590e8a)) (q (w 0x19407786f9139e 0x35c0a2876b00d6 0xa6c5d7811880f3 0x196416989f5095e) (w 0x1a2c4e781fd089a 0x248c0648a270812 0x3043b587b70e8a 0x1e407d8c770196))) (q (q (w 0xfb41f784c90f52 0x1e743028283059a 0xec14e4079828a 0x137453f830d0ca2) (w 0x181406c807909b6 0x1e3c20681450ed6 0x4740d683ed0856 0x1e611f879d02da)) (q (w 0x16042a98c8b0871 0xf0c35080830466 0x19fc32e83b7078a 0x1d12041c6cb0d86) (w 0x203c2148713103a 0x3bc273846d0df2 0x20c1a384ad00d6 0x1edc26d84dd0d0a)))) (q (q (q (w 0x63c1f7840d028a 0x273c06b842b0f1e 0x194401d87a9000e 0x6b41f6807913f6) (w 0x8fc3ce816d023a 0x7bc37c40078ed6 0xc6c1188347078a 0x1efc28b824d0a12)) (q (w 0x303c0ff82091832 0x1764263828902e2 0x10ac3c7818f000e 0x27ec328803b0f52) (w 0x5b40d683ed00f2 0x120460640078ed6 0x1ac4003834b069a 0x1e3c206876b139e))) (q (q (w 0x277a003c1ad0856 0x139a003c00700ca 0x3d407c85d90182 0x51403c80070516) (w 0x1e740d6842b0f1e 0xa32003c23f023a 0x139c2ec84c909fa 0x6407a80f90182)) (q (w 0xee1f6818f0ed6 0x139c3e285d11191 0x20641578277058e 0x3bc37c880f0e8a) (w 0x6ec01d87ef00d6 0x261203cc1d7028a 0xf1423686f9026a 0x102422684af0956)))))) (q (q (q (q (q (w 0x3040658745144e 0x35c3f7807901f6 0x1c0eb81bb0076 0x10ac3c783ef028a) (w 0x5b408e879d035a 0x10ac3c7812f047e 0xb343f24007835a 0x4b440c86f88077)) (q (w 0x201420f407981ea 0x4ac00c80c3181e 0x7f411a828d05d2 0x30413d8cf304aa) (w 0x140a2876b00f2 0xb0c003877f01c2 0xe40b0879d031e 0x1fbc0af881b0d9a))) (q (q (w 0xe6c2c2407982b6 0x132419e8aa30836 0x1da436487a9034a 0x30c02d8bdf0c92) (w 0x1dac07a80f90032 0x7f43ce80e1028a 0x1b942d280070efe 0x8d43f782af0a32)) (q (w 0x5840ad8079114a 0xb0c003877f000a 0x34244354079828a 0x1d1412b8c3d051a) (w 0x1f140a287b700f2 0x1c3bf80e1000a 0xacc37840798586 0x21ac50180c5019a)))) (q (q (q (w 0x1d1412b828d101e 0x1f140a2876b0f6e 0x20e39680e1000a 0x22c207ec45d1651) (w 0xabc5274117821a 0x2a6c649853f0c3e 0xfc420341198b4a 0xf641eb84331462)) (q (w 0x27604e80a7074e 0x10cc51883f11501 0x28c1e883d907ae 0x26b401488a9008a) (w 0x2741eb8a108053 0x30e437c8029014e 0xc6c2844029935a 0x143c0378307068a))) (q (q (w 0x113408c409d899a 0x1f142f684330816 0x14f208cc77f000a 0x1be408c80fd07b2) (w 0x30e464985590a1e 0x5c40148165013a 0x67411280c10256 0x287440a87a901f2)) (q (w 0x17b40a28dcd00de 0x1dfc041872d01c2 0x4ac6ba8a308053 0x3f455080e101f2) (w 0x87c11088d2813b 0xc6c28685a1039e 0xfcc20b841908da 0xd4c231840907ca))))) (q (q (q (q (w 0x3e409580fd013a 0x276266816501c2 0xc1c0e085ad022d 0x26cc37c84f9013a) (w 0x1f1407c8dcd0f52 0x28740708225000a 0x205406080290f7e 0x20c037819d02e2)) (q (w 0x1dfc03c81450e5a 0x1462041c2c3000e 0x205407c8083021a 0x1cb4070814500de) (w 0x1dfc00280790052 0x187a003c2c3000e 0x2832014c2bd0a92 0xda4187407983e2))) (q (q (w 0x27628d85f68107 0x16e207ec4831131 0x7641394119892e 0x1234498411d83b6) (w 0x2d3c6ec80fc82db 0xfd422e842b080a 0x6b61578710834b 0x110c1d183791939)) (q (w 0x7be22e8c9c8377 0x8861ea83cf1939 0x1224118c4631939 0x5bc3ed88828467) (w 0x1ccc3a189c908da 0x33c42a423f938a 0x1ce46d586dd0942 0x1d0c4e2873302de)))) (q (q (q (w 0x7ca067c23f0e6e 0x33c0b787391a1e 0x33e3a189c50e66 0x2ccc39f80ad17e9) (w 0x7ce3a180cf0e8a 0x1ce40568bf70e7d 0x1d0c067874502de 0x33c0f98024819f)) (q (w 0x271439940cf8e86 0xf5c69840cf819e 0x7ce1968ad482df 0xfdc07480e70079) (w 0x8fe00480d4807b 0x9de1e683d31939 0x1ff2067c0cf1a99 0x120c13b429d81ae))) (q (q (w 0x8c2161c4bf098a 0xb0c22e82c3129a 0xcf61ec8b588587 0x13021a6c54115b9) (w 0x10ac161436997ae 0x26340ec8a6a8587 0x97437843a78a8a 0xb744c589e287ef)) (q (w 0x107e4e287408817 0x33a21cc5fd167d 0x10c439a812f03a2 0x2fdc16544818e82) (w 0x1d04240873f165e 0x1d042f9841f0e66 0x107e0608d968597 0xd6a240c22b0b69))))))) (q (q (q (q (q (q (w 0x4bc47644c581ce 0x267469744db88b2 0x27fc64e44dd847a 0x108c22485ea89cf) (w 0x17aa05bc0b3016e 0x101c22283a90176 0x13341f780b7080a 0x16e42ac8c92816f)) (q (w 0x41405f844a8753 0xffc1fd85b9092e 0x14fc4db40bf87de 0x1fac274874309f3) (w 0x146644e8d2a89fb 0x6642028b4f1979 0x168c273845d01fa 0x2c05b453d87de))) (q (q (w 0x16840e782668a8b 0x1124525850d0bd6 0xfbc5d18b950666 0x4bc659444986ae) (w 0x3040198b5d0aa7 0x112436d8317080e 0x1cd426683ef0a8a 0x144c2a944498a7a)) (q (w 0x100c060838509d2 0x112464e85b9171e 0x14f439a84cd07de 0x1a120f9c3ef03e6) (w 0x1bc43f89bf025e 0x1cd41f787150893 0x154e39f81f30856 0x6141d7849f0b41)))) (q (q (q (w 0x133420e85090a0a 0x184464e43af8a26 0x225c3ca826506ce 0x15c432285070d1e) (w 0xd1c2d7806500be 0x1cfc1e184d10e5e 0x2d740ae831b0152 0xcb405f84e90a7e)) (q (w 0xebc07383ef0852 0x358436d842b0e6a 0x144c26681f3185a 0x39c05f40a98aa6) (w 0x10ac39a84fd017f 0x162c2d284f309a2 0x1b6c1f785190e8a 0x143c6558c2d1ac2))) (q (q (w 0x13f20f9c4cd0152 0x14f405b87350b72 0x169427984d103e6 0xfbc28c87450b16) (w 0x32ac6168d610db6 0x2de26680a90a1e 0x327405fc0bf0a89 0xa8c0b4855909da)) (q (w 0x2a4287858b099a 0x16e20f9c00b016e 0x7cc2ad84e9017e 0x2a4287858b099a) (w 0x67444d8344817f 0x31fc0b8831b00de 0x13cc2688745192a 0x7ce28785a5099a))))) (q (q (q (q (w 0x5a422680330811 0x1d0c29f855b12fa 0x13443f58c9309da 0x143c2d284cd09e6) (w 0x76451686728067 0x67c0ce8a9d0d32 0xe3c0b885710656 0xd140e0897f0a0a)) (q (w 0x1b6c01c833300de 0x1cec0198307062e 0x133427983ef081a 0x1c540f980bf0a1e) (w 0x1b6a019c0a9016e 0x35c49e40a981ce 0xc1c1a2831b084e 0x17c32540b780de))) (q (q (w 0x119439a40bf80ca 0x11945a8873483e7 0xcd2151c44d076a 0xf6a195cc7f00ae) (w 0xa8c1bc833590ba 0xa2c3338cb8871f 0x168c0f743af851a 0xde41c784b507de)) (q (w 0xe3e0708c3883df 0x1ccc22e82210dc2 0xa8c1bc833503de 0xf6e22e827683df) (w 0xed45a841ef83de 0x7bc39a841d889a 0x1cd425c82c283df 0x1f643e742c3883a)))) (q (q (q (w 0xabc66985b2883b 0x1d1442189131866 0x32744c183a5083a 0x11341da84b908ba) (w 0xb0c39f83790376 0xa8c3a181ef0e72 0xa8c1618379066a 0x12e425a83348973)) (q (w 0xb0e15183790586 0x117464e82dd0dc5 0x16941bc833506f2 0x16fc17843358546) (w 0x12bc09582dd0c82 0xcd439f83db0e6a 0x6ee0dd844d076a 0x151c2d982291815))) (q (q (w 0x244c52286e1124a 0x11741ed82210e7e 0x25f40f288e90e6a 0x6ec3a285fb1086) (w 0x7bc39c82c30e66 0x1cec39782a30e86 0x2e4a0ddc44d076a 0x127464e41ef885a)) (q (w 0x2244bd4229892e 0x2152151c23b026a 0xcd62c782c38936 0x18da1edc50f0b15) (w 0xe5c1a143c18782 0x12d623b83b70c66 0x12e623b83b70951 0x12fa040c1f50101)))))) (q (q (q (q (q (w 0x1a720fac4c30376 0x292057c43b015e 0x25421f44bf826a 0xccc212443f8d06) (w 0x1cfc28e85c6884b 0x2941da85c089fb 0x146647786e1026a 0x19432989a706a1)) (q (w 0xed4166834713f6 0x1cbc09a80a5024e 0x36cc370453d8e76 0x11b423884770a7a) (w 0x12c028831b0072 0x144126851900aa 0x2f5443245198096 0x244c1e184ff153a))) (q (q (w 0x1cec39785190e7e 0x146619987390636 0x1cfc3708251097d 0xd1c43f83b5078a) (w 0xc6c28c871500de 0x9d2028c04b00a2 0x2aec211427584a2 0x146624581f4897f)) (q (w 0xc0229ec251014d 0x7bc5ce870f0166 0x15162f682ca83df 0x1cd22a9c46d1af5) (w 0x8ce22185530466 0x27b2054c0e90151 0x8cc41041038206 0x2d441e184fc8467)))) (q (q (q (w 0xcda27ec44d0e86 0x2a45ed842700a2 0x1cd4127851d0b92 0x11c4100890280a3) (w 0x25bc60c8c330a8e 0x794028873f1226 0x13f4421897d0a7e 0x228c25c87150dc2)) (q (w 0xcc18b8739016e 0x1134183873b0e5e 0x14f2019c7350376 0x1b840158031026a) (w 0x1cfc18388a30632 0xc639b85fb11fe 0x1b7404581351a09 0xc6437080310e86))) (q (q (w 0x11340dd80331146 0x101418382330e6a 0x97426a403187de 0x2e444d0828b051e) (w 0x101a019c64708e2 0x2d62018c3ef0062 0xfbc20280310376 0xca018c3ef171e)) (q (w 0x108c39d872f01ae 0xaf4255819508da 0x1d0c2fd812f1086 0x113423184690e6a) (w 0x282019c36707de 0x213439f824f114e 0x23c4498871508da 0x1b8406a812f001e))))) (q (q (q (q (w 0xc1c1bb83831146 0xfbc39a8403169e 0xcc1a980310182 0x354007816c80a3) (w 0xc42018353006a 0xd61f780510066 0x22fc39f83d31855 0x1cdc019873b0e5e)) (q (w 0xd4c27389430e86 0xd4059835707de 0x4ac07a40338062 0xd406b80c10066) (w 0x359439a40338062 0x30401a80d70066 0x3c11f40338062 0x100c2e2844a806b))) (q (q (w 0x3d406b884080a3 0x8a401880c1025e 0x122464e40a18066 0xb461540a98906) (w 0x16c37082210116 0x3d407b812b025a 0xb448540b78182 0x16c03586e1026e)) (q (w 0x4820b6c3ad0742 0x5b407d812b11fa 0x2dc06b8427075a 0x2a40188c9d0182) (w 0x69401980a10e6a 0x2aca018c0a10e6a 0x2ef407d84ad18fa 0x1cec397812f01ea)))) (q (q (q (w 0xce018842b0e6a 0x3d407d8c7d0d41 0x1cec397812f13ee 0x1cd401983b7077a) (w 0x1f72019c0310856 0x2acc46b40a18266 0x30c5de864b0153 0x4bc00c80f900be)) (q (w 0x1cd4019873b0e5e 0x27b205bc0310856 0x273c5594121820a 0x3bc63b873b0e5e) (w 0x1cd401980b701da 0x4520b6c0310856 0x113432580411552 0x1cec39784ab11ae))) (q (q (w 0x5b4018842b0e6a 0x3bc05580c10192 0xc601980b701da 0xce02f89cf01f1) (w 0x2de06480a90c96 0xc43a2842b0a31 0x65609586fb02db 0x1cfc3e58abd1391)) (q (w 0x1d0c3f980950592 0x654018874508b2 0xc6c67f4195889a 0x2b620d2c6e1076a) (w 0x4ec0d242298c1a 0x122c42f81f50976 0x69601887450856 0x1cd20fac3170229)))))))) (q (q (q (q (q (q (w 0x65622681a5032a 0x18fc150821f10a9 0x7bc55b41a58c0e 0x7be1f7842d169e) (w 0x8c2119c0e91759 0x33446f423188ba 0x33400d880e847f 0x3da150c8c50037)) (q (w 0x32c3994319915e 0x32c61c86e08897 0x318c0c08a0e89ab 0xdc457e808289cf) (w 0xdc601181e309ae 0x9fa27ec4f30e9d 0x234417f453d81a2 0x50c367455389da))) (q (q (w 0x154e2a981670b03 0xc560b3831509dd 0x249a2c5c3851435 0x11a4313458f8c1e) (w 0xa9e0b282a68b43 0x13a22dfc16518b9 0x118c65645c18b72 0xa6c05845c588ba)) (q (w 0x19a4078868705a6 0x298c19f8cb9095e 0x11d45a389f9040a 0x4ec4c940b18b86) (w 0x94c10a80b88537 0x32c5ba40b98396 0x8562b486a48397 0x94e031805d0c95)))) (q (q (q (w 0x59c13d82630285 0x137c1a442d38502 0x176c5f344df861a 0x38c328828b0b8f) (w 0x2ae43f840e393f2 0x32e414645c99322 0xc2c67446058516 0x19dc1b5865112fa)) (q (w 0xd0a30bc57f0afa 0xe741c98551061a 0x31922a8c5310d3e 0x1b1c33b85510696) (w 0x1e521a5c5310cf2 0xdac34f839309be 0x1a4c328834b12fa 0x185c3e482d10cee))) (q (q (w 0x13c29880e50822 0xdb45f8434b87d2 0x251a1b5c36b12fa 0x1d521b6c7c9041a) (w 0x40a1f4c45d08c6 0x4dc6ad410384ca 0x137e0698a088823 0x662156c2d50559)) (q (w 0x12841d8419987ea 0x26e297809a8763 0x163a1fac49b0839 0x14c454f441d8bbe) (w 0x15460628d448943 0x7da19ccb050671 0xd7404841f7974a 0x1b60c7806c8123))))) (q (q (q (q (w 0x318a2c7c60d1a49 0x29d230bc2af0a7e 0x8442834633962e 0x141a108c5df10f6) (w 0x160231bc6410d4e 0x78c4354647801a 0x21da32cc2b918c6 0x318a32ec3510bf6)) (q (w 0x10dc30e466b857a 0x3c03b467f8bfa 0xa4c14546858016 0x122c5ca4295852a) (w 0x12345b0894a8d0f 0x1a4e04d85ae8d17 0x49c1d9821f0b39 0x12f210fc0e9065e))) (q (q (w 0x20222cec3cf0912 0x43c4214699872a 0xe444a3469d821a 0x1439546a58726) (w 0x81410684fe8d4f 0xd1c04183448d63 0x1b0e2438b668107 0x21ea362c1791211)) (q (w 0x2eac3be46c78b2e 0x1b6e0bc87d08d9f 0x58451c880d0361 0x13de27b88028dbb) (w 0x1bee070815308ea 0x1c3e30684990c7d 0x28a389c0ad0f4d 0x2734658474f870e)))) (q (q (q (w 0xeee61783ba8ed3 0xa9a3e8c64b0ca6 0x31443d347d98622 0xf723eec17102f2) (w 0x50407d43dd9246 0xe242b7414181ea 0x2f44631456f83f2 0x42c42147eb8a9e)) (q (w 0x11d422784410956 0x1fce23a836c8217 0x6fa3fec2dd1505 0x1cfc3708901035a) (w 0x1cec43a83bd078a 0xc43a2840d0e5e 0x4bc25784ab0722 0x127c21f41ad832a))) (q (q (w 0x65425783c30e7e 0x1d0c09780310e8a 0x2a641a341ad835a 0x1b243658675017e) (w 0xc9c55141bf8b0a 0x187c2e885fd0a8e 0x6b453743bd8c3a 0x200e0d687348ba3)) (q (w 0xc43a286070815 0x33c3a0874314de 0x6b40f98d4e8817 0x102c39c80310e8a) (w 0x1d0c067874114de 0xcfc544850a819f 0x15c40f541f38636 0x1d145ff87348817)))))) (q (q (q (q (q (w 0x1c643998031035a 0x202603780f901ae 0x5b60d6816d0e69 0x23fa405c12f1011) (w 0x38420b44398872 0x10e463c85d31043 0x7ac2da88cb0726 0x1504397873b1492)) (q (w 0x4ac0b68733019e 0x17e449a43939012 0x10e648e82af129e 0x1b8421c88bf0e89) (w 0x1cbc39d8393045a 0x1cd406788090256 0x1cec45f43939016 0x210606785d38e5e))) (q (q (w 0x1b8442084390e89 0x33c404812b045a 0x139a21cc80b0e6a 0x5241048b4d03e6) (w 0x134450e89090a56 0x15c42f685a5031e 0x15042da88cb03d6 0x1ed4465869f0da2)) (q (w 0xe4c39284390b6a 0x2024095816d0e66 0x1ce42a0872f0e76 0x7aa0b6c0cf0596) (w 0x30720c8c5410322 0x31cc1908a630302 0x1cd42fc8b5a8303 0x1ccc0ca81ad11fe)))) (q (q (q (w 0x1cbc39d83090302 0x53c1a6874514ee 0x15d42b8854114d6 0x33e0b680cf0322) (w 0x5b62b8858919ad 0x13040c0c44d0ba9 0x38407b80f90256 0x3e20c8c63b0bf2)) (q (w 0x232c1a441958d3a 0xc741cc41f38612 0x82e124820a8597 0x2ad2124c5d91429) (w 0x21ec321430988e6 0x30545bc434d8b3e 0xe661ec84bc8727 0x12e44218c690941))) (q (q (w 0x12f62268b768873 0x139e22a89e50951 0x13a427781630a51 0x7401181a08b3f) (w 0x12062a48480803b 0x1b443ca83210b0d 0x11bc617869f0d22 0x2b94532458788e6)) (q (w 0x205c34f89bb0da2 0x175418e887e8bab 0x80c2c384a9089e 0x1cbc39d85b50b5e) (w 0x1a6a2c3c3c30902 0x1e545ef80670b86 0x19e18e82cb08e6 0x5cc60c820d051d))))) (q (w 0x104c5218c37044e 0x1a443ca840f05fa 0x19c4a0846f185e 0x1c54397873b0b0e) (w 0x2cb8786 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1324114371378741267),(2,16979533911),(3,17047003262),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(12,2147663877),(13,3556843525),(14,37936372719621),(18,139103523110999),(20,68727060791341),(22,66800826099900788803485832),(24,118209580621876),(25,1787965338097344516),(26,12080816263),(29,12818227222),(30,1040453574210543748),(39,67),(40,5071152112789361040430739013935238),(43,1148550411634647175),(44,7305658333200229924999),(46,47831507533831),(48,26391030841351),(49,2751725573),(51,247617327518295509968773201961),(54,9150666050372171538449),(60,13221798029),(64,112162870763652),(65,1459221259547115524),(66,1026920227353051177),(70,572019281996005417),(72,69823103926603594629120022),(74,140204713058493),(77,37480722248663321169739820),(78,136905372770520),(79,7674566190327542120583),(80,6509740049),(84,119688342092277902438055968),(86,572019281996030039),(87,262472003489930288054682533909),(88,240188176125268156191961325574),(91,314468810091717037654871810066),(92,4868328016147311339566398491066512),(94,14161494171),(95,218257487446025),(99,62128917159968),(103,810710062112079913),(113,14943650676589988397060),(126,1013430327178879126),(128,60480052076566),(129,118210050556051),(133,572025878663094359),(138,120960709066900),(139,68726724763669),(140,1031446924644434117),(142,29140346839060),(144,986406527840714899),(148,549711271242537766875483488391),(158,6308945958),(159,140203907260576),(160,15089828501748629897236),(161,80273342496881),(169,69825901289542),(170,10773132750418941878293),(171,262473513614020486333089488900),(172,10773389486384832880644),(182,77077913407535411658154036),(183,9335137996364336988305),(189,9408875404469125963828),(191,7382818823),(192,995364245313167381),(196,1080943082923106385),(200,631421359423845757278621458440),(201,69826572460119),(202,572025873629356040),(203,125351506649129),(204,1013430327178879111),(209,1044962115666501694),(210,140204712902876),(211,136903627669652),(212,1013430876867543236),(214,118209580376116),(217,140204712960207),(221,121510062096436),(222,68726255132717),(223,20937612838342762561661904518285475858),(224,5369266217),(225,76473007712840831697797300),(226,9408979009251459317840),(227,1806001728584532012),(229,3556909064),(230,262474118076930293647676858374),(232,68727060832288),(233,8389533793),(234,12483674284),(238,563012082606833724),(243,1139534412930949280),(244,1148555909729329329),(245,563012083211083824),(246,1062975421308903557),(247,136904097628375),(249,68726255362056),(250,1031445275376517253),(251,34156065568772145859969028),(259,3355828239),(261,132503634845841),(264,77078282337941882249027756),(265,139102986404000),(266,139102986543277),(267,1144046262788145329),(271,42207857213995476752897974104795234439),(272,8302016732799110881332),(276,9408920467961177399502),(280,1013431426019131444),(281,999917328870793351),(287,1769950940997263366),(291,8523669591),(292,56629546868777),(297,14647106643979600658450),(310,1148550411634589865),(314,1085498367919530129),(315,8892344073304956895284),(330,4094124054),(331,1148548762098712766),(332,17114710241),(333,1013428677844263057),(334,7969804157050457325591),(336,3557031941),(337,936860885364105361),(339,8449626711987857039533),(340,124258908332187),(341,563017031214342189),(342,139100771729555),(353,1148557009174061263),(357,29911037661972693622160242384061431860),(361,8449455562004655816817),(368,56628070391816),(371,4685932413567103205380),(378,80273342496835),(379,69521425955105635693084806),(380,262474421489161483201370275844),(383,108311694327940),(384,109411205955716),(385,116008275722372),(386,124804368744580),(388,53332153065504),(391,1459221259950268420),(394,8707894651364148945029),(396,92368640589844),(399,62129319985231),(403,279808000370424893023302664236),(404,1044962114592628775),(405,9408924972111030304974),(408,8892267504412428337297),(410,1148557009375387855),(411,126457663250566),(412,77077507516135193789915270),(414,1085491219751690385),(421,21104030009135888703553986753731067927),(422,631421964071223004235155488940),(423,9298167939327409668244),(424,15053020595190753755202),(426,112709740839044),(428,32038969451239472898433028),(429,113809252466820),(431,4787215711312213245700122248380584),(432,120406322233476),(433,69276145549399),(434,1000293939306824141793743487026),(436,68010268644528310065274940),(437,69827377602630),(438,69827377741871),(440,504463087085592613),(447,32038674262801896899411984),(455,712721),(457,2028404384167901171741917249060868),(460,72846082666534655126405265),(462,69826572378191),(463,563012082741321796),(467,572019281996062765),(468,8892371100950639263949),(471,14462706748440755486726),(472,9408807865323961450646),(477,8276203600957061104902096953032736),(478,2535581006038571746771252910964780),(480,110621398517234025747955790),(484,508966138030661649),(493,1085494519158989007),(494,1823994135116406790),(495,1139534415481471191),(496,131956429430928),(497,125358822563987),(500,1117016417478754424),(502,262151),(506,9408911453064871403718),(507,262463237486290336104581316612),(508,283753167957860360),(517,1076429038002413616),(520,1013423728363749521),(526,9408970008105223291046),(527,10000015447),(530,8523368657784918950023),(535,140200350392465),(540,21104030011618116196143109909187510316),(543,140204713058526),(544,572007736318550042),(548,968389376189669417),(549,117659824472085),(559,8191322758101015461896),(563,9335169517714511872120),(565,8389361717),(576,563012081197359145),(592,33854018585804027250196524),(594,12752126097),(595,8523595835),(602,572024229395554372),(604,69825498677327),(606,130306959990909),(607,65289927304980062171430944),(610,968387729472667780),(613,216060880781411),(615,15436906723),(618,98965710356501),(621,69827377766487),(622,139104396026033),(623,127558718234757),(627,563017030140936269),(635,38387195225429858958237718),(636,130300651741281),(638,2555860939762476901350322098241602),(640,131407277514886),(641,6510272520),(650,1144040757645729833),(652,77077323008161508278665268),(659,110621398472192531379150926),(662,572019281995571222),(667,67627347927078),(668,9999933481),(669,508950742586228783),(670,846776247694688403),(674,16711581748),(677,8032148673972105493696688343695401),(680,3557064723),(681,72544109497576523344003206),(682,13429788191944442740780),(693,1823994135116398598),(694,1135039063399170220),(695,138554371768461),(702,314470321470415540720478142508),(704,131951194325124),(705,13503521126143398363182),(706,13503584177088541343790),(709,1135039063399309501),(711,1148550411634614491),(716,56630687809558),(717,572018181410177046),(718,68010194893611054184792209),(719,614090803742624650714901151877),(720,1139548160517578940),(721,8523409190731657134287),(725,122060220711062),(732,125908712800453),(733,140204713058494),(734,140203907686577),(735,9335083949869669720237),(736,8707908163813708087502),(737,6308945939),(738,1013431426019033128),(739,5838888967),(740,110621361578704934185582662),(744,1139509669892202548),(745,6641399892415175499828),(754,124809335308436),(770,10847144909993683369990),(776,1017933926738911410),(777,1144052860663341242),(779,130304812507261),(790,2662693),(791,37783101304556012197044290),(793,1148550411701772496),(795,77077802695573817945473046),(802,1751936540138848260),(803,8855419053362740609158),(804,1769950938648330244),(805,1787965337157812228),(806,1085491219751608480),(807,1751958533056086060),(808,1823994134176776196),(809,1842008532686258180),(810,99516138307731),(811,752170964209033238),(812,69827377405997),(813,1148557000113315910),(814,21104030014092484674631916113218715694),(815,495452590235639891),(817,1319612968828518444),(818,9335183037310225391812),(820,3252519),(821,69827377856557),(822,3350823),(823,1769972931565568044),(824,14352044320389790793794),(825,1783483730447679532),(826,14499618272979467206722),(827,1819512527466643500),(828,1842030525603495980),(831,68725852823612),(832,1085494518219399313),(833,140203907596460),(834,11275493513),(835,9408852906269715611783),(836,1040453574143393927),(837,1013428677844246688),(838,7584096350),(840,3252549),(841,2515298598550835377058386100469804),(843,14462706768234515324934),(844,69827377619015),(846,69827377242133),(847,14942340130748496445506),(848,14610298737421724516418),(849,218259904036963),(850,69827377635407),(851,756672915240050728),(852,2271892347914856037619194541916176),(854,3285359),(856,56629546967087),(857,9999556640),(858,3318111),(859,138003474841748),(860,80273342496875),(861,67625804152854),(862,1026900988382969956),(864,1134987379439861884),(865,123709756735648),(866,6912606249),(867,1148555909729673388),(870,1143994578694602878),(871,1135024762163298312),(874,963850593599782998),(875,1035908187637710950),(876,1008886589873487968),(877,56629546786838),(878,1044961019779424422),(881,140201759989950),(882,12752125985),(888,262463237744544753136515039236),(893,572013784035156007),(894,1013430876934627488),(895,98229908794118235862171714),(896,1031448572636463213),(897,9335137996365679403184),(898,9335065929974206136480),(899,139103322169492),(900,8117535747723531919430),(901,6912925703),(902,138554573168781),(903,17114554558),(904,140203907317905),(905,76170812710020874381303895),(908,5838807072),(914,68726725271643),(920,16107004001),(926,56631426015279),(932,2150098844208105591415719610859524),(934,5838905385),(935,66800826302577616448790670),(936,8412530547011919970441),(937,56080931921960),(938,1117012568181407864),(939,8389484636),(940,508950742452011053),(941,1139537711398051893),(942,140204712886445),(944,9335178533160573698252),(946,1116972980930379896),(948,6862977013325405192328),(950,47833453936662),(955,13221224527),(963,125906229543045),(970,1459221260218761286),(976,62129789599789),(982,21103644616111483832560088575209824260),(984,140203907727537),(986,62128782958640),(988,123616465476733269268643844),(995,1130534363857469606),(996,69827377741886),(997,17114325164),(998,17113604183),(999,9408812373322977894598),(1000,18777495616066588343973959022728495108),(1001,56631157776406),(1002,572025879736737840),(1003,572024230469492798),(1004,1031448573240582317),(1005,1035926876180766772),(1006,77078319244939172101038119),(1007,8254898198),(1008,1013432525396541492),(1009,51682885394454),(1010,4161183766),(1011,140204713017564),(1012,491573),(1013,572025878931587117),(1014,138549270642784),(1015,1564844),(1016,60480052568134),(1017,572025878663061551),(1018,136350247354464),(1019,262472306053458114634320543810),(1020,140204712886453),(1021,140202833838296),(1022,140203907670238),(1023,17114808542),(1024,1013428677844287511),(1025,123159732191284),(1026,132503903371433),(1027,140204713017532),(1030,12483698857),(1031,3557064724),(1032,1139543212245614780),(1033,139104060145843),(1034,5838807060),(1035,262470492037476332793191841836),(1036,104466222489745),(1037,12617949331),(1038,109413554888838),(1039,139104999932085),(1040,6308946002),(1041,140202833264782),(1042,8855473039376483336224),(1043,980482667179589947666675122242),(1044,9335043397681277042833),(1045,140204712763580),(1046,68725986926624),(1047,1139543211641512124),(1048,7181492294),(1049,69825498669118),(1050,9335052421375286984858),(1051,9335065933273479381197),(1052,140204712927420),(1053,572019281996005438),(1054,68727664812085),(1055,4026966036),(1057,69827377725500),(1058,123154966773782),(1059,68725651243059),(1060,12818202662),(1061,1004372543476129879),(1062,62128917299232),(1063,4685981960860659458085),(1064,2271904730338006202848682145497134),(1065,4161183782),(1066,140204713033950),(1067,6778568709),(1068,140195182403647),(1069,76171182117838041390874820),(1070,138553499295951),(1071,123709958054086),(1072,572019281996038231),(1073,563017031214809165),(1075,68725986951200),(1077,4026966052),(1078,563012082606768164),(1079,11953940561512666038276),(1080,495452589698629695),(1081,104465417109565),(1082,62128917282848),(1084,1085498367650955437),(1086,508963389251969032),(1087,62128917102633),(1088,5369282601),(1090,3557081110),(1091,69825498636358),(1092,2150170654704944627616123445100548),(1093,10133700616),(1094,7181492262),(1095,1787965339506745350),(1096,22542136033297),(1097,4698177577),(1098,563017029805252677),(1103,7584096323),(1104,60480052248614),(1105,6510116881),(1106,12685058222),(1109,99517749108884),(1110,981902380337037398),(1111,11275468809),(1113,5839044670),(1114,5839142982),(1115,963849490866184201),(1117,104466222547089),(1118,1013430327178821792),(1119,4686036006805168758850),(1120,60480052568111),(1121,132506252124320),(1123,139104395952301),(1125,68726255394893),(1126,47833453740054),(1127,5839044646),(1128,1044961022799282309),(1130,2751725590),(1131,119688342092277903646015520),(1132,55528894357545),(1133,69827377766453),(1134,55528894308372),(1136,62129789829217),(1137,8389042196),(1138,8389042226),(1139,1024053),(1141,3557031958),(1143,6510329873),(1144,2751725588),(1145,999903581619470359),(1146,120960373522453),(1147,55528894308390),(1148,9371909852130196578344),(1149,594278926303732231058777817224),(1151,563017031214735452),(1152,311992929939422362203222278210),(1154,17114300592),(1155,62125158744081),(1156,3221561382),(1157,68010194893611054185111712),(1158,1044961022799282285),(1159,118761685811348),(1160,1747451636101980164),(1161,8855473082259450224692),(1162,1085498367650930864),(1163,2040033),(1164,495452589698629654),(1165,104465752653969),(1166,140200350318737),(1167,16711950551),(1168,62127104729096),(1169,222655533981702),(1170,572024230469492830),(1172,1026938924687958057),(1173,123709488136340),(1174,1013430327178879174),(1175,118761685827734),(1176,67103352950438941372235908),(1177,103915996954748),(1178,17114808545),(1179,139103322169540),(1180,60480052568102),(1181,1026924081684324520),(1183,60480052314153),(1186,572024780225306694),(1187,69827377872990),(1188,16174776480),(1190,8892344072205848141984),(1191,563017031214735420),(1192,139103322169477),(1193,9372081028500401430560),(1194,136905372786904),(1195,7583858705),(1196,1482897),(1197,1540241),(1198,1144032512986611838),(1199,1765480327390117934),(1200,139104060448956),(1201,123709958054038),(1202,999917328870719511),(1203,1139548160853319868),(1204,8892393607403165769904),(1205,1080981565830127687),(1206,1044962122310688903),(1207,572025879736934494),(1209,124807187701924),(1210,124806717800596),(1211,454892702778163205),(1212,130303671771268),(1214,69827377856604),(1215,1085494519158849702),(1216,92368640671764),(1217,1035947775090065607),(1219,936845489248206983),(1220,1416241616446957784786020907491164268431196164),(1222,572019282331623472),(1223,62129655119889),(1226,56631627382820),(1227,15100936364),(1228,1139534415280095380),(1229,8191322758101015535648),(1230,16980091054),(1231,76473265944738765915865238),(1232,69827377872958),(1233,1139547059999326328),(1234,140202631716886),(1236,1130533264211607716),(1237,29140078370836),(1238,125355601207437),(1239,99517749076101),(1240,8892344075504718643407),(1242,4649142514806572949550),(1244,131400163344446),(1247,62128917086216),(1248,9408884439714182652111),(1249,1080994217999442085),(1250,2040023),(1251,2150190453584585897409895756611588),(1252,140204712902846),(1253,9335079442970970595496),(1254,12483698833),(1255,218257487486980),(1256,103365905481791),(1257,572019281996062761),(1258,8301971678658546483336),(1259,1139540462862303411),(1260,139102718140621),(1261,16980107453),(1262,16912310332),(1263,2147549189),(1264,572025879736918076),(1265,60480052568105),(1267,16980107409),(1268,7584178224),(1269,9335137996364538290321),(1271,434212),(1272,454892702778335252),(1273,15101255830),(1274,4649056922774018572332),(1275,69825498669088),(1276,5838979091),(1277,507923),(1278,1080994217999442092),(1279,69219305189674169667272909),(1280,77078171589914098054824056),(1282,139103456428220),(1283,118761014583444),(1285,17114833111),(1290,56631426072617),(1291,56631627399209),(1292,2576175538829759760667910886580290),(1293,1135039063399170237),(1294,3221561380),(1295,2150158270771006118243477641109550),(1296,14026326024),(1297,9408979024650863870072),(1298,1117015317564457080),(1299,99517480640660),(1300,572019281996062790),(1301,508963389318750249),(1302,8523227183),(1303,47832111587335),(1305,130299712094288),(1306,8412679167448890220630),(1307,7584178256),(1308,125906632220841),(1309,1117010915222388856),(1310,120960776290325),(1311,5839044627),(1312,2535563672460170107721144490016828),(1314,8389361723),(1315,69827176046639),(1318,2751725575),(1320,33853833920188962692194320),(1321,486444287844851717),(1322,314470623812366244741155962896),(1323,132503903371409),(1324,10133774368),(1325,22542538678277),(1326,3288719382),(1327,999917878961037335),(1328,548905),(1329,6912925715),(1331,6912614447),(1332,2271899778577775274351287710793772),(1333,59380540940324),(1334,56631426277455),(1335,1139528365549494324),(1336,311992929939435873002104389698),(1337,1135029716073300092),(1338,9408924972660920287408),(1339,59380540940356),(1341,123314344747334449559617602),(1342,262470492037476332790708486148),(1344,1026939476390346884),(1345,1148550411634589886),(1346,1049457474527338644),(1347,9297974246605583335548),(1349,90712930852872),(1350,1121522765952377038),(1351,999917878962077719),(1352,8191322758106854899847),(1354,463926289976598566),(1355,1135044559480275068),(1358,8523726907),(1361,60480052543575),(1362,1139543212245352635),(1363,9335178533707510620334),(1365,60480052568151),(1366,68725987065888),(1367,1026940575633998021),(1368,8412697201091672653972),(1369,119688342092277903713206338),(1371,136903963369620),(1375,1080987069898653895),(1376,16174760113),(1377,138000857333908),(1378,999917328870326343),(1379,999917328869679127),(1380,1148557009375502524),(1382,5838635016),(1383,131953542955024),(1384,125356473090064),(1385,2150170653798176453410861072367660),(1388,9408965509455546138830),(1389,9408979020254428250318),(1390,4685981960860659916841),(1392,140204713058509),(1393,7674638264415596716172),(1395,584376917884796147473245946020),(1396,311992929976338370547801489474),(1397,8389402641),(1398,563017031214735457),(1399,8855400979033330728992),(1400,68726255534157),(1401,999917878962176071),(1403,136904701575337),(1404,631422266302677912840251293830),(1405,463924644199129120),(1407,56629009989679),(1408,2150190453584585924434242635448324),(1409,98414478770258),(1411,7674638256168252850309),(1412,56630687973398),(1413,68725651431484),(1414,131407076188294),(1415,68010047292631918405255319),(1416,8389402718),(1418,1139548160853319900),(1419,140203907670193),(1420,1085491219751624864),(1421,132503903142033),(1422,62128917282833),(1423,8486475169637499846790),(1424,218257487560724),(1425,1842020080779714564),(1426,8412530547011919970436),(1427,51682885623830),(1429,8892375604550803300525),(1430,572025879736918108),(1431,16712081639),(1432,1085497268072390820),(1433,16712081637),(1434,815243901531111464),(1435,140204713058485),(1437,16711999717),(1438,14647106646730057334788),(1440,104466222629009),(1441,7583875089),(1442,563003285842878496),(1444,712771),(1445,1126026915805282482),(1446,13503584176538181550119),(1447,120960776290437),(1448,6510313552),(1449,887312492832915590),(1450,6509994006),(1451,8117513251720191443078),(1455,12684009522),(1457,8560320698775277699221),(1458,8302034753247350751377),(1460,1148555360108077278),(1461,5839020054),(1462,1148548761964372158),(1463,1148550411231813822),(1465,51682885287958),(1466,1342316552),(1468,88255274414892394825711620),(1469,70126220951342273124434054),(1470,140203706294462),(1471,140202833838288),(1472,17114734799),(1473,69827377766460),(1474,139105000063149),(1475,140204712960191),(1476,9408924972660920205478),(1477,8389042212),(1478,972895731106570390),(1479,118761350340756),(1480,314468809833471633322033012780),(1482,999917878962176135),(1483,1080994217999245484),(1485,999917878962151559),(1487,1476534280),(1488,9335137996365948010660),(1492,5838979122),(1493,5838733320),(1496,139104395952288),(1497,55531847393350),(1498,1130525566757953671),(1499,51683154124870),(1500,1148541614803255456),(1502,6510190624),(1503,68726725287996),(1504,9298172442926566744188),(1505,120411020517526),(1506,563017031214538822),(1507,51682885484566),(1508,6308945982),(1509,136904567357609),(1510,131957436235919),(1514,62127776063527),(1516,563012082607030308),(1518,53329065574417),(1519,5838544903),(1520,116010624778388),(1524,1801492083522560018),(1525,999917878961823879),(1527,12752224305),(1529,140203706007647),(1531,16712081577),(1532,77077802650529023699435670),(1533,140202632265839),(1534,572025879535558743),(1535,140202833797270),(1537,1040455223477985427),(1539,69826371084375),(1540,69826370846742),(1541,2576128491667288936085707345477676),(1542,53332622811168),(1543,252559716987521837668862312452),(1544,262463237744553761983627837444),(1545,56631425810439),(1547,76775645027646455489872070),(1548,62129789739056),(1549,1008926177124515936),(1551,60480052051990),(1552,30225949706249592599789572),(1555,572024230469533775),(1556,69824827506767),(1557,1013430876867526816),(1559,119687567288493311217205314),(1560,990907379897245829),(1561,572025879736934462),(1563,309519165997544756919495245870),(1564,180241),(1565,55531914207237),(1566,5838979125),(1567,454892702644117512),(1568,69825901322327),(1569,1071983720075411495),(1571,56628405936150),(1572,56630687735849),(1573,17614319710183555543598510614759227398),(1576,1148550411634647206),(1577,279807395833728110513388732462),(1578,56631157776425),(1579,2576128482901506729126833940480006),(1581,1652879341253935148),(1583,126457663250599),(1584,1148544913673461884),(1585,69827377856572),(1587,69826572509271),(1588,69825297096763),(1589,572019281996062807),(1590,860257356205662311),(1591,7584096348),(1592,126457663250575),(1593,463926292795170823),(1594,8389402704),(1595,53331481591816),(1597,5838905376),(1599,1148550411634647238),(1601,132506252124329),(1603,6912548900),(1604,11073806377),(1607,68726725247027),(1608,140204712976609),(1609,1085497268072390852),(1612,16912310364),(1613,8781695141208057848015),(1614,981897982156111924),(1615,2150173131189928839054456693186604),(1617,1035947774888738918),(1619,140200551882933),(1620,140204712468640),(1622,981897982156013608),(1623,140199545110688),(1627,1139548159443640494),(1628,10847144917140509089798),(1629,139104395952302),(1633,117661570228367),(1635,572024230469156911),(1636,6509895702),(1637,6510272553),(1638,572019282331172911),(1641,103364830945329),(1642,1139543211641372832),(1644,16711999657),(1645,8892375605650314879142),(1646,9150598490336890331256),(1647,5838733332),(1648,1117016417612955768),(1651,9150337241971252297848),(1653,1044962122310926447),(1655,459414994304696340),(1658,62129319985199),(1659,172884213794315999365151217887529065201710),(1660,2292164849161604518157858751168516),(1661,74962182511230070920511590),(1662,140204511453359),(1663,5369282577),(1664,1476558855),(1665,855780696961490994),(1667,631424986754742959875395158166),(1670,1148554259522584696),(1671,16711983273),(1673,53331011706888),(1674,1044961022799544357),(1677,1148557009979482334),(1678,140204712779966),(1690,2147647505),(1694,508967235126427693),(1695,238718270792957957),(1696,8302034753246746378385),(1697,1139510223205376148),(1699,1139532215585407016),(1700,6509895700),(1703,140204712976604),(1704,136349106503713),(1705,51683154124822),(1707,2751643668),(1708,8191286718314249896081),(1710,1139536614974398628),(1711,62129789829197),(1713,1819512527668027438),(1715,32989308690452),(1716,1044962115666583639),(1717,574473998380395573308752715798),(1718,69825095983126),(1719,17114833103),(1721,8523413689382341042342),(1726,1139543212379906212),(1727,9335079445721628950732),(1728,55529364168745),(1729,1148557009844928632),(1731,4649056922774018629678),(1733,6510272565),(1734,139104395632809),(1735,3557105696),(1736,6509994025),(1739,6510272532),(1742,105009669398550),(1744,136349106503689),(1748,75566202645143020033753268),(1751,55528894382121),(1756,140202833731759),(1757,2068969202770926079232633208881156),(1758,1548341),(1759,140204712886325),(1765,6912925734),(1766,6912925737),(1772,98966181159044),(1773,139104395698353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26d41ba830b01c5 0x89c33981110cee 0x186430f85b50bfe 0xb2c22a8547095e) (w 0x1cbc39d83c30902 0x15c449f40e38e2a 0xcac32087390fb6 0x1ccc2368b8105ba)) (q (w 0xc6c63f87da8223 0xbf65c0832a8597 0x10542eb8a150e72 0x38c39f81110596) (w 0x6b439987450e2a 0x30455840e38e6e 0x1784088c433102a 0x2e0416e870f0c7a))) (q (q (w 0x1c5439a81ad0e66 0x33c39f816d0a8a 0x6b439980e309a2 0x33e3a287150e6a) (w 0x2e42071c69910a1 0x5b61e185790902 0x106c1a587eb00cd 0x30a418e83b70bae)) (q (w 0x139c0b68c5510a2 0x2ff408587c9094e 0x17ec39984750fe6 0x1cbc39d80cf0062) (w 0x1d02033c7150e6a 0x1d0a067c5450ba2 0x19e39a80cf00ce 0x2c9a067c6fb16e5)))) (q (q (q (w 0x42e39a847301c2 0x6432980b1147d 0x29ec07080f917be 0x19c0c7872f0e76) (w 0x1d0c39a8b450216 0x15143a0840d14de 0x1cd45a88735025e 0x1034537874308b2)) (q (w 0x19e39a85450e82 0x19e03388030e65 0x1cca058c1f912f1 0x19c236848b1792) (w 0x5b6024818c8217 0x14740ae81b10372 0xc453741ad8486 0x5ee0bd873883f3))) (q (q (w 0x4ac09d84d501e9 0x10ac28c829d0487 0xa763a28067081a 0xb2e0338b810461) (w 0xf3424782430981 0x9b438a430b80ce 0x32e2136c17b00de 0xd9c33382f900de)) (q (w 0x105c64e864907ce 0x42c2e18b730836 0x2f7c136846d090a 0x1cbc39d80f90032) (w 0x384165830b00ce 0x42e3a2829d0e66 0x32742e58561195d 0x2c5c2c7858904ee))))) (q (q (q (q (w 0x19c085812b02f6 0x1ccc07082cb0616 0xc4085c745053a 0xd9c1f380e284db) (w 0x106c4a387d306da 0x130423687e1082e 0x29bc07087430272 0x1cbc39d826d0e66)) (q (w 0x1d0408580670b4a 0x23d456640e38a8a 0xc1c01883f10e66 0x9dc370806b0692) (w 0x19c07183b507b2 0x37468040e38216 0xabc09c894884db 0x11943a185fb0c3a))) (q (q (w 0x19c08580e3089a 0x42e3fd806681c7 0x4e426141bb8376 0x6ec0858231091e) (w 0x144c31b410b80ce 0x1bc2ef87370e2a 0x26940c8863b11fe 0x8c4258817b0b2a)) (q (w 0x1ccc03380e1089a 0x1d0c071873f0216 0x6462a2874114de 0x2ee20ddc24300cd) (w 0x1ccc07081bb0322 0x18120c8c74500ce 0x1b841a8822d0cda 0x15c411088630b66)))) (q (q (q (w 0xf9c31f86410c1a 0x105c1668323063a 0x1cec5e4841b0fc6 0x26941da80670e5e) (w 0x6ee07080e30e7e 0x75443181d7193d 0x190430785710b2e 0x1cbc39d82cd0c7e)) (q (w 0x38c39f80670946 0x2d340ed8c5a8463 0x30dc30d85af0b6a 0xa3c1458bd504ba) (w 0xed4397873b0462 0x13cc0dd80e1134a 0x644259873f02f6 0x1d0c085806701c6))) (q (q (w 0x1ccc2a2874114de 0x1946dd42318e8a 0xd1c52e85db17be 0x1ed420c8a3f1102) (w 0x1c52121c0e1063a 0xc1c274806d0a26 0x1b8439b8957099a 0x1c9411088ff0a7e)) (q (w 0x90c1188435086e 0x5ec27989a50376 0x3840c883b50966 0x1ccc53787430216) (w 0x19c2a287410e5e 0x19e3a280e30e7e 0x19a085c35d0451 0x77c1bf4067853a)))))) (q (q (q (q (q (w 0x1d0a0bdc5af0b66 0x1d04033819183f2 0xc403341bb8a8a 0x1bc0ca881483bf) (w 0x15c428585130e2a 0x1ccc07081bb00ce 0x1ccc070865703be 0x166a0efc06703be)) (q (w 0x174c03341f981c2 0x77c39b80e30e7e 0x152433541df8376 0x88601887331816) (w 0x218c16782d1128e 0x1cbc39d81df1342 0x6ec2fd80e30e7e 0x1cec11041df80ce))) (q (q (w 0x17ec43182218e5e 0x251c4d082d1059e 0x19c07189130e7e 0x1cca0ddc1bb03be) (w 0xc40dd831b1166 0x2edc39941df80ce 0x1cec1b5865d0062 0x15ec0dd831b0e5e)) (q (w 0x38c39f80670af2 0x19c0ef8631059e 0x1cfc11089468063 0xb3c168806701c6) (w 0x17ec01889a110c6 0x644071873f00ce 0xc62a2874100ce 0x2b02033c3ad18e1)))) (q (q (q (w 0x93416384dd1276 0x64640889ca81c7 0xb8209fc13f0061 0x6ee1128251116e) (w 0x25820efc8a50061 0x1dc2110cdbd0aae 0x95c38d82211b5e 0x8a651c80308443)) (q (w 0x2252118c2c70061 0x112c41f424386de 0x9de15788a50062 0xa76242848f1159) (w 0x2b0c2b886430f89 0xb34236865f02a6 0x2c243e983210182 0x16c3d38acd0b32))) (q (q (w 0x38436e81af0a26 0x54e51c880d02c2 0x24cc06881830d81 0x95413c827d135e) (w 0x3840a98171051a 0x2a1a0a9c161000a 0xb2e4528a271036 0xf9c3258827037d)) (q (w 0x298c1cd88570c62 0x22cc48c841b0832 0x38438588cf02fa 0x1e9c19081530f36) (w 0xbe600287670f66 0x1bdc060806b1599 0x8d41258a270617 0x30e425286f68657))))) (q (q (q (q (w 0x14070832b059a 0x303c18684d88657 0x176412e8cc718a6 0xa3c14587df0646) (w 0xcac63589f91166 0x1d9c07081530f36 0x11ec23c818f000a 0x11d43c68c830f7a)) (q (w 0xc2a0a9c0050f8a 0x144528a27085e 0x61c0c282ca8617 0x20640a98d9c8597) (w 0x3d409686f70616 0x3844528a270182 0x194566430b800a 0x170c0218c0f0192))) (q (q (w 0x63c3b3841b027a 0x330a186c0e109e6 0x190c111841d075a 0x11b40a982db0b2e) (w 0x7240fe8235061a 0x1420682cb0616 0x344543415385f2 0x10ac6a4878c8393)) (q (w 0x20543be42cb8182 0x9e2165c0c10596 0x1e9c16c88a51912 0x20543be83ef084a) (w 0xb6e06081c90596 0x355a17cc8ab0fdd 0xbe406082db01ae 0x1f6404242db8e56)))) (q (q (q (w 0x12345e1878d0022 0x355c06b8b8d0fde 0x103406082cb172a 0x2144f9878c8597) (w 0x2294140816505f3 0xc2e20682d90fde 0xa02165c2cb01d2 0xb643f788a502ca)) (q (w 0xb2c5d4877c861b 0xc2c3be42cb859a 0xb3414580d701c2 0x179c2f482cb0392) (w 0xb2e39582db04aa 0x7d4140850f0b15 0xbe40b384df03da 0x3840bc877d0f4e))) (q (q (w 0x7d6145828901ae 0x341a2848915e5 0x1014203845d060e 0x1e34037842b140e) (w 0xb6e2f4840d010a 0x224c499831b1ae5 0x724203830716a6 0x246c61c86f685f3)) (q (w 0x117400682f9096e 0xed415186f685f3 0xc1c49981c11872 0x72417c840916ae) (w 0x118c189840885f3 0x1e3217cc1c905f2 0x1df4185c0e11992 0x5c40bc87a705f2))))))) (q (q (q (q (q (q (w 0xb6c3be80e1051a 0x17a413186c104aa 0x2c0216dc1c90bce 0xa340ec82cf01b2) (w 0x5e464382e10f8a 0x16dc3d3863d00de 0xe140fe8a1b0a1e 0x7b41408c311266)) (q (w 0xb6c0b3831709be 0x98c360801703ea 0x9542f185e70bd2 0x7d60e487670f66) (w 0x17b43c689290865 0xb6c25b82f085b7 0x48a16dca1d044a 0x11b403780f90256))) (q (q (w 0x1df407580e1082e 0x2f61f283ef017a 0xdc05e82db080d 0x9ec15f800b0f0e) (w 0x7240fa827d028a 0x10ac637878c8017 0x1f7428387bd150a 0x165c0ce84cd02e2)) (q (w 0x24cc15f8b4b0c26 0x113413e814504f6 0x246c37b40bd80de 0x38407c812b025a) (w 0x321c3d380bd0efa 0x1b0459283f300de 0x7d413e81450016 0x2e0e4872b0596)))) (q (q (q (w 0x4ac09687690ded 0x4145bd85b8817b 0x35c07086550efa 0x321c3d380bd01f2) (w 0x1a1427284e100f2 0x1e1c36083f30812 0x24cc13e8145057e 0x1cac16581f504f6)) (q (w 0x1b3a03cc00b0392 0x26b401b80bd022a 0x9f403c8751164a 0x7d413d8933057e) (w 0x2c0e4872b0596 0x2e52005c72b00de 0xfbc005842b091a 0x2f663b80a880f3))) (q (q (w 0x29cc214831b0105 0x273c3298695017a 0x1ecc09788f10192 0x13441f780390ece) (w 0x10343c6808500de 0x1e3466480d901ae 0x1e6005872b00f2 0xa7a075c30b0e55)) (q (w 0x7d6301825d059e 0x192c1ce84410a96 0x43c08687c50f7a 0x230c06180c90212) (w 0x3e4095881518c2 0x1bc07087670f66 0x1cac0758dcd0f4e 0x1e43be800b0072))))) (q (q (q (q (w 0x13342878b2a8017 0xb1412282ee80f3 0x916306863e81d7 0x235214fc5c7145d) (w 0x2f447880c9139e 0xc2a165c06f025e 0x1cac00587c1122e 0xb6c4e2877c85b7)) (q (w 0xa0216dc00b0f82 0x75217cc97316c6 0x126c50042a5854a 0xcae4a289248617) (w 0x12921a5c25f07ed 0x1254085436d939a 0xdbe63d80308217 0x315c40780ef0339))) (q (q (w 0x311c16780d901ba 0x83a1bac17910a6 0x81c2bf817d14ce 0x1eb407a420785a2) (w 0x95c158812f0542 0x190a107c26b03c2 0x270c140426b8f8e 0xb1e16388070ff2)) (q (w 0x239415d8459108d 0xeb600287bc870b 0x318a1e6c3850f79 0x185c13a43f18576) (w 0x2a9c01843f794ae 0x1df40a9800a880f 0x54e00287728017 0x1e32207c0050edd)))) (q (q (q (w 0x12141224415922e 0x165419683f4848b 0x10762368b1087eb 0x1096196849d0851) (w 0xf0c217ca59097d 0x115604280308883 0x354a239c2630a79 0xc8c20d446f88de)) (q (w 0x151c30f40e581ca 0x121632486968903 0xa3a247c135024d 0xd2e027828b0696) (w 0x92252c59516d9 0x329c48d44b18a22 0x4432344b7923a 0x135651a876e897f))) (q (q (w 0x1fda25fc013097d 0x165416144d98c02 0x138643687808587 0x38401889591089) (w 0x1394216876e89cb 0x13962f984310be6 0xc42728b3b0109 0x13a6216871a810b)) (q (w 0x21604285118be6 0x14663bc81d30ef9 0x282042ccd90109 0x14f6272808501c2) (w 0x2cbc29e8875159d 0x4bc22c803109ca 0x2142f884b105b6 0x2160188cd909ca)))))) (q (q (q (q (q (w 0xa2c1a58549191d 0x189422184be85b7 0x27c21a5c6071056 0x1c6c3b882570896) (w 0x214134875b19b2 0x12fa225c42d1676 0x353c258c46108d2 0x112e22585f289cb)) (q (w 0x1df229ec1390d15 0x239c042454591ca 0x112c47284148a97 0x1df22b0c08504ae) (w 0x1caa2c3c44b0a96 0x4bc1e18af7085e 0x112c2a583ef085a 0x10bc4aa87bc885f))) (q (q (w 0x15842c3842d0a96 0x5c45c4442f8896 0x8fe11f83ae8ac3 0x1caa1d7c6711221) (w 0x112c0428cd90e9a 0x1012042c54b085e 0x146304846100a2 0x344a105c20b160d)) (q (w 0x1892217c6df115e 0x2e04546444b9a8e 0x1c6a2a5c085093e 0x214390854b0fa6) (w 0xb14482458788da 0x17c42de85870d06 0x1c74097836f01c2 0x2394395436f8e36)))) (q (q (q (w 0x152c48b836e8b0f 0x17741f5864a86df 0x4c458d86de87d7 0x1f2416684ab0256) (w 0x11641b7872d11f2 0x1442098c71d138a 0xdbe268872b004a 0x4c41b78b330e3d)) (q (w 0x193458c8cac8263 0x10c41b7c1390d86 0x16e420141318262 0x1c8405684e88a23) (w 0x1c9c48b871d010a 0x12c40e244e98262 0x71631e8d1d0ae2 0x1cb43038025170e))) (q (q (w 0xf0c216871b09d2 0x4c439389170e3a 0x15042a3879489d3 0x13a40e9872a8a97) (w 0x245c38e81310e4e 0x59416282788263 0x4c609885f289d3 0x126c3e783ab10a9)) (q (w 0x12542dc8b968937 0x6943ae8403012a 0x126c6a3844b0fce 0x181c002871b07de) (w 0x1cb2225c1310e52 0xe14395458b893e 0x101422287fe8b37 0x166c0188b35069e))))) (q (q (q (q (w 0xfbc5ca844b0946 0xd3a2c5c72d0b16 0x30431f85e10c1a 0x365c22582dd0946) (w 0x1cac2c5871b083a 0x10ca1a7c72d0896 0x1c4220ec1310946 0xf1434186df058a)) (q (w 0x12bc018846d0e4e 0x11641c28b1110ea 0x282c3954433825e 0x1cb41a7841d0866) (w 0x107652e853a869f 0x10ce03280cd01ed 0x1c74245842b0985 0x216a225c72d069e))) (q (q (w 0x1504551871f098e 0x12942d887210a52 0x130423185c507f6 0x1a9c30a85a50986) (w 0x124c39643fb8e52 0xef2261c34f0e3a 0xfec390822510e6 0x15c40148a45094a)) (q (w 0x1304320844d0b8a 0x1a9c39687170986 0xd3c38e844b0e36 0x1cb416e81310e52) (w 0x16cc11282f0877b 0xed439686410ae2 0xd3c38e83bd0966 0x1fea1fdc72d05ba)))) (q (q (q (w 0x1c7416e86e30b8a 0x1cb41fd83bd069e 0xef61a7871d0272 0x1c8426083211441) (w 0xb745c08a830b8a 0x1c9c39681390926 0x1c74215871b077a 0x1ada1fdc34f115e)) (q (w 0xb745b7863d0b8a 0x11403b80270056 0x143c2b780a70146 0x142c4863304ea) (w 0xfec128813b07b2 0x1c6c39683bd0e4e 0x1ca41a7871d0856 0x1f3439040458262))) (q (q (w 0x1c74215871b008a 0x1c741b7872d069e 0x1161de8727069e 0x28e1788ddb05d9) (w 0x1fcc2738c69102d 0x1c8c38b871b11f2 0x186430e81e50c56 0x1c8213ac0450bf6)) (q (w 0xd3e39380451866 0x218c23d82d10cb9 0x301c4a389a1153a 0x3244e7436f8bf6) (w 0x4bc03580a101f6 0x3240198a7c877b 0x31c55980339642 0x11dc3918717025e)))))))) (q (q (q (q (q (q (q (w 0x1da1fdc04508e2 0xe8409a80a5160e 0x112e1288067065e 0x29424b83d71305) (w 0x12c02a8135024e 0x10bc128844b066e 0xcaa02ac31b00ce 0x2c44353432b87f6)) (q (w 0x18ac38d88f90967 0x235c1db80328987 0x4bc5de89f7095a 0x29405f8a208067) (w 0xcc559813513f6 0x112c16683370096 0x4bc2618bbd00aa 0x94403387230e2e))) (q (q (w 0x1ca418d8045085e 0xc6c19540338262 0x11439080330e4e 0x133421a85c08067) (w 0x1c5c38f8a690a1e 0x156393853f0e46 0x20cc4a3820d0871 0x1c5c5c840a588e2)) (q (w 0xa3a195c0450e46 0x26844288209139e 0x13cc05286a10656 0x15442b87170e46) (w 0xdac4be884303ca 0xcc18d80450972 0x13cc0528275065a 0x210c0f280330972)))) (q (q (q (w 0x12a202ac04512fa 0x1541e1854b0dfe 0x1c8c38b836b12fa 0x28a02ac0450636) (w 0x2ec439340a585b2 0x1c6c1968d4718de 0x4d402a872b0d4e 0x1ca418d8033085e)) (q (w 0x4d405240338262 0x113421787271976 0xfec25640558e56 0x154052c3c3025e) (w 0xcc22c80330636 0x1561e988368067 0x32b213ac49f0d05 0x98c018432b893a))) (q (q (w 0xfee22784aa84c7 0x10be2bd8a470b65 0x263221cc0050f65 0xefc1a4444b83c6) (w 0x56c01843498486 0x99e134826682b7 0xc213cc2790061 0x9ec018427d84fa)) (q (w 0xafe15f803084f7 0xc2162c2c50061 0xa04018427f84fe 0x35613480d48503) (w 0xc2068c0d10061 0x57c01840d381a6 0x986130803082bf 0xc20b0c1610061))))) (q (q (q (q (w 0x59c018416582ca 0x5a6134816882cf 0xc2254c8ab0061 0x25d401844c392e6) (w 0xf8e1f180308a77 0xc22a5c7f90061 0x2564018456f966e 0x166e56880308b17)) (q (w 0xc22dbcacf0061 0x2d4c01845bd96ae 0x171e40f80308b87 0xc22e8c81d0061) (w 0x79c01845d39862 0x1756134875a83cf 0xc22ffc2691b51 0x350c018460395ce))) (q (q (w 0x184e6c680308c0b 0x70a1afc26906bd 0x24401841c384d2 0x7b60f680308123) (w 0xc226fc4df0061 0x32dc01846179186 0x18ce1348dd88c37 0xc231bc81b0061)) (q (w 0x154c0184315862a 0xa9e15380308aa7 0xc201ac2690069 0x16fc018426985a6) (w 0x16fe561803085a7 0xc2323cbe10061 0x3ac018400b8016 0xc36186803081d7)))) (q (q (q (w 0xc217cc2f90061 0x724018447388e6 0x38e07180308393 0xc20c8c1910061) (w 0xb1c018407980f2 0x12de25b8030858f 0xc226ac4d50061 0xe6c3fb403189d2)) (q (w 0xe6e2fd86350f92 0x13a63528699068d 0x1b232ac9cf01ed 0x9ca32bc5a50bda) (w 0x1ac0e5465f828e 0x9da333c6e70397 0x4e417882f305b2 0x19b638d8779049a))) (q (q (w 0x1de412b82210a89 0x259a110c66d031e 0x34fa332c51b0cca 0x241c3734671819a) (w 0xa4c5238a1e8d0b 0x318c61385b10e4a 0x17ec43189471342 0x1c1437e84be8527)) (q (w 0x183c13085ea8d2f 0x10ac1f785108d37 0xa8e15181de8a23 0x18637880610ca1) (w 0x15042a4866302b1 0x110c1bc875482b3 0x110e43a87ba86f3 0x27ca331c1391855)))))) (q (q (q (q (q (w 0x2d3c31946a581ae 0x2dcc6b5841a8d9f 0x5e40fc8c1e8dbb 0x68c31886dc8dc3) (w 0x92414446fb81c2 0xa262d689088493 0x24fa124c1790491 0x1bfe12482cd17f6)) (q (w 0x28e05189db1291 0x2a02382c25504f9 0x834429470b87e6 0xadc1ac47158412) (w 0x95c13780f50562 0x4ac15080cb0256 0xbba150c7470eea 0xa8616e82a104ee))) (q (q (w 0x93415081df1209 0x15c449c817d0ef2 0x1de42c487730b22 0x9dc564854482fb) (w 0x75213bc2570ef2 0x1dc413b8229035a 0x1de42c4859102fa 0x6b6162890482fb)) (q (w 0x8a637184991159 0xa8632085cd122a 0x1b92114c3d70451 0x273c36542b7849a) (w 0xcec1a085c901f2 0x29dc535802315f6 0x14fc31587470992 0x23bc37382290b96)))) (q (q (q (w 0x190423684ad0ef2 0xd0428e87708683 0xa8428b8773056e 0x5f4336876f05ba) (w 0x5f63bc818f049a 0x273a150cb5f05d5 0x23c41db86a1003e 0x1dcc2278c8711aa)) (q (w 0x13542a5850f0efa 0x128c38d87470eea 0x95c15042b7889a 0x12b460684ab056e) (w 0xb74097864108da 0x2df43b742a18b9a 0x1b9a150c2dd0542 0x8a6236822911de))) (q (q (w 0x8a43b783d30539 0x1dca114c2dd0c82 0x6ee38d8b170376 0x8a60dd82290541) (w 0x1b9c03180690725 0x77c17787110256 0xb744f1877104ee 0x5e460f80dd01b2)) (q (w 0x15c42c485910ee6 0x5f438d81bb0452 0x203a0bec7790e8e 0x32c4f8883f041e) (w 0x1d1c3ba82210ede 0x185a0ddc71b04ae 0x5140cd420f8272 0x894560826104f2))))) (q (q (q (q (w 0x2e0c3be419b85d6 0x33aa114c2af0462 0x1dcc4d084cd0a1e 0x5c40bc82870efa) (w 0x38e175819b01c6 0x13bc0fd831100fd 0x156c0b280d30bce 0xb943f7830d0062)) (q (w 0x2244114894901c6 0x162c373812f00d2 0x1c6c107876f09aa 0xc63bf87790376) (w 0x52c2ec8a2b0e91 0x1a6139826f028e 0xb9a03fc3f10f85 0x38409e888709ee))) (q (q (w 0x1b82071c0cd08ea 0x5f43bf414781c2 0x5c40bc8cfa8337 0x7ee3e5863c8377) (w 0xa8c11d80890e9d 0x502114c13503be 0x327a0a0c2530186 0x1b740d1847b0cfe)) (q (w 0x286439087270a1e 0x18741b980e1048e 0x1c8c0228c630bf6 0x8ee38f86a70e2e) (w 0xfdc13bc38f0dbd 0x251c3e48571059a 0x1a9c588871d008a 0xc640958398853b)))) (q (q (q (w 0x10ac1f78a3d01ea 0xa6c36f42a181ae 0xa6e06b842b1872 0x123414d85c50541) (w 0xa861da8b648537 0xa6e246829b12c5 0x174402882570b0d 0xf5425f885f172a)) (q (w 0x3d418c812b1856 0x3042e2842b07de 0xa8436f4051891a 0x100c18389570686) (w 0x14406b84270636 0x1c9c21583ef091a 0x1714202829b0b8a 0x1312028c42b07de))) (q (q (w 0xb34208808b043e 0x11409d834f0c56 0x1b7c10fc3cf0912 0x24ac183831712ae) (w 0x11340228b2d0e3e 0x1c9c4cc872b080a 0x10ac02885a30536 0x4b44c042a187de)) (q (w 0x9c01642b78dbe 0x16741e7821f0116 0xa6c0608139056e 0x1441f7842b0b46) (w 0x4dc2ce40278542 0x119418389570dbe 0x144013872b126e 0x9e215829b0e4e))))))) (q (q (q (q (q (q (w 0x15ec0fc82bd0399 0x38414a824706de 0xa3c10484a0805b 0x11ec52b82cd1342) (w 0x1c9c14e8277057a 0xabc38b8723005a 0x91c35380e1052a 0xb602280270e36)) (q (w 0x11ec5c881e50cd5 0x3941b588b308f2 0x1c5c391802d0646 0x114013871b0d4e) (w 0x21441f38820805b 0x13041ec827680a3 0x8ea072c44d08da 0x318c25189e10a92))) (q (q (w 0x1c6c3538045005a 0x39414e4137804e 0x187409c81370e4e 0x1a9c022802d0bf6) (w 0x12ca013c0270e36 0x9c38e804508ea 0x39638a8634805b 0xeca09bc4970655)) (q (w 0x32b404583d10066 0x1c6c09b80270e3a 0x277c325402d805a 0x2e444fd83ed017e) (w 0x187425c8ab303ca 0x2c444fb8bbd12fa 0x1c5c3918459025e 0x9c38e80450bf6)))) (q (q (q (w 0x23bc236845e8067 0x4d405187268117 0xb2051c1cb0dbe 0x111423485f91372) (w 0x1fbc16c88c7080e 0x11452b82cd05aa 0xb6019872b0462 0x1b7c45783bd0179)) (q (w 0x29439380a3005a 0xcc39587170e46 0x114013871d025e 0x9c0988728804f) (w 0x10bc5ea8536804f 0x7fc29b402d8ae6 0xfc3f24033948e 0x26a4311403f90a6))) (q (q (w 0x8c43f7856502ca 0x119409c86fc808b 0x33746d083468147 0xc8467084c1076a) (w 0xd4c3bd85d50f4a 0x10c4215846506ba 0x3502052c1390146 0x140e586e70922)) (q (w 0x28c2158465014a 0x1f4c3bd40a38272 0x2f652f84fe814b 0x328a098c1cb0ddd) (w 0xd7a09bc755010a 0x177c2f086090b72 0x942ab8811162a 0x5f401841f988ca))))) (q (q (q (q (w 0x7e62d280a303f2 0x245c3fa87ef1a05 0x7e412682570946 0x267a0fcc465118e) (w 0x157438185cb0a02 0x1d5401a863313b2 0x32ec1ef8999047a 0x119c4a883ef0856)) (q (w 0x7e448f81f90146 0x70c29e8d7e83f3 0x8841f7842b07be 0x28c2d281f9000a) (w 0x4e45af82128147 0x326a0e1c46504ae 0x2b742608153074a 0x1dec3bc877f0922))) (q (q (w 0x943b8852b115a 0x281441c8565042a 0x79c01389610a7e 0x4e434b84310856) (w 0x11942e386090462 0x263c37341538386 0x12fc2b180250ef2 0x20a411280b90922)) (q (w 0x10ac0a987ef05de 0x8c44b0853f0d2e 0x79c23285c70c12 0x79c0c881c30272) (w 0x11940e182310272 0x54e2b883b28173 0x19da0c8c563097d 0x1892030c04f00c2)))) (q (q (q (w 0x3920e1c62313fa 0x1c43b240e585a2 0x304a0f3c02700e6 0x96c0a58069138e) (w 0x9bc13985d904b2 0x36406e864480d3 0x1944e780a883f3 0x2a607d80f5177a)) (q (w 0x16940be8bf70061 0x5f6118827a8063 0x14fc1e4895b0dcd 0x7fe01887790c52) (w 0x1fbc1b68bdd0dcd 0xb2411882c10196 0x7fe013876f03fe 0x1dbc097803115dd))) (q (q (w 0x7fe05c81ff089a 0xc44e48dbd0695 0x2b641a582e31a3a 0xc40428ca91ade) (w 0x712109c60703fe 0xc43bc83c30c0e 0x18120e2c0b90ede 0x71416f861b07fa)) (q (w 0x7fc30382130be6 0x245c637876e838b 0x84e22680310ef2 0x14fc48b88e10edd) (w 0x1dfc2b982130c42 0x1dcc0188779038a 0x1f5c3bf4213810a 0x1dcc0188779038a)))))) (q (q (q (q (q (w 0x84c2fc82cd010a 0x203430581c2838b 0x8c468782eb0482 0xc60ff8031038a) (w 0x1b9c0e1c7ef06d9 0xc416082c90396 0xc44ad8666838b 0x15bc1634031838a)) (q (w 0x6e60dc8026838b 0x9a0ffc5e704f5 0x2bac37c416182c2 0x856131827c8427) (w 0x520c4c3c30311 0x178c13d421f95d6 0x8ee5e580268443 0x195c4c785410f01))) (q (q (w 0x27fc09b423d845a 0x96615d8bbe826f 0x1e320dac1b5004d 0x127c3fe425b91c6) (w 0x306a14dc2fd04ef 0x2c5c48a8a750dc6 0x162416e863d0c1a 0x9c5c08110853b)) (q (w 0xb7431e860d0bc2 0x9dc3b7829b0b12 0x44614e8517010a 0x141c18d81711199) (w 0x158213bc0e10a0a 0x22cc147829b8636 0x38413b8297059a 0x125c60d42778b12)))) (q (q (q (w 0x157c5c24297893a 0xa861688cc6853b 0xade2a6824314ed 0x1efc3ce839f0f51) (w 0xce442f42c78f8a 0xb8e24583ef0856 0x16ea172c67f07f5 0x1604303829d0f96)) (q (w 0x32c054429d8d82 0xb9e09782f50d72 0x9c22a84dd05d5 0x2e436c8581100a) (w 0x9a186c6c10462 0xc34309804508aa 0x1b6417f858105ce 0x1414e86cd0172))) (q (q (w 0x2fdc01240458d82 0x69c36a8b33004b 0x1143aa82ff0b02 0x1b041aa835b06c2) (w 0x271401286d4834f 0x69c06a82310cca 0xd6c17f80450eaa 0x1604360835506c2)) (q (w 0x11613282ac804b 0xde20d3c49d1735 0x123414b42658746 0xa761a983a8852f) (w 0x2302156c6071a35 0xbec05742e78afe 0xbee2988850815f 0x562019c2030065))))) (q (q (q (q (w 0xa9411041598a5e 0x9a101c5e30952 0x90401342218a42 0x56e0ad80268483) (w 0x9a11ac235004d 0x934013424b8496 0xa9628f8026849b 0x9a186c51d004d)) (q (w 0x145c01343198a26 0x93e12780268657 0x9a11cc239004d 0x6ac0134237846e) (w 0x1ce03980268357 0x9a038c071004d 0x60c013415f82be 0x6160c280268307))) (q (q (w 0x9a0c3c187004d 0x58c013415d82ba 0x6c60d8802682c7 0x9a0d7c1af004d) (w 0x63c0c54027836e 0x5ae0c7816a8317 0x14aa0b4c18f02d1 0x63c29441b7831e)) (q (w 0xd060c785248673 0x1b203bc18f00ed 0x14c40df406d8b4a 0x1b6406a892a831f) (w 0x100c21586d881ab 0x1b344be844d08b2 0x13bc29f855b04ea 0x143c36b8c87028a)))) (q (q (q (w 0x160417f8305061a 0x321a0dfc303004a 0x6fc17f83051a2a 0x141410e818a8697) (w 0x6fc18083050a12 0x62c1a586d68317 0xd2e0b084ec8317 0x170429f82ff04b2)) (q (w 0x6fc1b0835b060a 0x62c1a580d5004a 0x3560df82ff060a 0xd2a0c5c135043d) (w 0x25f436641bf861a 0x16241808504843f 0x96636683050b02 0x6840ce81bd14a1))) (q (q (w 0x160419582588343 0xd3e473802484b3 0x17c21aac24d05e1 0x1a9407c42218442) (w 0xb745418af886b3 0x29c1c3808086b7 0x16c09d84c105e6 0x1ac00a824f07b2)) (q (w 0x12342c0835900de 0x4b419e80148103 0x562c080810856 0x20600a812f0db1) (w 0x1b64012818b05e5 0x62e2c0824d002a 0x232c0c582af1481 0x1ae417a81bf0d7a))))))))) (q (q (q (q (q (q (q (q (w 0x103418282ff0b02 0x9400a86d908b2 0x11520c5c391069e 0x1b64206818b01aa) (w 0x12ac257834f002a 0x1b6401284590102 0x4e41aa4015802a 0x68c6b482cd0db2)) (q (w 0x1b542c0832b04b2 0x29b427e4081802a 0x22d420d863107ce 0x2a8c19080e10eda) (w 0x1ee436940d58992 0xc8427e85c907ce 0x2bc406a418b94c6 0x1b5c264814305ea))) (q (q (w 0x5436a80250102 0x3566208c4a8103 0x278c62a8859051d 0x1ada12cc0e102f2) (w 0x945b489a50302 0x1b5407082ff0b02 0x310a0c0c0c1002a 0x604236813d0602)) (q (w 0x1624037881501f2 0xc142c082590dae 0x5436a80e10102 0x139c1cb80508303) (w 0x11d43f98bfd110e 0x2bc417d40518bf6 0x11e410485d904b3 0x3024147828b08f6)))) (q (q (q (w 0x940a182f5178e 0x604366814701c2 0x82604080150daa 0xc742eb83e704b1) (w 0xbd4318841b082e 0x1b5407080250286 0x25f212cc2d1002a 0xcf62a682f388b6)) (q (w 0x302c0de81491439 0xb3c12c8947067a 0x1b340a3820905a2 0x1ae417a80810302) (w 0x1af400a86d5004a 0x31fc226821e8103 0x14fc18183010812 0x205436b80c11926))) (q (q (w 0x1b5404081bf1b9a 0xbfc182834f002a 0x303a00ac0250b02 0x9602183210866) (w 0x13c2040c55b1661 0x6a20a3c5590622 0xc342e7414987de 0x15c40fd4181849a)) (q (w 0x6a64308aa30f86 0x6f626385df0ef6 0x1bd40fdcda11241 0x131c0ae81a88413) (w 0xd4c2e084f10bbe 0x5243bd87a506ae 0x6043dd84630622 0x6a6218838906fa))))) (q (q (q (q (w 0x1ec37a8da116e9 0x5242f280c1037a 0x6043dd84630622 0x1ee218838906fa) (w 0x13bc0d5815d132d 0xe2418887a500f6 0x48a03dc1a90862 0x2dfc3f787c31096)) (q (w 0xfcc20480b50166 0x15642b380150f76 0x29c1c5807300e2 0x1dec09d824b07aa) (w 0x10c423183110292 0xf4c2ac81808167 0x118c03d838a816b 0x3374104407b8622))) (q (q (w 0x1e94190835700f6 0x118c18881490ef6 0x1ee21880b50f76 0x2cc3d283210411) (w 0x1eec03d85630e1a 0xc440a4877b016a 0x373421887a508c6 0x118c18881490ef6)) (q (w 0x2b8a03dc4310f4a 0x27344e840b3846e 0x2d612a82610516 0xc440a48bab0ef5) (w 0x606218806f08c6 0x6a632086c70c7d 0xd2c276814513dd 0x133418881810632)))) (q (q (q (w 0xc6c437418180f6 0x61c32985090d2a 0x10241f983030072 0x30407880cd018a) (w 0x58c3b1825704e2 0xc641a584ed028a 0x133418884d106ce 0x1fe5bf807e837b)) (q (w 0x1f041c5853f0862 0xc440a4877b0baa 0x82603d843108c6 0xe2427781f102d1) (w 0x6040de84cd0412 0x118c188843100f6 0xe2401784ee82d3 0xe2c29f807e805f))) (q (q (w 0x1f042668169005e 0xc440a4877b0baa 0xbe03d843108c6 0x1bd4277822d1515) (w 0x13340178cdd06f6 0x1bc1ab829d0f76 0x118c1888181037a 0x1022017c43100f6)) (q (w 0x27c37a407f8c8e 0x544b6812b025a 0x1fc1f9816709c6 0x158c38685390812) (w 0x6f41ab829d0ef6 0x1ec01784cd0302 0x118c18881490862 0x143410b89d480ff)))))) (q (q (q (q (q (w 0x11b40938053008e 0x38445a84170636 0xf941f98303010e 0x14e4204409f8256) (w 0x1f45bf87ef013e 0xd5c14e877b06a6 0x10c41538181037a 0xe2c01783150292)) (q (w 0x1ec266807f08c6 0x33746a8402f8622 0x10c41ab8181005e 0x22d427a8884805f) (w 0x12fa03dc5d701c2 0x7743c4407d88ba 0x2124321407f8f02 0x24fc50a85710bb2))) (q (q (w 0x58c468409f82f2 0x243a0a4c319099a 0x19c0934163862e 0xfbc58f4169884e) (w 0x11c025892e8303 0x77611a81d4837b 0x860118021101d 0x359a0f8c66f12bd)) (q (w 0xe5420b42098566 0x2f1464f42178832 0x251c39e8ad2843f 0x13242be86350fe2) (w 0x282c20742558bf6 0xbd61d0896884b3 0x1e3447382c504e9 0xc0e126890485ff)))) (q (q (q (w 0x4ac00c8a4d0c91 0x1ec42c282ef0d92 0xe5c106825f059a 0x404146828f0ae2) (w 0x8360bc85a50db6 0x18fc37f85e11589 0x83406b849f05ba 0x4443c1874b0606)) (q (w 0x56c0dc420d85fe 0x97e0c1804903aa 0x3a430781290b55 0x2a5c53982dd0e1e) (w 0x29cc1ad400f801e 0x6f40d7412981ae 0x1894203818307fa 0x34c2f18261002a))) (q (q (w 0x8c4239828104f2 0x61466d41bd849a 0x8c431142ff8656 0x12540c887e68607) (w 0x6460d982ad0962 0x18941c082c10bfd 0x181c2a587610fce 0xb0e16184e4855b)) (q (w 0x26c2182c1791141 0x58427843118912 0x1a1c17b4315861a 0x10ac1fa42f78916) (w 0x29d443c8210869f 0x4ec25b42118b12 0xd5609d80ea86a7 0x17446dc82030c75))))) (q (q (q (q (w 0x217c17b86870756 0x80e24583ef0856 0xbda1abcdcd0f4d 0x10ac42f86410756) (w 0xbc217bc48b07de 0x2e3c03e43598496 0xd3c34385d1080a 0x1f61f7842b10be)) (q (w 0x91425f434f8916 0x97c0d84245894a 0x44006801486b7 0x1b0c4a6800d8026) (w 0x10ac09c80118d16 0x4621580108027 0x1d2040c15d0101 0x6e40d8802b030e))) (q (q (w 0xcac2668161037e 0x15940ae84ea86bb 0xd7e0ed875882bb 0x6bc01381610a45) (w 0x2ed4586842086c3 0xdae31f86410bc2 0x183c1b6c24103b9 0x190a1b9c63f05de)) (q (w 0x6c4df43798ae2 0x35c683401b8042 0x105c10b847e86f7 0x131c48642178bfa) (w 0x42c415800c86fb 0xe1e118810b8366 0x55a1c4c1e10c3d 0x20fc40782090572)))) (q (q (q (w 0xe2e09780c68413 0x8444e083d30019 0x163c2458b690bbe 0x6c1e18cf88423) (w 0x6140134393809e 0x16211cc32b0472 0xccc0c3807101d2 0x19a4001864a80b3)) (q (w 0x22411b82228007 0x8de2cb818505be 0x1a4a16fc3811435 0xd7c4fa4327864e) (w 0x4041668378872f 0x752080c179051e 0xdec08043798d36 0x1840ac83888203))) (q (q (w 0xb740d44061943a 0x6a636287a682b3 0xca21bdc2610c21 0x242444085b3036e) (w 0x17b411683c70cae 0x3bc3308b788653 0x7c2077ca5b03f2 0x976147828d04ba)) (q (w 0x83210bc6af042d 0x35c5fc420d8c56 0x92414785710636 0x1862124c179060a) (w 0xea0f2c61d03ca 0xfbc1b5842301ae 0xcfc44585aa8077 0x1cc2c0436b8636))))))) (q (q (q (q (q (q (w 0x1184006438980e2 0x317c02984288733 0xe860738014873f 0x90411a82dd0699) (w 0x317c0258360869b 0x11c1b043a3866e 0xe7e1d18429073e 0x92c60c83e102a5)) (q (w 0x1340238361044a 0x17b4197842900a6 0x4d447d404787de 0xd1c025806b0dee) (w 0xf0c18d8067066e 0x35c5aa404b8f1a 0xfbc3c6804b0852 0x12e473834d15b6))) (q (q (w 0x12c026c3cd0f11 0x2ec133404b95b6 0xb5c1d585eb0852 0x6cc4e48855099e) (w 0x21d2029c3ef0c0e 0x4bc063884d14e2 0x18ac206878d0f66 0x12c029838d009e)) (q (w 0x12c029804d11ce 0x12c215803a8097 0x7141fe849a8077 0xfbc1c38adb034a) (w 0x5140b084e08097 0x98c31b827d055e 0x2240c6404d81a2 0x4d41cf88fb06c2)))) (q (q (q (w 0x240437b838d0496 0x10dc22b805b00d6 0x4bc42684af08be 0x17b43c687b30786) (w 0x80c1f7862b081a 0x2ee01d804f0096 0x14fc015859f0a45 0x8742d781af0362)) (q (w 0x14ec0ef86430ae2 0x34c0af82810b7e 0xe7c21480e70b02 0xfbc2f6834d0746) (w 0x1744384402b85ba 0x33f40ef41538636 0x34c0af85bd0b7e 0x54c21480e70b02))) (q (q (w 0xf0c015804710ba 0xec025820307de 0xf1c2c586e8808f 0x1fa015c2030056) (w 0xc1c2e18317055e 0x21742c085d301a6 0x11c026802b0466 0x12c10183ef0176)) (q (w 0x21cc172402b8076 0xe44480824b026a 0x2c445de88670de6 0x1ef416e812f15d6) (w 0x103401587ab0f12 0x13c02582030c56 0x4cc69a402b8076 0x214c01f83928077))))) (q (q (q (q (w 0x5c4135404793f6 0x35c3f28885059a 0xfbc2ca832d0852 0x8041cb87e88097) (w 0x18ac32185710b66 0x8043da407f85ba 0x20fc22889011b0e 0x4bc0658875109a)) (q (w 0x1fc30684bf06ce 0x18ac20683c3008e 0xac279804b0e62 0xac161804f079a) (w 0x12c473878c8097 0x12ea025c02b0586 0x9142318b0f06ee 0x168c42f87e5059a))) (q (q (w 0x35c01583ef0856 0x2402025c04b17fe 0x113422b81150eee 0x4bc42684af086e) (w 0x18ac20687b30392 0xf0c63a83c3009e 0xac34482c30096 0x77c174407f87de)) (q (w 0xb741258135046e 0x4b41e3845e8177 0xfbc03f86e900d6 0x1fe015804b0176) (w 0x1bcc3c48aeb0f79 0xac16180bb00fe 0xac025807d0096 0x3c0948b548057)))) (q (q (q (w 0x17e441e800f8c56 0xac21f82dd0c7e 0x12e015843f041a 0x1a0a03ec9cf1109) (w 0x12c015824d035a 0x1fe1ee856a8097 0x6141bc412987da 0x54e62884cd00f2)) (q (w 0x84208dc11b05ed 0x2ffc008811b0656 0x27a015c02b0096 0x1e0c3038c47158e) (w 0x14c56d404b8f1a 0x311c563887e80a7 0x12c02987a70f7a 0x12e473802b07de))) (q (q (w 0xfbc1e1812f1335 0xb0c3de40538056 0x1e32029c04b00a6 0x239c02580530586) (w 0x12c21f800e8097 0x12c21f820d070a 0xb6c20e81f0801f 0x35c0738143002e)) (q (w 0x224c0318c20802f 0x31dc526836b01b2 0x1bc1f7899b11aa 0xac206845509a2) (w 0x12e007804f025e 0x3426682a706f1 0xec403380890b72 0x14e1f78429024e)))))) (q (q (q (q (q (w 0xc3a033c04b04b1 0x1a3c2fe845311fe 0x7e432983511126 0x30c1dc83bf06d6) (w 0xfb44cd80f900c6 0x1d2c3c283ef11e2 0x8343c4806f0f1a 0x27e025802b00ce)) (q (w 0x9743c080d700a5 0x76411389b5129e 0xb8412485f90c1a 0x1e0c0808179190e) (w 0x4d416e87850c56 0x1e2411e86e900de 0x19c3c6802b041a 0x1a82080c04b001e))) (q (q (w 0x187c2fe810d0caa 0x150447f8bd9029e 0x113422380530f02 0xc1c1dc83bf022a) (w 0xc6c2e888931102 0x1d2c3c284290246 0x8f4374813505ba 0x1a2404f820d0f12)) (q (w 0x1e34007806f0202 0xfbc025802b00ce 0x5c3788288801f 0x43452280290c3e) (w 0x3dc06180c9021e 0x404344800f01ae 0x1bc1068789013e 0xfbc31580670f1a)))) (q (q (q (w 0x12c3a587850056 0x5e1b8819c801f 0xc1c07b80c11255 0x35c015889300de) (w 0x3c42f831b17fe 0x64426782ac801f 0xfbc57084690586 0xae2dc81148053)) (q (w 0x32007c49f001d 0x1c5431c404b87a2 0x15cc023405385a2 0xc9a033ca9d059e) (w 0x2b84185409f8f42 0xd40c04101834a 0xc64275411b8c66 0x50e22c87c08247))) (q (q (w 0x1d520a7c2a50be1 0x4620c0c3db053a 0x2d3c08d4119893a 0x2141f7842d156e) (w 0x1c400a411b889a 0xf7c188800c831b 0x1b3c202405580aa 0x6b615c865e834b)) (q (w 0x4bc3b187af0151 0x46c3c581b38196 0x644014876083e3 0x7c43e186070202) (w 0x52014c11b089a 0x4061f786890292 0x46c3c580290285 0x24c43fa890a8053))))) (q (q (q (q (w 0x10140d28035084e 0xfbc251844d169e 0x144201ac0290856 0xd208dc4830912) (w 0x7ba01ac029091a 0xa401a848d089a 0xd647287c08053 0x1eec097802910e9)) (q (w 0xcd451140298f16 0xd40d987c3012a 0xa6014878b04ae 0x1f0201ac043068d) (w 0xa405c809591ce 0x119408d80548053 0xcc0cf40558856 0x10b4014403382ea))) (q (q (w 0x17ba014c0290be6 0x118c00641438682 0x46e244811b02eb 0x5b60d8816d0371) (w 0x1bd46d0812d01e5 0x6460658d5681e7 0x644591814b1715 0x52e229845b06a2)) (q (w 0x6462bc847b128d 0x4de09b802f0ea9 0x67e11381731211 0x14fc091c4cd0245) (w 0x2e45aa878a834b 0xa43bd80e1012a 0x15ec04b837e812b 0x54426b85af0b6a)))) (q (q (q (w 0x54668e8a22812f 0xbb417882351339 0x7be380897c8367 0x1f120f8c0b90f81) (w 0x1df43de87a7015a 0x9042b640ad810a 0x2b20fcc1b909d6 0x254014818910ce)) (q (w 0x1e0c633876e815b 0x21401480ad0f12 0x1e3a056c12b012a 0xa4056877f1b16) (w 0xa46c58030815b 0x319c3c1420d812a 0x21410687890f1e 0x25401480ad0062))) (q (q (w 0x846035887c815b 0x2b210ec8db0efd 0x8743be40ad826a 0x2ab438987bc843b) (w 0x87404a808508ea 0xc210ec9530052 0x8de04a802918f6 0x1ba46e689e70365)) (q (w 0x8343c18237025a 0x25404280290062 0x4bc10e80ad815a 0x6cc47384148367) (w 0x196a056c095015a 0x83404287830642 0x2b404a80290062 0x362c0148518815b)))))))) (q (q (q (q (q (q (w 0xb741ac40ad815a 0xb341ac86e88367 0x337c61e812b025a 0x32c04287831b9a) (w 0x25401480ad0ede 0x2c8c32583ba815b 0x31e06380df01b6 0x2b605689170129)) (q (w 0x36e2b988711865 0x33fa018c0310ef9 0x23ca06fc6f30312 0xe140184189979a) (w 0x1dba106c0950052 0x254014820d122e 0x25411080ac8053 0x33e23a80ce841b))) (q (q (w 0x832039c0730319 0x63609780cb11e2 0x25404280a30f05 0x8340148dcd015a) (w 0x2b44738356815b 0x2540428029031a 0x1c2c00a4029841a 0x2b61688156812b)) (q (w 0x2fc32580350519 0x11c1688673139e 0x13c12b80670786 0x6c03380ac806b) (w 0x2240ea4067808e 0x39c0228135024e 0x1fbc45181010de6 0x13b40ae83070232)))) (q (q (q (w 0x1e8c3bc8319099a 0x1160a2873100ce 0x112054c12f0151 0x11612b827103c2) (w 0x3341e1835f0069 0x32c0224035818a 0xd7c0338270808b 0x1ef401ac3c3006a)) (q (w 0x11612b80450f66 0xe5c29f82010b69 0x11c18c84cd09d6 0x1ea43db80070786) (w 0x38c67740ad8f7e 0x12d45f4852681c7 0x1b4c00080210bba 0x19e410480670d46))) (q (q (w 0x38c3988673038e 0x9c42fd80e50cb2 0x10c041400184ae 0x192c4e780bf051a) (w 0x13c39886730d22 0x406680c50043 0x19642fd82b301ca 0x95c05680e3008a)) (q (w 0x1e743c980348003 0x612b80010f2e 0x96c059815d03a9 0x10a408180b1157e) (w 0x1ba407383ff026a 0x4644ab8101007a 0x13ac2768381060e 0x9c43b7814507de))))) (q (q (q (q (w 0xc643c4825719de 0x32c3c184cd0292 0x2a2000c0010f02 0x73403e4035809e) (w 0x11606580348087 0x80460c40678e62 0xf0c02383970e2a 0x11e39880670f7e)) (q (w 0x10e02780430ce5 0x1ed466685430fed 0xa840298a2d087a 0x78402782b10086) (w 0x33bc136827112ee 0x1e3c3c280cb04ae 0x1fa400080470f12 0x1c545338c188003))) (q (q (w 0x27ec3288d628087 0x1fa41af89f5007e 0x1efc1e1801b0086 0x6e398804f00ce) (w 0x31458081e3109d 0x95c435826f003e 0x18041f5401f809e 0x26c40b89770992)) (q (w 0x8bc1dc83bf0b62 0x5fc02781cb02f6 0x81c327867b0ce6 0x239c2b98a9d04ae) (w 0x81c0278673111e 0x15cc54e817f04ae 0x10e0ed8d3c807f 0x81c54e801f007e)))) (q (q (q (w 0x1e243c787850ae6 0x600082570036 0x6e0328023137d 0x256c16082c90385) (w 0x11e53082ca803f 0x364400040538e62 0x374338898880cf 0x237441f880f01b2)) (q (w 0x3dc06589ab04ae 0x1e140378a610196 0x6033878f0002 0x19e11383f9198d) (w 0x31a03ec49d0465 0x32c5aa80fb00ca 0x36fc3be4083913e 0xa443a844d001e))) (q (q (w 0x4bc39880010106 0x20c1d687788107 0xe140148001001e 0x3841f6823e8107) (w 0x1dbc3a5825719de 0x2ba204dc029001e 0x106c1dc83bf07ce 0x8140128347116a)) (q (w 0x30f406280f1110a 0x18ac04d8cef01c2 0x1dbc3a587850f12 0x20c0148001001e) (w 0xc741dc8880804b 0x2a60a5846a8137 0x103c3c6874b0f0a 0x3c3b780250136)))))) (q (q (q (q (q (w 0xa404187890002 0xf9c155821e804b 0x22d43e986bb063e 0xc840708c3d00f6) (w 0x1dbc207878d015b 0x1e243c2874b001e 0x20c00080250052 0x30ac45e81748003)) (q (w 0x1bdc2d180258276 0xfbc21580b90f4e 0x10ac40088ea8107 0x123401e40b187de) (w 0x3c404b880e8167 0xd0c1458347059e 0x217c3cd80d70636 0x300c246810112c6))) (q (q (w 0x95c05c87c50f4e 0xf1c04140978856 0x2c40008097076a 0x2e43be40978002) (w 0x25e00080970163 0x205fc0b90f65 0xc6c49740c58172 0xc1c07b889301ae)) (q (w 0x10ac38389370182 0xc6c49640c780de 0x3761da8bc11102 0xca437b842b0106) (w 0x25c01487a70efa 0x239c0628001017e 0x14bc1f887b68107 0xefc26c883a812f)))) (q (q (q (w 0xb416882a10772 0x4742258272818b 0xfc2b980430196 0x2e43e2403f8106) (w 0x239c000803f0087 0x10c5308374807f 0x239c01f80830002 0x1edc1f880be807f)) (q (w 0xfe000803f0a5e 0xa40078c910ef9 0x1dcc01f800111ce 0x10e014803f001e) (w 0x1df441c82af107d 0x1b9a041c029001e 0x35c07b806b06b2 0xb745be8bcd1046))) (q (q (w 0x13cc014800f0272 0x6b415d806881c7 0x1dd4000808301c6 0x10c01f800f0e8e) (w 0x33bc01fc0cb0052 0x1a601f88150087 0x1a400282470f89 0x2a2041c029007e)) (q (w 0x25c054c09b14c2 0x2dac056409799de 0x2b6190883101c2 0x404184a3012e) (w 0x2cf41a24083807e 0x20a04bc3af0d42 0x1fb40d940838196 0x38e01480050946))))) (q (q (q (w 0x1bda072c5710531 0x141908b4301c6 0x40348c490052 0x1a6065803f0106) (w 0x20e51b83c70ddd 0x2772021c0cb0085 0x23c405487570226 0x1403480430196)) (q (w 0x1a2021c03f0052 0x10c00084a3015a 0x1a2400a403f807e 0x2e447387bc8087) (w 0x1e0a000c03f0002 0x114374403f808a 0x118402589ea80d3 0x4d452b8cd50fde))) (q (q (w 0xabc126832b02de 0x12c022878c8097 0x12e41f81cb00d2 0x1a609983c50115) (w 0x401f80cb0095 0x12e05187a6807f 0x22e2d280130cd9 0x1dca01fc001007e)) (q (w 0x1be2051c7a9001e 0x3c3e281cb003e 0xfc2d2819b0052 0x7c098403f8002) (w 0x3201fc03f0f66 0x3c3be40a9853a 0xad8f8a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966133),(1,119989651124392436487471108),(2,16979533911),(3,17047003262),(5,1135024762164027444),(6,14631420108),(7,17114521721),(8,132506252402848),(9,16175079639),(10,9798992004),(11,33853944704247191293968392),(12,2147663877),(13,62128916832261),(14,37936372719621),(15,2072721),(16,4868025922202849150974901017001988),(18,8302007728900270571665),(19,1044931881714384936),(20,983093),(21,8449599697538193670292),(22,572019281995890735),(23,1031448024290271352),(24,136903559970902),(25,572013780679335944),(26,69826102698004),(29,6509723665),(30,1040453574210543748),(31,558502434658754600),(33,8523395679382683140228),(34,69826102698037),(35,69826102698025),(37,8892366595145679552565),(38,67705269804188986662879272),(39,67),(40,314474553042897657139131244610),(41,131949918953513),(42,1139543212245655767),(43,1148550411634647175),(44,1040449721154461736),(46,47831507533831),(48,170159960956072910154040706893463100211204),(49,2751725573),(51,4686022496002326732808),(52,968389375115272200),(54,1117018609252900881),(56,79723788034088),(57,80274080735272),(59,75325540171817),(60,1085494519158644788),(61,56631493320757),(62,118211594543239),(63,222655534071814),(64,1085494519158644776),(65,9664602219),(66,2040039),(69,132506251345960),(70,572019281996005417),(72,69823103926602493841539094),(74,1026939472229482628),(75,17614299407966004568997291295697338372),(77,62128246087721),(78,136905372770520),(79,168798831569546042090781371160463501901870),(80,6509740049),(81,1035897191648772182),(82,9150548896857805537302),(84,1085494519159013582),(86,1134976383652405334),(87,32040039488516880866050069),(88,123709420437590),(89,1040455223477985412),(90,6936782004018752159766),(91,314468810091717037654871810066),(92,2072801),(93,1148544908303695912),(94,67103352950386161659199511),(95,15100510315),(98,314470926044064370268937142319),(99,139103322169385),(103,572013784035155990),(104,10000425012),(105,10000310324),(106,1416241616946128259159331978041594020624482310),(109,4686036006804967317574),(110,623989789847146810111343689769),(111,1080943082923106374),(114,17114603631),(117,855779047694802996),(119,30225580694793182190428181),(121,1116971880478326804),(126,1013430327178879126),(128,8523427208428700975144),(133,77078356133924276696441020),(136,1148550411634606176),(138,120960709066900),(139,68726724763669),(140,125909048418501),(141,1031448024693031127),(144,986406527840714899),(145,1062976521021718568),(148,27179630624),(155,614087478790738287220828864614),(158,6308945958),(159,140203907088436),(160,15091224629179664637984),(161,9187559539077065408553),(163,1085495068914720932),(164,127008962027560),(167,16711983144),(168,9408979024649790128248),(169,77077913371533559988650024),(170,10773132750418941878293),(172,140203236507820),(173,95118829191208),(175,90718635196456),(176,125905154768936),(177,1031443076353261701),(178,125905692565556),(179,125905155432500),(180,69521425955105634350530710),(181,1026915284114505769),(182,8560325174884228694056),(189,279807698249605407915045617680),(190,139100167503924),(191,7382818823),(192,74962293187207959471120504),(193,96218475716648),(194,127005338427432),(195,127004801294376),(196,72544367756494956485935127),(197,2555860939762476887834575279505412),(199,2555860942179922658157416654684178),(200,572025879736803407),(201,69826572460119),(202,572025873629356040),(203,125351506649129),(204,1013430327178879111),(205,117656200806486),(207,7583686697),(208,2535578531065519451496867065626632),(209,1044962115666501694),(210,1040457419010711592),(211,118761685901447),(212,1135033558256451625),(213,128104984256552),(215,792724804889280552),(216,1044931881714614312),(218,1044926384022028328),(219,1117024664621449257),(220,1044931881580167208),(221,74962182511230067832856615),(222,9335137987015735672872),(223,8892362092100639424552),(224,5369266217),(226,1148557008502423604),(228,1134989028707237940),(229,434193),(230,262474118076930293647676858374),(232,68727060832288),(233,8389533793),(234,12483674284),(238,102266461061160),(239,12685000756),(242,68727664771117),(243,9150242665829321605160),(244,1148555909729329329),(245,563012083211083824),(246,1062975421308510260),(247,69219341984054532411203676),(248,136354542354552),(249,68726255362056),(250,69823015378970),(251,34156065568772145859969028),(252,5111761501465225093726586990034984),(253,9150233644884560494609),(255,124807187431476),(257,1148544363917926452),(261,72845455315073572302602373),(263,16175079476),(264,508963389251969041),(265,1143993478646046817),(266,90169886793780),(267,970583076575296010303868387350),(272,16712081448),(276,995409879542931508),(280,16980090932),(281,999917328870793351),(282,11879702568),(284,1085494515534463016),(285,136904567357480),(288,11879686184),(289,68727664648261),(290,9408920468511134417086),(291,8523669591),(293,11879456808),(294,16174686248),(295,132503030603816),(297,14647106643979600658450),(298,21104029996760417836154294109888528428),(302,4649056913427028819990),(303,70124560519169264784408616),(304,12550823988),(305,12013690932),(306,1117015317967151224),(308,8449455543861774262324),(314,140203907539116),(315,9408924972660920402007),(316,103366039732276),(317,103366039601204),(318,97867541938228),(319,846774597487591476),(320,103365100077108),(329,38388006967750141965844546),(330,4094124054),(331,122609976574048),(332,17114710241),(333,9408924972660919164967),(335,5838807047),(337,936860885363859508),(338,136904835899432),(340,124258908332187),(347,563017030543646797),(351,12685107252),(354,12684992564),(355,76776087785532471915823172),(357,572015433302425641),(361,9335083949869669654580),(367,1135039063399112893),(368,56628070391816),(369,1148544363917926534),(371,69825901404207),(377,69827377856589),(378,1085497266461532336),(380,8560320693825529217076),(381,277332120254960645426268094510),(382,1148550411634647254),(383,1085494518957334568),(384,109411205955716),(385,139105000063028),(386,60480052248617),(388,53332153065504),(390,132506789388328),(391,1459221259950268420),(394,8892393618947298459688),(396,128108608659496),(404,8855477553422544478225),(405,132506789404712),(408,8892267504412428337297),(412,1117024664621465641),(414,69827377799245),(416,1080992019110461481),(420,563017031214538760),(421,8560320698773867495464),(423,9408920468511134507060),(424,15053020595190753755202),(425,140202833223732),(426,1013414381374021684),(427,1135033558256771113),(429,70124560519167615516966952),(430,72846304058964542944084008),(433,69276145549399),(434,1000293939306824141793743487026),(436,68010268644528310065274940),(438,12483698728),(439,38388006967750141831471170),(441,9408839381175369990184),(442,4685950432912005832745),(445,1017933926738911284),(446,1044961018638082147),(452,1080944184649654312),(453,7584096333),(455,712721),(460,139103053660364),(461,2576175536713659888931101622157374),(462,69826572378191),(464,118207634522244),(465,614090803521155618943298601000),(467,572019281996062765),(470,1080932088410931287),(480,110621398517234025747955790),(493,1085494519158989007),(497,125358822285364),(500,1117016417478754424),(502,262151),(517,1076429038002413616),(520,1013423728363749521),(522,138555176222816),(527,10000015447),(530,1040449725517127830),(540,68177841971287),(544,65289927304959721205997600),(545,9150665990447714500640),(548,968389376189669417),(554,1026874047126208553),(567,53332421566486),(569,103365100068916),(576,563012082002927676),(578,252565762797351157964002607108),(583,999903580948406414),(592,33854018585804027250196524),(595,8523595835),(603,140198471147572),(606,130306959990909),(609,124807187562548),(613,216060880781411),(621,69827377766487),(622,139104396026033),(623,127558717841460),(628,69827377618952),(636,130300651741281),(641,6510272520),(650,1144040757645729833),(662,572019281995571222),(677,140204712886324),(680,3557064723),(681,72544109497576520995094580),(682,13429788191944442740780),(705,13503521126143398363182),(709,1187892),(716,56630687809558),(717,125351036878864),(720,1139548160517578940),(721,8523409190731657134287),(731,131948911951888),(732,125908712800453),(734,8117513251717976735796),(739,139104999931956),(744,109411407282228),(769,584376917884796147473044504628),(790,2662693),(791,37783101304556012197044290),(795,12617670708),(802,1751936540138848260),(804,1769950938648330244),(806,1085491219751608480),(807,1751958533056086060),(808,1823994134176776196),(814,21104030014092484674631916113218715694),(817,123709823836368),(822,1013427571419430952),(823,1769972931565568044),(826,14499618272979467206722),(827,1819512527466643500),(828,1842030525603495980),(831,68725852823612),(832,1085494518219399313),(834,7895855044022208110630),(836,1040453574143393927),(838,7584096350),(844,69827377619015),(846,69827377242133),(847,14942340130748496445506),(848,14610298737421724516418),(850,15101255703),(852,2271892347914856037619194541916176),(854,3285359),(856,56629546967087),(857,9999556640),(858,3318111),(861,67625804152854),(878,8560329651540451844118),(888,262463237744544753136515039236),(893,1044962115666698327),(898,90169886015539),(908,5838807072),(914,68726725271643),(920,16107004001),(934,5838905385),(937,56080931921960),(946,1116972980930379896),(950,47833453936662),(976,62129789599789),(996,69827377741886),(998,17113604183),(1000,18777495616066588343973959022728495108),(1001,56631157776406),(1002,572025879736737840),(1003,572024230469492798),(1013,572025878931587117),(1014,138549270642784),(1015,1564844),(1018,136350247354464),(1019,262472306053458114634320543810),(1032,1139543212245614780),(1033,139104060145843),(1034,5838807060),(1042,8855473039376483336224),(1046,68725986926624),(1047,1139543211641512124),(1048,7181492294),(1050,9335052421375286984858),(1053,572019281996005438),(1055,4026966036),(1057,69827377725500),(1062,62128917299232),(1072,572019281996038231),(1073,563017031214809165),(1080,495452589698629695),(1082,62128917282848),(1087,62128917102633),(1088,5369282601),(1091,69825498636358),(1092,2150170654704944627616123445100548),(1094,7181492262),(1097,4698177577),(1113,5839044670),(1114,5839142982),(1117,104466222547089),(1119,4686036006805168758850),(1123,139104395952301),(1125,68726255394893),(1128,1044961022799282309),(1130,2751725590),(1132,55528894357545),(1134,55528894308372),(1139,1024053),(1144,2751725588),(1147,55528894308390),(1152,311992929939422362203222278210),(1156,3221561382),(1159,118761685811348),(1163,2040033),(1164,495452589698629654),(1167,16711950551),(1169,222655533981702),(1174,1013430327178879174),(1178,17114808545),(1180,60480052568102),(1183,60480052314153),(1187,69827377872990),(1188,16174776480),(1198,1144032512986611838),(1201,123709958054038),(1202,999917328870719511),(1203,1139548160853319868),(1205,1080981565830127687),(1206,1044962122310688903),(1207,572025879736934494),(1214,69827377856604),(1215,1085494519158849702),(1219,936845489248206983),(1222,572019282331623472),(1226,56631627382820),(1229,8191322758101015535648),(1232,69827377872958),(1233,1139547059999326328),(1250,2040023),(1255,218257487486980),(1257,572019281996062761),(1259,1139540462862303411),(1262,16912310332),(1264,572025879736918076),(1265,60480052568105),(1268,7584178224),(1275,69825498669088),(1290,56631426072617),(1291,56631627399209),(1293,1135039063399170237),(1294,3221561380),(1298,1117015317564457080),(1300,572019281996062790),(1305,130299712094288),(1307,7584178256),(1309,1117010915222388856),(1314,8389361723),(1318,2751725575),(1321,486444287844851717),(1322,314470623812366244741155962896),(1323,132503903371409),(1328,548905),(1329,6912925715),(1334,56631426277455),(1342,262470492037476332790708486148),(1351,999917878962077719),(1352,8191322758106854899847),(1354,463926289976598566),(1358,8523726907),(1362,1139543212245352635),(1365,60480052568151),(1367,1026940575633998021),(1368,8412697201091672653972),(1378,999917328870326343),(1382,5838635016),(1396,311992929976338370547801489474),(1397,8389402641),(1398,563017031214735457),(1400,68726255534157),(1407,56629009989679),(1409,98414478770258),(1412,56630687973398),(1413,68725651431484),(1416,8389402718),(1422,62128917282833),(1430,572025879736918108),(1440,104466222629009),(1441,7583875089),(1444,712771),(1447,120960776290437),(1450,6509994006),(1468,88255274414892394825711620),(1471,140202833838288),(1475,140204712960191),(1480,314468809833471633322033012780),(1482,999917878962176135),(1487,1476534280),(1488,9335137996365948010660),(1497,55531847393350),(1502,6510190624),(1506,563017031214538822),(1519,5838544903),(1524,1801492083522560018),(1525,999917878961823879),(1527,12752224305),(1529,140203706007647),(1534,572025879535558743),(1535,140202833797270),(1544,262463237744553761983627837444),(1547,76775645027646455489872070),(1551,60480052051990),(1557,1013430876867526816),(1559,119687567288493311217205314),(1561,572025879736934462),(1564,180241),(1565,55531914207237),(1566,5838979125),(1567,454892702644117512),(1576,1148550411634647206),(1577,279807395833728110513388732462),(1585,69827377856572),(1590,860257356205662311),(1593,463926292795170823),(1594,8389402704),(1599,1148550411634647238),(1603,6912548900),(1609,1085497268072390852),(1612,16912310364),(1615,2150173131189928839054456693186604),(1636,6509895702),(1637,6510272553),(1641,103364830945329),(1642,1139543211641372832),(1651,9150337241971252297848),(1658,62129319985199),(1659,172884213794315999365151217887529065201710),(1670,1148554259522584696),(1678,140204712779966),(1690,2147647505),(1708,8191286718314249896081),(1710,1139536614974398628),(1711,62129789829197),(1713,1819512527668027438),(1716,1044962115666583639),(1718,69825095983126),(1726,1139543212379906212),(1728,55529364168745),(1729,1148557009844928632),(1735,3557105696),(1736,6509994025),(1739,6510272532),(1744,136349106503689),(1765,6912925734),(1766,6912925737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743026 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x364401fc753007d 0x38c025878281c7 0xc6c4bf404b8002 0xc1c0ce889302e2) (w 0x155c6be8c93028a 0x76c60840e380de 0x154406680ed052a 0x23646c08c3f02ee)) (q (w 0x1e0447b814d11ba 0x1bc5308d911b1e 0x4071803f032e 0x2c2025c04b007e) (w 0x12e01f804b018e 0x12c01f8d910f19 0x4025877d0026 0x12c3a6803e8097))) (q (q (w 0x2ff43c2403f91ce 0x1ac034404b8a62 0x1dbc007878e80d3 0x72c00f86e8818f) (w 0x2d52022c0450f1a 0x1e1431a84fb050e 0x11429a85310a66 0x22c0004045807e)) (q (w 0x2bfc6b14045808a 0x194409a82ef059a 0x95c41f80d9055e 0x17c03287b70ed6) (w 0xec07a80fb0df2 0x2e43c780cb025e 0x2b40cd824d001e 0xfc00085a5008a)))) (q (q (q (w 0x1e3a01dc8e70052 0x3c3db40458022 0x143c6405f8eea 0xc845d9818a8117) (w 0xf9c536818e819b 0x22d43e989190d62 0xc840708c3d00f6 0x2d242d2824714c6)) (q (w 0xee01f80010076 0x1ee0bc888d06e9 0x1ea076c60108f9 0x3644022407b94c2) (w 0x23c4095819b001e 0x401485a500f6 0x1772000c03b007e 0x32c000402997d2))) (q (q (w 0x601f803b1b9a 0xa201dc4690731 0x2c43b740298996 0x3c05c878e807f) (w 0x1dc2022c0ad007e 0x1efa03dc79d001e 0x3562065c779001e 0x10e43ba40f1893a)) (q (w 0x2fe05f87848207 0xdea089c005007d 0x6fc2dc81d50002 0x133403c83db05fe) (w 0xfcc180411d8002 0x15c63f814902a6 0x85400a40578002 0x6c40dc80490392))))) (q (q (q (q (w 0x584186824d09be 0xb404f41318002 0x4bc1e189f70716 0x724134402d8ae6) (w 0x30ac37b80e90452 0x1fbc1da83c702d2 0x123421581d70f42 0xefc2aa409f8002)) (q (w 0x4b4117817b131a 0x193c03f867d0d7e 0x31404f86770cde 0x2a74016878d0fda) (w 0x1344279857302fe 0x1df405687b30ece 0x52016c1310f7a 0x286c0fc863712da))) (q (q (w 0x48c0a4834b0702 0x58404fc4cd0632 0xb43d340c58002 0xb2a016c131018a) (w 0x1e32098c7b30ece 0x2b43be81310026 0x6c0104133805a 0x6a43c68c870456)) (q (w 0xc6c16884270856 0x35c06c828308da 0x23454e893f060a 0x1ef427985730a5a) (w 0x168c06e80248037 0x1bdc098878d0856 0x1ef400d87a700da 0x2b42f684d10266)))) (q (q (q (w 0x6e016877d07de 0x4010c40d0015 0x4010801a804b 0x189c200827e8037) (w 0x177c2f382310002 0x155c18a830d1742 0xb6000802182c2 0x8c414080c10069)) (q (w 0x2b600081610e62 0xffc1d182d303b9 0x3a45ca82330852 0x35741f785ed052e) (w 0x5413c82610986 0x8c4239828101a6 0x6d206ec00102c2 0x4c618c818712da))) (q (q (w 0xa04069801501ba 0x58411884730986 0x6c01680ad0002 0x35c54881ae815b) (w 0x3d4125838908da 0x4bc37c8015109a 0xa0403480c101a6 0x32c022823108e6)) (q (w 0x6c002802d015a 0x400783ef02c2 0x4010801a805b 0x1dfc226854a8043) (w 0x304097803510ea 0x1de408982310502 0x58400d80050042 0x86000802d0206)))))) (q (q (q (q (q (w 0xfbc18b81190085 0x3c434483a0805b 0xff40d34043893a 0x34406980150076) (w 0xaa408340ad8002 0xb2a06ec11f092e 0x180c0a28c870f3e 0x20444b388130bbe)) (q (w 0x42ab8a610462 0x23c407788d4823f 0x5e4097800114c2 0x134408f87a90267) (w 0x84007801b01c6 0x35c048827e823f 0xec02180f102ce 0x10e00083ef022a))) (q (q (w 0x222206ec08701b9 0x213443a8041072a 0x18c5de88f111aa 0x14c065887f025e) (w 0x6c002811f0e62 0x180a020c02114c2 0x259c40986290bbe 0x155c64381450462)) (q (w 0x15407187830002 0x14e00d80210082 0x11cc09380870aa5 0x35c23682cd098e) (w 0xce418284fb028a 0x5e4643852d011a 0x42f684f30ae6 0x224c0738ac480ab)))) (q (q (q (w 0xfbc1838119005a 0x35c06e8688810f 0x34406980f7002a 0x37600083ef0182) (w 0x10c08a832d0075 0x21c16987ef01ba 0x4d402a8783099a 0x8c43c4806d0dd2)) (q (w 0x1bc00d85ed0172 0x402980410042 0x6c0028041008a 0x10e3a382ca8083) (w 0x843a381030595 0x8600d80050082 0x152c5c38d1d0075 0x6c00280210efe))) (q (q (w 0x10401f80010082 0x6f200dc01b000a 0x28cc4eb40218002 0x40b0823104f2) (w 0x1ef40978440807f 0x8ec20a83ef013a 0x10600d87c1085a 0x58a029c42d0475)) (q (w 0x2b401f405581a6 0x1e9408587c30ae6 0xa0401087bb0786 0x40b0823100a6) (w 0xa0406987650262 0x6c11884730986 0x402981610082 0xfc05c878a807f))))) (q (q (q (q (w 0xfe020801b00a6 0x172c1328a3b0851 0x180c0b281d50b26 0xec2ef82f503da) (w 0x204455283031026 0x8c41f7855709ba 0x289421440538002 0x179c2a98d5d01d2)) (q (w 0x9fa056c00107de 0x51423980ad0d66 0x8c443f831b190e 0x14c3dd87a50672) (w 0x10401f80b90f16 0x1e2c09780010036 0x2b600d80410172 0x24c37a81350249))) (q (q (w 0x1fbc0ea8b1d020e 0xb4c22684610076 0xb451282610812 0xfbc2398d5d04fe) (w 0x133405c878b0462 0x268c01540938002 0x20d4082802c8057 0x268c0158115092e)) (q (w 0x24c0b38a3b084a 0x1eec359800107de 0x1e2c056812f00a6 0x6c020803f0172) (w 0x107c140402b938a 0x2e43c5823102c2 0x2e43c58ccb0002 0xac00d87c10ef6)))) (q (q (q (w 0x209419088868037 0x1e0a016c475025e 0x37340a7403f9b9a 0x10600d802b0062) (w 0x4bc07088d5029d 0xc448b80410f06 0x6e015801b010a 0x482015c001041d)) (q (w 0x121c054403184c6 0x15cc1b740418922 0xb7c2764053809e 0x6c30a83190246) (w 0x77a049c00102c2 0x59c46840a9846a 0xd540ac40ad8002 0xcc2071c49305ba))) (q (q (w 0x31d403a83b5026a 0x34413e40f18306 0x60c00a810584c6 0x93426f81b102da) (w 0x41e0008161061a 0x6c0838aeb0b6d 0x49a085c00109e6 0x1d400a813501ce)) (q (w 0x6e40c1821b0432 0x93426f81b102da 0x1e241868147052e 0x427981610216) (w 0x5b407881b88217 0x51c12684df0362 0x42c3b78779061a 0x400d816109e6))))))) (q (q (q (q (q (q (w 0x41e08e810681e3 0x185408380c50f45 0x48a083c0f10036 0x41c3b7877309f2) (w 0x400d816101e2 0xed4151847281e3 0x5b40c18c75002a 0x1be412784df0362)) (q (w 0xfbc007811d00d2 0xc340a380c70036 0x40b080f10196 0x6a034c0f10336) (w 0x248c69a40f183a6 0x162c33b86e9025a 0xb440bf82930a92 0x13c6198573059e))) (q (q (w 0x402083c0010f0a 0xd2c1c08473052e 0x133418c81230126 0x58407881070f06) (w 0x24e00085a50036 0x6c04981d30edd 0x74c063409380d2 0x1a600d80690126)) (q (w 0x38402780cf00a1 0xabc45d835c80a3 0x14fc3f78c63049a 0x91c3c181230102) (w 0x58402580510f12 0x1c12025c0010036 0x5c4566828d0182 0x9340dc81b100b6)))) (q (q (q (w 0x40708161061a 0xc241f68a7c80a3 0x4bc6cb80c9105a 0x13c23780510f56) (w 0x20603480e10036 0x1e2402b83630f05 0x1a402580810f1e 0x30c5ef87d08097)) (q (w 0x365c06480f91932 0x185409784590716 0x6c02bc0e1009e 0x1e0a040c04b00d2) (w 0x6bc18c81711b96 0x1ba412583890372 0x1694040804d1872 0x6c03480e10096))) (q (q (w 0x152025c00102c2 0x39c00a804d8002 0x10ac2468b9512c6 0x12c336805587de) (w 0x405a827880d3 0x318c0d287a28103 0x40b0801b048e 0x24c25b87be8127)) (q (w 0x1bcc09d8081055e 0x1a407080511872 0x146000804b02c2 0x8d4120826103a9) (w 0x19fc15782e904f2 0x4b411787d5193e 0x19bc03f867d0256 0x13c14985490cee))))) (q (q (q (q (w 0x218c16882cf059a 0x202034c0010bf6 0x13ec1578139050e 0x1a429989dd0106) (w 0x30cc2b9896f02fe 0x128c00d81610c2a 0x1543b940938002 0x6c30a8093018a)) (q (w 0x25744b140558b4a 0x24e215848d009a 0x2a417640b5801e 0x2d43bf82dd05e2) (w 0x15600080550272 0x1bb2054c3190df5 0x2a405ac0010b16 0x4e415780808153))) (q (q (w 0x2a41b789dd0106 0x13c30a82471872 0x6c02a80e102c2 0x185404f40838002) (w 0x169404fc1610036 0x15d457440a98002 0x21c435d8bc507ce 0x1f4c2cc8b091062)) (q (w 0x33e070804f0642 0x33c3d483530dd9 0x38404180a91872 0x12c251805100aa) (w 0x1d2025c0010036 0x86c51d8a25091e 0x6e40e782d904be 0x9340b681b109be)))) (q (q (q (w 0x58418681470096 0x1463dd8001023a 0x6c3c581d30096 0x1443bd40558096) (w 0x28ec5ff40518096 0x28ec0b440758f86 0x128c16687f5091a 0x80c3e18c330107)) (q (w 0x1442d280c50f4a 0x1dec02a842b009a 0x4025801b0c2a 0x156000810480a3) (w 0x137c0dc8ce70361 0x58402a830d049a 0x368407c40a98002 0x15c45f987c2818b))) (q (q (w 0x246406d80a5059a 0x10343d283210eda 0x404f40a581c2 0x14405487bb014a) (w 0xa2025c01b0096 0x1f242c186c90d5a 0xa62fd84e91342 0xa140bc81730146)) (q (w 0x3e405580ef050e 0x4037804f11e2 0x22340ec8a5480a3 0x5e464382e10066) (w 0x18b4187403380de 0x704011824316f2 0x321c17080330132 0x42fd806f02f2)))))) (q (q (q (q (q (w 0x1dcc00887828047 0x66c00880c68133 0x4bc09680990066 0x6c26880510256) (w 0x1c04384ec8133 0x3144014819b013f 0x5c40b98287050a 0x23c407c80ab01de)) (q (w 0x1bc00d804f09a2 0x26428784cd09e6 0x12f408a40298002 0x1fbc04380dd1926) (w 0x1334037801b0dd2 0x46008800100f2 0x10452b82af06d1 0x1dbc37383d90fde))) (q (q (w 0x6c097812d0022 0x46000812b00f2 0x440cd800f013d 0x264266850f0052) (w 0x1e8c01180508023 0x1eac02340238196 0x10ac02680b28053 0x1de401180290f12)) (q (w 0x6c26880110196 0x8e03f83648023 0x1e7c4d087c9015e 0x3bc0bc8287050a) (w 0x13c1f688f101f2 0x1bc2fd834909d2 0x4409780298002 0x13ea020c4d10036)))) (q (q (q (w 0x22340a2829306fa 0x13c0bc8c870ae6 0x1a7435280f6808f 0x134401480410f06) (w 0x6c008804700de 0x169419c80470ee6 0xa602580110036 0x1fdc4cd85a70e49)) (q (w 0x26843e4853108da 0x23c407c80ef050e 0x17ec1a484e9009e 0x46a020c00100de) (w 0x11e215896301fa 0x29142d6801d00c1 0x220408a844d12fa 0x1a2418d85d11126))) (q (q (w 0x1bc2fd80670852 0x25f2028c00107de 0x197448484530b52 0x1f244a384a7050e) (w 0x1e14043805108da 0x3dc06b80d9008e 0xfbc22480410d3a 0x19c274804f09a2)) (q (w 0x4403785fb0692 0x1dd402140418036 0xe6c21d80228087 0xa1c14289a10f92) (w 0xfb447880f901de 0x1bc2fd8349009e 0x740e040238002 0xad42d385a900c2))))) (q (q (q (q (w 0xe6c33f8725086e 0x19c02789a10f92 0x403785fb0692 0x5142dc81ee803b) (w 0x19740ce843508a6 0xb3416782870822 0x3dc06b80d9003a 0x10c3b780230d3a)) (q (w 0x133402087750dce 0x13a403383490052 0x1bc02784d10bf6 0x12c008801b00da) (w 0x3c404980c6803b 0x740258011001e 0xa6424981888047 0x31c09d825d05ba))) (q (q (w 0xb840ec822701e2 0x16940518179190e 0x743bf805f00de 0x4403680230dce) (w 0x38c06340298096 0x1dfc373802903a6 0x44036801d0046 0x46000804b0036)) (q (w 0x7607081951599 0xa600d802380de 0x12a020c54705e5 0x12a014c0110052) (w 0x10e00880e11992 0x192430e8b0b042d 0x30c064810f021a 0xa7c40a80f90086)))) (q (q (q (w 0x384025804f00de 0x46014801b0022 0xa602584d10265 0x10a42e880310029) (w 0x2b424b8a3b0d12 0x13341f7850f0302 0x116409784430002 0x1dec01487a50036)) (q (w 0x1f5c3dd40298022 0x10ac2fd80830026 0x13400d807509e6 0x1dec014878b0856) (w 0x174449640138022 0xfa409b84050332 0x10ac00987a50b46 0x1dec1f780290f16))) (q (q (w 0x295a009c0010022 0x30e437a83d90546 0x1fbc6b4878b01c2 0x37343d2850f00f2) (w 0x4008804b0026 0xa4017864c8053 0x143c6b4878b0fea 0x4c0258dcd0f4a)) (q (w 0xbf43e140298022 0x37343d2840d0052 0xa6008804b0026 0xc602587190025) (w 0x19143478481061d 0x30c064810f021a 0x7044408323102a 0x35b404b4043809e)))))))) (q (q (q (q (q (q (q (w 0xefc40a80c30192 0x13c26880310086 0x1eec037839d0f5e 0x384025801b0052) (w 0x91200dc0110026 0x1e2c68682dd005e 0x6c3e18031025e 0x4c6e687a50052)) (q (w 0xd4a008c04b0022 0x12400a40138002 0x1540dc81b109be 0x40b0830d049a) (w 0x44216809c8037 0x10c4099876e8053 0x6c01487730bee 0x4404284d10a36))) (q (q (w 0x77c11a835a8037 0x542fa82f9057e 0x584152805509be 0x42014c0010022) (w 0x162c342402f938a 0x2143b9877902f2 0xa401780010022 0xa46e6801b8036)) (q (w 0x162c5cf86ec805f 0x384014802f00de 0x400d8011010a 0x42c586f68023) (w 0xa600082788037 0xafa017c00104f5 0x416240318002 0x11e000827e8087)))) (q (q (q (w 0x342024c0010501 0x4069404b8002 0x1460008260809b 0x77a030c0010461) (w 0x426140678002 0x1d600083e280db 0x115203cc0010a95 0x42cd40838002)) (q (w 0x24e000813e810f 0x171a04bc0010b79 0x404840998002 0x27600086368123) (w 0x3aa005c0010015 0x42c5409f8002 0x29600082288147 0x5f2054c0010389))) (q (q (w 0x40ff40ab8002 0x2be000815e815b 0x552059c00102b5 0x41aa40d18002) (w 0x36e000834e81a7 0xe8a06ec00104bd 0x405d40e38002 0x2684298839a8003)) (q (w 0x39e6e6877a8177 0x6ea05ec0bd183d 0xa3c4d0831b0ae2 0x31c3c540eb8eda) (w 0x67411586f0818f 0x2da077c06f143a 0xd40618035177a 0x12c0268014806b))))) (q (q (q (q (w 0x2de06e80268097 0x37612080b3035d 0x3c6030824d05d5 0x8407880b30fdd) (w 0x3f605780488043 0x40609787b30069 0x5600a804d01f9 0x40401087310069)) (q (w 0xd2026c04f025e 0x4bc027897d0a5e 0x19da026c04d08b2 0x15c403f8a9d0f42) (w 0x1ba4111812d078e 0x7f411a8183011e 0x2cc3f781d51682 0x1d2c055804900a2))) (q (q (w 0x2ae01c80610f0a 0xba429182d5016d 0x4d4125805980b2 0x34d407d86e900b6) (w 0x1c402c40b78022 0x4ac09686e90496 0x18405580c1016e 0x8400a80110f12)) (q (w 0x2682010c061013a 0x15c449c8c39050e 0x2d0411187830dd2 0x1fbc0c1808f05fe) (w 0x2b402880b303aa 0x1e24126802f0092 0x1e043c2874b117e 0x28c374402f8022)))) (q (q (q (w 0x2522038c06b00b3 0x30403880fb0256 0x1d2c45f8789005e 0xbe00887810f0a) (w 0x163454e82550f05 0x114c22d854f0ae2 0xb640c1808f0446 0xabc033861d18c6)) (q (w 0x1e2412685fb005e 0x1e043c2874b117e 0x27400a402f8022 0x1e0c02d8238802b) (w 0xb3c5c8825509d2 0x114c22d854f0736 0xabc033861d18c6 0x22fc3c4802f002a))) (q (q (w 0x1e14010878d0bf6 0x4402687810e96 0x26403e803a8043 0xdc0b5404d87de) (w 0xde00888c70812 0x1f244a382d10941 0x44041802080b7 0xec417800c80e3)) (q (w 0xfbc026860900fa 0x5ac036400d80c2 0xa5c2ef85a10ad2 0x10943448333182e) (w 0x1e240db89d30f06 0x18ac00480e9001a 0x44030878107de 0x30401b80468013)))))) (q (q (q (q (q (w 0x33542f1812b11e2 0x30e2006c0610132 0x2854019831b12ca 0x30e201bc3ef0992) (w 0x1a0421286e901ae 0xec24e80370f06 0x1e041f785a5001a 0xfbc04b400d8022)) (q (w 0x514077403780c2 0x434084804703ea 0x3dc04880c90186 0x109419680d701f2) (w 0x4d402580370076 0x274c3c183290dd2 0x184004800d0f12 0x1e041f787850e96))) (q (q (w 0x7d2004c01100de 0x19dc35082b501fe 0x4b461c807f139e 0xcc2bf8af11876) (w 0x5e44f18a950992 0x3603784e9117e 0x16c17d845303c9 0x129c4a3836705a2)) (q (w 0x1a2423682970f92 0x17ec01c800d0f06 0x13a43c2874b117e 0xce008806f0f02) (w 0x132450a83250019 0x293406c8484801b 0xde0968c3900c6 0xc4c1c18077014d)))) (q (q (q (w 0x9443408435155e 0xdc37486a9026a 0x70444983b51196 0x1e043c2874b060e) (w 0xe600887830f12 0x36444986f1002d 0x30e401b80631336 0x11a00bc06f025a)) (q (w 0x6840a284d31606 0x11b43fb843b002e 0x7942a682af00b6 0x113430c861d148a) (w 0x12c00680390812 0x17ec45f84e90066 0x1d2c03780090f1a 0x1c43c083ef0f0a))) (q (q (w 0xa2004c0110042 0x1fbc059855f1026 0xd200bc06101e2 0x1dbc3ba8747025e) (w 0x19e2004c0090043 0x261a019c2bd056a 0xed41e286f503ce 0xd604e801518ea)) (q (w 0x2241058a3b024d 0xf1423686f5026a 0x31d425582d9076a 0x93401a80670062) (w 0x1f043c58459025e 0x17ec3cc8aed0f76 0x20c008878b0f82 0x44004877b0f16))))) (q (q (q (q (w 0x1f407184288063 0x3a4629829106da 0x15cc17385af0d12 0x11c423b86890f4a) (w 0x541e1868d08da 0x1843cc876307de 0x1e2c00b80110f76 0x20c00480310ef6)) (q (w 0x271400880090f16 0x2c3e040098042 0x1400b87ba8043 0x1eea018c40d0042) (w 0x332c0184035875a 0xc600484db0012 0xb604282210059 0x3734050801f0dd9))) (q (q (w 0x384042802d06ae 0x2426d80310012 0xb61a085f0803f 0x7e00f81930011) (w 0x1e0c3c48dcd0441 0x24045878b010a 0x1e0c2648861003e 0x1e04045878b010a)) (q (w 0xc6008801f0012 0x33da01bc2470011 0x1e044218c6308b6 0x2400f87850e96) (w 0xbc00a40398022 0x2a741688039055e 0xcac37d81a30dba 0x3843c480370f06)))) (q (q (q (w 0x8c00f80090062 0x352004c0310012 0x8e63984c914c6 0x243c2874b117d) (w 0x4400f87810062 0x1e5c00fc02b0013 0xb3c12a402f8022 0x13c00484a30176)) (q (w 0x13243f585fb056e 0xde02781288063 0x1fac33b84531489 0xe626482e70062) (w 0x12c5a7845d1561 0x1234344803d0b46 0xee008842b07de 0x92c1c48beb004d))) (q (q (w 0x4b415786f3002a 0xe422980370c3a 0xec3d185230062 0x1eac2f6842b00ea) (w 0x1ef424685fb005e 0x7c3bc80090172 0x343d140278022 0x1eac3af802f0076)) (q (w 0x9c00480b90f7a 0x1eea006c01f0ef2 0x1de4004800d123e 0x21c40e6400d803e) (w 0x175c318828d0fd6 0x106c16882cf0bb6 0x38401788b3116a 0x44c0104027801a))))))) (q (q (q (q (q (q (w 0x34011802e8063 0x3dc20988808047 0xf04096869d0796 0x19d436881410d56) (w 0x128c1a8869f0d42 0x13a401185fb0012 0x34017806f03e6 0xe661c86f48047)) (q (w 0x9c00186990d41 0xcf400e8bdf00ca 0x91c01a87ab0ebe 0x7c01780e11ada) (w 0x3846b68023001a 0x3401a87ab0ebe 0x245c004400d803e 0x22006c00d003f))) (q (q (w 0x2e43cd40238076 0xe5407640278022 0x24251883b0c6a 0x3da017c00d0ae6) (w 0xcec19f899501a2 0x4b401b40358b66 0xbc1438035045e 0x193c35a867d0cc2)) (q (w 0x33d454e86770cde 0x128c05f83a70992 0x2401389391452 0x1e9a017c00d0ae6) (w 0xd605880b90076 0x344e98009005e 0x22013c009004e 0x252013c027006a)))) (q (q (q (w 0x3a4034804b015e 0x128c215816902fe 0x11b461982cd09e6 0x15cc09c8793128e) (w 0x9c0088009001a 0x26341578bee805f 0xb34017854113c2 0xbe013800d1866)) (q (w 0x4401ac0230f21 0x1e7c45f4037805e 0xbc01b8023001a 0x2f2011c027009e) (w 0x2340bc846d0856 0xd4004800d0ae6 0x22fa011c0110046 0x8c0068027009e))) (q (q (w 0x28dc1da8662805f 0x8c596844d005e 0x8e00680270012 0x22fa017c9d30019) (w 0x8c3b887750e8e 0x8e0088027001a 0x2425181130015 0xa005c023081a)) (q (w 0x743508bdf00ca 0x35b43c980530082 0x8c006819101c2 0xe02780110016) (w 0x27a431a813919a5 0x17ec00680090a62 0x318c15788bf0016 0x34001801d8a82))))) (q (q (q (q (w 0x1bea001c04f0016 0x14c1b78791036e 0x13c2f685a50f26 0x2c011800d0006) (w 0x34027801d0022 0x245c0f840038016 0x32005c0030012 0x31b4174401d931a)) (q (w 0xabc3fa801d044a 0x1e642a080090946 0x44001800b001a 0xc3cc800d13c2) (w 0x3ca00ec0110016 0x37402481e70182 0x9e0c380030166 0x34285831b03f5))) (q (q (w 0x102c00186f5030e 0xdb402880290356 0x1fbc17482250496 0x1e6401180e1004e) (w 0x1fd4008800d0006 0x128c1578015013a 0x2400e87a50016 0x2c00689e10006)) (q (w 0x7c00880030f32 0xd4401989e0803b 0x1b746b686311abe 0x6dc0cf839d01d6) (w 0x342a080e10b4a 0x8c3d7802f0f4a 0x2c0278799003a 0x50a001c0110006)))) (q (q (q (w 0x342d2800b8862 0x240018085003a 0x30c3e840038022 0x4f414d841a8013) (w 0x384195827708da 0x763928ae8801b 0x5c3e280a30425 0xdb407140178006)) (q (w 0x1441c686890852 0x1dfc48080e90bd2 0x18400280150052 0x21d423684370f8a) (w 0x5c3df884d03a2 0x1edc003812f177a 0x5600187c30ed6 0x2e54183804b121d))) (q (q (w 0x10ac01d848d058e 0xc00880b907de 0x19c0c28522802f 0x1cc04081af0372) (w 0x38461c86f90496 0xac09c80170efe 0x543c7800700aa 0x360a00ac0030022)) (q (w 0x5e00a87c100c2 0x4bc07c806b010d 0x44007819b01c2 0x1f3405a401f8006) (w 0x3343d1400d801a 0x4bc00080190612 0x384050800d0de6 0x54007819b003e)))))) (q (q (q (q (q (w 0xbaa006c003009e 0x93416e82750086 0x3840624019802a 0x643bd812b026a) (w 0x5400687bb0126 0x116403c8020801b 0x3c09784af089a 0x6600683c3002a)) (q (w 0x3400c81d3002d 0x4443e68782801b 0x54007819b0056 0x30e437940178006) (w 0x5c3c480e10026 0x3400a800f0336 0x1fd404940178006 0x3400a80170f76))) (q (q (w 0xf1c07285ae802f 0x1dbc2a080130dce 0x44001800f00f6 0x4c61c86ea8033) (w 0x4e008878101c2 0x1ba431780010f05 0x60708c390f0a 0x24d417881e906e5)) (q (w 0x7e24982dd0532 0x6400980010272 0x13c00a800f0062 0x7a000c017001a) (w 0x400a878b0fea 0x361108001801a 0x17cc1fe85e30131 0x1f1403080490052)))) (q (q (q (w 0x74400180070002 0xc097800d0f7e 0x2a2003c0030f1e 0x42f9807907fa) (w 0x28c06f400d8022 0x1e8c3c489c512d6 0x4e0008221010a 0x1df43d382110035)) (q (w 0x3400089c5010a 0x162003c1d3000e 0x27143b783211686 0x1c00080850f06) (w 0x600089170026 0x2c4463a88cb185d 0x3d43e280c304a6 0x1e743b587b7000a))) (q (q (w 0x4097808301c2 0x20a003c0110006 0x1f0a006c0010022 0x20c28a8085000e) (w 0x400180110f1e 0x4e6658000800f 0x40098111007d 0x4e001800f0336)) (q (w 0x403785030019 0x10b46e6819a801b 0x1e2c08885f30f06 0xc0038013001a) (w 0x140c04140078002 0x4003878900de 0x3601580078022 0x448b80e70f49))))) (q (q (q (q (w 0x44042800a8027 0xe3c379400b8002 0x2aac3d1815901a6 0x124c14c82dd0ae2) (w 0x1e5c00587bb0196 0x44003800d0f7e 0x1ec3cc40078006 0x31a005c0030022)) (q (w 0x400880030106 0xe2c02e8008801b 0x22c0978d9700c6 0x103402780070206) (w 0x1a004c001001a 0x740fb401580ae 0x7cc0708acd14a6 0x543c087850a82))) (q (q (w 0x1bc003809b0012 0x4001800d009e 0x1840a840098022 0x74c00187c30f82) (w 0x243e1878b05ba 0x92004c003000e 0x242518045000a 0x2a3c12e40058006)) (q (w 0x285c2bb8a950636 0xec3d4817913c6 0x1c3bf842b091a 0x4001800b0012) (w 0x1b9c0528b7e801b 0x89411683b505de 0xb742b881eb0b5e 0x4e4006800f0532)))) (q (q (q (w 0x1c005805f0a82 0xc00080050012 0x56404f86ea8017 0x4e424982dd1872) (w 0x1e7406780e10f22 0x1400380090946 0x3600180110016 0x38440a811701f1)) (q (w 0x342a0800100de 0x1600380050016 0xfbc06d8b9505c5 0xe2005c42b0916) (w 0x124c16e8159013e 0x128c00980e10fea 0x243e1800b0ef6 0xc00280070b4a))) (q (w 0x1c2d2802c8007 0x40088003010a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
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
  have u91 := (R u27 Z1341 27)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2743026 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1131 21),(R u106 Z2161 106),(R u57 Z3117 57)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1340 u92 92) u122 122),(R Z2408 u15 15),Z3548⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 (R u65 Z1698 65) 101),Z2626,Z3990⟩,⟨Z959,(R u101 Z1937 101),Z2827,Z4133⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1171 85),(R Z2217 u123 123),(R (R Z3205 u122 122) u128 128)⟩,⟨Z402,(R u85 Z1475 85),(R u79 Z2428 79),Z3665⟩,⟨(R u79 Z772 79),(R u36 Z1773 36),Z2691,Z4027⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z2856,Z4149⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1219 96),(R Z2299 u173 173),(R (R Z3262 u123 123) u128 128)⟩,⟨Z459,(R u96 Z1530 96),(R Z2485 u128 128),Z3811⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1831 36),Z2764,Z4047⟩,⟨(R u21 Z1049 21),Z2025,Z2901,Z4165⟩⟩,⟨⟨(R u36 Z151 36),(R u121 Z1268 121),(R u106 Z2361 106),Z3488⟩,⟨(R u27 (R u12 Z522 12) 27),(R u96 Z1634 96),Z2577,Z3901⟩,⟨Z924,(R u101 Z1898 101),Z2795,Z4096⟩,⟨(R u21 Z1081 21),(R Z2062 u100 100),(R u121 Z2940 121),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1142 21),(R (R u106 Z2168 106) u122 122),(R u121 Z3137 121)⟩,⟨(R u79 Z334 79),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2413,Z3610⟩,⟨(R u14 Z672 14),(R u36 Z1724 36),(R Z2644 u123 123),Z4003⟩,⟨Z981,(R u101 Z1941 101),Z2837,Z4137⟩⟩,⟨⟨(R u65 Z64 65),Z1192,(R Z2222 u123 123),(R (R Z3210 u122 122) u128 128)⟩,⟨Z406,(R u85 Z1490 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u79 Z776 79),Z1785,(R Z2698 u100 100),Z4031⟩,⟨Z1022,(R u101 Z1995 101),Z2863,Z4153⟩⟩,⟨⟨(R u65 Z117 65),Z1224,(R u101 Z2316 101),Z3319⟩,⟨(R u14 (R u12 Z470 12) 14),(R u96 Z1541 96),(R u57 Z2490 57),Z3820⟩,⟨Z896,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2768,Z4084⟩,⟨(R u85 Z1060 85),Z2031,Z2908,(R u85 Z1060 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1288,(R u106 Z2372 106),Z3501⟩,⟨(R u79 Z556 79),(R u96 (R Z1653 u92 92) 96),(R Z2588 u122 122),Z3909⟩,⟨(R Z930 u81 81),(R u37 Z1906 37),Z2799,Z4100⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),(R u121 Z2944 121),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1156 85),Z2183,(R u121 Z3150 121)⟩,⟨Z345,Z1447,(R u79 Z2417 79),Z3635⟩,⟨(R u14 Z685 14),(R u106 Z1755 106),Z2675,Z4013⟩,⟨Z990,(R u37 Z1960 37),Z2841,Z4141⟩⟩,⟨⟨(R u65 Z68 65),(R Z1206 u32 32),(R u106 Z2261 106),Z3231⟩,⟨(R Z429 u137 137),(R u14 Z1506 14),Z2462,Z3753⟩,⟨(R u14 Z792 14),Z1810,(R u37 (R u21 Z2716 21) 37),Z4037⟩,⟨(R Z1037 u92 92),(R u101 Z2000 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4157⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1228 96),(R u14 Z2333 14),Z3325⟩,⟨(R u106 Z495 106),(R u27 Z1571 27),Z2541,Z3824⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),Z2776,Z4088⟩,⟨(R u85 Z1068 85),Z2047,(R u57 Z2923 57),(R u85 Z1068 85)⟩⟩,⟨⟨Z173,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2385,Z3519⟩,⟨(R u12 Z576 12),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z2593 u122 122),Z3913⟩,⟨Z936,(R u37 Z1911 37),Z2806,Z4125⟩,⟨(R u85 Z1108 85),(R u121 (R u106 Z2096 106) 121),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1166 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z373,(R u21 Z1458 21),(R u79 Z2424 79),Z3645⟩,⟨(R (R u14 Z695 14) u142 142),(R Z1761 u100 100),Z2682,Z4021⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1971 37),Z2851,Z4145⟩⟩,⟨⟨Z88,Z1215,(R u37 Z2281 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z443 65),Z1518,Z2476,Z3767⟩,⟨(R u96 (R u79 Z813 79) 96),(R Z1815 u100 100),(R u101 (R u85 Z2742 85) 101),Z4043⟩,⟨(R Z1041 u92 92),(R u36 Z2017 36),Z2888,Z4161⟩⟩,⟨⟨Z139,(R u57 Z1242 57),(R u14 Z2345 14),Z3375⟩,⟨(R u27 (R u12 Z515 12) 27),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3868⟩,⟨Z908,(R u101 Z1892 101),Z2791,Z4092⟩,⟨(R u21 Z1077 21),Z2057,(R u57 Z2927 57),(R u21 Z1077 21)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1336 u92 92) u122 122),Z2394,Z3525⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3917⟩,⟨(R u27 Z945 27),(R u101 Z1933 101),Z2814,Z4129⟩,⟨(R u85 Z1112 85),(R u106 Z2144 106),Z3105,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1133 21),(R (R u106 Z2164 106) u122 122),(R u57 Z3118 57)⟩,⟨(R (R Z322 u5 5) u15 15),(R u27 Z1353 27),Z2409,Z3551⟩,⟨(R u79 Z656 79),(R u101 (R u65 Z1703 65) 101),Z2630,Z3997⟩,⟨Z968,(R u101 Z1938 101),Z2829,Z4134⟩⟩,⟨⟨(R u1 Z45 1),Z1180,(R Z2219 u123 123),(R (R Z3206 u122 122) u128 128)⟩,⟨Z403,(R u85 Z1481 85),Z2435,Z3666⟩,⟨(R u79 Z773 79),(R u36 Z1774 36),(R Z2694 u100 100),Z4028⟩,⟨Z1016,(R u101 Z1986 101),Z2858,Z4150⟩⟩,⟨⟨(R u1 Z104 1),Z1221,(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1533,(R Z2486 u128 128),Z3813⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2765,Z4048⟩,⟨(R u21 Z1052 21),(R u36 Z2028 36),Z2904,Z4166⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1271 121),(R u106 Z2366 106),Z3491⟩,⟨(R u27 Z528 27),(R u96 Z1635 96),Z2580,Z3904⟩,⟨Z925,(R u101 Z1901 101),Z2796,Z4097⟩,⟨(R u21 Z1083 21),(R Z2063 u100 100),(R u121 Z2941 121),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1143 21),(R (R u106 Z2169 106) u122 122),(R u121 Z3138 121)⟩,⟨(R u79 Z335 79),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2414,Z3611⟩,⟨(R u14 Z674 14),(R u36 Z1725 36),(R Z2645 u123 123),Z4005⟩,⟨(R (R Z983 u81 81) u91 91),Z1957,Z2838,Z4138⟩⟩,⟨⟨(R u65 Z65 65),Z1195,(R u106 Z2250 106),Z3211⟩,⟨(R u1 Z408 1),(R u85 Z1493 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3690⟩,⟨Z777,Z1791,(R Z2699 u100 100),Z4032⟩,⟨Z1028,(R u101 Z1996 101),Z2869,Z4154⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1225 96),Z2325,Z3321⟩,⟨(R u14 (R u12 Z471 12) 14),Z1544,Z2511,Z3821⟩,⟨Z897,(R u37 Z1873 37),Z2769,Z4085⟩,⟨(R u85 Z1062 85),Z2035,(R Z2909 u128 128),(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1305,(R Z2379 u78 78),Z3505⟩,⟨(R (R Z562 u76 76) u91 91),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z2589 u122 122),Z3910⟩,⟨(R Z932 u81 81),(R u37 Z1907 37),Z2802,Z4101⟩,⟨(R u85 Z1105 85),(R u57 Z2083 57),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1157 85),Z2188,Z3155⟩,⟨(R u79 Z346 79),(R u21 Z1449 21),(R u79 Z2418 79),Z3639⟩,⟨(R u14 Z687 14),(R u106 Z1756 106),Z2677,Z4015⟩,⟨Z992,(R u37 Z1961 37),Z2842,Z4142⟩⟩,⟨⟨(R u65 Z69 65),(R Z1208 u32 32),(R (R Z2274 u76 76) u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z434 65),Z1507,Z2466,Z3754⟩,⟨(R u12 Z795 12),Z1811,(R u37 (R u21 Z2719 21) 37),Z4040⟩,⟨Z1038,Z2009,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4158⟩⟩,⟨⟨(R u65 Z128 65),Z1231,(R u14 Z2339 14),Z3327⟩,⟨(R u106 Z505 106),(R (R Z1577 u15 15) u32 32),Z2548,Z3825⟩,⟨Z903,(R u101 Z1889 101),Z2777,Z4089⟩,⟨(R u85 Z1073 85),Z2051,(R u57 Z2924 57),(R u85 Z1073 85)⟩⟩,⟨⟨Z179,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2387,Z3521⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2594,Z3914⟩,⟨(R u27 Z941 27),(R u37 Z1913 37),Z2811,Z4126⟩,⟨(R u85 Z1109 85),(R u121 (R u106 Z2100 106) 121),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1167 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z375 u136 136),(R u21 Z1461 21),Z2425,Z3651⟩,⟨(R u79 Z756 79),Z1765,Z2684,Z4024⟩,⟨(R (R Z1012 u52 52) u148 148),(R u37 Z1972 37),Z2852,Z4146⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1216 96),(R u37 Z2287 37),(R (R Z3258 u123 123) u128 128)⟩,⟨(R u65 Z446 65),(R u14 Z1519 14),(R Z2482 u128 128),Z3769⟩,⟨(R u96 Z823 96),(R u36 Z1819 36),(R u101 (R u85 Z2745 85) 101),Z4044⟩,⟨(R u21 Z1044 21),Z2019,Z2889,Z4162⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R u14 Z2349 14),Z3384⟩,⟨(R u12 Z516 12),(R u96 Z1588 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3872⟩,⟨Z920,(R u101 Z1894 101),Z2792,Z4093⟩,⟨(R u21 Z1078 21),(R Z2058 u100 100),(R u57 Z2928 57),(R u21 Z1078 21)⟩⟩,⟨⟨Z289,(R (R Z1337 u92 92) u122 122),Z2399,Z3545⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3981⟩,⟨Z946,(R u101 Z1934 101),Z2815,Z4130⟩,⟨Z1128,(R u106 Z2154 106),(R u57 Z3106 57),Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u21 Z1140 21),(R (R u106 Z2166 106) u122 122),Z3129⟩,⟨(R (R Z326 u5 5) u15 15),(R u27 Z1355 27),Z2411,Z3608⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1704 65) 101),(R Z2641 u123 123),Z3999⟩,⟨Z969,(R u101 Z1939 101),Z2830,Z4135⟩⟩,⟨⟨(R u65 Z62 65),Z1182,(R Z2220 u123 123),(R (R Z3207 u122 122) u128 128)⟩,⟨Z404,(R u85 Z1482 85),Z2437,Z3668⟩,⟨(R u79 Z774 79),(R u36 Z1775 36),(R Z2696 u100 100),Z4029⟩,⟨Z1018,(R u101 Z1987 101),Z2859,Z4151⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1222 96),(R u101 Z2310 101),Z3317⟩,⟨(R u12 Z462 12),(R u96 Z1537 96),(R Z2487 u128 128),Z3816⟩,⟨Z883,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2766,Z4049⟩,⟨(R u21 Z1057 21),(R u36 Z2029 36),(R Z2906 u128 128),Z4167⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u121 Z1280 121),(R u106 Z2367 106),Z3495⟩,⟨(R u27 Z532 27),(R u96 Z1640 96),Z2583,Z3905⟩,⟨Z927,(R u101 (R Z1904 u69 69) 101),Z2797,Z4098⟩,⟨(R u21 Z1085 21),Z2064,(R u121 Z2942 121),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1144 21),Z2170,(R u121 Z3143 121)⟩,⟨Z336,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u79 Z2415 79),Z3613⟩,⟨(R u14 Z683 14),(R u36 Z1728 36),(R Z2646 u123 123),Z4006⟩,⟨(R (R Z988 u81 81) u91 91),Z1958,Z2839,Z4139⟩⟩,⟨⟨(R u65 Z66 65),Z1201,(R u106 Z2252 106),Z3225⟩,⟨(R u1 Z414 1),Z1496,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3703⟩,⟨(R u14 (R u12 Z788 12) 14),Z1808,Z2700,Z4033⟩,⟨Z1031,(R u101 Z1997 101),Z2875,Z4155⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1226 96),Z2329,Z3322⟩,⟨(R u12 Z473 12),Z1553,(R u121 Z2516 121),Z3822⟩,⟨Z898,(R u37 Z1875 37),Z2770,Z4086⟩,⟨(R u85 Z1064 85),Z2045,(R Z2910 u128 128),(R u85 Z1064 85)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2382,Z3506⟩,⟨(R u12 Z566 12),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z2591 u122 122),Z3911⟩,⟨(R Z933 u81 81),(R u37 Z1908 37),Z2803,Z4102⟩,⟨(R u85 Z1106 85),(R Z2086 u42 42),Z3052,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1158 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158⟩,⟨Z353,(R u21 Z1452 21),Z2420,Z3641⟩,⟨(R u14 Z689 14),Z1757,Z2678,Z4017⟩,⟨Z995,(R u37 Z1969 37),Z2849,Z4143⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1213 96),Z2276,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z437 65),(R u14 Z1510 14),Z2472,Z3755⟩,⟨(R u96 (R u79 Z811 79) 96),(R Z1813 u100 100),(R u37 (R u21 Z2720 21) 37),Z4041⟩,⟨(R Z1039 u92 92),Z2011,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4159⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2343,Z3328⟩,⟨(R (R Z506 u76 76) u78 78),(R u96 (R u79 Z1582 79) 96),Z2551,Z3854⟩,⟨Z904,(R u101 Z1890 101),Z2778,Z4090⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2052,(R u57 Z2925 57),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1322,Z2388,Z3522⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1659,Z2610,Z3915⟩,⟨Z943,(R Z1931 u166 166),Z2812,Z4127⟩,⟨(R u85 Z1110 85),(R u121 Z2102 121),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),Z2201,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z400,(R u21 Z1462 21),(R u79 Z2426 79),Z3661⟩,⟨(R u79 Z759 79),(R u36 Z1770 36),Z2686,Z4025⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1974 37),Z2854,Z4147⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1217 96),(R u37 Z2290 37),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u65 Z450 65),(R u14 Z1520 14),Z2483,Z3773⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1822 36),(R u101 (R u85 Z2746 85) 101),Z4045⟩,⟨(R u21 Z1046 21),(R u36 Z2022 36),Z2892,Z4163⟩⟩,⟨⟨(R u12 Z149 12),(R u57 (R u27 Z1248 27) 57),(R u106 Z2356 106),Z3385⟩,⟨(R u27 (R u12 Z520 12) 27),(R u96 (R u79 Z1589 79) 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3898⟩,⟨Z922,(R u101 Z1895 101),Z2793,Z4094⟩,⟨(R u21 Z1079 21),(R Z2059 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1079 21)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z1338 u92 92) u122 122),(R Z2404 u15 15),Z3546⟩,⟨Z618,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3983⟩,⟨(R u27 Z954 27),(R u101 Z1935 101),Z2823,Z4131⟩,⟨Z1129,(R u106 Z2156 106),(R u57 Z3111 57),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1141 21),(R (R u106 Z2167 106) u122 122),(R u121 Z3132 121)⟩,⟨(R u79 Z331 79),(R u27 Z1358 27),(R u79 Z2412 79),Z3609⟩,⟨(R (R Z669 u69 69) u78 78),Z1712,(R Z2642 u123 123),Z4001⟩,⟨Z972,(R u101 Z1940 101),Z2832,Z4136⟩⟩,⟨⟨(R u65 Z63 65),Z1189,(R Z2221 u123 123),(R Z3209 u122 122)⟩,⟨Z405,(R u85 Z1487 85),Z2439,Z3670⟩,⟨(R u79 Z775 79),Z1782,(R Z2697 u100 100),Z4030⟩,⟨Z1019,(R u101 Z1988 101),Z2862,Z4152⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1223 96),(R u101 Z2311 101),Z3318⟩,⟨(R u14 Z465 14),(R u96 Z1539 96),Z2488,Z3817⟩,⟨Z894,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2767,Z4083⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2030 36),(R Z2907 u128 128),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1282 u81 81) u91 91),Z2369,Z3500⟩,⟨(R u79 Z551 79),(R u96 Z1646 96),Z2586,Z3908⟩,⟨Z929,Z1905,Z2798,Z4099⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),(R u121 Z2943 121),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1154 u151 151),Z2181,(R u121 Z3144 121)⟩,⟨(R u79 Z343 79),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2416,Z3632⟩,⟨(R u14 Z684 14),(R Z1737 u42 42),Z2674,Z4009⟩,⟨Z989,(R u37 Z1959 37),Z2840,Z4140⟩⟩,⟨⟨(R u65 Z67 65),(R Z1203 u32 32),Z2255,Z3227⟩,⟨(R u1 Z415 1),Z1500,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u14 (R u12 Z790 12) 14),Z1809,(R u37 (R u21 Z2710 21) 37),Z4036⟩,⟨(R Z1036 u92 92),(R u101 Z1998 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4156⟩⟩,⟨⟨(R u65 Z126 65),Z1227,Z2332,Z3323⟩,⟨(R u14 Z476 14),(R u27 Z1566 27),(R Z2537 u81 81),Z3823⟩,⟨Z899,(R u37 Z1885 37),Z2771,Z4087⟩,⟨(R u85 Z1066 85),Z2046,(R Z2911 u128 128),(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2383,Z3517⟩,⟨(R u12 Z567 12),(R (R u96 Z1656 96) u128 128),(R Z2592 u122 122),Z3912⟩,⟨(R Z934 u81 81),(R u37 Z1910 37),Z2804,Z4124⟩,⟨(R u85 Z1107 85),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3166⟩,⟨Z370,(R u21 Z1456 21),(R u79 Z2421 79),Z3644⟩,⟨(R (R u14 Z692 14) u142 142),(R u106 Z1758 106),Z2680,Z4020⟩,⟨Z1001,(R u37 Z1970 37),Z2850,Z4144⟩⟩,⟨⟨(R u65 Z71 65),Z1214,(R u37 Z2278 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z440 65),(R u14 Z1517 14),Z2474,Z3756⟩,⟨(R u79 Z812 79),(R Z1814 u100 100),(R u101 (R u85 Z2736 85) 101),Z4042⟩,⟨(R Z1040 u92 92),(R u36 Z2016 36),Z2886,Z4160⟩⟩,⟨⟨(R u65 Z130 65),(R u57 (R u27 Z1239 27) 57),(R u14 Z2344 14),Z3372⟩,⟨Z512,(R u96 Z1583 96),Z2560,Z3866⟩,⟨Z906,(R u101 Z1891 101),Z2790,Z4091⟩,⟨Z1076,Z2053,(R u57 Z2926 57),Z1076⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1331,Z2390,Z3524⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2613,Z3916⟩,⟨(R u27 Z944 27),(R u101 Z1932 101),Z2813,Z4128⟩,⟨(R u85 Z1111 85),(R u121 Z2106 121),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1170 85),Z2205,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z401,(R Z1470 u157 157),(R u79 Z2427 79),Z3663⟩,⟨(R u79 Z771 79),(R u36 Z1771 36),Z2688,Z4026⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1983 u167 167),Z2855,Z4148⟩⟩,⟨⟨(R u1 Z102 1),Z1218,(R u37 Z2291 37),(R (R Z3260 u123 123) u128 128)⟩,⟨Z455,(R u96 Z1527 96),(R Z2484 u128 128),Z3810⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1825 36),Z2753,Z4046⟩,⟨(R u21 Z1048 21),(R u36 Z2023 36),Z2895,Z4164⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u57 (R u27 Z1251 27) 57),Z2358,Z3446⟩,⟨(R u12 Z521 12),(R u79 Z1599 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3900⟩,⟨Z923,(R u101 Z1896 101),Z2794,Z4095⟩,⟨(R u21 Z1080 21),(R Z2060 u100 100),(R u121 Z2939 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z1339 u122 122),(R Z2406 u15 15),Z3547⟩,⟨(R u14 Z628 14),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3989⟩,⟨(R u27 Z956 27),(R u101 Z1936 101),Z2824,Z4132⟩,⟨(R u21 Z1130 21),(R u106 Z2158 106),(R u57 Z3112 57),(R u21 Z1130 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
