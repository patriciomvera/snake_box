import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2695900 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 15033876576) (lf 286727) (lf 286727)) (lf 128105521225897) (lf 1540278906820018198) (lf 3162371)) (node (lf 1207006482650996740) (lf 33538661834789) (lf 122609976598687) (lf 3375425)) (node (lf 118209782145171) (lf 630853) (lf 128108608659625) (lf 3408231)) (node (lf 1368227) (lf 15906480325) (lf 1859795) (lf 11275583528))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (lf 1925307) (lf 16644776150) (lf 3178765)) (node (lf 113811198828687) (lf 101717107957927) (lf 141302345441489) (lf 3162443)) (node (lf 18925436955) (lf 6912794631) (lf 68727060930661) (lf 3457393)) (node (lf 99517413531813) (lf 14966989007) (lf 3080313) (lf 12080930868))) (node (node (node (lf 2617319431) (lf 126459138850916) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 9224371956933029675162) (lf 3260709)) (node (lf 1543675923) (lf 136351858475176) (lf 1603340847750594628) (lf 3424599)) (node (lf 846764701211852940) (lf 180324605132808) (lf 1135037413930401964) (lf 3219847)) (node (lf 1324114368157466630) (lf 62128917192781) (lf 16980598971) (lf 1925283))) (node (node (node (lf 2751537159) (lf 16913358972) (lf 2751537159) (lf 2751537159)) (lf 62125695639569) (lf 16980353229) (lf 3309867)) (node (lf 3556941843) (lf 16980091067) (lf 1612349146651181094) (lf 3440993)) (node (lf 999887088878010510) (lf 1925327) (lf 1657386792661942320) (lf 10939924496)) (node (lf 26940786647049) (lf 14698602707) (lf 141304224653533) (lf 11275206696)))) (node (node (node (node (lf 1204357) (lf 1925302) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 122610110881991) (lf 3252619)) (node (lf 13758505101) (lf 1387141674136125460) (lf 53332690051153) (lf 3506497)) (node (lf 118209782145159) (lf 6778560517) (lf 136355080093864) (lf 3539303)) (node (lf 29140078370853) (lf 8707854109071898083468) (lf 16712130791) (lf 14362591318))) (node (node (node (lf 10000343173) (lf 14362173526) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 6241869907) (lf 3227927)) (node (lf 97316511015053) (lf 135801968320663) (lf 9445746397716005191840) (lf 3293515)) (node (lf 12550627475) (lf 12027736550504854511622) (lf 68727060930605) (lf 3359091)) (node (lf 125906229469349) (lf 16040714439) (lf 141303956185273) (lf 1597603))) (node (node (node (lf 4765048839) (lf 136354743648356) (lf 4765048839) (lf 4765048839)) (lf 11879702671) (lf 8389369947) (lf 3227943)) (node (lf 5570224147) (lf 16845873339) (lf 130307766132901) (lf 3391835)) (node (lf 990895282450497676) (lf 745549) (lf 7584211023) (lf 3441021)) (node (lf 127005875314855) (lf 62128917192721) (lf 68727732019293) (lf 16644333688))) (node (node (lf 73733) (lf 97318457409704) (lf 53332690001999) (lf 3277107)) (node (lf 172037) (lf 16980091053) (lf 131407277777095) (lf 3539297)) (node (lf 794657) (lf 1679437) (lf 1007667) (lf 13087408144)) (node (lf 1333091880732508168) (lf 6241804357) (lf 1153060609606779068) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 9076798002144061571270) (lf 3326211)) (node (lf 13758734477) (lf 103916265447589) (lf 1585320401457348640) (lf 3227975)) (node (lf 1543675913) (lf 125907840311429) (lf 909419) (lf 3309933)) (node (lf 55528894308389) (lf 7449747535) (lf 16577781943) (lf 1294443))) (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 6376087579) (lf 3408153)) (node (lf 97317584773257) (lf 9076626847213796245654) (lf 1859683) (lf 3375445)) (node (lf 10403094669) (lf 127008023044231) (lf 110016824881924623630434348) (lf 3375481)) (node (lf 125905692565637) (lf 8781650092566125265038) (lf 1153058410315186360) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 15435956326) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 8389369933) (lf 3408169)) (node (lf 12013707411) (lf 1548349) (lf 1044961022799544484) (lf 3277149)) (node (lf 122606352326799) (lf 876635) (lf 131407344681134) (lf 3359103)) (node (lf 127005338427527) (lf 123159329751244) (lf 1711436586065559612) (lf 12215189544))) (node (node (lf 2751602697) (lf 12282405043) (lf 6376054863) (lf 3391797)) (node (lf 12147925125) (lf 401441) (lf 131407143297191) (lf 3342691)) (node (lf 123705863954577) (lf 6241755205) (lf 1666398938913718322) (lf 126453501706256)) (node (lf 101716705222823) (lf 186923151409172) (lf 1007711) (lf 126455917625396)))) (node (node (node (node (lf 873787397950718084) (lf 1597547) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 9076798002144061472918) (lf 3482023)) (node (lf 96217938927759) (lf 846777897163571348) (lf 123709890961617) (lf 3424585)) (node (lf 153933104447496) (lf 5839118407) (lf 1958123) (lf 3342703)) (node (lf 55528894275589) (lf 7449862223) (lf 3080313) (lf 16912728188))) (node (node (node (lf 13221798021) (lf 15772418144) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 16846151899) (lf 3522841)) (node (lf 7674638256168252850316) (lf 136901614297269) (lf 8634112179769926238370) (lf 3490133)) (node (lf 14832607387) (lf 4765294601) (lf 130307497500845) (lf 3473785)) (node (lf 8412490009117514285188) (lf 62128917192783) (lf 1024123) (lf 15436374118))) (node (node (node (lf 13355901063) (lf 1925232) (lf 13355901063) (lf 13355901063)) (lf 62125695672361) (lf 16980353243) (lf 3522857)) (node (lf 12013756563) (lf 68723570810925) (lf 61029808365639) (lf 3293535)) (node (lf 720663361889681550) (lf 1794253) (lf 1657386792662171728) (lf 3473791)) (node (lf 8486322024707295297670) (lf 745555) (lf 141304224768237) (lf 125355600674856))) (node (node (lf 79174032212100) (lf 12282388627) (lf 123710025162959) (lf 3522869)) (node (lf 5838659591) (lf 1630403) (lf 9076843046387410583718) (lf 3457381)) (node (lf 319523) (lf 14832771277) (lf 2023603) (lf 136349106503696)) (node (lf 128105521160359) (lf 1761367) (lf 17249042680) (lf 136351522422836))))) (node (node (node (node (node (lf 286739) (lf 15302312036) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 1540282755446259734) (lf 3187075)) (node (lf 9731940485) (lf 29140480991253) (lf 1008928926708973774) (lf 3408193)) (node (lf 100615985488007) (lf 6778626117) (lf 136904835915945) (lf 3424615)) (node (lf 1466531) (lf 13758931085) (lf 1859763) (lf 12080889908))) (node (node (node (lf 2483200005) (lf 123159664394326) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430754) (lf 16644833497) (lf 3457297)) (node (lf 927837190414786694) (lf 101717107957911) (lf 141302345441441) (lf 3195211)) (node (lf 10671579283) (lf 56630687948871) (lf 62129722662989) (lf 3482023)) (node (lf 95119098552453) (lf 16040730831) (lf 3080313) (lf 1490979))) (node (node (node (lf 4764803079) (lf 15301697636) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 1810525) (lf 3309861)) (node (lf 1812111379) (lf 136351858458792) (lf 1603340847750594596) (lf 3473751)) (node (lf 990879889287708812) (lf 180325276237832) (lf 1957999) (lf 3375485)) (node (lf 100617059377319) (lf 7584096337) (lf 16846119099) (lf 917539))) (node (node (node (lf 73735) (lf 16643981424) (lf 73735) (lf 73735)) (lf 7583703057) (lf 1826911) (lf 3326251)) (node (lf 172051) (lf 12685058221) (lf 1612345298024710182) (lf 3473761)) (node (lf 999886538786652302) (lf 1794243) (lf 1657386792527724592) (lf 92368640737296)) (node (lf 10920688686960707141640) (lf 14430134419) (lf 141304224653501) (lf 136350717116456)))) (node (node (node (node (lf 1335429) (lf 1491056) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 122610110881943) (lf 3260675)) (node (lf 112711552868493) (lf 1387137825643986964) (lf 53332690051105) (lf 3522881)) (node (lf 819742003734659206) (lf 6778626117) (lf 136355080077480) (lf 3178861)) (node (lf 24741763391493) (lf 1695823) (lf 16712130775) (lf 15033679968))) (node (node (node (lf 11074084997) (lf 15772336214) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 8255152219) (lf 3277079)) (node (lf 114908697059469) (lf 828762948696850582) (lf 9445746397716005126304) (lf 3342667)) (node (lf 14698111123) (lf 127008023109831) (lf 68726792429645) (lf 3391859)) (node (lf 125905424130181) (lf 13893165199) (lf 141303956054201) (lf 14362001443))) (node (node (node (lf 9597689991) (lf 138553766936676) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 6510321741) (lf 3309863)) (node (lf 82814444134824463330082835) (lf 12550824091) (lf 130307497435301) (lf 3178845)) (node (lf 990895282853150860) (lf 876621) (lf 7449927759) (lf 3473789)) (node (lf 127004935774343) (lf 101553901350691461298487312) (lf 68726792364093) (lf 16912449571))) (node (node (lf 2751537157) (lf 1466419) (lf 6510338135) (lf 3309875)) (node (lf 434197) (lf 1135011022429913260) (lf 131407277777063) (lf 3162467)) (node (lf 6509830161) (lf 5436448837) (lf 811091) (lf 117657408552976)) (node (lf 1333091880732491784) (lf 6241804309) (lf 1139548160517701820) (lf 117659824472116)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 8191327264458147414166) (lf 3350935)) (node (lf 918828891648401540) (lf 101716973625493) (lf 1585320401457250336) (lf 3293511)) (node (lf 2214764553) (lf 112163408068740) (lf 876643) (lf 3342701)) (node (lf 55528088969221) (lf 6375989319) (lf 16577650871) (lf 1925278))) (node (node (node (lf 13221601413) (lf 125359358771296) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307602444) (lf 104576584825608357357961242) (lf 3424537)) (node (lf 6493974569610265067656) (lf 1107986675685179542) (lf 6913040483) (lf 3391829)) (node (lf 12684845205) (lf 963883583311200390) (lf 110016824868412175078228012) (lf 3408249)) (node (lf 125906229436549) (lf 1712209) (lf 1153058410315055288) (lf 15301640227))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 1071953480082833550) (lf 12839492374438441861196) (lf 3424553)) (node (lf 14161191059) (lf 4094074925) (lf 1062975421309026468) (lf 3293533)) (node (lf 87421577519247) (lf 1486246157188972620) (lf 62129856946257) (lf 3383707)) (node (lf 127005875298439) (lf 114912791199888) (lf 14020088513050138345532) (lf 13087604776))) (node (node (lf 335881) (lf 12550840499) (lf 12913153249393756520526) (lf 3424565)) (node (lf 98966046916740) (lf 4094042145) (lf 9076870068535266394310) (lf 3375461)) (node (lf 15100813457) (lf 7315497029) (lf 2056439) (lf 9664552976)) (node (lf 97318121824393) (lf 186922480205844) (lf 909407) (lf 12080472116)))) (node (node (node (node (lf 1089541) (lf 1925315) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 9076798001593970114710) (lf 3514795)) (node (lf 113810124972175) (lf 828761849185206420) (lf 141302345474265) (lf 3457353)) (node (lf 153933775552520) (lf 6912860231) (lf 1925347) (lf 3375473)) (node (lf 88253503491431971867082756) (lf 7449731087) (lf 3080313) (lf 11274616867))) (node (node (node (lf 7231862348606289805445) (lf 15033303136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992677) (lf 14967070875) (lf 3293467)) (node (lf 7674638256168252850312) (lf 136901614297257) (lf 1876069) (lf 3539285)) (node (lf 12684796045) (lf 5436383241) (lf 139104127393965) (lf 3506553)) (node (lf 1368103) (lf 6510223437) (lf 8389615707) (lf 876579))) (node (node (node (lf 13356032135) (lf 16643981419) (lf 13356032135) (lf 13356032135)) (lf 7583703085) (lf 139103322218701) (lf 3162411)) (node (lf 14161240211) (lf 1423205656064065580) (lf 61029808365607) (lf 3318163)) (node (lf 8191075032088930599054) (lf 1925325) (lf 1657386792662171696) (lf 3506559)) (node (lf 1384489) (lf 679955) (lf 141304224768221) (lf 126455112319016))) (node (node (lf 92368171745412) (lf 12550824083) (lf 123710025162911) (lf 3178813)) (node (lf 1252047976952643590) (lf 1728707) (lf 9076870068535266164902) (lf 3506533)) (node (lf 417827) (lf 15906513101) (lf 2056419) (lf 138548129792016)) (node (lf 101716705222821) (lf 52232641372183) (lf 141304157634784) (lf 138550545711156))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15436529766) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 8560081976655523119240) (lf 119311441748167) (lf 3195139)) (node (lf 95117487743109) (lf 33538661720085) (lf 1008928926708908190) (lf 3440961)) (node (lf 118208171532423) (lf 827461) (lf 136904835899561) (lf 3457383)) (node (lf 1859747) (lf 15906611405) (lf 1728691) (lf 1491102))) (node (node (node (lf 4630683653) (lf 125358687682646) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 1794139) (lf 3358995)) (node (lf 927837191354310790) (lf 101717107859607) (lf 9445746397716005191888) (lf 3244363)) (node (lf 12550660251) (lf 47834057990151) (lf 62129722662957) (lf 3506545)) (node (lf 125905692598437) (lf 14027448463) (lf 136905775456473) (lf 1491107))) (node (node (node (lf 2617434119) (lf 15772450916) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488437388) (lf 6510321755) (lf 3326245)) (node (lf 3422724115) (lf 12685107379) (lf 1603336999258325028) (lf 3490135)) (node (lf 990895282853200020) (lf 180325276221448) (lf 7584211047) (lf 3391869)) (node (lf 127005338443943) (lf 6510223377) (lf 1135045110511911098) (lf 1335408))) (node (node (node (lf 2751537159) (lf 16912449648) (lf 2751537159) (lf 2751537159)) (lf 97318524493969) (lf 53332690034775) (lf 3522861)) (node (lf 3556941843) (lf 139100905971885) (lf 1612349146650951718) (lf 3490145)) (node (lf 1318945) (lf 1925339) (lf 1007715) (lf 98965710602256)) (node (lf 1333091880732508196) (lf 14698569875) (lf 1153060609606910172) (lf 138549740404776)))) (node (node (node (node (lf 1597573) (lf 16644489336) (lf 1597573) (lf 1597573)) (lf 876589) (lf 119311441649815) (lf 3293443)) (node (lf 11610988677) (lf 1387141674136010772) (lf 53332689952801) (lf 3547567)) (node (lf 963857191810515078) (lf 5167947781) (lf 1925227) (lf 3244397)) (node (lf 55528357437477) (lf 5436465223) (lf 16712130743) (lf 15302115428))) (node (node (node (lf 13221568645) (lf 14362214486) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 6376087635) (lf 3293463)) (node (lf 88520417992841) (lf 1107986675685277862) (lf 9445746397715736690848) (lf 3359055)) (node (lf 981886983952621714) (lf 118211393151111) (lf 68726792429613) (lf 3506547)) (node (lf 99517413499013) (lf 16040845519) (lf 136904835801273) (lf 14362632278))) (node (node (node (lf 10134560903) (lf 15435915366) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 8389402717) (lf 3326247)) (node (lf 10134659219) (lf 16845856923) (lf 1062977070778040516) (lf 3195229)) (node (lf 88521357615255) (lf 745551) (lf 13503521126143666995278) (lf 3506557)) (node (lf 100617059360903) (lf 123709085573265) (lf 1711436586065690716) (lf 16912769148))) (node (node (lf 2751602697) (lf 3557187603) (lf 6510338127) (lf 3326259)) (node (lf 3556941829) (lf 499761) (lf 128108608413863) (lf 3228003)) (node (lf 10805829777) (lf 6241787981) (lf 811059) (lf 123154966773776)) (node (lf 97318121824421) (lf 6241689621) (lf 1153060608667254972) (lf 123157382692916)))) (node (node (node (node (lf 1335443) (lf 15302418532) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 9076798002144061571222) (lf 3416479)) (node (lf 1171471) (lf 103915996881045) (lf 1585320401323032608) (lf 3375433)) (node (lf 1261025489326342152) (lf 125357547602052) (lf 1007723) (lf 3211631)) (node (lf 29140078338053) (lf 7449731143) (lf 1117028512710705334) (lf 1294448))) (node (node (node (lf 11074183301) (lf 126458870415456) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 14967087323) (lf 3473689)) (node (lf 7674566190327676371080) (lf 1107986125593821334) (lf 13060772241828668530722) (lf 3424597)) (node (lf 14832328853) (lf 1035941177349128326) (lf 139104127590605) (lf 3424633)) (node (lf 6641602578041397330052) (lf 6510223439) (lf 1121531562716496056) (lf 15302156388))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 139103322218715) (lf 3457321)) (node (lf 10403111059) (lf 8389107765) (lf 1062977070777794724) (lf 3342685)) (node (lf 122606218076311) (lf 1695949) (lf 62129856946225) (lf 3408255)) (node (lf 6715398561535624495238) (lf 1728595) (lf 14020088513050138345532) (lf 117659019165736))) (node (node (lf 92918464454791) (lf 12148170899) (lf 123710025195735) (lf 3473717)) (node (lf 1237015) (lf 175925887369248) (lf 9076870068535266394278) (lf 3391845)) (node (lf 1335331) (lf 7315628109) (lf 2023651) (lf 15771762704)) (node (lf 128104984289447) (lf 1531274456344330260) (lf 210014909087838) (lf 15772057652)))) (node (node (node (node (lf 1409359877) (lf 1597552) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 136904298930391) (lf 3547567)) (node (lf 96217938911367) (lf 846776247694688404) (lf 123709890961569) (lf 3490121)) (node (lf 153933775536136) (lf 6912925767) (lf 2056427) (lf 3408241)) (node (lf 88255274378863047984037892) (lf 100949364644900102929432590) (lf 3080313) (lf 11275624488))) (node (node (node (lf 1105927) (lf 136354475212896) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 14698569883) (lf 3178789)) (node (lf 7674638256168252833928) (lf 136901614280873) (lf 55531981545509) (lf 3359063)) (node (lf 14832607381) (lf 180325276237892) (lf 1135037413930598572) (lf 3539321)) (node (lf 56627600613383) (lf 7583965261) (lf 1007707) (lf 1925155))) (node (node (node (lf 7305658333200028598407) (lf 16644923512) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670225) (lf 15101305037) (lf 3195179)) (node (lf 7748434236364146507923) (lf 12685107381) (lf 61029808136231) (lf 3375457)) (node (lf 999887088878043286) (lf 1695939) (lf 13577312605488510795824) (lf 3539327)) (node (lf 26940786663461) (lf 6107619411) (lf 141304224768189) (lf 11275165736))) (node (node (lf 92368641532038) (lf 6863008549520194945170) (lf 123710025097375) (lf 3326269)) (node (lf 100615985488019) (lf 1859779) (lf 9076870067985174806694) (lf 3539301)) (node (lf 811043) (lf 14027432077) (lf 2056403) (lf 1294371)) (node (lf 101716168319113) (lf 1540282755446358086) (lf 17249042656) (lf 1597622))))) (node (node (node (node (node (lf 1106053) (lf 1491051) (lf 1106053) (lf 1106053)) (lf 8560118005452542083208) (lf 119311441748119) (lf 3227907)) (node (lf 11611021453) (lf 1387141674136125476) (lf 1843297) (lf 3473729)) (node (lf 118209782210711) (lf 565253) (lf 128108541542568) (lf 3506535)) (node (lf 1351717) (lf 15906480269) (lf 1126035161941164210) (lf 1597598))) (node (node (node (lf 4630814725) (lf 126458199326806) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 6376104027) (lf 3522835)) (node (lf 82209907429036952849072136) (lf 100617327796375) (lf 8302034753247350751392) (lf 3260747)) (node (lf 14698143899) (lf 56630687883271) (lf 68727060930637) (lf 3539313)) (node (lf 99517145063557) (lf 14966972615) (lf 141303956185305) (lf 1597475))) (node (node (node (lf 4764917767) (lf 15301738596) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 68725987057755) (lf 3211559)) (node (lf 3422740499) (lf 12685107355) (lf 1603340847750348836) (lf 3539287)) (node (lf 990895282853200012) (lf 647245) (lf 62129856897103) (lf 3416479)) (node (lf 100616656707719) (lf 7583965201) (lf 2072701) (lf 16643981347))) (node (node (node (lf 2751537157) (lf 138555109113976) (lf 2751537157) (lf 2751537157)) (lf 97318390276241) (lf 6510338139) (lf 3227955)) (node (lf 3556941829) (lf 16980091061) (lf 13208364209366475784230) (lf 3514795)) (node (lf 270353) (lf 1053962173398220994) (lf 1007699) (lf 12214992912)) (node (lf 1333088032240467976) (lf 981902380672499858) (lf 1153060609606910140) (lf 12215287860)))) (node (node (node (node (lf 1204359) (lf 16912924796) (lf 1204359) (lf 1204359)) (lf 163834346438690) (lf 118211661586583) (lf 3318163)) (node (lf 13758472325) (lf 101716973740197) (lf 1585320401457348688) (lf 3211591)) (node (lf 2214780949) (lf 6778560517) (lf 893035) (lf 3260781)) (node (lf 29139809902597) (lf 6376005711) (lf 16577781975) (lf 15436333158))) (node (node (node (lf 10000375941) (lf 136353804124246) (lf 10000375941) (lf 10000375941)) (lf 7315234853) (lf 8255168603) (lf 3375385)) (node (lf 114910844559503) (lf 1107986675685277846) (lf 9445746396616225063072) (lf 3178833)) (node (lf 10805797013) (lf 127007486173319) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 125906229502117) (lf 16040714383) (lf 1153058410315186392) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 15772467302) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 68725987057741) (lf 3375401)) (node (lf 10403094675) (lf 1126003273486450842) (lf 1062977070778040484) (lf 3244381)) (node (lf 122606352326807) (lf 876623) (lf 131407143362735) (lf 3539325)) (node (lf 127005875364007) (lf 123709085556881) (lf 1711436586065690684) (lf 98967321215016))) (node (node (lf 139273) (lf 1378130076700524562) (lf 6376087639) (lf 3375413)) (node (lf 12147925139) (lf 499745) (lf 127008828350631) (lf 3309923)) (node (lf 15100813471) (lf 7315529805) (lf 679987) (lf 125353990062096)) (node (lf 101716168335525) (lf 186923151409220) (lf 8255299679) (lf 125356405981236)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 9076770979996205891734) (lf 3449251)) (node (lf 87420906365063) (lf 846777897163571364) (lf 141302345490649) (lf 3408201)) (node (lf 153933775552532) (lf 1630279) (lf 1941739) (lf 3285391)) (node (lf 55528894341157) (lf 5302181903) (lf 2039929) (lf 16644292728))) (node (node (node (lf 13221666949) (lf 15033262176) (lf 13221666949) (lf 13221666949)) (lf 12685025453) (lf 16846135515) (lf 3490073)) (node (lf 7674638247921714299016) (lf 101717107974313) (lf 15504023779) (lf 3473749)) (node (lf 14832328845) (lf 5436399685) (lf 139104127590573) (lf 3449251)) (node (lf 8412526040113757855906) (lf 7583965263) (lf 2056315) (lf 15435874339))) (node (node (node (lf 11208417415) (lf 917611) (lf 11208417415) (lf 11208417415)) (lf 3288703017) (lf 15101305051) (lf 3506473)) (node (lf 14161207443) (lf 8389107757) (lf 1892455) (lf 3211615)) (node (lf 122606218076303) (lf 1679555) (lf 62129856716849) (lf 3441023)) (node (lf 8486285992611741450374) (lf 712787) (lf 1711436585126035516) (lf 123156577386536))) (node (node (lf 92918464454789) (lf 12550856883) (lf 123710025195679) (lf 3506485)) (node (lf 5838659603) (lf 1614019) (lf 8781695141208057757862) (lf 3424613)) (node (lf 303139) (lf 14027432133) (lf 2023635) (lf 9664593936)) (node (lf 101716168335497) (lf 186923151294484) (lf 141304224751841) (lf 12080513076)))) (node (node (node (node (lf 2483101701) (lf 16644595832) (lf 2483101701) (lf 2483101701)) (lf 1532067) (lf 15034163414) (lf 3383707)) (node (lf 113810124955783) (lf 846777897163456660) (lf 141302345474257) (lf 3539273)) (node (lf 18924920850) (lf 5839052807) (lf 1941613) (lf 3441009)) (node (lf 88255274414894044026257412) (lf 14027448519) (lf 3080313) (lf 12080021539))) (node (node (node (lf 1543577607) (lf 138553498501216) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 16846119067) (lf 3227941)) (node (lf 1204243) (lf 101717040857256) (lf 59930162274341) (lf 3408215)) (node (lf 14832607373) (lf 1477224662940811272) (lf 1067481769849749676) (lf 3187075)) (node (lf 1324080283297005574) (lf 5436448785) (lf 16980599003) (lf 1335403))) (node (node (node (lf 1122313) (lf 16912449643) (lf 1122313) (lf 1122313)) (lf 7583703081) (lf 16980386013) (lf 3244331)) (node (lf 1220629) (lf 139100906021045) (lf 1612349146651181126) (lf 3408225)) (node (lf 999887088878043278) (lf 1794255) (lf 13577312605488510795824) (lf 10604380176)) (node (lf 22542605918217) (lf 5839151123) (lf 139105067180221) (lf 15771959336))) (node (node (lf 92368641532036) (lf 1482805) (lf 122610245099679) (lf 3350935)) (node (lf 118208171532435) (lf 1613893) (lf 136904835916005) (lf 3359079)) (node (lf 1351843) (lf 14832738501) (lf 2056371) (lf 1335454)) (node (lf 101716705222793) (lf 1540282755446358038) (lf 17249009888) (lf 14362787926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xff2434c31d07f9 0xaca435c32308d2 0x1b82155c2ab0af2 0x21b631982b38e6e) (w 0x9c4157486f8922 0x3c40d3829e90e3 0x21d61eb83fe90e7 0x21de2e6856707dd)) (q (w 0x185c30c87490d6e 0xc1426386f70df2 0x1d1c37a48798a42 0x131c43ec71d10f7) (w 0x1af4201487f8ac6 0x220608d862f0c3e 0x1a54441c7530d79 0x221e3a38744910b))) (q (q (w 0x12442e688898dbe 0x2236295844f1117 0x223e2bc858309e9 0x50c0a582c70259) (w 0x224e441862e9123 0x225623e847706cd 0xfc244bc56f07fd 0x163c19a489987ae)) (q (w 0x1d4244dc413082a 0x3bc0a0489d8ea6 0x15dc20c489f8246 0x221c38e44138826) (w 0x22862ac85cd0833 0x1cc2451c4b309bd 0x22962ce87510ea6 0x229e30b87350b3d)))) (q (q (q (w 0x1d4c35848a98dc2 0x1d1c34148ab8d7a 0x22be3a086a2915b 0x1c3e36887170e1d) (w 0x1d44458c7530db9 0xfca45ac4931167 0x1ca42b848b79156 0x1cdc33947298c3e)) (q (w 0x1c1439186c29173 0x22f62b584c49177 0x1b7c45fc7470d65 0x22c645886bc9183) (w 0x1b9c37248c387fa 0x19c2463c689118b 0x16e42fa48c9915a 0x233639b86b49197))) (q (q (w 0x1ae430d86770515 0x234623d8414919f 0xff4469c5670be9 0x235e30d875a91ab) (w 0x1acc30a86df0929 0x236e399859e91b3 0xfcc35988dd8c2a 0x88a470c3d711bf)) (q (w 0x5fc0d081a9108a 0x23963a9868091c7 0x1d0a453c8a70d09 0x68411148e78ea6) (w 0x23ae2bc829891d3 0xa2c46ec8dd0ce1 0x23be1c385ea91db 0x1c6a478c5690be9))))) (q (q (q (q (w 0x23d637f88f38ea6 0x1c72307c60f0c59 0x22a4249462d8e8e 0x198436d86a89153) (w 0x16ca47bc20f06a6 0x71c15848f98b16 0x23f62c685b291f7 0x235247fc2750531)) (q (w 0x198a1cbc3970736 0x1cca1cdc20f0c26 0x1312331c6710e8e 0xb9c2f448d58ada) (w 0x240e2e082229203 0x1b9630d86e50925 0x19c2314c72f0c51 0x207c00c49058e8e))) (q (q (w 0x1b9c33b481f8f92 0xfca484c6b9120f 0x1c8c35b48cf919e 0x13141f9890b8df2) (w 0x243e1738298921b 0x243a488c1c30555 0x23943a8490f84e2 0x232646482f491cb)) (q (w 0x1ae246cc8d907ed 0xaf42d849138dce 0x245e2c28416922b 0x1cd248cc51f0bd9) (w 0x22fc399491b8e6e 0x247e3a986fe923b 0x161415849218de6 0x16fc22049238aee)))) (q (q (q (w 0x249e22c8366924b 0x83a494c56f07e5 0x23cc3a846618cc2 0x1ce2479c5610ea3) (w 0x1866390859b0c32 0x1102495c45f1201 0x137a1f2c3e50256 0x12cc2a2861f0dfe)) (q (w 0x1dfc3c38018925b 0x24be2c982b08f0f 0x1d22498c21b04f9 0x1cdc3a448b99172) (w 0xa3445c85d09267 0x97c464828c926b 0x16e42e848c98322 0x24e62dc85ce926f))) (q (q (w 0x1942456c8ad0e89 0x24f6338893b8e8e 0x24fe32987370d09 0x120a4a0c3810a81) (w 0x5840ac83a70876 0x250e2e185868907 0xa224a2c46b07f9 0x22bc38a49478ade)) (q (w 0x1b024a4c54d06a6 0xff43ab86c18e6e 0x253639b86989297 0x25461a1894f8dc2) (w 0x1cbc30349538926 0x255e002865f12ab 0x1334268823f0a81 0x8e411f820a92b3)))))) (q (q (q (q (q (w 0x1cdc329495b8a82 0x144aa86a492bb 0x9e4157495586a6 0x258644485d092bf) (w 0x23a414d4963892a 0x2596138829a91d3 0x259e35987470d2d 0x25a609384590881)) (q (w 0x161a4b5c535099d 0x25be13d896d8b82 0xc440d280190446 0x25c629a84cd099e) (w 0xb8617082e90445 0xe22493c461124d 0x88c00c853b006e 0x49c09280cf06ce))) (q (q (w 0x249c170814b028e 0x642df83e492e7 0x25cc044808306ce 0xd41224973924e) (w 0x170406782230032 0x2bc2f5814b028e 0x25cc1e8837b06fa 0x93405180a505c2)) (q (w 0x1312057c9270302 0x184c308437d8322 0x184e13a80dc8c23 0x82c26882391281) (w 0x82e15e81a9099e 0xfbc4b9c56b0981 0x25d630a86b30dea 0x161a4bbc0ef0031)))) (q (q (q (w 0xf842e1897984ee 0x25f6441874292f7 0xafa4bfc6e70d89 0x23fa4c0c28f0542) (w 0x21cc00c88ff81de 0x2616077890e9307 0x88a4c3c19103c9 0x3c4487498984ee)) (q (w 0x124417785d09317 0x1af430f86dd0e86 0x11342dc83d707fa 0x30e061811e931b) (w 0x161a08fc5b90b99 0x14ec111498f8b7e 0x17a42df85c106ce 0x264649382e10bda))) (q (q (w 0x12524c9c3c30925 0x265e2e689959112 0x202a461c8c30921 0x12524ccc8030a42) (w 0x26760b4899b8786 0x173a4cfc9610921 0xb5417a89a1915a 0x269612f81e89347)) (q (w 0xd0c34e861b0cae 0x26a603989a78786 0xb544d5c5290b9d 0x26be373869c935b) (w 0x5b40ae49b18cae 0x18e630e86389367 0x26d612f85211345 0x46a4dbc0730685))))) (q (q (q (q (w 0xf0c2b149b981ea 0x26f62c485b09377 0x1fda4dfc30507ed 0xc141f749c18a42) (w 0x27160e487e69387 0xfdc4e3c8cd0e91 0x134428f82ff0b9a 0x1ad44df49c9899e)) (q (w 0xfc24e5c7490c2e 0x1d2435c85d10ace 0x19cc33b86170c36 0x17444e588028c37) (w 0x7bc2dc82d51392 0x72422684ef0b62 0x13b448a89c501d6 0x181c00246738b12))) (q (q (w 0x1ad41f846078c12 0xa243a4856f0c2e 0x1aca304c61b0ba2 0x15bc1f846b59276) (w 0x21bc08e46b98516 0x24ee16a860890df 0x27162dc80eb089a 0x24ee07585b91275)) (q (w 0x642e2843f01b9 0xa3c14981b30b0e 0x75415f821d0436 0xa3e2d885c70302) (w 0x211a4e4c9670681 0xd024e5c7d91352 0x5a408e49cd860a 0x27460dd89ca939f)))) (q (q (q (w 0x1f841e18521132d 0x202a4cbc5b902d2 0x13044e085210572 0x1acc37a83ef0ad6) (w 0x1cc1a086970c2a 0x11344e88305132e 0x133c4a084d0932f 0x7541478211043a)) (q (w 0x171c02d818105f2 0x2506092815c851f 0xae44e0c9a70fed 0x10340dd8073051e) (w 0x121c2d7841f080a 0x19cc4e28317132e 0xa3e2c484ed09de 0x265e3e782b90fa1))) (q (q (w 0x16c433989c5051e 0x107a147c4ed0b12 0xf844a14673890e 0x274603983409287) (w 0x1c624e9c3050fdd 0xc1440149d58736 0x27661b985cc93af 0xaba4bbc03512ed)) (q (w 0x276e0c081cf1312 0x275c0e483050fb1 0x277e07587e693bb 0xc524f0c95f0031) (w 0x1a6419e49e38072 0x12544f2c6e10c2e 0x27a606f83f693cf 0x194a4f5c271052d))))))) (q (q (q (q (q (q (w 0x1fd2159c4950566 0x187432c465384e2 0x27b60e282228cb3 0x171c4f7c4870bf9) (w 0xf0c1a1428f851e 0x19e24f9c07313e3 0x255c107461d8c3a 0x255e28f85cc8cf3)) (q (w 0x25924fac1af13d5 0x253c24a49f78572 0xf1415981e293f3 0x1cc4d3877704ba) (w 0x1cc4e041e382d2 0x269e17f84d08567 0x186e2b4861b0511 0x83a4e0c93b0f9d))) (q (q (w 0x271c1f8465f8cbe 0x159426049fb8b9a 0x1a96352835293fb 0x27fe17182dd0445) (w 0x14742bf82c911d1 0x28062b385d091d3 0x1854359874507de 0x1c8639187209407)) (q (w 0x12542b18a058dc6 0xf0c18289e6940f 0xcf2505c7d91413 0x15fc14e4a0d860a) (w 0xb9c508c901141f 0x88c1f1896e9427 0x25be0d581a50032 0x285633887470c61)))) (q (q (q (w 0x17b4148823b0369 0x133401c831306fe 0x26060f78980942f 0x110c1bc80b703c5) (w 0x21ec34b41e38bda 0x274450cc4c706f3 0x78c28f8847060a 0x61c0dc802b0062)) (q (w 0x14d450b41e39352 0x98c1e4887e942f 0x2dc0f187630fc2 0x934123802b060a) (w 0xdec11181b91396 0x147c29d85df070e 0x14740c381bb0302 0xbe449341e38b82))) (q (q (w 0xa4411d81b690ff 0x78c43f85ed036f 0x16fc28e8367142e 0xc5c17c89810b0e) (w 0x10142d881ef0302 0x13bc27685890b5e 0x28344e541e38656 0x124c37086170d32)) (q (w 0x19640f3461782d2 0x185a43fc9d10d3e 0xbe44f183890766 0x24a414549e3862e) (w 0x185433886b3142f 0x3ac08e86311437 0x1b7a159c0730566 0xf0c07584931436))))) (q (q (q (q (w 0xbfc15987e10f9e 0x8f423189e3099a 0xae415282231136 0x13b402d8181039e) (w 0x61c0f7816909de 0xcac1b383170376 0x26bc19e49e385f2 0xc5c4d4880a943b)) (q (w 0x16fc2e089e30fa2 0x16242c3851d0bb6 0x7bc4c085ab09de 0x282a2edc1bb03c6) (w 0x110c0b483171352 0x278c42c892693c7 0xe426681b70bd6 0x176c2be83e30032))) (q (q (w 0x13b402d818105f2 0x6ec0f7832b09de 0x176e43d8650836f 0x1cc18281e7098e) (w 0x28324f1c7e1108e 0x272c1e183051432 0xf841b3853513c6 0x145c28f85d90b0e)) (q (w 0xbe40f78981036e 0x13bc0dd8589062e 0x6de0f181870656 0xa624c0c2ff0999) (w 0xac03d49e3806a 0x278617c89e09417 0x28340758a1b0d2d 0x6b44e589dd0f9e)))) (q (q (q (w 0x61c4d483c30362 0x1f444ed89e10376 0x60418b89a90fbe 0x16242da840d0376) (w 0x278602d84ed036e 0x21fa50cc23b0531 0x21fe03989cb060a 0x17640ea89310b0d)) (q (w 0x6c426681b313b6 0x6042c480090072 0xacc11f89809263 0xace0c3887f036a) (w 0x161c2ee80ef0531 0x24c400c82b304ea 0x1f8442c816910fe 0x60418b82f913c2))) (q (q (w 0x61c277805b0376 0x16d4202840d03c6 0x78e2768589036e 0x68413a896d0445) (w 0x24c60e4880a8567 0x13142b589df07e5 0x1a5c30a86b30dea 0xf0c4ee8803141a)) (q (w 0x145c18984cc8deb 0x161a4b6c96f06b6 0x1bd413a82b30a3a 0xbe400c893112da) (w 0x16c0c08589062e 0x76c0c384ef09da 0x202a159c1c50392 0xacc0d381ab0dea)))))) (q (q (q (q (q (w 0x10140f181db0392 0xc5c0c381b70b6a 0xa2a0dbc4ed0b12 0x17742c341e381d6) (w 0x202411142b3852e 0x64439818105ca 0xbe4159827504e6 0x58237ac05b0302)) (q (w 0x1c8c34d40af815e 0x2ba4b6c6350d37 0x16c24380a302da 0xb2c0b140a385f2) (w 0x9f2057c5c10b0e 0x22c12240d981b2 0x16fc1b3876704ce 0x3642c385d90bba))) (q (q (w 0x28c057822302c6 0x22e0c086f505f2 0x88a051c1c90f09 0x14dc22085870596) (w 0x133c1b385e10bb2 0x22c05140af92e2 0x22e27781c9038a 0x161c06c89b30f25)) (q (w 0x22c110851d0eea 0x13bc0e481c50dea 0x25b408e408b8302 0x1bc0758a0d0147) (w 0x202405787e71006 0x1bd40b4808b0792 0x16d4204840d080a 0x16c0c0831705f2)))) (q (q (q (w 0x7140e4832b09de 0x45a045c58909da 0xf0c0758a0d12da 0x17760b487e71006) (w 0x17742678517015d 0xc5c17c889b01ea 0x17764b383f2815f 0x25ac40189dd141a)) (q (w 0x1f9c1e1836701d6 0x2bc1ea83e11012 0x16c0c0831705f2 0x76c19584ef09da) (w 0x124a057c1c50392 0xf0c0b48a0d129e 0x1bd623183171006 0xd9c01b843b0291))) (q (q (w 0x178c2f083130066 0x133c268896b0a2e 0xaf42d580af0dea 0xcac27782f90116) (w 0x162427681c9036e 0x20244c8408b9262 0xbe40e481c50116 0x1f42045c32b0302)) (q (w 0xae44f540af9352 0x110409387808877 0x249c2f5853b06ce 0xaba37ac2f90fbe) (w 0x10144ed86f50afe 0x16242da8409081a 0x13b40e782e10656 0x6ec4d481810fbe))))) (q (q (q (q (w 0x4943c046f5862e 0xd9c29d8223059e 0x249c2be83e10bd6 0x249e3ef82e105f2) (w 0x118c2ec84cf0c2d 0x16ac493889b0b0e 0x1bd44c882a50542 0x6042c482f9039e)) (q (w 0x13bc1e1832b00b6 0x6ec4d487df09da 0x6ec18b80af062e 0x1d8a057c08b036e) (w 0x27c230bc07300de 0x21c2051c0730146 0x14dc26746f58572 0x134417f83f29137))) (q (q (w 0x272c0c8887e924f 0x25ac3f087f71263 0x14742df896f86ce 0xbe415c82a10b0e) (w 0xaca4b8c1bb062e 0x21fc0c887f704e2 0x1f844ed889b1396 0xc5c4b885b110b2)) (q (w 0x13bc27681bb0b12 0x21644b742b38656 0xf8420285b50572 0x24c2202c31705f2) (w 0x1fdc2c385d9099e 0x16d415c82a10fc2 0xaca43fc1bb0b5e 0xc5c202887f081a)))) (q (q (q (w 0x13bc27681bb0b12 0x22c057880b0656 0x22fc318408b836e 0x120dbc3f3015f) (w 0x260a159c6030c02 0x26a43f24405857a 0x22c432880f0392 0x22e0dd8317051e)) (q (w 0x27fc21d89770531 0xa3e0e782710572 0xbe40c0805b10c2 0x180606b858689df) (w 0x19ba277c4ef101d 0x1c8c32a46039106 0x251243fc6350cab 0x1cc08e4931862e))) (q (q (w 0x1af430f862f12df 0x7243f281691262 0x24c607583d7101e 0x1fea4b8c8930801) (w 0x22c41884ef1262 0x1b1446b85f489df 0x235e1eb89448d8b 0x100a498c46b1319)) (q (w 0xc5c498497781ea 0x263630e81e29307 0x26461f880af022d 0x26ce0bb817b03c5) (w 0x22c27789830ffd 0x16c0c082f9051e 0x260c4e287eb1056 0x24da147c08b09de)))))))) (q (q (q (q (q (q (q (w 0x1f52277c6150e8a 0xc5c0e489839352 0xfcc19d84929397 0x18bc35886dd023a) (w 0x11ac4a286bd0c3e 0x3ac0b4831707ae 0x2786093836693bb 0x1a14319c7370c65)) (q (w 0x1ffa50dc11713e3 0x6ec4ee882d1396 0x7244d487ce9397 0x6ec18b87f70fce) (w 0x26144c580189353 0x16c0c082f90572 0x120c02f89b8930b 0xf243b3816d0176))) (q (q (w 0x18bc36e84930766 0x202c3c286bd0c3e 0x121c18b846b128a 0x754126824702d2) (w 0xbe44c282e7080a 0x272c4d4805b0302 0x187e1eb808b051e 0x260a461c46b1185)) (q (w 0x187c41682e7080a 0xc5c17c89cb1352 0xa3c02d81bb0302 0xbe4199408b8116) (w 0x17d44ea854c851f 0x39c034811c8667 0x187e39f863c880b 0x46a4a2c9f10235)))) (q (q (q (w 0x11ac248498380e6 0x26a6073811c930b 0x2e24e5c19103cd 0x15a42e849d5810e) (w 0x185433887450512 0x18dc48382888c2b 0x22c645884928ce3 0x25b408d49078806)) (q (w 0x272e03989ca93bb 0x230a50fc46b0fa9 0x372461c44707ba 0x16e42e94a218246) (w 0x288e2b482888ba7 0x2cc05d808907a1 0x231e4638494944b 0x56a513c7530c9d))) (q (q (w 0x14842e64a29819e 0xb3416585869457 0xd4c45786d6859b 0xb1e16382ea915f) (w 0x28aa516c25d05e9 0x35c1f34a2f8e9a 0x17d43a8855a9463 0x28d615c85b09467)) (q (w 0x5840ae83ab13c1 0x133a44ac2f9112a 0xd024f0c4d10702 0x129a51bc1e91362) (w 0x271c1f74a39873e 0x28f632c81e49477 0x1bca50dca1b05e9 0x15b42614a3f8ea6))))) (q (q (q (q (w 0x472521c28b1483 0x291603981e910fe 0x7a2523c32b083d 0x28c42c34a4980e6) (w 0x14741b2851b1036 0x292e2b584de9463 0x107447c4a4d8802 0x293e04c80ba91f3)) (q (w 0x17d2528c5450be9 0x1cdc3ab48f391e6 0x13fc25b84f894a7 0x1c0864a558b12) (w 0x259c1a24a578012 0x296e49986f694b3 0x104252ec4c70b9e 0x278c21d4a5f88f2))) (q (q (w 0x187c32d49e384e2 0x104230fc20f033e 0x105a530c3e108ea 0x298e2c9810107c6) (w 0x22f618288bd07e5 0x1af2532c5650b99 0x22ac1f84a67944e 0x1b9c3834a6990ea)) (q (w 0x29b617f84d294d7 0x13842e788e70dfd 0x1002473c4b30a42 0x1a72537c4e51176) (w 0x6e414b4a6b94d6 0x1c02538c21504e6 0x16c1584a738e8e 0x61c14f4a7580b2)))) (q (q (q (w 0x29e61d4855094ef 0x23da53dc23d0295 0x15ac2714a7d8a96 0x2216442834094ff) (w 0x1c7a540c4b709e9 0x1c0c2ad8a838e6e 0x2a1e2c282ae950b 0x1382544c71b0ac1)) (q (w 0x239a542c521150a 0x1002473c5b90a8a 0xf5c18e88991156 0x12cc2a28a849517) (w 0x2a3643e855a950b 0x156a547c54509bd 0x159426f4a918a8a 0xfd44e385d49527))) (q (q (w 0x1bda2eac30b0a56 0x242c26046f78e6e 0x2a5e28f85e6952b 0x23ca529ca530e05) (w 0x1c8c38248f38b72 0x1ace53986b28e0b 0x274c1f94a7389c6 0x11ec2564a9987ae)) (q (w 0x2a7622e84ae9537 0x2a7e23a84570951 0x173a37fca270dfd 0xc5c27e4a278a42) (w 0x2a8e0dd85431543 0x2976182852114b9 0x16d237cc7230df1 0x1a62552c58909fe)))))) (q (q (q (q (q (w 0x26412946999506 0x2aa62bf8298954f 0xfcc22180df0bd2 0x2a5c2634aab87de) (w 0xa7c14c81870afe 0x2ab60e782ac952f 0x16642e889330e69 0x1cc2557c5b91267)) (q (w 0xbfc1c44ab19106 0x2ac41ff4ab38a3e 0x17a255ac3d70b32 0x4941674ab788be) (w 0xa4015829e9573 0x29de06f8a769577 0x24762cc891d07e1 0xc744164abd87ae))) (q (q (w 0x2b062a284e0957f 0x10042628a3f0d79 0x1af6259831d060a 0x1a74373873b0b31) (w 0x2ac42cc469d8686 0xfbc4e385cc947f 0x2b0e2c182969563 0xa6a562c3c70689)) (q (w 0xdec2574ac78b06 0x184630880049593 0xac2565c0710689 0x2640b04acd83a6) (w 0x2b460d9829a959f 0xd0a569c24f0559 0x15142b08ad58d32 0x12cc2704ad7878e)))) (q (q (q (w 0x2ab62c88aac95b3 0xa6a56dc59110e1 0x2a0c39a4a199432 0x2a0e2ee83408e6b) (w 0x156a56ec1bb0555 0x1dda316c7450c5a 0x26823a2c25f04ba 0x1a3434549a18a42)) (q (w 0xaac12681608d17 0x2b861e3856295bf 0xc74571c4b309c5 0x2b9e11a826895cb) (w 0x2ba62a2831d14dd 0x2bae02780530165 0x1c0a576c0570559 0xbfc01d47038e6e))) (q (q (w 0x29a61eb8a688e6f 0x105a577c5b914b9 0x15ec2694af1862e 0x240e48185e895e7) (w 0x6e257ac3051095 0x2bde0bf8031047a 0x171213ec18304f9 0xbe419a45c58a3a)) (q (w 0x12e617e84b8866b 0xc4a1f3c2fb07cd 0xbdc18a431385ee 0x7560c081d4862b) (w 0x75a0ecc18103b1 0x14642a841d78302 0x14fe28b853e8aa3 0x14f22a0c5170a81))))) (q (q (q (q (w 0x5fc0dc453d8a2e 0x6d60bf81b48373 0x36257cc58d0de9 0x163451a40d98596) (w 0x28d628c8a788597 0x14c2299c50f0a65 0x143c29745318a1e 0x6fe0bc81be8a5f)) (q (w 0x9ba0e0c1790381 0x5dc0cd426f82f6 0x1536288854c8337 0x67225ac5130969) (w 0x5dc0cf419d82ee 0x278e15c89e2833f 0x256a4edc59113b5 0x5bc44a495b8a2e))) (q (q (w 0x29c610f8a70912b 0x175253cc577150d 0x11c41cb45d588a2 0x29f62888a7c872f) (w 0x12306c60d0009 0x182c00246058c0a 0x182e31280ca800b 0x83a065c6270195)) (q (w 0x197410746258cb6 0x8ce3328232841f 0x9ba313c66704dd 0x19ac137465b8cd2) (w 0x9be336826e8cbb 0xd4a332c6a106a5 0x1a9c1a946678d46 0x19ae35483528cd3)))) (q (q (q (w 0xe721a9c6ab06a5 0x1b24219439d8d5a 0x19b637684b48867 0x12d2350c6f10969) (w 0x1bac25a46a38dde 0x1a9e3958570896b 0x182a2b8c72d0ae1 0x1d4c1ce460b8ea6)) (q (w 0x10ce3a38432873b 0x188a353c7470d4d 0x1b9c31b46238e46 0x32e34680ca8c6f) (w 0x1892119c68d0465 0x1cfc33246258e7e 0x12d639f84b48ccb 0x1812346c7410d99))) (q (q (w 0x1d0410746058e82 0x199e3a08666841f 0x192231fc72f0c7d 0x1cbc34846498e5e) (w 0x189e39786268d23 0x1902336c72f0cd9 0x1c5c00246418e2e 0x19a638b8668800b)) (q (w 0x1a4a31dc6db0c75 0x1b6c36946938db6 0x1aae36d86d88d53 0x19aa306c6db0c19) (w 0x19fc322466b8db6 0x193633f864c8c8b 0x9ba33ec67f0cf9 0x206c00c426f8cfe))))))) (q (q (q (q (q (q (w 0xd761ae80188cff 0x6217dc2fb0031 0x1e9c00c42f785ee 0x1b2640c80188d5b) (w 0x6217cc2f90031 0xd5c00c42fd85fa 0xd8e1b1801886af 0x62366c7d30031)) (q (w 0x208400c46d3902a 0x1b6e40e80188db3 0x62373c8110031 0x205c00c46eb8ffa) (w 0x1bbe40980188ddb 0x62378c7e90031 0x5c1b340198ed2 0x1c5e3d48366802f))) (q (q (w 0xd9a006c00d06cd 0x1f0438b40138026 0x19fe3e0867e86cf 0x36225cc1850971) (w 0x5d435640d98306 0x1b263df86c88d5b 0x1a8217ec18505f9 0x5f435146a182fa)) (q (w 0x12d60be84b48d47 0x1b32336c17d0cd9 0x1ed436946cd8f3a 0x1b663e686d88da7) (w 0x1b9a36dc7c50db5 0x1e9437546e78f5a 0x1bb63dc86ec8dd7 0x1bc2377c7b10ddd)))) (q (q (q (w 0x1d8400c46f18f42 0x1c5e4ed82aa8033 0x290a105c5050415 0x229c17a47238322) (w 0x64446a82868e57 0x1cbe13686788e5b 0x1cfe1468289031e 0xa6c50c802b0371)) (q (w 0x241443d872c8e83 0x4c00b881e8e5b 0x130a3a3c85d001a 0xbd42b2868310f6) (w 0x1d4e0c88521136a 0x187437b8a41050d 0x14842e7874f0e92 0x164427c47618322))) (q (q (w 0x17a23d3c1c90ed3 0xa223d4c53f0482 0x2b82331c59b0cc6 0x1fc23e0c2630a42) (w 0xc7c30347d3863a 0x1fa61ff840307be 0x1ff63fb85450fe1 0x1792408c1a70535)) (q (w 0x1cd42b147a98f52 0x13d239ac3c70b32 0x1be426148138392 0x1d8414385650cea) (w 0x1d4a40ac5210322 0x20523a9c25f05aa 0x2f23b0c7610ad2 0xb4417a48158766))))) (q (q (q (q (w 0x206601a8296902f 0x26ea40dca7104e6 0x2bdc0a5481d8e42 0x130a4dac29f1043) (w 0x276e43d888714ca 0x25561ed83d912a9 0xfda50cc3c30689 0xd12521c11d015e)) (q (w 0xf0450349f993f2 0x61c2624a658a46 0xfbc06f856b053e 0x29c645f887b07ee) (w 0x241445f89290511 0x182630d86089253 0x21c230dc1bd0cf1 0x8fc0dc4679820e))) (q (q (w 0x15fc14b8299006a 0x792570c5ed0bd2 0x206c14c4afb8376 0xf041a9481b84e6) (w 0x15fc2f54afd8772 0x2c06291855895ff 0x124a581c57d082d 0x2c1e2b08b058be6)) (q (w 0x2c26312867b05b5 0xbd2585c1e5031a 0x14442ad4b0d84be 0x5dc0f24b0f8a1e) (w 0xf844b44b1182f2 0x1c9a4b4c5bf08fe 0x3fc06e4b138c72 0x3bc091827507c6)))) (q (q (q (w 0x2c5e04186d3162b 0x2c1a58cc7270ab5 0x18aa583c6e90e4e 0x114315c0fb000a) (w 0x46c0f480e901c6 0x19645888639023a 0x19ac38885329637 0x2c7e1ec83f0963b)) (q (w 0x124c225846d06a5 0x1ce2590cafd092a 0x2c962d18b238caa 0x2c9e45f80df07e5) (w 0x1242594c44507dd 0x2462595c44508ce 0x2cb624a85630886 0xa72597c4bd0d4d))) (q (q (w 0x2cce06f8b31830e 0x1ce439083c31659 0x5a42d1873b118a 0x240a2d1c4870bfe) (w 0x214c24881cf0886 0x21743e485450be6 0xe6c11285251632 0x1f1c3748b2b1642)) (q (w 0x2c2c17a490390b6 0x6ec481868b0cb2 0x9fc3cb8107056a 0x5a442d87c70b8e) (w 0x2034138882f0b26 0x582481c4870bfe 0x112c5324b0b812e 0x47459981ea94cb)))))) (q (q (q (q (q (w 0x2122319c95d0c66 0x10522d1c5a31206 0x1cc0f54903820e 0x2c8634c83449633) (w 0x158a547c4b3151d 0xd14596c1eb097e 0x168a59ac0730786 0x20c05e45a385ce)) (q (w 0x1cc1828344966f 0x2cee28f85589673 0x1252585c1051615 0x130c3d94b3d8782) (w 0x168a59fc17702fa 0x227431745a384be 0x2d0e29084c09683 0x217a5a2c44d0929))) (q (q (w 0x2d1e28785150b9e 0x2bf25a4c5b9144d 0x173424a85bb0736 0x148422689da9697) (w 0x6b41c2824493b7 0x88c00680f10296 0x49c09286d3162e 0x57404b809b0132)) (q (w 0x2c5442287b502c2 0x15841cc8492962f 0x2d365878afd06a6 0xbfc04181ad0075) (w 0xfbc36c822301be 0x25c04c812507e2 0x1840b0815d12aa 0x41c0b6805f00ce)))) (q (q (q (w 0x1dec3cc8b1b162a 0x125423183c90772 0x1f3432c8b110922 0x7020d6c80f10c2) (w 0x6340f284c30966 0x2c6c16d80610a4a 0x11145a6864d0cfa 0x2c3c532827f035a)) (q (w 0x212c0b482f50cb2 0x1cec46288bf0d16 0x1c8439e873310f6 0x2d2a0d6c5a10e72) (w 0x221c4ed8521031a 0x1cda33ec44d161e 0xfbc57386d301be 0x2a4124809707e2))) (q (q (w 0x18458b816112aa 0x41c0b6805f00ce 0x200c3c68b1b162a 0x1dbc248846303b6) (w 0x196458883b90792 0xbd416884950782 0x11340b4867d0d16 0x1cec46288bf035a)) (q (w 0x1cf432c8b110e66 0x168439c8721161e 0x1732054c5a304be 0x26bc59a41ad8a2a) (w 0x1c8439e86590e76 0x209412f85a10e72 0x221c08f40a98152 0x1cde290811e8cfb))))) (q (q (q (q (w 0x20743a549db9092 0x97c433852113b6 0x207605485a31092 0x276e07f8105103d) (w 0x2a4433844d1039 0x9c416040a98b46 0x79a2d1c29f053a 0x18408d881d808a)) (q (w 0x25d2532c6590c72 0x1c2c2984b17860a 0x8ac1b78b358cca 0xf644e14b4b8a1e) (w 0x12441c78b4b169b 0x1cec4628b17092a 0x5a42d08733117e 0x143c59a4b178152))) (q (q (w 0x79a5a5c22b166b 0x19943574b4f830e 0x2d4611585308d5f 0x1b62313c6270cbd) (w 0x6b25a9c1090202 0x5dc0f341ad8a1e 0xbb45574b5582f2 0x14ac185897496af)) (q (w 0x2c5e5ab8b1696b3 0x12425abc1870b45 0x11c2714b5b82d2 0x19c074811c96bb) (w 0x130c37c873896bf 0x137a5b0c4b30b3e 0x2d721ccc3930732 0x18e439e4b5d808a)))) (q (q (q (w 0x2d962cf811b16c7 0x131a5b3c4b30981 0x181a5b4c37106ea 0x2d2a5b5c6a501c6) (w 0x11c1a14b4b86ea 0x46c08e80c10c56 0x12240b481e10326 0x130c28988f683c3)) (q (w 0x1684399887b16d2 0x11b45a58b3f03c2 0x18e458b80a9084e 0x26bc399887b0e7a) (w 0x78612b85a10e76 0x143c5a8839b0e25 0x145428885f49697 0x2db61da88f696a3))) (q (q (w 0xdb412b8177088a 0x5a439d88c50926 0x1684398889d16a2 0x2d842b2833296df) (w 0x1ccc43d8b4b0986 0x1684398889d16a2 0x15945a584c28667 0x21ec19983910bea)) (q (w 0x1684398889d0e66 0x1cc5aa433386da 0x124c5b783331697 0x196458b80a903c2) (w 0x168439d88c50e7a 0x1302054c25702d2 0x2d8c2d041e18ada 0x2dbe2598b5c8667))))))))) (q (q (q (q (q (q (q (q (w 0x11b424983910be9 0x27f64fe85ce96e3 0xbda5b9c3b50685 0x11340544b758072) (w 0x37c14e40a9962e 0x2994599811c962f 0x25ba599c63900c2 0x2d7c3d9862b01c6)) (q (w 0x1cf431c8b331306 0x9c442582e70b42 0x2a422681691006 0x2de607a898296ef) (w 0x2dee07180c907e1 0x183431f819f14c9 0x9fc5bd86610cbe 0x18e45af87b31086))) (q (q (w 0x18e412b898302d2 0x1cf439988bf02d2 0x4c3694b7d8b42 0xfba5bfc00d002e) (w 0x2ddc5be4b8186d6 0x19c0f540a98152 0x2dc43334b778326 0x159453281c10c8e)) (q (w 0x8c40f28b610986 0x1ccc43d8b09031a 0x1cec4628731113a 0x168439e86591622) (w 0x2996222844b089a 0xacc08b80c70e51 0x19ec1f683e91666 0x201c16d84c104e2)))) (q (q (q (w 0x143c28a820d0a26 0x18e4398827f14ca 0xb44588873310f6 0x168439e865916ee) (w 0x1cf434582f5089a 0x45a1f4c0a90b42 0xccc08b4a658c6e 0x2cce59281e88667)) (q (w 0x2c8e2d08b2303d5 0x4745b0c87f03d5 0x2e0e4d7873a96fb 0x2d5a5c2c56516e1) (w 0x2d5e08e81eb01be 0xfa25c3c3b50925 0x20842d143e982d2 0x2dd60bf8b749043))) (q (q (w 0x2d5a5c4c1070569 0x2d5e0ed86390cb2 0x25d25c5c2d1155d 0x25525c6c36b06de) (w 0x7a41f7850f008a 0x196445f89750236 0x1ccc5c683b50c72 0x3a42d089f90e7a)) (q (w 0xc1459181771486 0xfa61f480a900e6 0x197c314c62901f5 0x7a402281ad1622) (w 0x46c08e80c10cb2 0x144c26041ad8c72 0x1c1439c4b8f8a1e 0x5a41f44b918b3e))))) (q (q (q (q (w 0x2e4e0dd82b487d3 0x8b430f4b9581ea 0xad403381bb03ca 0x164c138810716ae) (w 0x1cf432c88030f1a 0x5a439585a105a2 0x1ecc42180a904fe 0xdbc43b40a987d2)) (q (w 0x1c4429743e986d6 0x1c642a6461f8cd6 0xca434886a48e23 0x2e5e023862a8e33) (w 0x26bc5af83050682 0x46c08e80c10e76 0x168439e863900e6 0x2a605488250f56))) (q (q (w 0x23da5ccc2570cc1 0x4c3734b9b85ae 0x2e764158017001a 0xd12054c1690151) (w 0x23da4a7c493129e 0x119c23689f90606 0x95c47b80730776 0x119c236885b0f8e)) (q (w 0x1cc18289f8973f 0x18cc16889369743 0x2e8e3418685110e 0xeec5d18b9b05e9) (w 0x119c5cf80731742 0x9c442d87c708da 0x1cc0d64b9b901a 0x1b7c16b888705da)))) (q (q (q (w 0x2e6c248899f0dd2 0x2a4424844d0b72 0xfcc06f8820835b 0xf54173816d117e) (w 0xc1459c84150d2e 0x121c12e87790846 0x2e6e221884903b6 0x205e345881716ad)) (q (w 0x2e6c40b869f1671 0x118c03988490912 0x254424a4b578f2e 0xc5c4e483ee92a3) (w 0xc1420a841307aa 0x1e5c0838b570846 0x6b4433848708c6 0x20342c980731092))) (q (q (w 0x1e5a4e4c0a9105e 0x2db44a74b57820e 0x95c2258445060a 0x1cc424885b0f8e) (w 0x63411884c696db 0x18cc34282f505b6 0xc1433282e70cf6 0x124c1b683b5088a)) (q (w 0x2db440b86e90dfa 0x2124433885b04fe 0x2e5a16dc27100e6 0x3044fc89510612) (w 0x1ba431c811b023a 0xfba319c0730922 0x2d3447b467b87b2 0x95c31983b50776)))))) (q (q (q (q (q (w 0x1ba436f8817117e 0x20344e482db0922 0x21240d6885b0f8e 0x472054c0a900e6) (w 0x17042f541ad93e2 0x18ce184834085b7 0x13022edc5db03cd 0x29c436f481794b6)) (q (w 0x27e618b84129393 0x2a25a6c0830171 0xb2440d40a982d2 0x27ac4f181b89037) (w 0xbfc1a04b6d8572 0x2e6e2dc899e972f 0x2e7e23684670cd5 0x2e8623684670d49))) (q (q (w 0x2ca25d1c8bf07e5 0x21fc08d4b2987b2 0x2ce458d869e90ff 0x19e615c8678974b) (w 0x2a42c5880b0f2a 0xf0c58d8b068153 0x2a603980a904be 0xa5a58dc44d0921)) (q (w 0x124a5d3c18302fe 0x203a5d4c11d10da 0xb445014bab889a 0x14844ba4a0394e2) (w 0x2a25d6c44d14e3 0x16ec2e640a982d2 0x2ec645682f4975f 0xbe40c1898f06cd)))) (q (q (q (w 0x93c0ea436785fa 0xa725d9c4f909e6 0x146c25c4bb585ce 0x103e2078a788973) (w 0x230624888c107e1 0xb9c40cc8190531 0x2ee6078829c976f 0x130c56c81dd0ab5)) (q (w 0xf8c17d4bbb8e42 0x124445985f4977b 0x2efe04c80b89167 0x16ca5e0c6391371) (w 0x97c5d24bc3883e 0x2094039882d0786 0x2ca054c0a902d2 0x1c0c3424ba5812e))) (q (q (w 0x23144cd468595b2 0x2f1e1d18550978b 0xed419e83930925 0x2c5e1688b169793) (w 0xca25e5c63f0335 0x2f361a2833d00c6 0x137a5e7c3990925 0x2f3c5e8c391071a)) (q (w 0x2f4e18b833c979f 0x66a5eac1c30559 0xb542e74bd7845e 0x2f6e06b83e697b3) (w 0xaaa5eec8c50e75 0x16e44504bdf81ea 0x11dc0ae48a18a8a 0x15142dc8a3297c3))))) (q (q (q (q (w 0x2f962fb85b297c7 0x280e1828a0311b5 0x1f02566c5911599 0x2b5a3e0c3c71642) (w 0x147c26a4ad7863a 0x1b7444183fe9643 0x1c145474be78922 0x13c40eb4be98d86)) (q (w 0x22a2278c05b049e 0x220c43448a98786 0x151c18d84de97d7 0x1584502849497db) (w 0x22fc36f898497df 0x26542eb498587e2 0x2fc629b85ea932b 0x13d253fca7f10d1))) (q (q (w 0x24c2045c4f30116 0x13325f9c7db063a 0x2ca5fac4ff096e 0x1b325fbc099048e) (w 0x1b325fcc0fd0206 0x2bb457c4bfb81de 0x75a576c2710b1a 0x12dc0454bfd80ae)) (q (w 0x16c25ffc58909fe 0x17d2600c58909fe 0x3e43084c038a92 0x1a941a987e901ee) (w 0xc641cb839c8fd3 0xe5e44e88830a92 0x2d0a1cec8bb09bd 0x18fc3524b438966)))) (q (q (q (w 0x1d463a88558980b 0x301e25983051219 0x2b1256bc06f15ad 0x247c5264c0980de) (w 0x91c0eb4a4d9106 0x303634a83429817 0x27d2607ca9507e5 0xf5c57449f585c6)) (q (w 0x30460788ad095d3 0x130a609c97307e5 0x3c45fd4c158966 0x53c0aa814297f7) (w 0x266c44485d6829f 0xfda0aac44f0a4e 0x199c3028451061a 0x109c21683f0861b))) (q (q (w 0x175e07588de885b 0x19da444c4b70b0d 0x1d8246fc28914ca 0x5340854a6585aa) (w 0x5362a18bfe8217 0x129a60bc9090511 0xecc2534c1982e6 0x28e623c8a389837)) (q (w 0x2e0e2ce8b830681 0x1ca260ec3a502c1 0x28fc2004c1f8b72 0x30862c78416947f) (w 0x1712611c23f0369 0x2e4426f4c25859a 0x309e34582f49723 0xfca495c5f71255))))))) (q (q (q (q (q (q (w 0xf342564c298d62 0x30b630e86fc9857 0xa22617c1650295 0x2342618c7290cde) (w 0x16242d748d1883a 0x294452984de9867 0x30de27f8c32986b 0x30e620880590829)) (q (w 0x156261dc31309a1 0x12a243ec4c110fa 0x2540b04c3d82de 0x15cc2be8c38812b) (w 0x2b2656485ec987f 0x1342620c2430a81 0x11f42534c43896e 0x311e23a8924988b))) (q (q (w 0xa2260bcc1707e5 0xb5c4d546038c06 0x11740b784a69357 0x98c1e385609893) (w 0x313612085409897 0x16d2220c4570881 0x24b434a4c4f8a06 0x314612f8560925b)) (q (w 0xa7a629c1690925 0x25ac18985e3006e 0xaf40d484d1099e 0x2be057811898ab) (w 0x104262bc4630925 0xf8420a4c59866a 0x134461184cc98b7 0x7241034c238b02)))) (q (q (q (w 0x17ac28f856298bb 0x31861d984aa98bf 0x1a9a631c5930569 0x16c19a42838506) (w 0x319e0e482b098cb 0x6d2634c6490381 0xadc14c4c6b847a 0xadc0d4896498db)) (q (w 0x10541988bbc98df 0x15425dec58f0826 0x16441564c718496 0x28fe1eb8a3e98e7) (w 0x2b9418e81df0681 0xdd4213835283bf 0x25e62c8897898eb 0x222e22685b91115))) (q (q (w 0x8ec63bc0390369 0x138a63cc4cf099a 0x12dc3d34c7b837e 0x17341b8833c98fb) (w 0x22ca63fc527077a 0xb6a640c44d0b72 0x184216dc22305c2 0x14ca641c0e501da)) (q (w 0x28a2642c19105aa 0xf846234a29819a 0x1cbc1444c4788aa 0x321e16c85d08e5f) (w 0x31f229cc53909a5 0x239c3e14c7d8a02 0x1af61eb86bc9913 0x322e35681030ef9))))) (q (q (q (q (w 0x2bb4066898b0d59 0xae448782b915f2 0x323e07886ac991b 0x3246066877d0206) (w 0x1382644c1791911 0x1e6c12f8a490dfe 0x32242a287b318de 0x32343e5817d02f2)) (q (w 0xae4138829905a2 0x1a9c3284c898f86 0x97c3d58a4907ae 0x31bc552879b083a) (w 0x1f0c0be817b02f2 0x1edc64687cb0b72 0x2cfa644c2b91912 0x1ecc2908a2714b6))) (q (q (w 0x1f2c3e185b91912 0x9c414c82d1191a 0x21fc5aa4b3f8572 0x2cfc3d7816900e6) (w 0xab259fc0f51922 0x2d5615c858d04e2 0x1ab447484b90c01 0x2d5402b81c30392)) (q (w 0x2cfc3cd8c6f034e 0x27dc14c858d02ea 0x180613882b91922 0x23a63de817513fd) (w 0x138a300c60115f1 0x2cfe0be8179063a 0x2b063e18ac10f6d 0x2b025aac443155d)))) (q (q (q (w 0x5e45a5879b0a02 0x247c39e865902fa 0xc1426241798e62 0x21ec0bc87b31583) (w 0x5f40bb85990e66 0x42447d41798f8e 0x5e6300817891f7 0x2b02592cb251695)) (q (w 0x1ecc644c17d02ee 0x16745b1811c991b 0x71c0778c8e96c7 0x324615b82710562) (w 0x322c0d38029040d 0xab402b8c8e9917 0xadc1388c91019a 0x3341548c8a991f))) (q (q (w 0x5e664782b702f2 0xadc13888e9052d 0xaa60bc82b71222 0xb3c0e380cf0d59) (w 0x68448882230556 0x5e41548035052a 0x1ef40ba8c8f0ae6 0x1ab20bac2b704e2)) (q (w 0x70c15580fd0206 0xa6414d81a711d2 0x1df40ba82b704e2 0x5e60e78a8082eb) (w 0x1f1a14ac8d307fd 0x5d43cd8601164a 0xaa6036811c82eb 0x17aa300c1b30625)))))) (q (q (q (q (q (w 0x110c28f86ad85a2 0x5ac24a85630e56 0x15421e4c2630792 0xdcc19e477d875e) (w 0x234e4ab84ce8f7b 0xb4474c3810625 0x2c962318a509503 0x17d25a5c6551695)) (q (w 0x1e8a645c5b908d6 0xea4147417582ea 0x1332648c4f5191f 0x24846444c9386f6) (w 0x163415d85b49913 0x1e7c33789b2992b 0x5f40bd8c1f02ea 0x23744d9417d87ae))) (q (q (w 0x246260fc1750f3e 0x90c29f4c9785a2 0x112c59e4c99870e 0x5dc0bd88ec967b) (w 0x1f1a0bbc1750f3e 0x11ac247417b983e 0x1ecc6448b3e91db 0x1ece28185050f6e)) (q (w 0x1ede2c682bb0b62 0x26cc59fcb4b0ce9 0x5ec3d187b70f36 0x1e7a3dbc1750f3e) (w 0x2c424d9c1751366 0x97c4d986750caa 0x107c64a4b118f86 0x1e6c3d983f90f46)))) (q (q (q (w 0x5f43e585f71622 0xa1a0bdc17b0f6e 0x994527417d91ba 0xe861d084ae8f67) (w 0x2d6a3dbc5bd0d4d 0x16440bc47cb88d6 0xdd41b6856282f3 0x293e13b8ab891bb)) (q (w 0x2cfc3cd8c950f45 0x2c462828c8c8f47 0x124c22586291741 0x3ac1e1899d022e) (w 0x1e8c20e87af02d2 0x1e7c3dd80030002 0x1f0c0bd87ab02ea 0x2c4433b88c50c6e))) (q (q (w 0x19d437c8b3f0f36 0x5dc3e340019366 0xe418940018002 0x5de22d8ac88007) (w 0x2942000c0eb0001 0x43cf417b94a6 0xe1c620400182ea 0x18a615c8aec82eb)) (q (w 0x2342045c5890115 0x1624444479b8b16 0x1e8e2c988fa8f3f 0x2d623d5c50f18e9) (w 0x143c58e47af88a2 0x1f0e1168c848f77 0x31521cbc471072d 0x1c03f47c78a0a))))) (q (q (q (q (w 0x15d427d407d80fa 0xdb45c6407f89ee 0xfa622883e889ef 0xd4a1cbc3b7072d) (w 0xdf227dc4450896 0x32640a5437d8966 0x1cca468c5ed1113 0xa2a47dc59f1252)) (q (w 0x29641f749b38332 0x2ac2529c3d7060a 0x2ac62b2856b097a 0x2b260de806103cd) (w 0x2bb62c682bb0b61 0x4b2484c9090519 0x52c0048b1182de 0x6e657b81b90292))) (q (q (w 0x24062df84591201 0x2b9225cc4b90b0d 0xe042f64b1d8d66 0x2d2e15c88fc967f) (w 0x270c1f98c8309f5 0x3dc2004b598002 0x2e3618e8b5b87be 0x307e1458c2d0989)) (q (w 0x21d2620c4210951 0x31d608b8c559126 0x414681970e5d 0xf0c2908994990b) (w 0x322618e84de932b 0x21145bf4c8d8966 0x100402284e496ff 0x1844351831f0a8a)))) (q (q (q (w 0x15ac1cb83530cd6 0x326e000891f1106 0xffa020c041037d 0x2f7424a43ff81ee) (w 0xc742004c9d8b32 0xc0c29184c0993f 0x268417a4ca18ad6 0x11444ec83ee9343)) (q (w 0x67a651c887117e 0xe842544ca5844e 0x329e22f85ea8743 0x1eea601c5671805) (w 0x32a62ac85610456 0x672655c8b514a1 0x431f860700c2 0x31b61388c6c995b))) (q (q (w 0x104a657c2d70ba1 0x104a658c05700b6 0x17d2659c04d00a2 0x56a65ac5bd08de) (w 0x11c447b415b82e2 0x1cea65bc00108de 0x3250ec59d143a 0x124265cc3cf079a)) (q (w 0x1cca65dc49306da 0x453e4cbd92ea 0x1cfe000873e94fb 0xaca30dc0010c35) (w 0x400242b38002 0x18160008604800b 0x18424aac00112a9 0x430346118002)))))))) (q (q (q (q (q (q (q (w 0x1836000860c8c0f 0xe6a330c0010cc1 0x432f439b8002 0x189600086248cbf) (w 0x18aa107c001041d 0x447b462b8002 0x189e000862691ef 0x2c225ccc0011731)) (q (w 0x45b54b098002 0xc36000830c96d7 0x1cba3f4c0010fd1 0x4641472f8002) (w 0x320e2828c948003 0x16244024cbf908e 0x2142660cc950b6a 0x1982661c5490a96))) (q (q (w 0xc842714cc58c1a 0x33262818c94998f 0x13d2447c88f0561 0x332e25b81c90a02) (w 0x333641281910fa9 0xd4018812d0291 0x18343214ccf8012 0x19240df4cd1833a)) (q (w 0x10745f24cd38cbe 0x335e1e1856099ab 0x336623284451181 0x5c00680130ddd) (w 0x18441a94cdb9072 0xed418c833c99bb 0x164c080841499bf 0xdfc59f4ce187c6)))) (q (q (q (w 0x2cfe0c8828a86ff 0x338e104802b0405 0x52a672c57f0bc9 0x27b2121c2430482) (w 0x6c426a49ed8302 0x17d41c7855899cf 0x1c84398889d0a92 0xc641fe4ce98e72)) (q (w 0x89c3974ceb88e2 0x47414680f9003e 0x65c0be4ced822e 0x33be15b89ea82fb) (w 0x163c0e5833109f1 0x11a423286a499e3 0xabc0e1898899e7 0x262615d858d0556))) (q (q (w 0x319a67ac30119b9 0xc4c2694c678b22 0x33e64aa83f299ef 0x17b2550c1bb1541) (w 0x72427e4cfb88be 0x187445f86b899fb 0x179a35cc73d0e66 0x133a67fc5170a3a)) (q (w 0x145c1ad84cd0006 0x6ec27e40038a36 0x26dc5508a4886b7 0x332a550c51b0a32) (w 0x1441474d018b22 0x341626a88449a07 0x7aa409c5911025 0x342632c8d078322))))) (q (q (q (q (w 0x342e27a805b09e5 0x19fa686c51b0a32 0x206414c858701a6 0x13f2687c51b0a3a) (w 0x28f439e4d11851e 0x344e67f8860947b 0x29b268ac54519ad 0x41c3c94d17830e)) (q (w 0x346e07587f49a33 0x46268ec0eb0231 0x166c39e8d1f8c72 0x27e64fc84e49a43) (w 0x211426b85090005 0x349629488f69a47 0x349e27286ff1491 0x75c1564d298a8a))) (q (q (w 0xab45fe82ae9a57 0x34b668c82aa97fb 0x2a144304d2f9012 0x9c46954a8590b2) (w 0xa22695c58d0c52 0xc7419e48f191e2 0x34ce49e81ea9a63 0x1c7c32c894d1541)) (q (w 0x31ca69ac5630e4e 0x7ac0dd81910ca6 0x1cc599465383d2 0x13d40dd81c90fbe) (w 0x34de28d85190b22 0x1f7a69cc06d03d1 0xc5c4bb4d3b9492 0x25de2c884fd056a)))) (q (q (q (w 0xd0269ec1bb1491 0x142c03981eb1a2e 0x345e3ef851b0a2e 0xc4a69fc0f10cfd) (w 0x14842ad4d41806e 0x145c28e85e49a87 0x133c63b84cc9a8b 0x146c28b821718ef)) (q (w 0x352602b81d49a8f 0x14746a5c3d50b0d 0x16444044d4d8a36 0xbfc1828d049a9f) (w 0x351c4224d058a2e 0x87410b82689aa3 0xb4416a8d129aa7 0x1c842f985609a27))) (q (q (w 0xf0c2cc8d558e72 0x954281885d10b2 0x20226abc8391aa6 0x163c6ab84f50392) (w 0x146c28c846b1056 0x21826abc8391aa6 0x158c22185210bca 0x1ce44628721091e)) (q (w 0xf0c2ff85990e76 0x140442e884510b2 0x95428b851d0a06 0x355e6ab88391aa6) (w 0x204e28d85191025 0x355e6ab8d531012 0x21826acc0f105f1 0x356e16882d5194e)))))) (q (q (q (q (q (w 0x10526aec41d051d 0x34644044d5f9246 0x1ccc6ad89289ac3 0x1fd42cc80eb060a) (w 0x14746b08c6704e2 0x21141008d570a2e 0x217428c85911996 0x354c40488130a06)) (q (w 0xa3c02c82aa9aaf 0x204c27e82011aae 0x146440485910392 0x355e6a9851b06c2) (w 0x146c28c859119f9 0x334c169817c99fb 0x133c2718b5d108a 0xadc0fd891f0fea))) (q (q (w 0x3d42cc82ab0e62 0xff4201856f0ad6 0x76c28d85170a1a 0x355c427831d08c6) (w 0x16542cc87311106 0x5f66ab85971056 0x5f60be85931011 0x213c2a2831d1499)) (q (w 0x8bc39745959aae 0x1fd433f828d0036 0x57415b80970246 0x3e408782ab02c2) (w 0x2164548859501ea 0x14340b281670eea 0x1e4c6ab884f04aa 0x1f2a6adc25505ea)))) (q (q (q (w 0x329c2f588390886 0x145c28e82d510c2 0x3d419947cb85a2 0xadc14c82ab01be) (w 0xb4417787cb0fea 0x20242c9882b1ab6 0x1a2c30e88c50e42 0x15e439e873b0e72)) (q (w 0x5f62ce873102fa 0x355c42782ef179d 0xf6428688f68f97 0x114c31286ca9ab7) (w 0xdd46ad87cb1ac3 0xa141f983f707b2 0x22fc28684c50982 0x1cc448f873310f6))) (q (q (w 0x12cc2ce873b118a 0xb541698d57109e 0x1f2e0018845060a 0x106c6adc0970669) (w 0x5840b385850eea 0x1e4c083847b056a 0x5940b488391012 0x9541b087cb05ea)) (q (w 0x167439e868b02fa 0x149466947cb9aae 0x151454880f915b2 0x95428688590b2a) (w 0x1c84398891f03b6 0x355c427859d0e72 0xc42287cb1056 0x358e0d3867e8f97))))) (q (q (q (q (w 0xac46a680f5193d 0x355c42782b704e2 0x220c0be88091056 0x1f2c3fa85990e62) (w 0x1e8c6b182069a9b 0xac408082b704e2 0x5f440482b704e2 0x358e6a687cb0fea)) (q (w 0x20241388d190561 0x1fd46a68d6303fe 0xac20bec17d0f96 0x7fe2c682711462) (w 0x2a3c16a89290e01 0x211442c8861060a 0x213c57680030bee 0x7fc3fa80eb1aae))) (q (q (w 0xc740be885d0576 0x20246ab884f1056 0x1f2e0be885d083a 0x107a518c0031089) (w 0x217440482bb1a5a 0xe6a3e5c7cb02fa 0x32544044d1985a6 0x5f442e87cb1a5b)) (q (w 0x1f2e136861a82fb 0x9a26a6c3f9083d 0x5f610e821702fa 0xdf26b1c2d711ed) (w 0x3d415a4d65860a 0x29fe18e8a7e9acf 0x17326b4c63f0cbd 0x32326b5c5bb0892)))) (q (q (q (w 0x20226b6ca0d0aa6 0x8046974d6f8572 0x270a6b8c17d1aa6 0x35142218d7387ae) (w 0x20e429088610bee 0x22fc38d8cd70ab6 0x9546448701123e 0x151428288450966)) (q (w 0x213c0be8d5310b2 0x248c20d4d539aae 0x35c44154d75820e 0x15e414b4d539aa6) (w 0x8045ef8594852f 0x166c398885904d2 0x21740be821d042e 0x20246b8882b1aa6))) (q (q (w 0x13c0f981d682fb 0x220c48f8a7e83e7 0x7d40f684ce8403 0x16560be851b0a2e) (w 0x151442c4a7f908a 0x5f40dd8a7f15b2 0x213c2d08731123e 0x6ec69d4a7f9aae)) (q (w 0x1cf432c825502fa 0x34fa53fca7f0b42 0x9c44fb858701a6 0x87428e81d90b1a) (w 0x21740f68d570a36 0x2022069c17d14fe 0x34e0be80d3038e 0x20220ecc28505e9))))))) (q (q (q (q (q (q (w 0x7d453f885d15da 0xf0c42c4d3b82fa 0x34c3fa80eb11b2 0x5f40fa81ed1a0a) (w 0x217420e883902d2 0x1c7466b4d3f94fe 0x216416885451252 0x110c22688610bd6)) (q (w 0x95428b851d1a7e 0x1fd4075841d1072 0x7d40f68d0501a6 0x21746ab884f02fa) (w 0x5a44c241ed94fe 0xf5c06987f501d6 0xbd2069c1ed1056 0x216416885450d0a))) (q (q (w 0x110c22688610bd6 0x95428b851d01a6 0x1654422817d0376 0x34e0b48d57109e) (w 0x34c41c85f71509 0x213c12a8595108a 0x29fc42e81bb1aae 0x2172069cd3b02fa)) (q (w 0x5f40fa8a7f1a5a 0x87410b826901a6 0x146c28b84ce81a7 0x261c37f8ad882fb) (w 0x6d40be884503db 0x213c0eb8545000e 0x1f7c3fa821d042e 0x35742d7417d8376)))) (q (q (q (w 0x22c0e984f31072 0x163428d836102fa 0xaec3ef825f0596 0x15820bec51910b2) (w 0x1c9c1be8a8f066e 0x193c32c887b123e 0x21642a2825f0ca2 0x64442c825f1632)) (q (w 0xaec3ef82cb0fea 0x146c0be84f5109e 0xaec6a8858d0a32 0x17920bec8090596) (w 0x7d628b851d08be 0x16342d8437d9072 0x32220bec17d1012 0x32ac36e8565123e))) (q (q (w 0x11ac2a283c30926 0x110c4e4899a8b2b 0x145c28e82e70bd6 0x96c47b4685860a) (w 0x1b7c17a8bc90dff 0xb4449486830d2e 0x110c22585eb088a 0x1a143fa80eb11b2)) (q (w 0xc1e18845060a 0x216428b850d0a3a 0x5f42fb883902d2 0x1ba42b4898c8007) (w 0x281a4c2c4911166 0x119c5cf8afd0a46 0x19841cd8443130a 0x64416882d30bd6))))) (q (q (q (q (w 0x3ac12f88451192 0xaec3fa87df1a8e 0x5a400188090572 0x2164045884f0a8a) (w 0x146428e85f71072 0x5f428d85170a1a 0xc4f7817c8007 0x34346ae84f282fb)) (q (w 0x232628d83610a32 0x12cc64689210981 0xc14464884f0a8a 0x107442c882b0a42) (w 0xc430817d1072 0x20220beca310b6a 0x5f60be88c98b1a 0xaec40449219ade))) (q (q (w 0xb543b087df130b 0x21840be89210fea 0x351a001c8590006 0xc4228921130a) (w 0x61c146400382fa 0x14841e188a082fb 0x30540ee84e08ec3 0x2eea0eec87b0e06)) (q (w 0x1d243a5891f0dee 0x2a3a490c4b30e86 0x3c1f349c9863a 0x9c40ff858703ae) (w 0x146c1b2821d0a3a 0x7fe00184ff0a0a 0x1c0c434856b1911 0x11ac64587570d82)))) (q (q (q (w 0x23b61e188ec86cb 0x323438088bf1ae5 0x23624f7c5450886 0xb9c1e181691a36) (w 0x20ac47c8839060a 0x33fc2f2844313de 0x140c42785170a3a 0xc42c8505108a)) (q (w 0x289c176855a91f3 0x1c0448f88870e36 0x27be2dc85450a42 0x34ba518c0eb1251) (w 0x2b644158a7f8376 0x1514542c9ef191a 0x211442c88f910c2 0xc281884f0a0a))) (q (q (w 0x23d647a8c8891f3 0xde626083790679 0x1b7448f8a7f15b1 0x10456c4a7f8926) (w 0x24a43188701023a 0x13ec2f5864d05a2 0x1fd407588d90886 0x145c286851d0d0a)) (q (w 0x16544158a7f08da 0x211418285450786 0x17dc41c81690a0a 0x140c427885911f2) (w 0x2182342c0030fbe 0x21642a28685150a 0x140c282884f108a 0x1fd2342c0030fbe)))))) (q (q (q (q (q (w 0x85c16882d516da 0x34d247cc68503b6 0x76c25d85070a42 0x194e32c865294ff) (w 0xf0c12f8809160e 0x2c1a542c16900e6 0x2a142834bbb8cb2 0x335a542c1db0976)) (q (w 0xbfc2a283450d32 0x211427f84d3109e 0x2eec0f58187150a 0x146c28b807302d2) (w 0xf0c342825f0006 0x148c47b4a8590b2 0x2db44044bbb8a4a 0x1d4c4d087f505a2))) (q (q (w 0x85c5f288610b72 0x1624542883904be 0x216400188450a0e 0xdf2682c68503b6) (w 0x343600185a7150a 0x26843fa82d116d9 0x343443085b90ea6 0x97c10b8d051012)) (q (w 0x1a140ed8859108a 0xbd44728a50842f 0x1fd443082d50b72 0x20242c68d2b17ca) (w 0x20e442c825f043a 0x213c34281db150a 0x3d456e8d288ea7 0x20ac18e88811012)))) (q (q (q (w 0x216412f8753083a 0x13fc4278a851072 0x1a14001821700e6 0x239616b8cb68ea7) (w 0x3d408d8a4d0c5d 0x34a40dd88090556 0x1a14039825f063a 0x13fc42788590a8a)) (q (w 0x75a4d0c003042e 0x26844158d2f1962 0x13fc34281db043a 0x1d4c2318003042e) (w 0x6b60d682f48ea7 0x7fc3fa8d1301d6 0x169c2d2841d1012 0xc10b80730ea6))) (q (q (w 0x2a1441c885904be 0x194c3a742178d0a 0x216412f88f9144e 0x169640488450d0a) (w 0x97c5f1884f00e6 0x216442285210d0a 0x20e45f288610b72 0x2ac42604653950a)) (q (w 0x1d2418288790dee 0xecc25384430b9a 0x194c231852114fe 0xc5f288610b72) (w 0x594342885904be 0x21145428839042e 0x194c2c485068ca7 0x194e34281db0006))))) (q (q (q (q (w 0x1d4e2e689c71385 0x7d443085b90b49 0x194c2d3850700e6 0x20e434281db0006) (w 0x41c6af45a5950a 0xd0418e882b08f6 0x61c40484d305fe 0x253452481eb0376)) (q (w 0x145c3ae87570cb2 0x32da329c0730a36 0x1d0c34a89ab18fe 0x6ec15580f5149a) (w 0x97c286831d1a52 0x16e442c884f0a8a 0x1a1400185a509fe 0x23e4481882a91f3))) (q (q (w 0x118c4048bfd0b0a 0x21842dc865314a2 0x97c0ed821d17ca 0x20e43c9868510b2) (w 0x169427f884f150a 0x252c52846538006 0x240e34c89b691f3 0x118c25583b30ac2)) (q (w 0x1fd449d844311f2 0xc742dc880903fe 0x7d4415886107ae 0x232432985a7083a) (w 0x169427f884f0a8a 0x1a1442c825f0006 0x2a1441c821702ca 0x7fe4f78a8e83eb)))) (q (q (q (w 0x1d5c2b587031911 0xc742a28a5111f2 0xbd449f81ea842f 0x194e4c281f48b4b) (w 0x5a417a8bc50d11 0x17942218cff05a2 0x7d42d4851d0a2e 0x194c3ef825f0006)) (q (w 0x7d42d4837d10b2 0x35bc3fa437d8006 0x7d427f884514ca 0x1f7c1be88610006) (w 0x2c1a342c8590ca6 0x5a41e182f50d16 0x15841db87aa9193 0x221c3908a51126e))) (q (q (w 0x1a0c343839b113a 0x268c17a85290d02 0x344c2a285b90a1a 0x16a440482b90fea) (w 0x97c342884f0006 0xdf443086530fbe 0x24ea343c1f510b2 0x118c254893f8886)) (q (w 0x20e42dc85ad042e 0xae43fa8d131192 0x1a1442785a91012 0x218432987df04be) (w 0xc0fa885906fa 0xcd21bec68702ca 0x104c0b0894b80aa 0xdf4415847b020e)))))))))) (q (q (w 0x20e43c9868702ca 0xae43fa8d131192 0x1f7c12f86851012 0x16a41b088590ca6) (w 0xe00181f50b5a 0x280a0fac30507e5 0x2f5c2604361889a 0x152c2fa437d898a)) (q (w 0xc14494465388da 0x11bc66e468581d6 0x2326224867a8d0f 0x11bc1fe4985860a) (w 0x1c2a4d0c31d07ba 0x18aa385c52f0c4a 0xbc40f54a0384da 0x14ff))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224853684822022),(1,2040043),(2,220453289377796),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(32,161630893957129),(62,11275468937),(63,1071984270166769830),(69,9187550532977523703905),(74,999887088878010383),(81,4169401048307872301076),(84,1026920227353051177),(87,187468209094664),(97,18924920853),(101,130869245464505973024653331),(105,1925297),(108,100067639189659),(133,6715340007592569225350),(143,208915598770268),(166,1121523316177100897),(167,8228238736213790589068),(170,4612194978516762591264),(173,68010268423848631332905102),(186,16913375373),(187,77380587521266241387331744),(188,8781695141208258961583),(189,1616859344019447902),(190,1387199398966370324),(205,10773132750418941878276),(206,10773348923201055662084),(207,10773348927599370608644),(214,270242368068943880),(218,810742502202318980),(219,154486887186452),(220,37887561966790434683153743409923268756),(223,161630893957126),(224,161635054706694),(234,819750800968704134),(235,1035923583082487942),(236,11806154924345126027285),(238,8539926918379562255679575762018345),(239,886464203846024866999950450725),(240,1603340847750348851),(241,169328347856932),(246,33249260523574189116170278),(249,1035925232752582793),(250,186923755388948),(255,563012082741321798),(256,1860043277261791270),(261,623997044066210344282984095880),(263,26374651948),(267,549501283859152983),(281,130870204740245898366582796),(289,1067474069577007252),(311,224853617958930),(318,837769598330101906),(321,126035018141776923609833493),(327,117661570228358),(330,14094852763866106617878),(331,1112492474403037348),(340,1261030437799755793),(341,101167352037526),(345,213856219611140),(355,1135011022027194523),(357,1153058409375260853),(358,1108009767241474203),(365,76473266007791356970631330),(368,1139539361270186146),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,124804368744580),(390,7971828811244663513265838053539846),(393,13691822212),(394,15302434948),(409,66522601144340),(410,126457663250566),(425,1837526928123871308),(427,923326993851793540),(429,9076870067985174806567),(430,932334193106534532),(432,6789217039385266790497),(433,986377388634980484),(434,563010433473847383),(435,5132058759699407531524040141357188),(444,3984951637365066612804),(446,881501563282706316697627066372),(447,1153060606586691772),(459,227056735150159),(460,1612345298024915023),(461,27448393772),(462,1544795152240623686),(464,9445746396616225054880),(484,911230263721344437425042890769),(498,1126021967399051411),(499,119861130453138),(500,1711554783766782029),(511,1540282755446358035),(514,153935184920581),(519,968389931717558455),(521,999917878962077846),(524,3121521),(534,186923352809492),(537,126035018123768025208995866),(541,1121499673590669476),(544,9224385468831423414426),(577,67707742001187078920126606),(602,213861857525859),(604,9224480048822248685746),(631,229256563753020),(632,131404995559591),(635,229254953050189),(637,1837526928593756238),(663,13429734148748914294828),(664,13429788193594314162220),(665,13429788191944442740780),(668,8449626711987856973988),(670,138554371768492),(671,130307430383788),(672,138554371571884),(678,1648379043718676558),(680,16040706222),(696,1927607717301207090),(714,508963389251969056),(721,9150431836806961201300),(722,2213825484169664528392),(738,138555311210682),(745,1711436585126035516),(746,37783433323419794349195284),(747,66525956964405),(749,1607807609510068232),(750,180875166253076),(768,1031436478075805861),(769,1544767661094092820),(770,216055242866692),(771,218254266122244),(772,563000534983155732),(773,124824616366432827151122451),(774,222652312633348),(775,3318039),(776,224851335888900),(777,7748447747163028619411),(778,15385147558008749203476),(779,11275468809),(780,3022969),(781,32040334447247783507410948),(782,3547445),(783,277331515939669833294834925612),(785,3481873),(786,26106216492),(787,477410151226507282),(788,136901480063111),(789,387322213545590788),(790,1715933587817988144),(793,1477236207812411397),(795,3514649),(796,3547417),(797,3318043),(799,3252517),(800,3285285),(802,3350821),(804,3252519),(806,3350823),(809,1720442134777831503),(810,3481897),(812,3547433),(813,219905815633938),(814,222104838889490),(815,26575978540),(816,27112849452),(817,544968543817842708),(818,1751958535203831884),(819,1769972933713313868),(820,1806001730732277836),(821,1824016129241759820),(822,218259904036963),(824,1265544484197122068),(825,14564376673),(828,9187586552425472237727),(829,186923151482948),(830,229256563884124),(831,129202415255684),(834,229254952878133),(835,262472003526801257100560351236),(837,3547457),(838,3219805),(840,3252551),(841,3318087),(844,3023177),(845,3481929),(846,66525822763016),(848,224307217989731),(849,222108194734179),(850,1783483732595425356),(851,1878068121400131634),(852,3318109),(853,3318111),(854,1139548160517701693),(855,1517771354580566092),(857,2941269),(858,2793769),(860,1697907640610619412),(862,463926292795129878),(864,3449175),(866,188574432346206),(868,80273342496875),(870,756685010740740136),(873,1026900988382969956),(876,1134987379439861884),(877,80273342496880),(882,1932097572764778528),(883,963850593599782998),(885,100065357119620),(886,1035908187637710950),(887,1008886589873487968),(888,810728206269186100),(890,1121531559427874966),(891,3449189),(892,3481957),(895,4169441591702118301745),(897,3449191),(898,3481959),(901,4132561623151150727212),(903,2990429),(904,1837530228068237390),(907,8634116659177344827542),(908,262474119257702077044296835078),(912,3481969),(913,107605761626495690282967060),(916,1860053722890649650),(917,66524480405536),(918,15385039458423552778281),(919,762603102947862040826985103364),(922,544997684566949905),(923,1711436585461653596),(927,762603102947862040828394504198),(928,68915560935102388437680265),(930,9664077865),(931,1117012568181407864),(936,1724940787072729168),(937,4612235516962333753426),(944,4612194981816908390492),(948,8560329705973257527462),(958,16040444047),(963,86871217586308),(973,9187491976835109216406),(975,9224493560170953719986),(977,7932928714643804070023),(979,8560329705973257527465),(980,9445872513899271258316),(981,1837528577726980174),(983,229256563826765),(985,62870599741582824055120008),(987,1878054926790836274),(989,37480722248671019093557292),(990,1477240606530576454),(992,4612194980715181514760),(993,110016271317446433922424869),(995,77682819084263437972709545),(997,262474420123940274566078980100),(1001,1035926876180766772),(1012,846783026873813153361980653572),(1022,126455917699124),(1032,6789217068525546537093),(1033,1058473471284535465),(1034,6493974569610130817105),(1035,1715930838434857028),(1036,846777897163571333),(1037,9261292448533922095272),(1038,10920657159013529616391),(1039,1116972980930379896),(1040,614087176374680818892150145172),(1076,1540287703718486098),(1077,12618036870511105556559),(1078,2892057),(1079,3579091739244308365320),(1080,1107986675685302422),(1081,846777897163497605),(1082,188022797295638),(1083,14021056788619290443844),(1084,563012082607030308),(1085,3416421),(1086,34156213174253781957345348),(1087,163279624388616),(1088,3468379737510031573000),(1089,3383639),(1090,188570942341128),(1091,3416445),(1092,8744783632612264771732),(1093,563009333559541792),(1094,37783433323428041827393568),(1095,609138438975003848568770707606),(1096,66498963579883553704525964),(1097,2810137),(1098,8634089648575770517654),(1099,1540282755446104086),(1100,186923151450132),(1101,9335097462319832473764),(1102,3383679),(1103,6936791011218947203212),(1104,4612194984565821636688),(1105,1612349146651205702),(1106,3137657),(1107,2629753),(1108,544997683829129248),(1109,2810197),(1110,3121473),(1111,1580821749363753036),(1112,1544788004810915872),(1113,4501501003276764282912),(1114,1724931989905735712),(1115,188571747647508),(1116,3121461),(1117,2941271),(1118,1603468391098908692),(1119,3416405),(1120,3579091739247663906836),(1121,4612122917624860950560),(1122,3514721),(1123,1445708812874547232),(1124,186925366075460),(1125,210015110414430),(1126,3449173),(1127,3025572302003441532948),(1128,77380587534779238151618708),(1129,940904556004053346858570825820),(1130,1603336997244919844),(1131,188022998622278),(1132,3579082725450399875092),(1133,3407993),(1134,1657386791521067056),(1135,2213848007115335188500),(1136,66526292508692),(1137,6863004042621361627236),(1138,4612163452220530589757),(1139,4612194981816908087334),(1140,15906414724),(1141,1112492474403037332),(1142,1585329197751697495),(1143,9335178522163913654413),(1144,115463779462994131352461332),(1145,4612194985664729186352),(1146,1661888742552256599),(1147,477431043759636524),(1148,36876406926329292692013126),(1149,544972942334140436),(1150,1153058408301527223),(1151,103366442524819),(1152,140754468692149),(1153,202865264607273),(1154,3416373),(1155,29319919505397767626555414),(1156,1535760461839237140),(1157,2924885),(1158,3726683700737352171540),(1159,1139511873076895892),(1160,828762948495548566),(1161,3514709),(1162,9445854497302006636713),(1163,9076770979995400429718),(1164,1153060607593250925),(1165,3449209),(1166,66526628167700),(1167,3383655),(1168,115154353777909426801123369),(1169,950360688727212182),(1170,9335052421375286984858),(1171,102767254987942251570282516),(1172,1878038432035807252),(1173,1139548161390158005),(1174,1481746406724902982),(1175,7932928714643804045462),(1176,68725987008582),(1177,563017031751532604),(1178,37783433282875301464145940),(1179,208915598639164),(1180,208915598770236),(1181,8389361717),(1182,2531625),(1183,14832082997),(1184,999901932352168086),(1185,9076816018191838306482),(1186,176473763921928),(1187,1387154318989631508),(1188,33854018603831622046957644),(1189,126457663250575),(1190,3449161),(1191,3579091732649654616072),(1192,3579082725450534092808),(1193,3579091732649788833800),(1194,3911083585281550499844),(1195,1711498158918287452),(1196,76170960756909156876255428),(1197,76171071437359852419358856),(1198,3449129),(1199,1107986675685048467),(1200,1589839396126556220),(1201,37783433305410893599178784),(1202,828762948898160788),(1203,2793801),(1204,139102919516319),(1205,9335097462319832735908),(1206,2695449),(1207,153934379614228),(1208,1265559329550417942),(1209,1603340847750471748),(1210,1878060425020145732),(1211,6937173413731375961323562964074583),(1212,9224412492627606724791),(1213,9076816018191838306487),(1214,3121495),(1215,3514711),(1216,1062977070778040389),(1217,153934379614230),(1218,186925366157403),(1219,10920927384338698674214),(1220,75264266171490463347130518),(1221,1139511873076895877),(1222,238047824592932),(1223,9335160511064878760114),(1224,414376247842488340),(1225,1585329197751713824),(1226,37783101282034714921107488),(1227,1121498023315537960),(1228,125356540403821),(1229,1585329197751697440),(1230,193521630584924),(1231,37783433305411993916112928),(1232,188023401308247),(1233,4612235516959112167456),(1234,1333127614860410888),(1235,1044961022799282245),(1236,1261037034869424133),(1237,1711436586065731629),(1238,14020088513050473570349),(1239,3514697),(1240,2695465),(1241,11363649242107861958661),(1242,564567155771016743521914978452),(1243,180325276237865),(1244,153941761589256),(1245,1657386792527863856),(1246,1153058409375654072),(1247,186923755470868),(1248,810740300292784168),(1249,186923755470930),(1250,8389402677),(1251,3121493),(1252,1612350795918647383),(1253,1333121018595975206),(1254,180326685523976),(1255,153938137612296),(1256,180324605132841),(1257,125356405727284),(1258,7674638263316085088398),(1259,15302312005),(1260,14020088513049064480837),(1261,9150553421901131186296),(1262,180871810433032),(1263,12215287829),(1264,1044961022799618212),(1265,1121499673590669445),(1266,194069171585092),(1267,3579082725450534387744),(1268,186926976696388),(1269,846777897297813668),(1270,8634116660276118233255),(1271,1616860993286889573),(1272,2629913),(1273,1477242806694625321),(1274,1031425482020004013),(1275,1121496924677243028),(1276,886432171481282684980134993958),(1277,4612235516961729691668),(1278,114861087508179586625601596),(1279,1053946228801650850),(1280,1711436584052219964),(1281,3173078699497383575556),(1282,3023201),(1283,34156139337732942207516704),(1284,4169419077553211621408),(1285,92370050818182),(1286,180326685605958),(1287,1130506872711053460),(1288,77380587498732848476881044),(1289,9445872497403442266260),(1290,2531609),(1291,12545173116194677620756),(1292,1477242806694608904),(1293,270242368068960276),(1294,66525822763076),(1295,963862685744357416),(1296,7748434239112925577363),(1297,1387176309222187028),(1298,67707446749699107198189704),(1299,14020088513050473963580),(1300,8191075032088595030158),(1301,14020088513050473963612),(1302,1441184868859117585),(1303,15790975944126590918748),(1304,229252738285621),(1305,4501514521223411515440),(1306,16040648878),(1307,2582850441485029261320),(1308,68010194893611054185111712),(1309,209463139778628),(1310,1697883450549518372),(1311,66526292525078),(1312,1603340847750209572),(1313,414368551261077512),(1314,216195324652552212),(1315,1040454673789214919),(1316,162730942472230),(1317,1612349146651058246),(1318,15237506057473788264470),(1319,1126003273486491807),(1320,1720442135448969310),(1321,454914145738424328),(1322,1121523316177813670),(1323,117658348609669),(1324,187472101801992),(1325,3121509),(1326,4612235519711112560676),(1327,74357239914028594649227462),(1328,9076811514592278274246),(1329,972895730301067411),(1330,563012082606710825),(1331,2810153),(1332,423388948346355732),(1333,2941257),(1334,1062975421308764229),(1335,33249260460539738727956502),(1336,15385147569556373078084),(1337,1535784104359411750),(1338,9076694401758298259591),(1339,846777897162416149),(1340,116010826260630),(1341,8117414164280978440340),(1342,499956189527375916),(1343,1333088032106225672),(1344,15906414729),(1345,369333656914919432),(1347,1108001519159402646),(1348,1855545176266244144),(1349,463921344992690196),(1350,1607847196761096240),(1351,1612350795918647366),(1352,1657386792527913008),(1353,1612356293946564678),(1354,1535786853340037188),(1355,7221171720671603680784827072421956),(1356,12544812889799420968980),(1357,77379554463065167451390111),(1358,9445746394416664912032),(1359,9445746396066469306528),(1360,812178135358717500069247320105),(1361,9076838540031285583911),(1362,1121523316177961144),(1363,8781442908838572581009),(1364,1130506872912519316),(1365,841876607301413202392781570116),(1366,1040432681274720431),(1367,68727597662268),(1369,8117504253864033755205),(1370,66526762426390),(1371,1153060609606820028),(1372,1126003273486450847),(1373,846777897163235461),(1374,66526628208660),(1375,117655261208647),(1376,195719848542244),(1377,1022420481855627428),(1378,1477242804748034056),(1379,1022418282630906004),(1380,1333122117302255623),(1381,1477224662806372369),(1382,8523224525002509566087),(1383,8191142586633432514705),(1384,8449437547608159715461),(1385,9076874545743393079471),(1386,202865264607240),(1387,508963388580560913),(1388,1612349146651205670),(1389,1040432681274744982),(1390,101167351906343),(1391,67102172214685994126139542),(1392,633901773084911518939671339176),(1393,1612345298226036774),(1394,1612345298226176038),(1395,97318457376933),(1396,508963388580478998),(1397,6494006103054195196039),(1398,1153058409375260841),(1399,563012082606768164),(1400,9076770979996205498439),(1401,1130533264211607716),(1402,138553766936645),(1403,125355601207437),(1404,136901480063126),(1405,1333157302144147492),(1406,15053052129185513554001),(1407,1139540462862303411),(1408,13577312605488041033805),(1409,9261373529272213880982),(1410,1585328098239971360),(1411,15938495839774628511776),(1412,558504632004280364),(1413,8191322730618527293575),(1414,1441214007192395808),(1415,202317723689008),(1416,8302016720153452175506),(1417,3023129),(1418,118209647992979),(1419,815249400095285269),(1420,162730942472228),(1421,1585335794821480480),(1422,1535784104560877606),(1423,186923151482900),(1424,1044961020786016365),(1425,544961945942654984),(1426,1720497661390233703),(1427,229258174283844),(1428,186923487027268),(1429,193520556793888),(1430,7464659628802952667877398832029704),(1431,126035018155287723565793317),(1432,846776247694557221),(1433,544961945942671368),(1434,37480832969667857997201452),(1435,7674638256168252801157),(1436,180326685605929),(1437,1657454962584436816),(1438,1585329197751574560),(1439,11363649242107862130708),(1440,3137817),(1441,13134644792563942072388),(1442,1585335794821365792),(1443,208924121587772),(1444,1711436585461653564),(1445,1153058408301519029),(1446,7674638256168252850309),(1447,1333156202162733064),(1448,25636462686),(1449,9298127387684947132540),(1450,121504424468540),(1451,1117010917370028152),(1452,6896281739058852427718085327626246),(1453,188022327394323),(1454,1612345298024325127),(1455,153934379614213),(1456,1265537886321934344),(1457,66522601127944),(1458,66522601144328),(1459,1603340847884836932),(1460,1603336998922854436),(1461,32039854985043494635094020),(1463,1612345298225651719),(1464,14094897806459651350560),(1465,1477234009393643528),(1466,108312969494662),(1467,1333121018260430853),(1468,153941761663008),(1469,186923150925843),(1470,1771072098454196092936),(1471,1026940575633997924),(1472,1531274456344436813),(1473,66525151657992),(1474,14094897793815267631136),(1475,1585320401457242144),(1476,9076766458802244731039),(1477,103912238424156),(1478,188023401275411),(1479,195720251220036),(1480,544996034964373574),(1481,1107986125593690151),(1482,1107986125592780823),(1483,180333127974920),(1484,222108462751785),(1485,4612122919274463854624),(1486,981902380337037398),(1487,1824016129711661132),(1488,1783483733065326668),(1489,229253677875220),(1490,53198639737299335484866695),(1491,103366442524835),(1492,3579091732647238598664),(1493,138550679707741),(1494,15385147569556373119044),(1495,1711436585126035547),(1496,209460992016416),(1497,609136625549358428175966994566),(1498,1139510223473770644),(1499,1139511872942653573),(1500,846776247694688389),(1501,4169455111298637054030),(1502,69823657410009289765077124),(1503,62870636662092569238446220),(1504,238054401114120),(1505,9445854497301470036152),(1507,16040730798),(1508,12987985061900917964832),(1509,14646949005897947717636),(1510,99143944944950097314693188),(1511,108211847827261846859669536),(1512,1612345298024800335),(1513,180333262274628),(1514,9076626847213796319401),(1516,1711436586065690677),(1517,119861130453143),(1518,3088737),(1519,101167352037399),(1520,8302021209459294158998),(1521,4612194984565821653040),(1522,9335174032859279851704),(1523,29319919527919614859411478),(1524,1544796801508089926),(1525,1860043277261791314),(1526,1612350795918622799),(1527,34156213124709237045723168),(1528,9335178527112722612397),(1529,8486258947369778995240),(1530,1121526065091354820),(1531,52896666541324006669254792),(1532,6752265023136403062824),(1533,815243901531111464),(1534,74357424237336549335089320),(1535,1121527164602982497),(1536,1153058409308528824),(1537,1720437186371412047),(1538,1319612970976264268),(1539,463926292459585556),(1540,180327490813969),(1541,1035925232349929606),(1542,226504764604424),(1543,3984951637365200814100),(1544,1031425481885761669),(1545,13135613063734913171476),(1546,1603340847884836900),(1547,3025572305851933671444),(1548,8302034753247350751377),(1549,8302034753247350358097),(1550,8191295734859353546902),(1551,30528992813381748808515604),(1552,8523368657784919343254),(1553,70126147096801536703266948),(1554,76171588009256407979933851),(1555,238048294338592),(1556,226504898805780),(1557,77379554490087314904318097),(1558,2924853),(1559,990895282047778849),(1560,36875853429412795251048468),(1561,1153058409375654104),(1562,36876406957859438624227398),(1563,1153058409308528856),(1564,9076798002144061571207),(1565,8560320698774405283972),(1566,9445746397716005191839),(1567,1130525566757953671),(1568,77380403053828803833544864),(1569,1044962122512498852),(1570,68010194893607205894095007),(1571,1139534415481462938),(1572,8302034751047790600351),(1573,202317723713553),(1574,138554371571901),(1575,9187586561223779877033),(1576,1657386792661942313),(1577,193520556818512),(1578,154487692648470),(1579,1585389670891126816),(1580,609136020754362200886062203014),(1581,9076798003793396162710),(1582,70126220762173494038659208),(1583,911200342696493439755529879600),(1584,9445746397716004733009),(1585,968374537145335958),(1586,126457663250599),(1587,8523224525002509721750),(1588,218259903537158),(1589,810740302977540228),(1590,846777347407683732),(1591,1031424932129874068),(1592,16040706225),(1593,1040432681274720422),(1594,423386195876298772),(1595,71335183677961894102401192),(1596,71335183677961894706446504),(1597,108209708004949294739423238),(1598,1040457421293019305),(1600,563010433071169568),(1601,1121522215793647785),(1602,762603104460526585016362254340),(1603,14020088513049064284205),(1604,1612349146651181143),(1605,1720443784515035223),(1606,1612349146651205719),(1607,131406002446470),(1608,609136625549358436973200851078),(1609,8560320698774741164228),(1610,1121523865061089449),(1611,1153060607592603709),(1612,15906668685),(1613,68623687457155009704268627929160892420),(1614,544988887400448032),(1615,1540287703248683030),(1616,1603343596529541197),(1617,1878069772278186061),(1618,10773348927599706152964),(1619,1139548160517742780),(1620,7464233777429770628539699872514124),(1621,36876406926330942429200416),(1622,119989577143745413277360132),(1623,1711436586065559597),(1624,999917878961823879),(1625,999917878961578119),(1626,210014103625815),(1627,477433793142685740),(1628,8634089656273022886021),(1629,1585320401457225760),(1630,1697916439925325892),(1631,9187451426843524989028),(1632,9187523502580511875174),(1633,15435948111),(1634,477405750965092356),(1635,1612345298024448007),(1636,1121523315305275561),(1637,9076870067985376010409),(1638,8412679160296561352741),(1639,66498963705999737574637701),(1640,30224768984008543076139012),(1641,477405752441757702),(1642,9335174032859279843512),(1643,1657386792662081584),(1644,3579078225700002725908),(1645,1008926177124515936),(1646,32039854985043494433767428),(1647,1477234009930588228),(1648,999917878961954963),(1649,8560118009301034123397),(1650,1153060608667254963),(1651,8707908163811694452869),(1652,1697924137312157775),(1653,188022327492687),(1654,6247675436386458527031313486315540),(1655,846777347407683748),(1656,8560329705974398263431),(1657,14610298741271156154444),(1658,32039854985039646143070212),(1659,8707894651364081696900),(1660,841831266126312761059641966596),(1661,1153060608667295932),(1662,1058472919314129065),(1664,1071983720276615337),(1665,117661570228361),(1667,10920927384338698674184),(1668,15975335260535115816968),(1669,9076870068535266394247),(1671,74357608722792234897260678),(1672,609138438938087858917432672390),(1674,1657386792192319536),(1675,812178135432504477469502914608),(1676,224857241919541),(1678,153935184838664),(1679,238045743972360),(1680,66521930039304),(1681,1117021911479279716),(1682,37783101318068459608326220),(1683,4058747605463849050150),(1687,129207046176934),(1688,1477237308465479748),(1689,1391638675888308232),(1691,8671014676762914136112),(1692,1333091880732508177),(1694,162738928484393),(1696,13691822229),(1697,13577366650333441073200),(1698,140754468823260),(1699,1058473471150293160),(1700,819750800968704151),(1701,1126035161940901971),(1702,15034163287),(1703,16577814759),(1706,1697919188301643824),(1708,7342619381939397869702),(1709,8486430124841710526607),(1710,9187491977934352736390),(1711,609133602681357522099328303254),(1712,37480611550193828399513644),(1713,4612163449471147540541),(1714,1603338098971156521),(1715,1107986125593821207),(1716,19663765548),(1717,208915598770267),(1718,886464204214995786069468438598),(1722,609133602644387472758243901599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695900,get4 s2695900 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695900 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7aa542c60d1731 0xf2a558c18d04ae 0xfec63d43cb8d5e 0x462357c4b316de) (w 0x13125b6c0f701c6 0x2b8a5b7c193061e 0x1a92571c1bd064e 0x181c2378bc588e2)) (q (w 0x31fe238835297af 0xff247dc0eb11f5 0x329a67fc38d1806 0x14746a38d0585ce) (w 0x14746824d0d8a2e 0x353c27e4d058a2e 0x343468b8509062e 0x34143fa8191108a))) (q (q (w 0x292403981bb03d6 0x196441c851b0a32 0x168439d89af0e7a 0x1f7c12f800310ba) (w 0x6ec1564d0d90b2 0x345e5bd862a9a27 0x221c2dc82ef144d 0x154c5504d1b8e66)) (q (w 0x202417785910b9e 0x227439e86590bea 0x16e439d89af0e62 0x168412f8733110e) (w 0x34a642c800310ba 0x3552550c58f1541 0x217442c85a104be 0xbbc49b4d2b8006)))) (q (q (q (w 0x34ac1d984ab0886 0x1ccc4438d2908c6 0xc42e85a102ca 0x34a4691884e9a53) (w 0xc42e85a11a36 0x34da68dc8590fbe 0x1484548884f0a16 0x168439c87210976)) (q (w 0x34a6001885d10b2 0x189c06380c50665 0x316001885d0a1a 0x1a842c88d4b0d4d) (w 0x348c28d851d109e 0xe6c1388d29018a 0xbd416a87f51012 0x17e42dc89ab1a36))) (q (q (w 0x143412f8d0d10c2 0x221c39e868b1072 0x21643ef85a10e66 0x1582062c00310ba) (w 0xd12686c38f0a92 0x348e1b68d1b80e6 0x123a694cd050fe9 0x3512695c8590786)) (q (w 0x121c24884430bfe 0x34b643081690006 0x15842a28aa1109d 0x1cec4d7873d0cb2) (w 0x21642d087390e42 0x20ac1e1800310ba 0x1cec4628d2d08d6 0x2164001885d0b42))))) (q (q (q (q (w 0x21643ef80c504be 0x2a8608788748fbf 0x23da4ddc25f1375 0x34ac696c46708da) (w 0x1cec462850d089a 0x14a4001885d0b42 0x358a695c8590a4e 0x113c2238ce90a1a)) (q (w 0x221c69585cd0b9e 0x16e442c85a10e66 0x158a695c00310ba 0x34ac3ef4d3584be) (w 0x109c2e640c5818a 0x111c57e47df8b76 0x1842695c4910926 0xa1a69bc0f701f2))) (q (q (w 0x2114135833d097e 0x33f42808977062e 0x151442788130392 0x146c28c85630ac2) (w 0x1cf430e80c510b2 0x1cec4d787311106 0x21742d087390e42 0xc5c67e48138006)) (q (w 0xf7452883fd109e 0x220c06288590b7a 0x65414643dd913a 0x143447b87e901ce) (w 0x1fd44098cff077a 0x20e442c82ef1a0a 0x2274441873d0c3a 0x21742d0873107ba)))) (q (q (q (w 0x21120cac8090006 0x213c29185911996 0x8c42a2854911ee 0x143428c85630ac2) (w 0x34a2409c0c510b2 0xef447b497785a6 0xbd44098cff12ee 0x227439083dd032a)) (q (w 0x1cc439c868b1106 0x216428685a10e7a 0x2024001885d1072 0x2834422419590c2) (w 0x213c67e8ccb062e 0x2f41d985610a8a 0x25c33f80770106 0x5740b087750246))) (q (q (w 0x34c28c816502ce 0x11ec08380c510b2 0x1ce4390873b135e 0xc42e85930b3a) (w 0x145c28e8ca681a7 0x218406982f505a2 0x167439e868b0f26 0x34e001885d1012)) (q (w 0x65641c81951056 0x159407c8cd309c1 0x19fe2a28a51052a 0xff41cb8ca111ed) (w 0x33f46658317108a 0xf7433f884f0b22 0x76c42c850d0a32 0x247c441873310f6)))))) (q (q (q (q (q (w 0x3142ce8731113a 0x20241eec00310ba 0x21c233fc85904b6 0x32146564775856e) (w 0xa34010803f04da 0x23ec08b811d0cc6 0x187431c850d01d6 0xc42e859b0e7a)) (q (w 0x197c08387750fea 0xbb440485930f26 0x96c062850d05e2 0x8a447b481390b2) (w 0x19fc409882a92ef 0x26ac1ee4195832a 0x1ccc44385b91012 0xc42e88590b3a))) (q (q (w 0x16e452843dd832a 0xb5415b87f48cff 0x332c4228a271a5e 0x2274528884f0392) (w 0x16643998731110e 0x217442c80c50a32 0x20ac2c985b90006 0x656404819507ba)) (q (w 0xf7642288e309a5 0x654409c1691151 0x65642c800310ba 0x147412d86ad0e55) (w 0x1476001885d0a2e 0x114a356c0eb1a51 0x11bc334c6690da2 0xdc40ca850d08e2)))) (q (q (q (w 0x217435688e1157a 0x1b4643088390006 0x34a642c3710cd1 0x1cba650c83905e2) (w 0x1fd4494828d004e 0x34c3ba82ed04b6 0x1ab406288590a1a 0x343a069c59310c2)) (q (w 0x164c15b82710f46 0x1ccc30e80d2995b 0x45c08e803f01ea 0x166439e86390d5a) (w 0x34e001885d10c2 0x34a356c3350835 0x20e4368882b1942 0xb9c65640d39012))) (q (q (w 0x654235882b018a 0x112c28e8d2c8da3 0x5a40ca850d0886 0x9c4aa451d90b2) (w 0xfc41fb86b90782 0x1434236851d092a 0xfc39d8195118a 0x1fd40758117023a)) (q (w 0x5a439988bf0da2 0x21742d0873d0c72 0x125228ec8590006 0x147440446d18896) (w 0x213a069c0d310c2 0x184418b832719fa 0x43c07180e9147e 0x1476001885d018a))))) (q (q (q (q (w 0x147455e84431881 0x11c42378ca306a6 0x118c28685f90b72 0x168439985c7032a) (w 0xf5c001885d01a6 0xf7228ec1651056 0x1f7c33d852105fe 0x145c110821d084e)) (q (w 0x34c0ca80c50a36 0x1474404421d90b2 0x66c26342219072 0x17341a983ed0c8a) (w 0x14342dc84711356 0x3a40ca80c503b6 0x21ec42c80d30a42 0x1ebc45f8887043a))) (q (q (w 0x31406f8c6f108a 0x34c2d087330fea 0xf76404800310ba 0x3e401086071789) (w 0x45c08e845101ee 0x8841ee88e1157a 0x18e40ca850d043a 0x1ccc44388bf0e7a)) (q (w 0x2174069882b0b42 0x156210ec7f50006 0x221c29385cd06da 0xf7639c87210e66) (w 0xb5417a80eb19d9 0x187431c868b0a1a 0x34c41585a10e7a 0x88410e800310ba)))) (q (q (q (w 0x164c0838774843b 0x8863c98809018a 0xe4c19e4517843a 0x147617f851b871e) (w 0x67442783991809 0xa342c98ccb0ada 0x23ec18388090512 0x109c422852701d6)) (q (w 0x26ac49b8a270b9e 0x76c286851905aa 0x1fd410e8195018a 0x1cf430e85b90a2e) (w 0x1cc448f8733110e 0x217442c80d30b36 0x88441540c58006 0x876062819508d6))) (q (q (w 0x17cc4d683dd1a59 0x34c0ca850d0b72 0x1684399888710b2 0x1fd4001885d018a) (w 0xf5c6514003843a 0xa340c4873e818b 0x6560dd84e481a7 0x138210ecb2b1669)) (q (w 0x151452882218aca 0x145e11885628a1b 0x125228cc2791441 0x3b430347758886) (w 0x18407c81188f27 0x202602481e88feb 0x5c09185c3059d 0x26c36689ff0446))))))) (q (q (q (q (q (q (w 0x1e7413880970132 0x8b4330482b8006 0x1cac41cc1eb0c1a 0x2116087811101f2) (w 0x34dc30883270801 0x7a401f8a3e909f 0x1cf432c81bd064e 0x1eac26048598b3e)) (q (w 0x10bc352830b07de 0x211443a84010726 0x22fc39e865907ae 0x1cc4441873310f6) (w 0x145407180e90b3e 0x1834303865d0e52 0x1cc444183d7109e 0x216407180e90b3e))) (q (q (w 0x196c394442f8966 0x3a4542465b8a2a 0xf5c002865b01c6 0x2b8c25980e301d2) (w 0x9fc2cf8731123e 0x217622f8a1290b3 0x218607180e91989 0x232a470c42b0e51)) (q (w 0x11c41fe8a13872a 0xd361a684529443 0x7d251fc3931425 0x1ccc45f8a8587ae) (w 0x34dc63f4ae38b3e 0x9fc2178ae2966b 0x2022217cae310b2 0x34dc308840100c2)))) (q (q (q (w 0x21660e081e89013 0x144c32d4bc58222 0x24ce2dd89328cb7 0x196c602cb991089) (w 0x31fe07c860d000a 0x1cf432c83d7156a 0x38c074859f0e62 0x196c5cc8bc49943)) (q (w 0x181430680050c8e 0x109c5b54bc581f2 0x270c18f84f7171e 0x22fc1eb8b39060a) (w 0x1cec4d7873310f6 0x32b6200839301d2 0x1cf432c83d7178a 0x3a42cf87311106))) (q (q (w 0x2b8c2178ca101c6 0x1114352442f84fe 0xff465d8491071a 0x32725e2c3d70926) (w 0x11a467984fb09ee 0x181c002865b178a 0x220c1eb80f91a6e 0x11bc1a944f782d2)) (q (w 0xb9c22f88209943 0x33b64c283529043 0x22fc1eb83fd1426 0x1cc444e88830e66) (w 0x1f746504a138fba 0x1f943d78a1308e2 0x34dc3c0816f1042 0x167c39984bb0b2e))))) (q (q (q (q (w 0x10bc57180e901be 0x33f60b787809427 0x33b2410c5971042 0x14b42e74ced8c22) (w 0x1ebc18f8cec8a5b 0x10041c988210fca 0xf5c3eb8a1310ea 0x220c39988bf0976)) (q (w 0x3a406f859f0e62 0x10bc57187dd01c6 0xd4c18583ee9043 0x11a4232861109f6) (w 0x46c43a84010086 0x1f74410816909ee 0x2b8c07480e3085e 0x1cf431c827f07ae))) (q (q (w 0x1cc44418733117e 0x10be2cf873b118a 0x1ca227bc8bf03e9 0x1ca2215c42b0cba) (w 0x79a410c65d0b7a 0x34dc27d4a138382 0x122c234833319db 0x1ccc45f83d707e2)) (q (w 0x18408c4cff8b3e 0x79a682cd370c22 0x3e403084010092 0x34a636584529a1f) (w 0x1a8418c842b0fd1 0x3e407b8d370c1a 0x34be1b8888307fa 0x34ee2f585b70be9)))) (q (q (q (w 0x3dc002865b1a5d 0x112447b4d2f81f2 0xc741838d2e9a7f 0x22fc13f83f107e6) (w 0x220c1eb83fd0e66 0x351655a859f0e62 0x1cc444183d710d1 0x284c65288589a8f)) (q (w 0x191c30686431a8e 0x167c39e86590c0a 0x1834602485984fe 0x2162602c0f701f2) (w 0x10bc6a280e90222 0x216655a80f901ee 0x220c1fe831d1a5d 0x26dc1c783529a5f))) (q (q (w 0x3dc69b80050cb6 0x34fc6944d4587f6 0x29fa694c4710cca 0x2d7c0108659004e) (w 0x10b43fa83711a8a 0x1cc439d89af07e6 0xfc439e863904fe 0x167c39988bf07ae)) (q (w 0x156442b4d4590b2 0x352e03981189a8f 0x167c39e86391a8a 0xf5c13f8c7e9a8b) (w 0x167c39e86590e62 0x31fe6a280e301d2 0x20243088ca51a1d 0x67c6874d4f8c8a)))))) (q (q (q (q (q (w 0x83432d8641000a 0x348c1a940059106 0x3a40718d4f000a 0x9fc217873d0cb2) (w 0x220c63f84010726 0x216421383d70e62 0x1cec4d78d4507da 0xc041a9420d8b3e)) (q (w 0x353c200839308de 0x3a407180051106 0x167c398873d0cb2 0x31fc42c800587ae) (w 0xfbc13f842f1a8a 0x167c39988bf041a 0x129c41b420d87ae 0x79c65281e88c83))) (q (q (w 0x114c35088e08cb7 0x183436a865d063a 0x3e407b83711a6e 0x224415816090b3) (w 0x20ae14e814b035e 0x9fc1eb830710b1 0x1ca426c854c90b3 0x23dc38a826f1356)) (q (w 0x232c1ca830d06a6 0x9fc42c85b90892 0x227444387dd085e 0x22fc1f883f306e2) (w 0x220c1eb83fd0e66 0x3e407b859f0e62 0x4740b4820d156a 0x1cf431c83fd0672)))) (q (q (q (w 0xf5c1f987311106 0x9be2cf8733117e 0xfcc1b887dd1669 0x22fc21683d707e2) (w 0x834137859f0e66 0xc36138882a84df 0xf5c1f9830704dd 0x9be2cf8733117e)) (q (w 0x153620083390231 0x122c38ac0210239 0xfc439e863919fe 0x1ccc45f83d707e6) (w 0x9bc2a6448b8b3e 0x1cc4441873d0c72 0x1ccc45f83d707e6 0x15341f9426f8b3e))) (q (q (w 0xd4a42cc3d71057 0xc0418c86a11042 0x18343ee827f063a 0x1cc444183d707fa) (w 0x10ac1a948218b3e 0xc641a286a106da 0xff441083ef063a 0x22fc3ee827f07ae)) (q (w 0x26bc39888830e66 0x10ae306859f0e76 0x6cc0d7830d0125 0x117c173829d0296) (w 0xda41b9811f0fca 0x1e043eb816f04e2 0xe3c650430d88c6 0x1f741f6830d0686))))) (q (q (q (q (w 0x26bc39988870fb2 0xd0406f859f0e76 0x1cec4d7842b07f6 0xc363e880f50b3e) (w 0x33cc27d8b810929 0x181c1868bc508d2 0x3e408781111a6e 0x22fc21787dd07ae)) (q (w 0x231439888830e66 0x38c074859f0e76 0x1a1a186c20d04de 0xc041c987dd063e) (w 0xf5c441840110ea 0x10ae131856286e7 0x9bc07180e906e5 0x8342cf8731061a))) (q (q (w 0xd4c18f861086e7 0x10041c987dd0d0f 0xec2410c4271106 0x150c04e8013079a) (w 0x24c2ac86cd0446 0x1f840938123024a 0x1e040b781450296 0xb9c2d181b3035e)) (q (w 0x11441b683750fca 0xfbc221882106d2 0x1e742cb87d706e6 0x1ccc45f842f0fb2) (w 0x3a406f87390e42 0x21d4231826f01c6 0x220c1868401062e 0x8341eb859f0e62)))) (q (q (q (w 0xdac64e43738006 0x18441a984fb07de 0x5a4232811b0086 0x1cf431c87dd06e6) (w 0x38c0748733117e 0xf5c200839304de 0x1cc4441830d10ea 0x1982106c20d0b3e)) (q (w 0x341436a845306a2 0x284c0c4860d0c72 0xce43028647063a 0x220c1fe80f901ee) (w 0xfcc1f88d2f06e2 0x1cf432c8733117e 0xf5c55a859f0e62 0x143c28a8bd884df))) (q (q (w 0x9bc22487e9061b 0x221c5718d2f0632 0x1cc444183fd156a 0xf5c1f883f306e2) (w 0x9be2cf8733117e 0x840138a7f16bd 0x18e41eb83f304de 0x1ccc45f873d0cb2)) (q (w 0x1fcc602426f8b3e 0x196413780eb01d2 0x8342cf8ab50e7a 0x594320835284df) (w 0x108408e83b3071e 0xfec69b8073136e 0x220c42c846307f2 0xfcc1b88443085a)))))))) (q (q (q (q (q (q (q (w 0x2a621b5c3d707e2 0x26bc1b543738976 0x18e439988bf0e76 0x165c2cf87310e7a) (w 0x2ac4330436b84de 0x196407c81110c1a 0x1fcc071859f0e7a 0x2e6440443b181d6)) (q (w 0x11bc3f983530cd6 0xf5c1d88cac885f 0xec62cf87311106 0x1fda320c60d0cb9) (w 0x19763f9884504be 0x22fc0028d2307dd 0xec439d89af0e66 0x19742008393085e))) (q (q (w 0x1cc444180eb01c6 0xf5c2cf873d0cb2 0x16e40628352800b 0x9ba1d8c46f08e2) (w 0x161b5820d000a 0x10b43f982571a51 0x7ac1f8837104de 0xf5c07483f3004e)) (q (w 0x1cf432c8733117e 0x14033820d0b3e 0x9bc179828c84df 0x2d7c1f9802703d6) (w 0xf5c00280e900ce 0x1cf430e86590c72 0x162cf8733117e 0x2ad439883051a5d)))) (q (q (q (w 0x22fc1eb83f107e6 0x2d7a137c59f0e66 0x1cf431c826f02d2 0x43c5e2426f8b3e) (w 0x9bc07486070fe6 0x1cec46280f701f2 0x2ad42cf87311106 0xdae19c89ce84df)) (q (w 0xff413780eb07e6 0x22fc39e863907ae 0x167c39888830e66 0x16106800508d6) (w 0x9be16981970519 0xc7411287170fb5 0x3d43ee860d0cc2 0xc3e880f901ee))) (q (q (w 0x1976177828c885f 0xce408e842f004e 0x1cf430e86390586 0x22fc3e780eb07e6) (w 0x220c1eb83fd0e66 0x83455a859f0e62 0x7d2217c0050b2e 0xb54229480981d6)) (q (w 0x34dc3658027051a 0x216423883530cca 0x220c39e861d0c72 0xfcc1b887dd0e62) (w 0x10bc21683d707e2 0x22fc00287cf01d6 0x10be106859f0e66 0xff2410c3d71011))))) (q (q (q (q (w 0xfcc217848b06d6 0x143e787dd01d6 0x1cc431c88bf1106 0x8342cf873d0e66) (w 0xb5c296400587ae 0xdae32286a0841b 0x10be183831919b9 0x197a245c25f161d)) (q (w 0x2b74286452d98d2 0x273e0e984f8908b 0x7aa53fc573055d 0x284a571c01d0046) (w 0xe542ac4b358c8e 0xb4c1464b81871a 0x25c02e4b998312 0x1b2c18c866480bb))) (q (q (w 0x1a8a5e2c37108a6 0x301618c831d0cd6 0x197a351c6a30e51 0xdd4299425984b2) (w 0x114422486a498d3 0xd361a3834c98ff 0x1e620e0c64d0381 0x14c0eb4ca188be)) (q (w 0xc0418f842e995b 0x237646e8668885f 0x2372635c03118d5 0x1ca246ecd0d084e) (w 0x60415642818502 0x109c2294cf38306 0x1941a04cff96d2 0x15143514d05863e)))) (q (q (q (w 0x14dc0da45ef8bde 0x88e00182228d47 0x82a38bc0030e2d 0xc170420b8006) (w 0x27fe00189fe85c3 0x22524acc00312b1 0xc00648958006 0x4e0018012801b)) (q (w 0xb6a00bc003002d 0xc65c42db8006 0x262600189889973 0xcf2001c00313d9) (w 0x76c00249ed86da 0x34a6117819e9a47 0x14ba697c31f0801 0x343784d458462))) (q (q (w 0x354608182aa9a9f 0x21925c7c305171d 0x5c3754d5384be 0x5c36c4d55801a) (w 0x5c00986ec9aaf 0x3ac48e4d6f801a 0x22ae4558c9e923b 0x353e00b80131a9d)) (q (w 0x35c60c1817f0535 0x1b326b9c7210ab5 0x17926bbc00d002e 0x2d7463d4d7986f6) (w 0x35f625f819c9af7 0x18446bfc0430801 0x5a40718d370236 0xadc0024d8187ae)))))) (q (q (q (q (q (w 0x36162808c429b07 0x355e00680131aad 0x1fb26c3c2d30cc1 0x12cc2624d8981d6) (w 0x362e07587f6898b 0x14fa6c6c0eb0fdd 0x52c2f580870112 0x36060748d808a7f)) (q (w 0x20c04480130dd5 0x23c6aa4d8f8ece 0x1484263408f8dd6 0x36160d48d849b23) (w 0x1f4a6c9c0990165 0x88a6cac31718fa 0x52c0a28087024a 0x18f40ce4d9785c2))) (q (q (w 0x33be0d48cee9b33 0xa7c2bf81a90a7d 0xfca6cdc2e70532 0xf5c6c08d370e2a) (w 0x1fb463788328e2b 0x10ce2dd84329b03 0x367641a8c7d1065 0x367e29b82e90bd5)) (q (w 0x35da6d0c3cf1aad 0x4c6aa4d778026 0x9c1698cd09aab 0x33761878cdc99a3) (w 0x5a4248871509f5 0x368e1388c668e2b 0x32ec69b838d06a5 0x43c07484931656)))) (q (q (q (w 0x15fc477410f88d6 0xa646cd81a10126 0x24e439829f0296 0x31b20d0cd370761) (w 0x71c6a848ef85ce 0x32ee1838cf498db 0x1bba67ac2711021 0x20d2377c0fd0206)) (q (w 0x33d43778da3063a 0x11ac0028d830f16 0x3d46d188349b37 0x366c32684010d5e) (w 0x3604477883f0762 0x1ccc69183d71b06 0x1664398891f1106 0x11ac400846b000a))) (q (q (w 0x38c07486108d5f 0x18e418f882b1b03 0x10041d888bf0e7a 0x1ccc1eb87311106) (w 0x117c049482b8b32 0x4c047409385ce 0xd140378767079a 0xda41b681270246)) (q (w 0xfbc25381450296 0x5bc22f82e706a6 0xf5c0718d81085e 0x1cec4d78733117e) (w 0x1e14238846f08c6 0x165c1fc8421063e 0x1cf431c880f10b2 0x220c2008733117e))))) (q (q (q (q (w 0x23e1eb85990e62 0x368c6cdc90f10a9 0x369e487884a9b4b 0x1caa6d4c90f0f31) (w 0x66c089822d044e 0x18f41b68b69068a 0x360415983ef06a6 0x3a418f842f1b4e)) (q (w 0x22fc69183d701c6 0x1cec4d7873310f6 0x31bc238846f0b32 0x23c42c80051b06) (w 0x18e41eb84011056 0x220c39988bf0e7a 0x23e35785990e62 0x3604415ccbb07e5))) (q (q (w 0x1ccc45f83d70762 0x3dc238846f0b32 0x89c46e4b6981f2 0x36ae67f819b1016) (w 0xa742ac826b0bdd 0x36ac40181a91016 0x32ec1f7837506da 0x183436a83530c7a)) (q (w 0x3a46c082e70566 0x32141f945ef901e 0x3e45b485ef157a 0x22fc69183d701ee) (w 0x1c84398873310f6 0x11ac00285990e72 0x17be047847108de 0x166439980e90341)))) (q (q (q (w 0x4944714b69811e 0x2b7c4ff8145053e 0x31bc6b8878d02de 0xfcc22181a1061e) (w 0x22fc1eb8b69157a 0x1abc23185990e66 0x17bc6c1808f01ea 0x17cc45141a1800a)) (q (w 0x1cc448f8da71b36 0x6846c183fb0b32 0x17bc6c18c6f1b46 0x23e002808f01ea) (w 0x15320d0c9ff0539 0x1cc4441873d0c72 0x1ccc45f83d707e6 0x17e4255454d8b32))) (q (q (w 0x3dc07c8cba8bdf 0xfcc238846f0a9a 0x1ccc45f83d701be 0xd02047c08f0b32) (w 0x220c18f8401007e 0x153639d89af0e62 0x11241a980e91a6d 0xfcc1f785b9018a)) (q (w 0x166439988bf07ae 0x5bc04946af956a 0x36944008785101e 0x363a049c3f301be) (w 0x129c405847d158a 0x52c1d981270246 0x5bc1738345028a 0x20043c2880f0222))))))) (q (q (q (q (q (q (w 0x1cec4d780931b06 0x165c1fc842101ea 0xfbc22183f301be 0x1abc1eb8733117e) (w 0x1cec462831d0e2a 0x1cf431c8733117e 0xf5c67583fd156a 0x24e2cc87311106)) (q (w 0x34dc32086a10f6d 0x3dc1838305085e 0x14399831d0126 0x220c1eb83fd008e) (w 0x23c55a85990e62 0x232c1ca86ae811f 0x220c1eb83fd113a 0x310a049c5990e62))) (q (q (w 0x66c67f46a18352 0x237463e825b0fde 0xcf43fb83170fa6 0x1b541d883b30c7a) (w 0x3a46c084a70566 0x15340b7842101c6 0x26bc43d859707f2 0x1f3c39c87210e76)) (q (w 0x1fb423187e71a46 0xfcc047878308d6 0x1ccc45f83ef0886 0x332a2a6c3d70b32) (w 0x1abe2c88c7d146a 0xd4c6ca8d370801 0xf5c183830113a6 0x1f9c23784710a9a)))) (q (q (q (w 0x1cc44418d230f9e 0x13f22a6c08f0b32 0x32d439485430962 0x16440e487e90b7a) (w 0x22741a287d306da 0x1c5644183fd062e 0x1ede23b847d1a9d 0x190436a834d0e29)) (q (w 0x43c07481111b02 0xfcc1f780930182 0x23144d78733117e 0x1f9c69187cf0e76) (w 0xf5c1fe8047011e 0x2ad42cc87311106 0x36544e940938a9a 0x1f9c2a683fd0126))) (q (q (w 0x1664398888307ae 0x23e691808f0f9e 0x24e04783d70bad 0x19822a6c22f050d) (w 0x6722ebc5b9135a 0xb5414685cf045e 0x1b564a082228c83 0x1ccc30e88870c81)) (q (w 0x348c2dc85990e7a 0xc1418383ed011e 0xd4c322846b0cd2 0x24c238846f06e2) (w 0xc5c63e878e8c83 0x35f238ac401193e 0x173c146822f004e 0x190448e48e385aa))))) (q (q (q (q (w 0xad2320c3d7011e 0x181c63f49418b06 0xfcc1f780e501da 0x31fc31f88e2957b) (w 0x2af42dc888707da 0x11c44e88cb072a 0xf5c45f888307fa 0x3940768cc491c7)) (q (w 0x11c47183f1190e 0x22fc443888307fa 0x1cf439987310c3a 0xf5c2dc8599156a) (w 0x238e320808f1a46 0x221618e888507f9 0x2f1469b87111969 0x158a55ec31d060e))) (q (q (w 0xbbc178828d045e 0x2af407b811d198a 0xc1c19b8ceb0672 0x1cf430e863907da) (w 0x11c39c8721113a 0x1664398888307fa 0x23c3208ab507ae 0x238e04988e3090e)) (q (w 0xc746ce84450fd1 0xf5c1fe8ceb062e 0x220c1b88307060a 0x24c47185990e62) (w 0x11142174abd8c82 0x3dc1fe88e31002 0x167c3988ab51106 0x19041eb8093157a)))) (q (q (q (w 0x24c1eb891c8127 0x672002c005011e 0x11c465d408f845a 0x724270884c8127) (w 0x190628985110376 0x31f442183050981 0x14442878c89109a 0x348c00287dd0a26)) (q (w 0x16446b3840091c7 0x3224471884d062e 0x9ac441887b0a22 0x1ccc35388070c82) (w 0x247c28983d70a2a 0x1469187dd0e62 0x27dc3e440058b32 0x27fa471c17f0f42))) (q (q (w 0x163414c891d97aa 0x3f440f4ab584e2 0x23ac4384abd8206 0x2ad455e8adf13fe) (w 0x16341564b6999ea 0x327c45d8ae4978b 0x36543fe8a6e95cb 0x2b943f74a6f8fe2)) (q (w 0x724537c7f114de 0xf5c07a8bc50376 0x1a5a572c0050ff2 0x34dc65d83410762) (w 0xc7453780f90222 0x38c238846f07ae 0x6ec5e2c7f101d2 0x16345728c670562)))))) (q (q (q (q (q (w 0x118c0b78b690ff2 0x2f5600280df11c6 0x140c621cc9109f1 0x6ac4d38340990f) (w 0x18443f780630a0a 0x1a9c1d8869b0966 0x1f4c64f86bf0d86 0xf5c1fc8c870fe2)) (q (w 0x1bc400287f90b72 0x1fe42c680f50206 0x28d427a43b1800a 0x140c648c4f9134f) (w 0x33ae34b83409997 0x3a407183b10555 0x6ec0e48bc48763 0x9ac2c182790762))) (q (q (w 0x238c0b78b6917aa 0xec600280df08c6 0x1e341688aef0f29 0x9c46378299030e) (w 0x2bbe3cb878313ee 0xec600280df0762 0xec441e8ab50fd9 0x11ac00280df11c6)) (q (w 0x274c496833c8763 0xecc3f887d30fde 0x2bb425585030a0a 0x1fec2fb845f0fee) (w 0x238c0b78b690ff2 0x36a43c1492d800a 0x1fb4477883e956b 0x11ac1d88ab5125a)))) (q (q (q (w 0x327a1d8c46301be 0x1fc43e988a31176 0x23be50285609177 0x21c4475891113fd) (w 0x238c5778cf5157a 0x37c496c90f10ce 0x238c48e4ab5800a 0x9c414c858d000a)) (q (w 0x2ad655a80df16d3 0x321c3f884db14dd 0x9ac2c182a70d4e 0x1d6c0818ae51196) (w 0x21d435f897f15de 0x16341eb83f901ea 0x136e2dc80050ff2 0x198453780f90c19))) (q (q (w 0xaac11281bb0392 0x136c07180e91312 0xec406f88e307ae 0x136e0028ab50ff2) (w 0x1f4c3f78be907f9 0x2bb428185050fe2 0x136c3fd85f70fee 0x2ad43fc83b107ae)) (q (w 0x140c3f843b1800a 0xfe420f85950b6a 0x43c1fe44db8fda 0xf5c4bf88c510ea) (w 0x1fdc0b484da821f 0x1fe42c683b10fda 0x24b21d8c005156a 0x2af43cb44db800a))))) (q (q (q (q (w 0x71c55ac2ab125b 0x136c07780f1103e 0x1bc3e044db800a 0x9c448e47c1860a) (w 0x24762c68cf30b1a 0xab40e48c070dd9 0x16341eb81030da6 0x12c427c4aef830e)) (q (w 0xc143c7890d0a06 0x1e340e38a75180e 0xf5c1fc8aef021a 0x4360c3858d04e2) (w 0x432577c5f7083d 0x3c448e843b19de 0x136c1d88b6901de 0x20aa086c4db15f2))) (q (q (w 0x139438088bf01ee 0x136e07c846f08e2 0x1ac428281ab124d 0x1f4c45d8a4d0fde) (w 0x1fc400287f907ae 0x40c3788c870ffa 0xab42c182790f06 0x1fe42c683b107f2)) (q (w 0x22ee07a8005021a 0x43445d82a715c9 0x24762fb8ab69177 0x2a6245dc8bb0555) (w 0x29ba54cc7ef163a 0x29be0e481bb07ae 0x1fdc3fe84db042d 0x6ec1d883d70fa6)))) (q (q (q (w 0x29bc2dc81c90fe2 0x235c3f644db821a 0x1c1c576897f0bee 0x1f4c54c84e50a0a) (w 0x1fe43fe87f10376 0x136c3fd81c9000a 0x43608688bb0762 0x26f21d8c6b3151d)) (q (w 0x5343f844db8a06 0x226a0a6ca510bea 0xadc3fc46b3834a 0x436002810d0576) (w 0x1de245dc419144d 0x115c3a348d780de 0x2be05783f294df 0x2a661e683cf0e8d))) (q (q (w 0x270a55bc47d0e8d 0x7d2455c3d71156 0x25fc42c4ae581be 0xe5c18c8c0c963b) (w 0x2a4e2a28a9296d3 0x20325e2c5370445 0x133a5eac10d000a 0x301e2688be991d2)) (q (w 0x202c18e83b107e5 0xec61eb880513ae 0x1c9a67ac5530679 0x242c5554cff8d16) (w 0x25ac189490b952e 0x20140ff880a952f 0x434402831d101e 0x80a555c10d1006))))))))) (q (q (q (q (q (q (q (q (w 0x1baa101c1c504ca 0x21cc0778ccb0396 0x80c4ff829f1586 0x203c40587c10ece) (w 0x2aac08685030f4a 0x80e086880317aa 0x202c402854506c9 0x1be44cc89fc86cb)) (q (w 0xfcc489874d0d6e 0x43440783d7060a 0xa6c06f829705a2 0x43440182030af2) (w 0x360407c8d2e8407 0xe5c489835307e6 0x112437986fb1106 0x202c43c84c708a2))) (q (q (w 0xc141eb880f1332 0x80e1018187021a 0x200a14bcd1f0d8d 0x242a101c10d0406) (w 0x35b2379c0df05ce 0x1ac435b891f0d36 0x202c3798c0f07e6 0x136c40284b3063a)) (q (w 0x1bce18283d70bee 0x21e640285031981 0x165444281130761 0x11ac405887909ae) (w 0xfe4379841f1002 0x313a1d8c30507ae 0x4341d845958b12 0x2aa2101c20317aa)))) (q (q (q (w 0xec606f892b05ce 0x200a379c2270ab5 0x133a101c10d0406 0x12dc350820b1502) (w 0x1502105c1a90a0a 0x134426782410702 0x6a42828ac7053e 0x133c01b88e88d43)) (q (w 0x2e3465d487989a2 0x22fc4bf803d07e6 0x3bc38087070dd6 0x3224238846f1822) (w 0x202c2dc8545042e 0x221606f83d7101e 0x23a6103805f0231 0x160c25888851009))) (q (q (w 0x6a428286a110f2 0x21e414d420b8416 0x82a350c5750af2 0x16d448a841f0bee) (w 0x80c28281a90d42 0x80e5ea810d07f2 0x3492105c25b196d 0x117400b48858a4e)) (q (w 0x1544279490b88ae 0x1624643828f038a 0x80c08687e69503 0x2a5654a83ee8407) (w 0x2a544898565145d 0x337a517c52107de 0x156a54ac3970d2a 0x1e5a554c5630722))))) (q (q (q (q (w 0xaf44064aab82de 0x80e0028203021a 0xd0a5eac31312b1 0x117c61e4c4f8d36) (w 0x1f9a665c5f7187b 0x21e2086c10d0406 0x117453742038a02 0x115422d8d4e94df)) (q (w 0x9bc0cc872e9a3f 0x1aec30e8d23851a 0xc941fe4d2587e6 0xc963978cb711ee) (w 0x34be07c80630231 0xc143428d250c62 0x9fc6c58d6787ae 0x4326b6c10d05aa))) (q (q (w 0xc3c1924d7d81d6 0x17541f9826f0892 0x220c4668d7d13f6 0x1d3c3a187490c3a) (w 0x148416a83d7144e 0x17562dc8325821a 0x17544054d6d9ada 0x360e0758d668bab)) (q (w 0x150c03f4d8f821a 0x366e17781169b2b 0x366a6d2c1c90555 0x2bd41f986bb0c72) (w 0x1ac26cdc0eb07ae 0xa061f9890d0502 0x18746d3c9b31989 0x3e435d856d1b53)))) (q (q (q (w 0x366c1f9828101ee 0x35b407583d715ea 0x366e0868d8f05a6 0x1ac4291839711ed) (w 0xf5c57a83f3181e 0x1594432810d01d6 0x34dc1a94dab8b7a 0xb4c6d58d9a9b5b)) (q (w 0x35b60868d6d1b1e 0xab26c7c2bb101d 0x36940818c870b06 0x2f626cdc58d0392) (w 0x1afc2388887110a 0x36ae2dc8c9f042e 0xfe46d58d9b1081 0x24ec22488471b37))) (q (q (w 0x36be1eb810d0f1a 0x9e4303801b0da5 0x11c41578c6d18fe 0x43449d85b9042e) (w 0x3e46d288410f1a 0x16346d780f501ee 0x200a6d7c803108e 0x35b44258daf0576)) (q (w 0xbfc5904d6d8bf2 0xb544438a3117b2 0x1b1c35f861d02fa 0x21620bec0eb05aa) (w 0x19dc44186371226 0x72464348598cde 0x36be2c684b71643 0x6c308826d1861)))))) (q (q (q (q (q (w 0x40c63e83530dda 0xc6418f8c0501fa 0x327c2008715062e 0x16e416a84bb02fa) (w 0x114407583d701ea 0x434282893b0892 0xe0412185408e2b 0x301643c84d1099e)) (q (w 0xa344028187096e 0x5f442c8443193e 0x1e140b789df1276 0xb54282827f07ae) (w 0x4342dc871501ea 0xfcc4e38bd882fb 0x134426782ff0a3e 0x36c62c182ae8e2b))) (q (q (w 0x36ce2dc83d70e2a 0x36cc0bf81a51311 0x43415d858d0a0a 0x12dc38a4db39afa) (w 0x36ac1468805030e 0x16e416a83d710b2 0x33aa6d5c93b0892 0x32ec3038a3100d2)) (q (w 0xc7410b847118fe 0x24ec22485b905aa 0xe5c489882a99d7 0x61c146866f0cee) (w 0x33ac40284b70e2a 0x11246d580f701f2 0x9fc1eb89df1276 0x202c2dc810d05aa)))) (q (q (q (w 0x5f46d987158a0a 0x23a20bec5f91ada 0x2ba452681bb0c5e 0x6ac42a8545063a) (w 0x3f408186d91b5e 0xfe415d80eb0f32 0x43440780f50a0a 0x2ba656e8ae891d3)) (q (w 0x322403483bd1935 0x1c043588341067a 0x32ec51883f30d2e 0x3ac1eb847108de) (w 0x180a64dc31d0a8a 0x326c10b83fd0ad2 0x180e18e80eb07ae 0x1ac448f8cd309c9))) (q (q (w 0x11c42378cbb07e6 0x15140ed83d7042e 0x24c1fe4c9b863a 0x1c1c45f897f07e6) (w 0x15942de8c890e02 0x3e430182d31936 0x151418e8ae901ee 0xf5c15d8da510aa)) (q (w 0x43447480eb0976 0x17e40be8865101e 0x17ee2fd817d9ada 0xbe2301c1bb14e5) (w 0x22dc43448e994ea 0x3252539c3d7060a 0x17ec6b685051a9a 0x180c1f945fb82fa))))) (q (q (q (q (w 0x160c25882ff0562 0x2002301c4cf09aa 0x4320bec5fb02fa 0x1b620bec17d138a) (w 0x203a53ac0fd0206 0x30320bec17d0bf6 0x17ee2a2831d149a 0x16d2574c4511a7d)) (q (w 0x12f41f94c0d8a0a 0x28be1828a2e897b 0x286419e804316b1 0x15941ce4a95952a) (w 0xe7610b831d10d2 0x6b25acc54508d6 0x59c03781ad84c6 0xf3c43187791937))) (q (q (w 0x12a41d084770e8e 0xad269fc421095e 0x5bc69f4d6d8392 0xfe449d87970886) (w 0x43407582d5000a 0x14433817d107a 0x14433810d138a 0x2c862c68b209a7f)) (q (w 0x3ac16a8d670f19 0x36be2828aec9b57 0xb540758d67108d 0xc942b28c0e9acf) (w 0xc961eb8521060a 0x3e46d28ceb1081 0x36ac6cd80f501ee 0x24ec2248d67064a)))) (q (q (q (w 0x43415d80eb07ae 0xc960be8d3f1b5e 0x34fc2ea87151005 0xaec26d4325864a) (w 0x323467a8c0e8bab 0x175442a84b3063a 0x1ac435b891f0d36 0x36bc4258af507e6)) (q (w 0xc94432880f07ae 0x34fc0be810d01d6 0xc964f789c882fb 0x214238ac9c51001) (w 0x16246434c8d8a06 0x33ae18b8d94990f 0xfc267ac02707e5 0x67269fc3f3190a))) (q (q (w 0x359e144828b05a6 0x88a66ec30b19b9 0x158a6cac26704ca 0xfec08b82f31776) (w 0x5bc25383b3141a 0x18e434d872108be 0x360c1f986bb0d6e 0xf5c1fc8421060a)) (q (w 0x218c086846301d6 0x5f43cb846f08e2 0xa046924d9b800a 0x3374140c56d0ad2) (w 0xb4c6d44dab84da 0x33741f98c170d76 0x1afc6bf8118982f 0x20f266ec0f90c62))))))) (q (q (q (q (q (q (w 0x214a6bfc0051b36 0x100464f831718fa 0x36a645f8d3e9b37 0xf5c4068d9b0d7e) (w 0x11c408680eb0b8e 0x35fc424817d08de 0x5bc60d4d7f800a 0x1adc34d833d08be)) (q (w 0xfe465d842107e6 0x434075817d07ae 0xa2466881e29837 0x118c60d4cd181d6) (w 0x20f43cb846f08e2 0x146bf83fb01ee 0xef40348dac9837 0x1adc34d833d0682))) (q (q (w 0x3dc1eb8cbb07e6 0x35b62c88d6c9aff 0x11bc60d8da919b9 0x3ac2e383d708e2) (w 0x33b260dc10d02fa 0xf5c1f983f1061e 0x306e2358c1a9b37 0xf5c43a84f70d7d)) (q (w 0x305a6d9c10d01d6 0xbb42b04c179b56 0x18741378da69b57 0x3dc07588210d76) (w 0xc14140482181f2 0xf5c6d980f91042 0x23c2410c10d01d6 0x32146b0854905a6)))) (q (q (q (w 0x22fc3ad83f306e2 0x29a442c86bf12fe 0x216607583d710ea 0x31f44298cd30a19) (w 0x247c44e83fd062e 0xfcc16986b11106 0x76c1eb8cd10512 0x2084424810d01d6)) (q (w 0x3e407b8c1b10c6 0x214a478c005101a 0xc5c63e8c850646 0x244c1fe83f307e2) (w 0xf5c33786771106 0x1d52534c84901d6 0x23e452883231b52 0x9ac2b48d6d10a6))) (q (q (w 0x3d44068a6911e2 0x3ac2e383d710b2 0x5f44318821021a 0x2032478c0051836) (w 0x29442a188531a02 0x214a534c5bd196a 0xc5c4068c7d042e 0x29a43ab86c107fa)) (q (w 0x208442488f10b7a 0x306c00283d710c6 0x26cc67684908d83 0x1aec45f861d0dbe) (w 0x23c60b480eb1b36 0x29a6075816918e9 0x306e45f86df1325 0x34dc1fe8afd1161))))) (q (q (q (q (w 0xff219cc0210672 0x4743178883085e 0xce607b83d70672 0x52a458c00109f5) (w 0x1a6c66f4ced85a2 0xfcc14086b711e2 0x31d407c83d7060a 0x23c6075816908d6)) (q (w 0xfca613cc270e4d 0x33644318c1b0672 0x29a40b480eb07ae 0x43400286c108d6) (w 0x15146928d9c8673 0x23742ac831705e6 0x220c3908cdd0802 0xdd435886b7117e))) (q (q (w 0x321433483f306da 0x3624237847107ae 0xce42fb883b04fe 0x1b06086817d0b8e) (w 0xc7420f85951069 0x1ac4441840107f2 0xaec1eb86c107e2 0x17dc086827f1b12)) (q (w 0x35fa360c33902fa 0x1b0407c8a6987f6 0x9fc6c4846f08e2 0x5f419c85f71076) (w 0x32145d146c1821a 0x45c4c886311747 0x69429b86029837 0x305c41a88330a0a)))) (q (q (q (w 0x3e41fd8da51312 0x1ec41eb80f501ee 0x163415d846f08e2 0xce42fb827f1b12) (w 0x306a301c10d02fa 0x11bc23883d70d82 0xce42fb827f1b12 0x180c086817d0b8e)) (q (w 0xce40be85f71002 0x150c68088348c07 0x25fc3ad8cb514a2 0x20cc42c88750b7a) (w 0x6946d8889a8d83 0x141436080f51312 0xaec2c688211066 0x20ec3d885c7021a))) (q (q (w 0x180c19c817d0bee 0x5f419c85f71002 0x3692360c46b0c07 0x107c65f48598576) (w 0x180c2fb83f911e2 0x5f419c810d1016 0x22fc1cb882a91e3 0xf0c24986df0dba)) (q (w 0x23c4415c3d719b2 0x5a463a80f701f2 0x43430186c101d6 0x1b061de86688c07) (w 0x20121cec5450739 0x202a478cc8d15da 0xce44bfcc8d15da 0x2e8c35f4c1b8c06)))))) (q (q (q (q (q (w 0x2a2e1eb8c9f1516 0x31ec2b684b31acd 0x1a430686430c96 0x187448f869b0682) (w 0xfcc35d86b10d6e 0x2a2c07b80f91976 0xf5c60d864b863a 0x35f42e3810d03b6)) (q (w 0x2e8e237847102fa 0x202c60dcdaf108d 0x1afc45f83f3060a 0x2e8c4bf831d07fa) (w 0x35f4301833907ae 0x306c53988f092ff 0x35f4301880b0baa 0x23c64bf846b0672))) (q (q (w 0x45c4bfc2f30ac5 0x12ac07b851f0766 0x117c0b78c170bda 0x22fc31c872119ba) (w 0xfcc16886bb0d6e 0x1e3c539c3051b06 0x36bc2ea8841106a 0x180c19c817d07ae)) (q (w 0x2e8e08688f11afa 0x11c423183d714e5 0x180c6be88f108de 0x1e14400810d02fa) (w 0x2f1c05d876694e7 0x15441d7806f02ca 0x45c0fb81f1038a 0xfec52a84f30232)))) (q (q (q (w 0x12dc2818589062e 0x7c46bf840083e3 0x22fc31c888319ba 0x136c1eb86bb0d62) (w 0x200c69f83390c06 0xf5c5d1880514e6 0x11bc23884630b8e 0x192c0be8d7d11e2)) (q (w 0x76c1eb847108de 0x35f40be85c7021a 0x1754410884083e3 0x100630183391b5e) (w 0x321c325c0591129 0x134429a81ef14aa 0xfe41f982ff17ea 0x12dc26d850307ae))) (q (q (w 0x1d9c0b8816089b7 0x2a04625847d075e 0x295427981cb0a86 0x21d41fe80f5062e) (w 0x1ac435b88830e42 0x140c40184b709b6 0x1e1440288210b12 0x7c41ce84011002)) (q (w 0xce40be83d707f2 0x5f64788d7d0c06 0x31d407b80f91055 0x5f40f8c46b02d2) (w 0x23f20bec8f11afa 0x281424944018576 0xc1446744db8ab2 0xebc0b046038322))))) (q (q (q (q (w 0x16344024821875a 0x2eca415c5b1137a 0x93c52a48f1991e 0x335a47ec551051e) (w 0x15b44864a058e42 0x644301c60314e7 0x2e8e14b88749503 0x305e18b81bb14a9)) (q (w 0x284c0f5864904b1 0x644182860284b3 0x306e14b8c9e8c07 0x306a5b0cb610231) (w 0x5942564c7b80e6 0x11ac0398ba2990b 0x325c3914c8d81d6 0x2bdc5074723851a))) (q (q (w 0x1841dc8b6a941f 0x46c2498b3d1656 0x1b74363863901d2 0xee623588751106) (w 0x2bde4218305181d 0x88a59ec54f0445 0x285408c4c0f9572 0x323e11d81b4942b)) (q (w 0x1a8e26686a309a1 0x123a02bc05709f1 0x22742864c978dbe 0x92c0bc450d923e) (w 0xad40e78c0e997f 0x16444474c0f8b22 0x293e5278222911f 0x133a692c91d1069)))) (q (q (q (w 0x33aa6b0cc77046a 0x2f5c1fe4ceb8376 0x18e44418cdd16da 0xf5c35d86b1117e) (w 0x147c2db8a3297af 0x16de2a285ed0bd2 0x9a2519ca8d1829 0x92605e80b50492)) (q (w 0x2a36036816716f9 0xc3c5bb86b507e5 0x194435f8d0e8d6b 0x2f162e08bc49a1f) (w 0x293e2f58537149d 0x35f629a84610bc9 0x366e2f2857b18ed 0x2e8a6b9c5451ae5))) (q (q (w 0x1eea6cec0f900c2 0x1eee628855b06de 0x150c2a28bff1009 0x369e030811a9b4b) (w 0x3e4088883905e9 0x3a41dc86890cae 0x97c0b4810f01c6 0x2fac31743b988d6)) (q (w 0x1cc61b811d10a2 0x121c1fc841f02d2 0x5a40398ba89073 0x36d630e8b989b67) (w 0x2a526dbc1690145 0x22fc1e183d7060a 0x2a56370894d0dbe 0x147c18b8ad50ab9)))))))) (q (q (q (q (q (q (w 0x5e463b8a550a86 0x12dc27f8211039e 0x2b560b980ba8abb 0x2c3cf83131845) (w 0x17b2611c4ff0306 0x2f1617085e9178a 0x211c6dcc3c31b65 0x180c1fc841f186e)) (q (w 0x211a6ddc46b07ae 0x20e26dec841073a 0x11ac6de846b1b72 0x20e66dd83d70c06) (w 0x20cc1fc841f186d 0x1c845cc87ba9b77 0x97c35d86b70c3a 0x11c42378d3f0f77))) (q (q (w 0x20d42a2839d1b7f 0x20ec41b8dbb1b83 0xf5c30185c71072 0x295432588fc9073) (w 0x73c29a864b8a9e 0x1e544058d9b02f2 0x211c5e284ff0422 0x36ee22f83f90f8a)) (q (w 0x2d42c18d0309f1 0x1dbc15a85ad0132 0x1c5c64d81cf095e 0xb841aa838706f6) (w 0x17a43d4824105a2 0x1ed422f85890bca 0x30742554dc382de 0x14ec2f64c1d88fa)))) (q (q (q (w 0xad26e2c2e10446 0x2dfc6e28dc7839e 0x15fc2df85c1183a 0x1ed422f85891b86) (w 0x11bc6d44c1d82de 0x4645d1863108e2 0x1e344018c1d01ea 0x171c1fc884300e6)) (q (w 0x307624383d70c06 0xb840e7864b02f1 0x117c6be85e91846 0x40c47e464b89fe) (w 0x73c0bc82b50a9e 0x1a8a47ec4ff0b12 0x2a5e005817f152e 0x1c611c3130d45))) (q (q (w 0x29542a78535051e 0x8440e781791b36 0x26f415f8a97178a 0x36ec60e84ff096e) (w 0x117c1eb860307f2 0x34f452a4a979072 0x2a0c35d83170cb2 0x36f260ec07307e6)) (q (w 0x210c42385451b7e 0xf5c30185c71082 0x19bc2378bea9afb 0x1b3c44c80d308a6) (w 0x18343038bd71b0e 0x3e407b8301060e 0xc740398c1b1506 0x171c1eb885710a2))))) (q (q (q (q (w 0x2f5e07c8d7e8d9f 0x306c2388beb88de 0x1efc3dc831d073a 0xcdc1f94d7f87ae) (w 0x1c8448983fd1a6a 0x19bc33a86771106 0x1794168851f01a6 0x19d642683d71a4a)) (q (w 0x1dc43768cb91699 0x29140ac81670246 0x6ec1268247039a 0x19d42bf85bf056a) (w 0x2e8c3c780f502de 0x121c1eb839d1b3a 0x1634039825f08be 0x1eee2f987ba8ceb))) (q (q (w 0x144c58788f51099 0x19d440248f58a22 0x46233ac3d7073a 0x22fc31c8cdd14d2) (w 0x11bc1eb8d3f0d76 0x35fc5e2867508e2 0x117c24385c700e6 0x35f4367825f11ea)) (q (w 0x3ac41c8a97090e 0x124c54a87d88ceb 0x11ac1e18169186e 0x1f741fc87d7083e) (w 0x21d421881208d9f 0x18ec30680f70196 0x337414089b31b0e 0x1ac445f861d1106)))) (q (q (q (w 0xc141f98d830d76 0x15fc32540cb87ae 0x2f144de82bf11fa 0x117c06587d909fe) (w 0x1e043ce87dd07f2 0x32e33a87e10d9e 0x11c42378bd71515 0x1f6c18e8b59073a)) (q (w 0x1f742e383d70196 0x32e07586750fc2 0xed407b8cbb036d 0x32346ce8cd9023a) (w 0x11ac03981691b66 0x215c41d828187ae 0x10c606585f71b16 0x2df233ac46b1b71))) (q (q (w 0x61c0188035185e 0x134435185e30bc2 0x1cc60e82ff17ea 0x20cc25b84ff04be) (w 0xf5c33a86030bee 0x23dc6da87268d9f 0x370241cc25f0ac2 0x180c33a88370d9e)) (q (w 0x1b3e2fb85c707ae 0xedc1cb85491511 0x10c407586ce91eb 0x1f740f844318196) (w 0x1f8406585f70fae 0x1fda065c0eb0862 0x26c450c41f18cea 0x7c200ec01d15c6)))))) (w 0x7c63fb87f30772 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224853684822022),(1,1040433780048076967),(2,991319),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,34155733378734739530358789),(32,161630893957129),(43,74357498236005667501695111),(46,59847953106111429574983815),(62,11275468937),(63,1071984270166769830),(69,9187550532977523703905),(71,10773348932546904498180),(73,32040039506533477794332678),(74,999887088878010383),(81,4169401048307872301076),(84,1026920227353051177),(87,369332554316283912),(97,18924920853),(98,1878069772278227021),(101,9335173996571569872949),(105,93091199090315190329311238),(108,100067639189659),(133,6715340007592569225350),(134,92915846799412),(135,15827783850135919452181),(143,208915598770268),(166,7748497031952146771630088902131764),(167,8228238736213790589068),(170,4612194978516762591264),(173,68010268423848631332905102),(186,16913375373),(187,77380587521266241387331744),(188,8781695141208258961583),(189,1616859344019447902),(190,11342266455),(202,1612380483202375750),(205,10773132750418941878276),(206,10773348923201055662084),(207,10773348927599370608644),(208,6678523091085048430740),(214,4169234394229529255944),(218,810742502202318980),(219,154486887186452),(220,37887561966790434683153743409923268756),(223,161630893957126),(224,224856973303814),(234,819750800968704134),(235,1035923583082487942),(236,11806154924345126027285),(238,8539926918379562255679575762018345),(239,886464203846024866999950450725),(240,1603340847750348851),(241,169328347856932),(246,33249260523574189116170278),(248,810701265079533609),(249,1035925232752582793),(250,186923755388948),(255,563012082741321798),(256,1860043277261791270),(257,8523427210624637370517),(261,4169441594451501350961),(262,1711436586065633325),(263,26374651948),(267,549501283859152983),(270,7139715223469075539847342918565920),(272,1612356293946564646),(273,102266259734690),(281,130870204740245898366582796),(289,1067474069577007252),(292,62870489056614781230874760),(300,732894659322518369345288077318),(311,1387164214124453908),(318,837769598330101906),(320,3911146640622592794644),(321,126035018141776923609833493),(327,117661570228358),(330,14094852763866106617878),(331,188567720722440),(340,1261030437799755793),(341,101167352037526),(345,213856219611140),(355,1135011022027194523),(357,1153058409375260853),(358,1108009767241474203),(365,9335115471767049961634),(368,139100905914530),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,124804368744580),(390,208915598762037),(393,13691822212),(394,15302434948),(402,563012082741321815),(409,66522601144340),(410,126457663250566),(412,136350784110679),(422,1567320846489067599),(425,1837526928123871308),(427,923326993851793540),(429,9076870067985174806567),(430,932334193106534532),(432,6789217039385266790497),(433,986377388634980484),(434,1035927978242744407),(435,5132058759699407531524040141357188),(437,161085299392611),(441,12544596673586597888020),(444,3984951637365066612804),(446,881501563282706316697627066372),(447,1153060606586691772),(459,227056735150159),(460,1612345298024915023),(461,27448393772),(462,508963389050642514),(464,9445746396616225054880),(472,9335174021311656009749),(476,4169441595551012691989),(484,911230263721344437425042890769),(485,277330608876325199904686833680),(494,13909408048608216727629),(498,1126021967399051411),(499,119861130453138),(500,1711554783766782029),(511,1540282755446358035),(512,1153058408301519017),(514,153935184920581),(519,968389931717558455),(521,999917878962077846),(524,3121521),(533,1657386792527724561),(534,186923352809492),(535,3911115115426409390098),(537,126035128804232467466305562),(541,1121499673590669476),(544,9224385468831423414426),(577,67707742001187078920126606),(581,202317723689001),(602,213861857525859),(604,9224480048822248685746),(606,12544240888116188323860),(610,1603338098971279396),(621,34156213174251582665654304),(631,229256563753020),(632,131404995559591),(635,229254953058324),(637,1837526928593756238),(646,1860048775423967270),(651,13577312588992682000429),(652,7748456757111062429843),(653,180326282944580),(654,180333128179791),(662,477437638547398662),(663,13429734148748914294828),(664,13429788193594314162220),(665,13429788191944442740780),(668,8449626711987856973988),(670,138554371768492),(671,626473226154834526316784681105),(672,138554371571884),(678,11363685274753373192237),(680,16040706222),(686,338959623556757938754081182446416736681992),(696,1927607717301207090),(714,1121523315305283753),(721,9150431836806961201300),(722,2213825484169664528392),(731,633901772789619457335120085040),(738,138555311210682),(745,1711436585126035516),(746,1153058409308151977),(747,14906680648142779400245),(749,1607807609510068232),(750,180875166253076),(759,76171477234214174658789536),(765,4169428079254102523912),(768,1031436478075805861),(769,454908645898264596),(770,216055242866692),(771,218254266122244),(772,563000534983155732),(773,124824616366432827151122451),(774,222652312633348),(775,3318039),(776,224851335888900),(777,7748447747163028619411),(778,15385147558008749203476),(779,11275468809),(780,3022969),(781,32040334447247783507410948),(782,3547445),(783,277331515939669833294834925612),(785,3481873),(786,26106216492),(787,477410151226507282),(788,136901480063111),(789,387322213545590788),(790,1715933587817988144),(793,1477236207812411397),(795,3514649),(796,3547417),(797,3318043),(799,3252517),(800,1612389283255345259),(802,3350821),(804,3252519),(805,2854839792710669512109044623198573352124219551),(806,3350823),(809,1720442134777831503),(810,3481897),(812,3547433),(813,732948758531360015135107252228),(814,1387137824704438292),(815,26575978540),(816,27112849452),(817,544968543817842708),(818,1751958535203831884),(819,1769972933713313868),(820,37480611550193828399530060),(821,1824016129241759820),(822,218259904036963),(824,1265544484197122068),(825,14564376673),(826,508960090045620244),(828,9187586552425472237727),(829,186923151482948),(830,229256563884124),(831,1720443784716410974),(834,229254952878133),(835,262470492369526738817648836612),(837,3547457),(838,3219805),(840,3252551),(841,3318087),(844,3023177),(845,3481929),(846,66525822763016),(848,9113736533432499347620),(849,626467786025566774630070681732),(850,1783483732595425356),(851,1878068121400131634),(852,3318109),(853,3318111),(854,609136020754357694537386868870),(855,1040457420286312617),(857,9335097462319832473769),(858,3726611624449804500997),(860,1697907640610619412),(862,463926292795129878),(864,307043285808320561773151920206),(866,188574432346206),(868,80273342496875),(870,756685010740740136),(872,1585320400517701664),(873,1026900988382969956),(874,67101803230257777208451222),(876,1134987379439861884),(877,80273342496880),(882,1932097572764778528),(883,963850593599782998),(885,100065357119620),(886,1035908187637710950),(887,8264965591174996852832),(888,810728206269186100),(889,13577312605488510509093),(890,1121531559427874966),(891,3449189),(892,3481957),(895,4169441591702118301745),(897,3449191),(898,3481959),(901,4132561623151150727212),(903,2990429),(904,1837530228068237390),(906,123157517148213),(907,1040432681274671254),(908,262474119257702077044296835078),(912,3481969),(913,59156893428488453847937601113900220436),(916,1860053722890649650),(917,66524480405536),(918,15385039458423552778281),(919,762603102947862040826985103364),(922,544997684566949905),(923,1711436585461653596),(927,762603102947862040828394504198),(928,68915560935102388437680265),(930,9664077865),(931,1117012568181407864),(936,1724940787072729168),(937,4612235516962333753426),(944,4612194981816908390492),(948,8560329705973257527462),(954,1585388571379499040),(958,16040444047),(963,86871217586308),(969,1787958190533656582),(973,9187491976835109216406),(975,9224493560170953719986),(977,7932928714643804070023),(979,8560329705973257527465),(980,9445872513899271258316),(981,1837528577726980174),(983,229256563826765),(985,62870599741582824055120008),(987,8302039248048468779060),(989,56660858618927567418930394115967623188),(990,1477240606530576454),(992,68727060865041),(993,110016271317446433922424869),(995,77682819084263437972709545),(997,262474420123940274566078980100),(1001,1035926876180766772),(1007,1711436585126060123),(1012,846783026873813153361980653572),(1018,1261055727171174407),(1022,126455917699124),(1028,186923755388981),(1032,6789217068525546537093),(1033,66528037576798),(1034,6493974569610130817105),(1035,1715930838434857028),(1036,846777897163571333),(1037,9261292448533922095272),(1038,10920657159013529616391),(1039,1116972980930379896),(1040,1076474121133744278),(1045,1153058409375268966),(1052,18777576767988830499785230708608671764),(1058,945894395664112099661947134046),(1063,123625283092460846325055492),(1068,1121523313090568342),(1070,9445872500152221335700),(1072,58277069234182),(1076,1540287703718486098),(1077,12618036870511105556559),(1078,2892057),(1079,3579091739244308365320),(1080,1107986675685302422),(1081,846777897163497605),(1082,188022797295638),(1083,14021056788619290443844),(1084,1044961022799282325),(1085,3416421),(1086,34156213174253781957345348),(1087,163279624388616),(1088,3468379737510031573000),(1089,3383639),(1090,4612194985115778760782),(1091,3416445),(1092,8744783632612264771732),(1093,563009333559541792),(1094,37783433323428041827393568),(1095,71939646596753318401589398),(1096,66498963579883553704525964),(1097,2810137),(1098,1013422079700361366),(1099,1540282755446104086),(1100,186923151450132),(1101,9335097462319832473764),(1102,3383679),(1103,6936791011218947203212),(1104,4612194984565821636688),(1105,1612349146651205702),(1106,3137657),(1107,2629753),(1108,544997683829129248),(1109,463926293131091990),(1110,3121473),(1111,1580821749363753036),(1112,32040113307015622638608390),(1113,4501501003276764282912),(1114,1724931989905735712),(1115,188571747647508),(1116,3121461),(1117,13614260143428863828028),(1118,1603468391098908692),(1119,3416405),(1120,3579091739247663906836),(1121,4612122917624860950560),(1122,3514721),(1123,1445708812874547232),(1124,186925366075460),(1125,210015110414430),(1126,3449173),(1127,3025572302003441532948),(1128,77380587534779238151618708),(1129,940904556004053346858570825820),(1130,1603336997244919844),(1131,136349106503689),(1132,3579082725450399875092),(1133,3407993),(1134,911161349783889530831965495344),(1135,2213848007115335188500),(1136,15237452008780970213426),(1137,824248351939559476),(1138,4612163452220530589757),(1139,4612194981816908087334),(1140,609126650177158998776142250116),(1141,1112492474403037332),(1142,1585329197751697495),(1143,1589832798251384880),(1144,4990064567963310287404147288637574),(1145,4612194985664729186352),(1146,62128246087728),(1147,477431043759636524),(1148,36876406926329292692013126),(1149,66525017374773),(1150,616563963479774778431095824543),(1151,103366442524819),(1152,140754468692149),(1153,202865264607273),(1154,3416373),(1155,29319919505397767626555414),(1156,1535760461839237140),(1157,123709890871443),(1158,3726683700737352171540),(1159,1139511873076895892),(1160,828762948495548566),(1161,3514709),(1162,9445854497302006636713),(1163,9076770979995400429718),(1164,1153060607593250925),(1165,3449209),(1166,1139548161390158012),(1167,3383655),(1168,115154353777909426801123369),(1169,950360688727212182),(1170,9335052421375286984858),(1171,102767254987942251570282516),(1172,1878038432035807252),(1173,1139548161390158005),(1174,1116993323036344440),(1175,7932928714643804045462),(1176,68725987008582),(1177,563016480049553468),(1178,37783433282875301464145940),(1179,208915598639164),(1180,208915598770236),(1181,8389361717),(1182,2531625),(1183,14832082997),(1184,1108010315185176726),(1185,9076816018191838306482),(1186,176473763921928),(1187,1387154318989631508),(1188,33854018603831622046957644),(1189,126457663250575),(1190,3449161),(1191,3579091732649654616072),(1192,3579082725450534092808),(1193,3579091732649788833800),(1194,3911083585281550499844),(1195,1711498158918287452),(1196,9298203974172413624516),(1197,76171071437359852419358856),(1198,3449129),(1199,1107986675685048467),(1200,1589839396126556220),(1201,37783433305410893599178784),(1202,828762948898160788),(1203,2793801),(1204,139102919516319),(1205,9335097462319832735908),(1206,2695449),(1207,153934379614228),(1208,1265559329550417942),(1209,1603340847750471748),(1210,1878060425020145732),(1211,3911115110478942543921),(1212,9224412492627606724791),(1213,9076816018191838306487),(1214,3121495),(1215,13577312604387119964193),(1216,1062977070778040389),(1217,153934379614230),(1218,186925366157403),(1219,10920927384338698674214),(1220,9187302802008508219542),(1221,1139511873076895877),(1222,238047824592932),(1223,9335160511064878760114),(1224,414376247842488340),(1225,1585329197751713824),(1226,37783101282034714921107488),(1227,1121498023315537960),(1228,125356540403821),(1229,1585329197751697440),(1230,193521630584924),(1231,37783433305411993916112928),(1232,188023401308247),(1233,4612235516959112167456),(1234,1333127614860410888),(1235,74357498236005667568992422),(1236,1261037034869424133),(1237,1711436586065731629),(1238,14020088513050473570349),(1239,3514697),(1241,11363649242107861958661),(1242,564567155771016743521914978452),(1243,180325276237865),(1244,153941761589256),(1245,1657386792527863849),(1246,1153058409375654072),(1247,186923755470868),(1248,810740300292784168),(1249,186923755470930),(1250,8389402677),(1251,3121493),(1252,1612350795918647383),(1253,1333121018595975206),(1254,180326685523976),(1255,74357498236005667501957255),(1256,180324605132841),(1257,125356405727284),(1258,7674638263316085088398),(1259,15302312005),(1260,14020088513049064480837),(1261,9150553421901131186296),(1262,180871810433032),(1263,12215287829),(1264,1044961022799618212),(1265,1121499673590669445),(1266,194069171585092),(1267,3579082725450534387744),(1268,186926976696388),(1269,846777897297813668),(1270,1477231810236170308),(1271,1616860993286889573),(1272,2629913),(1273,1477242806694625321),(1274,1031425482020004013),(1275,1121496924677243028),(1276,886432171481282684980134993958),(1277,4612235516961729691668),(1278,114861087508179586625601596),(1279,103915996954786),(1280,1711436584052219964),(1281,3173078699497383575556),(1282,1914091971422199856),(1283,34156139337732942207516704),(1284,4169419077553211621408),(1285,92370050818182),(1286,180326685605958),(1287,75868507742891839291818125),(1288,77380587498732848476881044),(1289,89471357796387604540751878),(1290,169876023050248),(1291,12545173116194677620756),(1292,1477242806694608904),(1293,270242368068960276),(1294,66525822763076),(1295,963862685744357416),(1296,14094852772111974023247),(1297,1387176309222187028),(1298,67707446749699107198189704),(1299,14020088513050473963580),(1300,8191075032088595030158),(1301,14020088513050473963612),(1302,1441184868859117585),(1303,563012082607030354),(1304,229252738285621),(1305,34156213174254881670037540),(1306,16040648878),(1307,2582850441485029261320),(1308,68010194893611054185111712),(1309,209463139778628),(1310,1697883450549518372),(1311,210015110160455),(1312,1603340847750209572),(1313,414368551261077512),(1314,216195324652552212),(1315,1040454673789214919),(1316,162730942472230),(1317,1612349146651058246),(1318,15237506057473788264470),(1319,5132068668962635894503403529978015),(1320,1720442135448969310),(1321,454914145738424328),(1322,1121523316177813670),(1323,117658348609669),(1324,187472101801992),(1325,3121509),(1326,4612235519711112560676),(1327,74357239914028594649227462),(1328,9076811514592278274246),(1329,972895730301067411),(1330,563012082606710825),(1331,2810153),(1333,2941257),(1334,1062975421308764229),(1335,1117016417478754424),(1336,15385147569556373078084),(1337,3726611635445591998484),(1338,9297983259302731743356),(1339,846777897162416149),(1340,116010826260630),(1341,8117414164280978440340),(1342,499956189527375916),(1343,1130504673822130326),(1344,3726611635445726257172),(1345,369333656914919432),(1346,186923755429908),(1347,1108001519159402646),(1350,216195324518236177),(1351,1612350795918647366),(1352,1657386792527913008),(1353,1612356294147891270),(1356,9150598490336890331256),(1357,77379554463065167451390111),(1358,9445746394416664912032),(1359,9445746396066469306528),(1360,1540282755445956629),(1361,9076838540031285583911),(1362,1121523316177961144),(1363,8781442908838572581009),(1364,1657386792527716400),(1365,136354542657656),(1366,1040432681274720431),(1367,68727597662268),(1368,1333121018059104264),(1369,8117504253864033755205),(1370,9150413823507828867192),(1371,74961702855362755492569208),(1372,1126003273486450847),(1373,846777897163235461),(1374,9150409306713055330424),(1375,117655261208647),(1376,195719848542244),(1377,1022420481855627428),(1378,1477242804748034056),(1379,1022418282630906004),(1380,1333122117302255623),(1381,1477224662806372369),(1382,8523224525002509566087),(1383,8191142586633432514705),(1384,8449437547608159715461),(1385,9076874545743393079471),(1386,8301971678658546483336),(1387,508963388580560913),(1388,1612349146651205670),(1389,1040432681274744982),(1390,101167351906343),(1391,67102172214685994126139542),(1392,633901773084911518939671339176),(1394,186926976770130),(1395,97318457376933),(1396,563008233779347500),(1397,6494006103054195196039),(1398,1153058409375260841),(1399,1157564209167016150),(1400,9076770979996205498439),(1401,1130533264211607716),(1402,138553766936645),(1403,8412201745201760976916),(1404,136901480063126),(1405,1333157302144147492),(1406,15053052129185513554001),(1407,1139540462862303411),(1408,13577312605488041033805),(1409,9261373529272213880982),(1410,1585328098239971360),(1411,15938495839774628511776),(1412,558504632004280364),(1413,8191322730618527293575),(1414,1441214007192395808),(1415,202317723689008),(1416,8302016720153452175506),(1417,3023129),(1418,118209647992979),(1419,815249400095285269),(1420,162730942472228),(1421,1585335794821480480),(1422,15828837793053567795220),(1423,186923151482900),(1424,75264155684703895750516870),(1425,544961945942654984),(1426,1720497661390233703),(1427,229258174283844),(1428,186923487027268),(1429,193520556793888),(1430,7464659628802952667877398832029704),(1431,126035018155287723565793317),(1432,846776247694557221),(1433,544961945942671368),(1434,118485651254114999571906566),(1435,7674638256168252801157),(1436,180326685605929),(1437,1657454962584436816),(1438,8818584112559025389730),(1439,11363649242107862130708),(1440,3137817),(1441,13134644792563942072388),(1442,1585335794821365792),(1443,208924121587772),(1444,1711436585461653564),(1445,1153058408301519029),(1446,7674638256168252850309),(1447,1333156202162733064),(1448,25636462686),(1449,9298127387684947132540),(1450,121504424468540),(1451,1117010917370028152),(1453,188022327394323),(1454,1612345298024325127),(1455,153934379614213),(1456,1771072098453525004296),(1457,66522601127944),(1458,66522601144328),(1459,1603340847884836932),(1460,508954592018030600),(1461,32039854985043494635094020),(1462,153937466515464),(1463,1603336999258103813),(1464,14094897806459651350560),(1465,1477234009393643528),(1466,108312969494662),(1467,1333121018260430853),(1468,153941761663008),(1469,186923150925843),(1470,1771072098454196092936),(1471,1026940575633997924),(1472,1657386792527716423),(1473,66525151657992),(1474,14094897793815267631136),(1475,1585320401457242144),(1476,9076766458802244731039),(1477,103912238424156),(1478,188023401275411),(1479,23891632229),(1480,544996034964373574),(1481,1107986125593690151),(1482,1107986125592780823),(1483,180333127974920),(1484,1387137825308483604),(1485,4612122919274463854624),(1486,981902380337037398),(1487,1824016129711661132),(1488,1783483733065326668),(1489,423386195205193736),(1490,53198639737299335484866695),(1491,103366442524835),(1492,3579091732647238598664),(1493,138550679707741),(1494,15385147569556373119044),(1495,1711436585126035547),(1496,209460992016416),(1497,609136625549358428175966994566),(1498,1139510223473770644),(1499,1139511872942653573),(1500,846776247694688389),(1501,4169455111298637054030),(1502,69823657410009289765077124),(1503,62870636662092569238446220),(1504,238054401114120),(1505,9445854497301470036152),(1506,9445872502353861918882),(1507,16040730798),(1508,12987985061900917964832),(1509,14646949005897947717636),(1510,99143944944950097314693188),(1511,108211847827261846859669536),(1512,1612345298024800335),(1513,180333262274628),(1514,9298203974172413624452),(1516,1711436586065690677),(1517,119861130453143),(1518,3088737),(1519,101167352037399),(1520,8302021209459294158998),(1521,4612194984565821653040),(1522,9335174032859279851704),(1523,29319919527919614859411478),(1524,8560320698773935521924),(1525,279806488917988959858379120660),(1526,1612350795918622799),(1527,34156213124709237045723168),(1528,9335178527112722612397),(1529,8486258947369778995240),(1530,1121526065091354820),(1531,52896666541324006669254792),(1532,6752265023136403062824),(1533,815243901531111464),(1534,74357424237336549335089320),(1535,1121527164602982497),(1536,1153058409308528824),(1537,1720437186371412047),(1538,76170886956420413485514912),(1539,1044961022799282308),(1540,180327490813969),(1541,1035925232349929606),(1542,9187586560124268249257),(1543,5071174386037333283627667668852886),(1544,1031425481885761669),(1545,13135613063734913171476),(1546,1603340847884836900),(1547,1121523316176773159),(1548,8302034753247350751377),(1549,3800421137433202163720),(1551,30528992813381748808515604),(1552,8523368657784919343254),(1553,626467786025566779028117192836),(1554,76171588009256407979933851),(1555,202863922249760),(1556,226504898805780),(1557,77379554490087314904318097),(1558,2924853),(1560,36875853429412795251048468),(1561,1153058409375654104),(1562,36876406957859438624227398),(1563,1153058409308528856),(1564,9076798002144061571207),(1565,8560320698774405283972),(1566,9445872500154973225119),(1567,1130525566757953671),(1568,77380403053828803833544864),(1569,74357498236005668575559814),(1570,68010194893607205894095007),(1571,1139534415481462938),(1572,8302034751047790600351),(1573,202317723713553),(1574,138554371571901),(1575,233651590184968),(1576,1657386792661942313),(1577,193520556818512),(1578,154487692648470),(1579,1585389670891126816),(1580,609136020754362200886062203014),(1581,9076798003793396162710),(1582,70126220762173494038659208),(1583,911200342696493439755529879600),(1584,9445746397716004733009),(1585,968374537145335958),(1586,126457663250599),(1587,8523224525002509721750),(1588,13429788191944442880044),(1589,98967322140813),(1590,828762948092813447),(1591,1031424932129874068),(1592,16040706225),(1593,1040432681274720422),(1594,423386195876298772),(1595,71335183677961894102401192),(1596,71335183677961894706446504),(1597,3800421137434477248532),(1598,1040457421293019305),(1599,1783494179029753934),(1600,563010433071169568),(1601,1121522215793647785),(1602,9445746397715736690721),(1603,75264155684703894810968198),(1604,1612349146651181143),(1605,1720443784515035223),(1607,851279296895164548),(1608,9076843046387410387110),(1609,8560320698774741164228),(1610,1121523865061089449),(1611,1873550777609060432),(1612,15906668685),(1613,62126433665041),(1614,544988887400448032),(1615,1540287703248683030),(1616,123709890478204),(1617,1878069772278186061),(1618,10773348927599706152964),(1619,1139548160517742780),(1620,7464233777429770628539699872514124),(1621,36876406926330942429200416),(1622,1035923583082487951),(1623,1711436586065559597),(1624,999917878961823879),(1625,999917878961578119),(1626,210014103625815),(1627,477433793142685740),(1628,1013429776952729733),(1629,3911115110478472429574),(1630,1697916439925325892),(1631,8560329707621518287023),(1632,9187523502580511875174),(1633,15435948111),(1634,477405750965092356),(1635,1612345298024448007),(1636,1121523315305275561),(1637,9335174021314206433439),(1638,8412679160296561352741),(1639,66498963705999737574637701),(1640,762601289891174015509872132102),(1641,477405752441757702),(1642,9335174032859279843512),(1643,1657386792662081584),(1645,1008926177124515936),(1647,1477234009930588228),(1648,999917878961954963),(1649,8560118009301034123397),(1650,1153060608667254963),(1651,8707908163811694452869),(1652,1697924137312157775),(1653,1044962114592628775),(1654,990879888884990013),(1655,1031427681043259561),(1656,8560329705974398263431),(1657,135252279746723),(1658,1531268955765899269),(1659,8707894651364081696900),(1660,841831266126312761059641966596),(1661,1153060608667295932),(1662,123706333732904),(1663,3023169),(1664,1071983720276615337),(1665,117661570228361),(1666,1477228511097069575),(1667,10920927384338698674184),(1668,15975335260535115816968),(1669,9076870068535266394247),(1670,1657386791655301168),(1671,15348082927576656674823),(1672,609138438938087858917432672390),(1673,1107986675685277735),(1674,1657386792192319536),(1675,12544200348568756731908),(1676,224857241919541),(1677,180325276221481),(1678,153935184838664),(1679,9335065932723052249140),(1680,66521930039304),(1681,93091199274966624147505158),(1683,4058747605463849050150),(1684,10773389486384832880644),(1685,1010265462141191375150966882336),(1686,477434893191184428),(1687,153937466523655),(1688,1477237308465479748),(1689,1391638675888308232),(1690,1657386792527724585),(1691,224855966539780),(1692,1333091880732508177),(1693,115461750888668854173417566),(1694,162738928484393),(1695,841836707325608779109999689748),(1696,13691822229),(1697,13577366650333441073200),(1698,13429734148748914294845),(1699,1657385143260504144),(1700,819750800968704151),(1701,153934379532308),(1702,15034163287),(1703,981897982156111924),(1704,828762947891486855),(1705,138546787000361),(1706,119860593524918),(1707,1135026966690889852),(1708,7342619381939397869702),(1709,8486430124841710526607),(1710,9187491977934352736390),(1711,609133602681357522099328303254),(1712,71335183677961894102442152),(1713,4612163449471147540541),(1714,1603338098971156521),(1715,762659319474213650280250245124),(1716,19663765548),(1717,208915598770267),(1718,1040432131183288470),(1719,1035947774888738918),(1720,101167217795220),(1721,1914091971288031280),(1722,609133602644387472758243901599),(1723,981897982156013608),(1724,9445872513898734297293),(1725,108209708004949294739423255),(1728,27447697414),(1730,1040457421158785193),(1731,222108462850101),(1732,123157382692885),(1733,12080513045),(1734,125356405981205),(1735,1135044007711547516),(1736,13134644792563807584292),(1737,53199193144132843315757192),(1738,837766848812695697),(1739,626464157218677832465725423761),(1740,14315123785353289572356),(1743,1139548160047939757),(1744,76170628652454438862200956),(1745,8523224525002711048342),(1746,9187509973085166887009),(1747,1261030437799772167),(1749,1657386792661942333),(1750,32039855025576994484183044),(1751,1153058409173934249),(1752,1108010315252424854),(1753,436900846270488596),(1755,508960088904769556),(1756,508960090515382292),(1762,77380587498742194661343394),(1763,9076838516396282732694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695900 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad45588b6d1989 0x341412f83d700e6 0x196434d8431860a 0x1ad635d86b70c72) (w 0x2f121b9c7f306e6 0x15fc47e46cf88be 0xafc3c1864b0d9e 0xdcc3f784ff0b62)) (q (w 0x17dc3fb87a107f2 0x32c3e781f10fda 0x237455043738b12 0x1a2c441872505ea) (w 0x294c34f8695135e 0x192e039825f1672 0x91c27e89410fcd 0x2d405c8d0318e2))) (q (q (w 0x11f404c8089029e 0xf1c25587650f6e 0xb44170864b0766 0x171c1fc816f11a2) (w 0x37c3fb87f30f42 0x1e0c3f6845f0976 0x16240f887ed0bee 0x1d946818ad48c97)) (q (w 0xf1c52a854f04a2 0x73c0bc8cbf0766 0xafc03986cf0aba 0x192c3f784ff0b62) (w 0x1e841fc858906e6 0x1fb42fb87f704be 0xdce06587cf03e2 0x12ac1d9890318a1)))) (q (q (q (w 0x2b5c3b2817108be 0x1f4c1ce84630f06 0x17dc1b987fd0fe2 0x1f3c12f81f10fda) (w 0x32e1eb80cb0fee 0xa1a0f8c54711ed 0x31142a843738312 0x15762bf8a7e8a8f)) (q (w 0x16446e3464b949e 0x8f40468cf68d2b 0x10f41f340918122 0x216c14040db81b6) (w 0x844174864a8503 0x2e8c3cb80f50e2e 0x21243e482c300e6 0x20f422f83d70c06))) (q (q (w 0x32c3fc87e30502 0x11bc3dd8d3e887b 0x180c42d85c7087a 0x218c12f88f507ae) (w 0x32c3fc87e30502 0x25e406d82ce8503 0x34cc5cc42cf84ee 0x20e419d86610312)) (q (w 0x1eec1f983010cd6 0x214c2a2839d08de 0x180c47a880d0502 0x1fe442d85c707ae) (w 0x32c43187e304be 0x88c2ec80908503 0x12dc2bf86950d9e 0x1fe407582808123))))) (q (q (q (q (w 0x624330443d8196 0x2741288d108c07 0x91c0f940a18142 0x192e2c58cd483e7) (w 0x35d23dbc2b71b45 0x164c6af47bb8b26 0x221628788849073 0x7c2468c50f1775)) (q (w 0x93405041f18a22 0x23f61db8b688143 0x23fa46ecb0f11b9 0xb84527494185ce) (w 0xb9c22f8ae09363 0x2be2529c5f7149f 0x1e2c15c898b0dde 0x27ac26485ec94d3))) (q (q (w 0x202a53fc2e708be 0x211a33ac8010cea 0x4741e1863109ee 0xf5c23581691b66) (w 0x1ad40fa4a8980e6 0x2a2441b883b1066 0x6ec10046b587ae 0xf0c31782b110a2)) (q (w 0x2e8c6d9811d01ea 0x13fc534846b02d2 0x163413885b50d6a 0xfe420f86750572) (w 0x2d44218420180e6 0x18e432c889d0d36 0x1aec35886b707f6 0xc140fa80af1506)))) (q (q (q (w 0x293a057c07307ae 0xb2c15c843189fe 0x141a33ac2010bee 0xae4165867514fe) (w 0x13ca33ac2010bee 0x11f42a784ab073e 0x5bc2f685351aaa 0xb9c480845f0d9e)) (q (w 0x13fc35ac4b70f4a 0x306a534c5f70b12 0x201418e839d17d6 0x23f4057880314d2) (w 0x19d440387851016 0x80603983d70402 0x124c3ec84f70dbd 0xfe420f8169154a))) (q (q (w 0x11ac1e187d707ae 0x26f227bc7e10fae 0xae427b85f70862 0x1f82218c2010fa2) (w 0x13de1eb846b073a 0x17dc33ac2b9149d 0x1f5c2fb85b114fe 0x163421887db09ee)) (q (w 0x32c10087d10572 0x10c610889b08403 0x15ec2e086b30445 0x1fcc08644f79362) (w 0x143c2898af6937b 0x1bc08e4a4f82fa 0x2bbc64a4a6982ce 0xfe40be880715da)))))) (q (q (q (q (q (w 0xf5c2828a4e94ff 0x11bc65d4a4f94fe 0x806527820094ff 0x293e2b9857f0569) (w 0xa02541c477156d 0xa06100885b0672 0x20f42358db910c5 0xce43f14a898402)) (q (w 0x2a26100885b1512 0x1f8a545c96f0fc5 0x9fc42d810d015e 0x2be10088630502) (w 0x1b5254ac2310ab5 0x2e545224a97959e 0x2a863f1825f18ea 0x2a840d4820318dd))) (q (q (w 0xe7442984b70b22 0x32da101c27107ae 0x17cc1168c51077a 0x2df4390868905ea) (w 0x97c03986350c6e 0xce442d87e31516 0xa04406885b0406 0x804057884910c6)) (q (w 0x2a2e0e982b48407 0x227c0a580f1103e 0x1a544d885c10122 0x2e8c42980f50b22) (w 0x9c43e483d7073a 0x117c3cb816510c6 0x33bc3f180731512 0x2124406820305ce)))) (q (q (q (w 0x2461008281015e 0x49c4d8809902bd 0xf341e787470b7e 0x117c0488463094e) (w 0x5940b387970ef2 0x2bc42484210406 0x80440687c907f2 0xae448740919512)) (q (w 0xee440540af81be 0x200405788070fa2 0x2be04880cb015e 0x216c04883b910c5) (w 0x2be057883d0fc6 0x28442e0823f0371 0x24ac17389010bda 0x24406f85f708be))) (q (q (w 0x20120dcc0cb015e 0x156c3c285450d6a 0x97c0f586590e4e 0x13243e8880b00e6) (w 0x17b40c382b90a3e 0x28442b9857f0532 0x17dc22f892b05ce 0xf34255420181be)) (q (w 0x2bc10080908407 0x329a065c1b90196 0x117c444814b141e 0x37c55581b985ce) (w 0x10f406580af0122 0x214c231839c8403 0x9c455e869502c2 0x207c111809d101a))))) (q (q (q (q (w 0x5bc0a28123024a 0x168c0d781b30f2e 0x37c1eb845f05ce 0x218c10087c90122) (w 0x27621e80cb015e 0x2be04880eb137a 0x11ac1e1875116a1 0x143c288883710ae)) (q (w 0xde2065c09d02fa 0xec40484201860a 0x27406580af057a 0x2be12d839a8123) (w 0x24442d83390139 0x2761778a228123 0x12a2065c3770625 0x242140c45508ee))) (q (q (w 0x15d46d84091800a 0xde600b87868673 0x644482887b0e45 0xee651a84f88763) (w 0x2e5a21ec5bf0f51 0xf342534575862e 0x1c8e47784928d6b 0x2ea23a3c86d022d)) (q (w 0x2d8a3a8c0730786 0x3d46a547a980e6 0x96632c825890db 0x49c0a98cb90169) (w 0x582444c14302a7 0x158a477c47d0136 0x1e9a480c22f044e 0x24ae2818b2100b2)))) (q (q (q (w 0xb824dec6c507f9 0x313c31a4a0f8d2a 0x2846534806f078e 0x1e9a511c25b0cc1) (w 0x54a544c2fd05f2 0xbd20a9c08302de 0xc2446a4a239446 0x288a46ac1991366)) (q (w 0xbcc62f4a239b0e 0x160c6394aa185a2 0xa5418b854309fa 0x1644441889d0806) (w 0x269e4d38a54852b 0xb4c146822705e9 0x2ade131872a9557 0xd141a183030d0d))) (q (q (w 0x18c18f88808607 0x1a1e3028b34863f 0xc7a567c0f91b4d 0x7640f5431f81f2) (w 0x18dc32a868903b3 0x2b8612f811b0c6a 0x5a571c6e90925 0x1cc5704aef87ca)) (q (w 0x2bde14281ea95c3 0x766345865903b1 0x1ba44f983fb0925 0x97c57081d90d3e) (w 0x76603983c302d2 0x2b862cc8bdd1339 0x2c3e019802d0169 0x72590c16d1b2d))))))) (q (q (q (q (q (q (w 0x98c3b1401d804a 0x25c05a402584be 0x1c461cd8710966b 0x24f60f5893d0519) (w 0xa22536c51f14d9 0x18bc4828883112e 0xab244bc1170c62 0xd0a5acc5770b0a)) (q (w 0x30b414649dd93ba 0x2db605b876296d3 0x27425ebc7451631 0x147c4dd4bdd863a) (w 0x2fae11b82689377 0x85e10b85670739 0x1caa1cecba70f41 0xc2450c4ba784be))) (q (q (w 0x122c42b406b80d6 0x135425b85088917 0xbfc28f818709a6 0x1c4565856303d6) (w 0x151465a407184c2 0x143c2888d469597 0xdec1bb84cc9837 0x2c62616c3d1183b)) (q (w 0x40c15a4c2f845e 0x18ce0348632988b 0x2a421ffc3df07fd 0x153612d82d30a9a) (w 0x2f405c804b1415 0x31160e98c448097 0x85a627c5e318f1 0x7646db4c5f88d6)))) (q (q (q (w 0x26e64dc887083b3 0xf0c12f8b2d1431 0x2cb6390869b0caa 0x261c19e8aa319ad) (w 0xf0c32886970e3a 0x2a8e5c98a48930f 0x31be12f86350caa 0x306a5d6c3051759)) (q (w 0x243260dc8570786 0x6441828c1f0ade 0x3400b86c8921b 0x2f643f94c798026) (w 0x216c30c8558991b 0x12a4255841d0766 0x1866288850f08be 0x1dcc3c8810711dd))) (q (q (w 0x166439c87211896 0x144430c85f710b6 0x329e08387908c33 0x156c2098bc10e4d) (w 0x1294039825f073e 0x17dc200845f0fba 0x594288850f083a 0x5c43c844018c32)) (q (w 0x1ce43908c4b0ee6 0x100442d85110b32 0x201c41488570c32 0x1f7469e8c628803) (w 0x1e446778271020e 0x210c5ec82ed0fe6 0x14542e782d1171e 0x196443d88870a1e))))) (q (q (q (q (w 0x18662cc873d0e66 0x10ec3f9477390be 0x173c5ec818705a2 0x1c7432c888703d6) (w 0x1cc12f855b0e4e 0x144428a850f0fba 0x2e3c52d8b469783 0x206442182d1168f)) (q (w 0x1e8c64a86c90a0a 0x1eea66ac2bb04e2 0x137c3208791062e 0x1fcc5ec8743123e) (w 0x143c5e082bb19aa 0x217c28985110a2a 0x104a5e0c41d19c2 0x2f04426832b194e))) (q (q (w 0x215c3b9885b083a 0x100640388290802 0x1dce3a486f7171d 0xb444f182d50fe5) (w 0x32325a3c85f168e 0x32c441c82b90ee6 0x143c5a386c90212 0x217c20e8ce10a2a)) (q (w 0x30e42c28c628ee7 0x164c36481091962 0x16a42524b4799c2 0x134c268838506f6) (w 0x1fcc075828d030e 0x2a946324bc18572 0x323620e84131072 0xb543a7861d1781)))) (q (q (q (w 0x323415c87f317b2 0x316c2c08c790622 0x2d1c3c881070f36 0x143c20e87731086) (w 0x1dce42f85930a2a 0x1f742688073169d 0x139c42681c909da 0xc5c2c282b50376)) (q (w 0x144c2888413082a 0x186441444e78b26 0x1dcc42d885f100e 0x186620088071052) (w 0x4041f187b70d59 0xadc13887a30b26 0x1ab45db86c88d5b 0x1ab613882b70f46))) (q (q (w 0x1dce22a845b18f1 0x167439c87210915 0x18aa356c6ad0fba 0x45c08e8307007e) (w 0xf6c22982ef07ee 0xd2c13586a70512 0x22fc30e85c70a26 0x11cc36b868d0e66)) (q (w 0xd4439e86390a2a 0x1cc444e8b51069e 0x1ab43f980eb0b3a 0x201c41484010c32) (w 0x190415a468d890e 0x1c8424587dd0d1a 0x16743988739123e 0x201c4148593194e)))))) (q (q (q (q (q (w 0x1a366bc8c788917 0x1ab620a8c5b0afa 0x1a362be83e10d19 0x104418b807313b9) (w 0x59435680f50d1a 0x129425487dd0766 0x192c20e85f70576 0x18643b9848b10b6)) (q (w 0x20a440385930802 0x122e45288ca8803 0x20a4200847b0f21 0x186608382ae8803) (w 0x139a346c5930f22 0x160418b8073172e 0xadc20a84130fba 0x26bc5a8868d08c6))) (q (q (w 0x1cec32c891f113a 0x108c2ce873d0e62 0x2be4138859310b6 0xadc34644e7994e) (w 0x9c427380a90fba 0x106a273c829106e 0x108c20a468d87aa 0x164c3208c630b0a)) (q (w 0x41c231891f0b2e 0x1cc444e8b510f22 0x3ac3d446418b3a 0x26bc4db848d0d5b) (w 0x1cc444e8b510e76 0x108c20947738b3a 0x19043ee8773062e 0x2d442318791020e)))) (q (q (q (w 0x165c2ce8731113a 0x100427387f3106e 0x215a320c8071052 0x1fcc3ee80eb0ea2) (w 0x31bc42b477382d2 0x106c2c28169023a 0x1dcc2318791020e 0x164c3ee807301d6)) (q (w 0x164c15747738fe6 0x140c3d347b78576 0x215c1e18cab109a 0x160c2c2841b08c6) (w 0x164c28a81690f6e 0x216c3b98791020e 0x1dce4a383f08a2b 0x282437187211951))) (q (q (w 0xd441a5834f1336 0xd2e42b83c30a22 0x8021a7c50509ed 0xd3a100c5130a1e) (w 0x1f721a7c2bb1222 0x804421834f0146 0x215c1e1834b0886 0x41c07589c510be)) (q (w 0xc5c3f987bf0f22 0x28e42d851502d2 0x28a100c0eb022d 0x100441b84e70c82) (w 0x222a051c8071052 0x147c5ec434b8a42 0xd4623e86b4869f 0x105420b84810669))))) (q (q (q (q (w 0x13cc02d81d48803 0x244c58e44e789ea 0x33fc2af44f78c6e 0x190655b882c8a2b) (w 0xf4a35ac2a509e9 0x12941ac835f02e6 0x280a3dbc4550952 0x2d8c331803f00d2)) (q (w 0x304c3f748a58666 0x70c161494793a6 0x31024eec2b5055e 0x6142c34a0382e2) (w 0x59c3af4a098306 0x2c7602d82b4956f 0x2d9a5a3c0910fd5 0x1e41044b4f90f6))) (q (q (w 0xc145b3407999c6 0x133c11e8c768413 0x2e5e23d8796847b 0x25ca5dbc47b0955) (w 0x21ec2f683f30a3e 0x2445ce4bc1917e 0xe7c009833498f3 0x30ae23c8c2a991b)) (q (w 0x30f23dbc4750f6d 0x15cc5814c3d88f6 0x47401083f69607 0x22fc374863901d2) (w 0xb5c2d24ca78dbe 0xad22d2c16904ae 0x17b2658c271157a 0xb41024cd58bfe)))) (q (q (q (w 0x13ca102c1ab09a2 0x33662c484b709fe 0x2f8c3aa81dd0ead 0x1484259867f0a8a) (w 0xdce16c837283bb 0x255266ec44706a5 0xfdc1f8803f0042 0x138a671c117023a)) (q (w 0x40406e44e38086 0x104267fc3e304f2 0x1ffa688c2f905f6 0xf1c0384d258122) (w 0xe6c389853280e3 0x2c061e08b008a67 0x21e2699c4ff09a1 0x84438b4d3f806a))) (q (q (w 0x140c15d8cc09a8f 0x352e0b38a2c9983 0x31726afc0f510e1 0x18ca62ec2bb0a06) (w 0x35d66bd8707135e 0x13524adc02d12b5 0xa240c38569069e 0x1f3a1a7c2d5051a)) (q (w 0x7d26bcc9d31a36 0x13e26bec90d0ad6 0x241a6bfc181030a 0x269a6c1c31d0786) (w 0xf3c62449a789fe 0x6040088c429b2f 0xdc44f64c43830a 0x22be457847293db)))))))) (q (q (q (q (q (q (q (w 0x129a6cdc06512a9 0x221c49c4d9d879e 0xcf26d1c5990e66 0x134a5e8cbd10636) (w 0x3943c94da78a6a 0x36a61ed83f08f27 0xe7c19a4db181ca 0x15145ef8a4c873f)) (q (w 0xb4416a839c949b 0x6140bf89e0873b 0x36d6024862a93c3 0x150262bc8c518ad) (w 0x34b26dcc4cf13c2 0x156412d83750f7e 0x22a41e185f319ae 0x1ce43908ae102d2))) (q (q (w 0x54005881f0b42 0x2e243bf4dbb8022 0x2c0c180150dd6 0x16246dec1810022) (w 0x37066dd87b91b7f 0x7469b846909f5 0x47408d899b0926 0x97c59686350dc6)) (q (w 0x13fc36686d300e6 0x37043d68c43190e 0x2c00a87b90b12 0x1efc0c281810022) (w 0x317c6dd81690786 0x1b9c2c58dbc803b 0x4400a800b003a 0x84c6dc401d9b76)))) (q (q (q (w 0x35f23dfc18502fe 0x149c43b4db981d6 0x111c5d748778602 0x168433e8732975f) (w 0x21ec52089b28cfb 0x1e820ccc199120a 0x5fc16882d50876 0x269e2c489a68877)) (q (w 0x97c51384191a85 0x140c2d486cd073a 0x28d43e685b91afe 0x743d882190bee) (w 0x1624008800b002a 0xae437544198a86 0x29942d987a11367 0x1b4c20c85890d9a))) (q (q (w 0x6040c28219134e 0x1066008800b002a 0x162420c85030771 0xee60c081850432) (w 0x1eb41dc80910f99 0x2c9c14d43b99b7e 0x29942ad87a10e3a 0x1b4c3e683050a42)) (q (w 0x16b404883d704be 0x321c62186cd09fe 0x5fc0c185430772 0x2c00a81850302) (w 0x36fc3d685890022 0xf9c2e28a088307 0xd7c2c4821f002a 0x60c27e828f0122))))) (q (q (q (q (w 0x6042c48dbf0f5a 0x26ca0c0c011030a 0x60e008800b002a 0x15142dc88bb0ab5) (w 0x1bdc10443b98a42 0xe742dc8a270e92 0x540c086ed0306 0x1f3429080110016)) (q (w 0x163415d8cf28303 0x54532879d0dd6 0x60437880110016 0x4400580150f9a) (w 0x5d40448cf68303 0x110c00c81730296 0xb54075893b1936 0x84c37882eb01e6))) (q (q (w 0x1ec410f818502fe 0x4400587cd003a 0xddc05e4183802a 0x2f210fc3130706) (w 0x134c2a0817506f6 0x1baa10fc173043e 0x165c64d80df11c6 0x60c10f801904fe)) (q (w 0x1efc282826900f6 0x1ec40c087b50432 0x84c0bf8185003a 0x606008800b002a) (w 0x1f340c0843b0dd5 0x606008800b002a 0x1b9c20e8c3d0efd 0x743d885f70122)))) (q (q (q (w 0x5400580110302 0x6061aa8550803b 0xbd20c1c8871691 0xaa20c2c26302ce) (w 0x54375421382ce 0x36f210cc0110016 0x17ba10cc2190b26 0x143d6421f978e)) (q (w 0x2c00e881f0432 0x1302008c011002a 0x41c631401d9232 0xaa62c986ea8433) (w 0x336a1bbc107152d 0x283c2f6439d82d2 0x11ec1ce441999ca 0x1bac3c381070836))) (q (q (w 0xd5c1ae82f906c6 0xaa6154801105f6 0x22a21cec4490ba1 0xbec17c841b08c6) (w 0x149c2e6443b8022 0x16ce2818a888b5b 0x14322f7c3370981 0xaec2d986ed15ba)) (q (w 0x38c6da45b38022 0x1d444f98a490236 0x1b3412f8b5f00e6 0x18e432c894d0b66) (w 0x124c37486dd0dc2 0x1e6c2318cdb0786 0xd8c3c381070836 0xbec1ab835d05f2)))))) (q (q (q (q (q (w 0x162c15483f90022 0x114443b45b38dd6 0x11ec21d8cda8ea3 0xd8c3c381070836) (w 0xbec1ab835d05f2 0x16cc40f82a90022 0x1832154c6eb0b26 0x154221dc0e301d2)) (q (w 0x93e27c84f3049e 0x34722d9c44d0ec1 0x1b24086476180e6 0xd5c1ae82a9173a) (w 0x1efe13f801106c6 0x1efc2e2821b17f9 0xd5c1b182a918f2 0x9c42c382b906ba))) (q (q (w 0xbf400882fb0b1a 0x171427f881a90ef 0x9c42c38877049e 0xbe417e858d0572) (w 0xaa463c87bf05f6 0x441ae835706c6 0x1b240be42fb8dd6 0xd5c1ae82a9173a)) (q (w 0x134a3dfc01106c6 0x29ea40dc1b50a82 0x21de12184d30476 0x2844221801902e6) (w 0xbf407980eb1276 0x1b64378831d05ee 0xd5c1548b9d0122 0x206c008835d06c6)))) (q (q (q (w 0x1efc3668a6516fe 0x1bc417b82fd19b6 0x2e7404886d905f6 0xd8c1ab835d0552) (w 0x317c5ce47bf8022 0xd8c1ab835d0552 0x27f23dfc7bf0022 0x221c0fa84c7050a)) (q (w 0xa1618288bf10f6 0x1b24532817d0d99 0xaa45ce80910db2 0x441b1835706ba) (w 0x256217dc2fb0de2 0x1bb417d8b7f09fe 0x24417b82fd0f7e 0xd5c1ae82a9173a))) (q (q (w 0x2e7217dc01106c6 0xd5c1ae82a9000a 0xbec40f801106c6 0xbf62a28c8885f7) (w 0x13f427981c90a15 0xd8e23a8c3886af 0xcac2c3843f002d 0x324c4ac46c9896e)) (q (w 0x34342a488ca8f7f 0x2e0402187189037 0x11141e18a0d1432 0x2c3238cc3050896) (w 0x28b2456c5d3115a 0x21fc0f548bb82d6 0x238e227849490ff 0x2ca48cc25f19ad))))) (q (q (q (q (w 0x316a1d2c0bd074a 0x231c45d49b388fe 0xed448343c5878a 0x15a451348bb88d2) (w 0x18743a58287118f 0x148460a86fd0df2 0x1b9637286fa920f 0x28261d483ad0825)) (q (w 0x297a02bc0571765 0x2f2507c58f0656 0x307a0a8c0b702a2 0x8ac3954a2d8966) (w 0x12dc3b44a418462 0x33406a814094bf 0x50c163814a81ab 0x28b60c88a2c858f))) (q (q (w 0xfcc168856b0039 0x7645f887b1462 0x316a53dc3b70d81 0x12dc6994a8988ea) (w 0x8a4113828c964f 0x11341f48c9c97fb 0x2e6e2358b9a983f 0x353a61cc1690e45)) (q (w 0x292621c3cf079a 0x15ac3a940a584a2 0x28ac3a486f70982 0x324e23d87829913) (w 0x82264ec2bf0b61 0xad2372c3c30dca 0x137c0dd8317122e 0x2443fd491789c2)))) (q (q (q (w 0x1c8459d824499ef 0x266c5f786e304aa 0x147c3724b3b8786 0x26c42f58b9f0fde) (w 0x23459d84430896 0xaa40d1816905c2 0x8942bf82790cc2 0x1ff44c48911055e)) (q (w 0xaec0838c6d0fee 0x1fcc3d087e70f06 0x33dc3f5858b0ff6 0x17543f3408d89ae) (w 0x223a0d1c08d0fe2 0x17562068d47146a 0x319c372c1070f05 0x7242ea87a70b06))) (q (q (w 0x1fc428185ab0fce 0x68c67b87eb011a 0x41407f8d108347 0x33043f3488f977a) (w 0x23604687f10346 0x68e3fb87fd1231 0x274c4e18d9b1431 0x148c3f7806b0fe6)) (q (w 0x22fc4a68bff0fde 0x1b7c37085430a92 0x1f3c24a8bef140e 0x5a43fb83c3011a) (w 0x2343e787f704be 0x346c1f6811c80d7 0x1f3c1e1807302d2 0x1c7c4a687270c72))))))) (q (q (q (q (q (q (w 0x1f3c1e18c511233 0x1941944989811a 0x281e1e18a0d1432 0x2c1634d86e31609) (w 0x274c333868f140d 0x1fbc3f984450896 0x15245ff8169160a 0x33dc03589890a86)) (q (w 0x1f3c3fb83c309ae 0x41c15f406b811a 0x68c48c8bee9313 0x1fc41e1825f0a8a) (w 0x1ac3fb81690f9e 0x17dc61e406b811a 0x1fb43fd8783083a 0x1ae3fd8b4700d6))) (q (q (w 0x12ba046c26315ad 0x1a6469a41a382e6 0xeac63282b48d33 0x105420981610b0a) (w 0x162c0b787e7020e 0x318248cc783083a 0x2d542554a078886 0x13940dd8a4c960b)) (q (w 0x252e1d5894a9677 0x149454882271829 0x107408687ea844f 0x17bc4514b478fe6) (w 0x1d0c3a4891f0dee 0xe044ad45ef8966 0x256e0d584cf09a2 0x2274515814d0fdd)))) (q (q (q (w 0x23b436f86dd110e 0xd1260ac06b0b72 0x1fbc1848c6180d2 0xe5c4a6814d0fd2) (w 0x1b743708883113a 0x113c1e185b90fe6 0x5360358c15088e 0xe5e22683d71181)) (q (w 0x1fa62268961091d 0x15624b0c2611a71 0x49c0af4c158786 0x28ac2b5881698cf) (w 0x1fbc4e985211386 0x33062a188ca902f 0xb342c3843f0b89 0x1d1e3a3849499ef))) (q (q (w 0x344608385930835 0x181a052c3af0149 0x1faa699c06900c6 0xc6c65d4d39800a) (w 0x21ac47b4d478642 0xf5468887e690d7 0x118c37284129b37 0x1614153841a8dcb)) (q (w 0x104418b84de9b6b 0x182a6ddc3d50ad6 0xe5419e41218242 0x182e23683b50bea) (w 0x2cda1bbc16d06ed 0x14046784b3780ee 0x182c4aa4dbd896e 0x3a44aa83ee8c17))))) (q (q (q (q (w 0x370608281609b7f 0xac2610c3311841 0x370e2c982790202 0x27f25a7cb4f0e39) (w 0x156a6e4c87b110e 0x1aca5a7c545169e 0xc4a6e5c4b70a02 0x251a6e6c0330706)) (q (w 0x21ec45f87ef0a42 0xc142908c129b9f 0x23da609c87b117e 0x19aa6e8cd1b076e) (w 0x1744238866106ea 0x1d3c65a88cb0b9e 0x16e4337861d113a 0x26ac2b48372996b))) (q (q (w 0x1ccc443873d0c3a 0x13f425b850a86e7 0xc5c0f481bb00fe 0x76c68d83410aae) (w 0x150c1ad407f80e6 0xd6e12f8c5103d2 0x161418b81951711 0x65608384150826)) (q (w 0x100c1fe856b1af5 0x184a201c91f1106 0x155e1388299054a 0xb3c56d8291180d) (w 0xf8c2be8009096e 0x40414740d781ae 0x13d415a83a9059f 0x12dc138800f0ed2)))) (q (q (q (w 0xa4c43c4c078b22 0x155c0668adb1af7 0x161c16682c9180e 0x9c425b859101ae) (w 0x904077829c81af 0x73c11181af099e 0x35c00a8271096e 0x9c406682b48aaf)) (q (w 0xa72603c5910aae 0x374e0d784cf0482 0x374c11182cf0d29 0x1da427a83a9180e) (w 0x3c00a80d70aae 0x5613884b70b22 0x16419786950aa1 0x16440e9876909ea))) (q (q (w 0x1b9a06bc4b704e2 0xb3e00a80d70122 0xb3c0d988791769 0x1f12167c271096e) (w 0x21e46e940118022 0xcbe13884b7035e 0x35c17c835d049d 0x35e00a84b70b22)) (q (w 0x134426783110a81 0xb3c25b80d70366 0x1b6a06bc011065e 0x1cc5c142cf85f6) (w 0x164419889ce86bb 0x133c16f85408aaf 0xdc5ba8311053a 0x1b6a17bc4b705ee)))))) (q (q (q (q (q (w 0xbdc26881b30552 0x35fc0e7832f0446 0x54138859109f2 0xbde25b80d70aae) (w 0xf842c385df0a81 0x21e4188829d001a 0xbe40d984d1099e 0x541388591065e)) (q (w 0xbdc19584b70aae 0x278461d401581ae 0x12dc00a800b02fe 0x561498cfe8017) (w 0xbe406bc10118c5 0xcc4276801104e2 0x2e243ca417f8016 0x24e41688bb885ef))) (q (q (w 0xbfc44384d30a3e 0x21942ce835d0e66 0x6cc18b8271096e 0x14043f084ff10c6) (w 0xf844c7432f8016 0x341888da68bbf 0x6cc19785df0db7 0x9c425b859102fe)) (q (w 0x6cc36d417f8656 0x1b6e1e78ad4865f 0xcbc06bc0d70551 0x9c425b85910bbe) (w 0xcac198800b09da 0x2c5c0c2432f82fe 0x185c34e47698426 0x61c3b4469d878e)))) (q (q (q (w 0x1a2c31c865903d6 0x9841e383430d3e 0x9c434e87e311ae 0xee078803a8d3b) (w 0x61c269817501ae 0x1cf417f865903d6 0x1cc12f85a106ba 0x1f434e87790ec6)) (q (w 0x140427f8271096e 0x2c2768331062e 0x161c09485c480fb 0x4041f180ef0c26) (w 0x35e13884b70b22 0x224405680b104a5 0x134c4ff83851712 0xc44078803b053a))) (q (q (w 0x22406b82f90366 0x9c425b859100fa 0x2c27684e90022 0x5fc19783590662) (w 0x1f662684d28077 0x6cc5688819006e 0x12dc2c88dc311d2 0x2c276801104e2)) (q (w 0x5cc1e187d6815b 0xd0430b8073067a 0x2c62d0873b135e 0x1cc06bc9451619) (w 0x50c0b280b10fc6 0x10dc16882b501ea 0xdc2c3829d087e 0x134c1f082ff1b9a))))) (q (q (q (q (w 0x12dc2c881b3001a 0xc5c28084ff04e2 0x5fc195800b09da 0x5426940b18076) (w 0xaa418983e30d92 0x9c425b85910162 0xec056817f0662 0x3bc6ac4015865e)) (q (w 0x542648c4d053a 0x2c00882710076 0x31ca00ac32f0662 0xee00584ed04e2) (w 0xa7416482e70b89 0x4417c81b301e2 0x2b602c828f06be 0x1f614882e700f9))) (q (q (w 0x1f5439e86591631 0x1e5a058c0050b42 0x97c058412989fe 0x140409480050faa) (w 0x61c03e829c82ff 0x3f4066831302fe 0x2f6c2c380ad0012 0x164147835506be)) (q (w 0x16440058271096e 0x56a01dc03b002a 0xad203ec12708ee 0x2c27682710076) (w 0x14431403b8b22 0x13fc00a803b105a 0x97c3c040158016 0x2b6637811c8077)))) (q (q (q (w 0x5fe0d782e50539 0x9c42c88dc70445 0xd7c2a842538022 0x61c0d042c98b8a) (w 0xbe62c88c448343 0xcbe3ea89a51059 0x1e5221bc1af0a71 0x3c416744c9820e)) (q (w 0x73c0d081e689d3 0x1cc00882710376 0x20b4138859105ee 0x167c39e8659000a) (w 0x68600585010fc2 0xfc427e8443043d 0x344416783d503a6 0x1e5423d869501e2))) (q (q (w 0x4740b281691076 0x1cc0d080df0992 0x13fc13884b70b22 0x18e4002882d002a) (w 0x167c39988bf0e7a 0x68600585010fc2 0x10e40778c2519fd 0x4041f185870836)) (q (w 0x1644002882d0342 0x68600a8271096e 0x87e1f18cf719fd 0x97c13885911545) (w 0xbde2cc873d0cb2 0xbdc08080fd0f11 0x2c221cc1a1000a 0x2b440c382cf0212))))))))) (q (q (q (q (q (q (q (q (w 0x1e22058c2710536 0x922264c2f90212 0x2ada29cc76b05c6 0x14e408380a5161e) (w 0x37340168b0d02ca 0x6cc14e84d305a2 0xecc28f84c9059e 0x13f42a18c510ab6)) (q (w 0x12dc2c880b1054a 0x97c002801504e2 0x1cf432c80710d16 0x1c8439d89af09fe) (w 0x14040d085990e72 0x792052c4390016 0x9c42c881871726 0xb7417182528163))) (q (q (w 0x2c421cc29d05bb 0x166439e8659014a 0x2960d0825f04e2 0x87a058c2d11619) (w 0x87e13884b70b22 0xa740d98a8b059d 0x87c138859105ba 0x2c00285010faa)) (q (w 0x13260838780843f 0x1405287d5043e 0x2fea052c00b0a02 0x9c42c882f71516) (w 0x29400585010342 0x87e26487d48343 0x18e443642f7800a 0x348229cc5a10e7a)))) (q (q (q (w 0x68407a82f700e6 0x2c28080a501be 0x68607784e8814b 0x3740d7857d181d) (w 0x9c416e8123053a 0x2c05281290022 0x74c658879681bb 0x13fc2c881b3059e)) (q (w 0x37421c81298016 0x280a06ec0a504e2 0x20f40418a6f029e 0x35c0b381690ef2) (w 0x17e43cb8107157a 0xb4427e89ff0a9e 0x16444b2829d054a 0x540088271096e))) (q (q (w 0x14043f1807310c6 0x3d400584ff014a 0x6cc496414f81ba 0x13fc05280dd029e) (w 0x74c65840dd8016 0x3743cb80f10342 0x2c27f8591014a 0x37613882b4814b)) (q (w 0x372056c0730159 0x3762c881a103a6 0xa742c383e30251 0x5fc12982df0b82) (w 0x9c425b859101ba 0x13fc0528091105e 0x2444178b570016 0x376052800b09fe))))) (q (q (q (q (w 0x6cc17381a10539 0x9c40848129859e 0xb9c598414f814a 0x244416825f1632) (w 0x9c429c817f81be 0xb762d0873d0cb2 0xb7416fc0910fa9 0x2c280814f05bb)) (q (w 0xb720a7c0dd014a 0x2c280814f0202 0x13f20a7c0dd014a 0x6ec34a845f0a8e) (w 0xd6c3c488230766 0x1cc0b281691492 0x5fc41680ad04be 0x9c42c884210122))) (q (q (w 0x1ce4390873d0cb2 0x10da0bfc2df0b42 0x94c00b82e506fe 0x108c2e0849708f2) (w 0xf8c53185870836 0x3740a7817f0bbe 0x2c27f8501002a 0x164425b8271014a)) (q (w 0x9c427582b481bb 0x2e005814f0b22 0x53e039874503d1 0x2c27e81d30251) (w 0x12dc13880a5002a 0x20ea005c0dd0b22 0x1fe200ac7d718a2 0x24441740a59a72)))) (q (q (q (w 0xe1c1c18bf481bb 0xc1465e85a08253 0xf64224843282ff 0xa6413a82fa84a7) (w 0x7d213ac29f0366 0x190c159843b07b6 0xace03180690c7a 0x360418b89ed06a5)) (q (w 0xfcc1ab851b084e 0x15ac25885f507de 0x1fbc159837d0aca 0x18c3e78d0113a6) (w 0x164c3f9807300d2 0x12dc1ad42dd814a 0x35e418b84dd0fe2 0x1cc0ed834318a2))) (q (q (w 0x1fc2172c25f1492 0x1fe2a1807f09ba 0xbde3f387bb0f05 0xd5e3f98d69033d) (w 0x1e0c23d83770fcd 0x2943d08357044a 0x1cf432c8b190b2e 0xd0418389cd04be)) (q (w 0xf1c3b289f30fda 0x168439d89af0686 0x163c03f435780e6 0x158c26e83370fe2) (w 0x163c3f8407f8ab6 0x29242a984dd05ca 0x324c17b42e584be 0x1fc1728cd70fda)))))) (q (q (q (q (q (w 0x29240dd8357062e 0x1ce432c89af0e42 0xb0c2d0873d0e76 0x165c0ed80a504be) (w 0xb966df83f680ff 0x1ef217bca891971 0x221c4f6811f06de 0x166439d89af0e66)) (q (w 0xd5e48483f2823f 0xd8a1adc17111dd 0x11846e2436387c2 0xe1e28785328707) (w 0x1c42219c58f111d 0x5b454b44378a22 0x13a625b89a68873 0x2a32275c3191175))) (q (q (w 0x5ac1e2453384ba 0xf162c9891682d7 0x358a00ec0eb0039 0x76c038453996a2) (w 0x151e07587fa80e3 0x31ac163823b0295 0x5d412182c68477 0x184e00682ce858f)) (q (w 0x2fa230bc1270246 0x1a7625b8d850352 0x1b262dd84270ba1 0x52a368c3bb0da1) (w 0x1ea388c45f05ce 0x35ba3b4c009001e 0x25a43c747bb879e 0x1f162c988048f7b)))) (q (q (q (w 0x21b604887bd104d 0x1e3a3ddc3cd0f75 0x1eec253888f88f6 0x209c0b9845f10da) (w 0x223c413486d8122 0xdc37648bb8122 0x2c841c480cf012e 0x84429d815d02c2)) (q (w 0x1e3c4028377020e 0x22404888270f72 0x23a621688ae8f73 0x5cc22f88bb0f71) (w 0x68404187108f73 0x22ee0b98b15059e 0x17c68e80f502c1 0x56a477c083016a))) (q (q (w 0x1bb407f815b8246 0x370445d87f111de 0x1cf431c878f0136 0x1ee46b784790b3e) (w 0x107442981730f76 0x1ef4048882710da 0x129a376c091104e 0x1e3a3dcc3cd08f2)) (q (w 0x24441347bb82de 0x1eec44784a88f7b 0x1ef420e85f708be 0xd5461f8c588f77) (w 0x2c22436c57d0ae6 0x29043958b6301d6 0x59c42882630e6a 0x1eec42985c7109a))))) (q (q (q (q (w 0x1bb6376877100de 0x232a2d6c3710b59 0x1caa1c8c391071e 0x86c134473585aa) (w 0x25b408c47bb842a 0xf5c45b8c9e911f 0x22ee0838798916f 0x1f94477c85f02f9)) (q (w 0x22ec20b49099062 0x105e20e858b062e 0xacc4aa880906f9 0xd0429183b700c6) (w 0x26bc1048633141a 0x1c0438388bf10f6 0x27da159c4b31146 0xdf606f8547034e))) (q (q (w 0x2b640dd88bb1245 0xdf40fa86b1123e 0x16141ea87a30552 0xc5c407841714c6) (w 0x212c2a28af50566 0x217c43285b50a0a 0x162c20e859510aa 0x1f946c787e51212)) (q (w 0xdf634c8b388567 0x7a220bccbb0681 0x2ab442a463394ce 0x27fc43880f50d7a) (w 0x37c4fb8299030e 0xae4418858d0f9a 0x2426425806b04e2 0xac40dd8d531491)))) (q (q (q (w 0x18e432c811901ea 0x212c4848a850d76 0x20c415980730b1a 0x1ac13882b9083a) (w 0x2a9c3cc4917901e 0x95412e81bb0ef6 0x27fc0f581e715a6 0x37c4fb8299030e)) (q (w 0x220c317864f0232 0x2c42a8d5f193e 0x1ac15c8271122e 0x1cc407858d0f9a) (w 0x107441883d70566 0x327c449876083cf 0x17745ee489387ae 0x2e6433045dd87ae))) (q (q (w 0xf5c1fe86c70c3a 0x11bc04946c7863a 0x224c07c80f70d8e 0xc1c30680eb0bba) (w 0x224c07b80f90bba 0x20c4159885f10aa 0x249a049c0eb083a 0x2df43188187117e)) (q (w 0x1b6c6ab46c7823a 0x16427a807d18e2 0x357468181d300aa 0x13fc407858d049e) (w 0x10740f38093096e 0x2564587831280ab 0x1541aa83cd0136 0x13fc0b3877b0f32))))))) (q (q (q (q (q (q (w 0x5940f38093096e 0x1e7c21f8cce80ab 0x8ec06d82cd02de 0x9ac16880350292) (w 0x8fc145828d036a 0x2c9c5fa818718d6 0xfcc44c82ff0886 0x4743188905117e)) (q (w 0x76c04984b700aa 0xacc039880f0b1a 0x9fc20e883107ae 0x2a0202ac1e701d6) (w 0x3ac02a884b15ea 0x107441883d703ce 0x15b44c640558566 0x6446dc890d0d76))) (q (q (w 0x21ec45e409381d6 0x36e58c8651117e 0x27ac0f3caad13fd 0xae43e680db030e) (w 0x203c049806b04e2 0x21c211dc2b304be 0x141c11d89091176 0x1ac15c88650b6a)) (q (w 0x203c2c681db0126 0x8ee42580550566 0xb3634a81d309d1 0x9c46088b5310e1) (w 0x2cd221fc58d0572 0x11ec659832d1b42 0x256404d8b0e9177 0x2a6c62485a91aae)))) (q (q (q (w 0x103c45d86d91972 0x33841bb8581010e 0x11ec3cd8a890826 0x59c3bd8799020e) (w 0x8ec2c687cd02ca 0x862207c80f00aa 0x1e64083879b0b0a 0x151c2078a450376)) (q (w 0x203c11d825f087e 0x1bd42a3440f8566 0x21a442a443f8b1a 0x226436388dd09fe) (w 0x97c2c680ad0b06 0x220c31888bf07ae 0x47431a87210c5e 0x103c41882b300e6))) (q (q (w 0x203c11d8487087e 0x3dc07c8a7e815b 0x23f444982170bba 0x1b6c44a46c780e6) (w 0xd6c65f80a11a06 0x2a9415084e914aa 0x1fec363885509fe 0xacc42f858304e2)) (q (w 0x10fc20788310b1a 0x8ec05681670ef6 0x93a02ac80f00aa 0xb341ad86d9851e) (w 0xb362c684ff096e 0xabc36382b900d5 0xacc42f82cd10aa 0x10fc20788310b1a))))) (q (q (q (q (w 0x8ec05681670ef6 0x1563cc8055101e 0x2b615c82711821 0x1c8444c88dd10e9) (w 0x18bc31a88bf1106 0x1fec2a387610c62 0x3d43cc8a75015a 0x97c207883100aa)) (q (w 0x121c407823b0566 0x29cc467405590ca 0x9c415b8810815b 0xace09384408477) (w 0x219a166c46b170d 0x10fe02a840f800a 0x28414780590905 0x2f52050ca350752))) (q (q (w 0x93c5d98355000e 0x22c46be4441896e 0x110c4da44839386 0x194684869e8d8f) (w 0x12c456046db9a0a 0x1adc45f86f9130e 0x1cb237ac3050322 0x120c66f86971b0e)) (q (w 0x39436d860d0dea 0xc1428380ad01da 0x203c2c683d710be 0x97c21f883f081e) (w 0x1f94425819110ca 0x1ac6a68b4a81cb 0x103c21f85fd101e 0x13fc62f885481db)))) (q (q (q (w 0x10fc41f80ed01ca 0x36ca072c865081e 0x17f416583c30a8e 0x20fc407840f08d6) (w 0x3943f28865087e 0x3b615c85b481cb 0x1b1a072c8ef01c9 0xf6c65d42cb85a2)) (q (w 0x103e1fb83f107b2 0x10ca21fc271125d 0x1d346b5448388f6 0x7d434789130cce) (w 0x11426e89550652 0x2ddc4e883bd076e 0x158c524855b0232 0x18c432886970e3a))) (q (q (w 0xc14609852104be 0x151e416832980e6 0x294c41846679052 0x1fac21084bb0cce) (w 0x199e0ed841f0126 0x1a3e1b683d90cd1 0x1fac33382b90ffd 0xf2a333c4210126)) (q (w 0x13121e5c44908a2 0xab441381bb0bb6 0xa640c389ff155a 0xae4138858d13ee) (w 0x1d446e845db8f5a 0x1be43a589af060a 0x1b1e37d8913130a 0x196455888291989)))))) (q (q (q (q (q (w 0x1b6e07480e300e6 0x76c1ae8049065d 0xd7632c8073060a 0x176e41785db0ffd) (w 0xc1406f86db06ba 0x151c04987eb00e6 0x5dc5ce435d9052 0xf6453d41778742)) (q (w 0x7d41fb8b390a8f 0x1ccc39d88bf135e 0x5dc2fb882f0b32 0x684416809700fa) (w 0x1e2422f82e70372 0x84c0b280f50ed6 0x20a4333811d0232 0x208c039830503b6))) (q (q (w 0x12ec04987eb0152 0x5de1ae88310c72 0x37c0dc816f0f11 0x76c1ae883102ee) (w 0x24c3f580a91046 0x2b1441641778976 0x208c0dc81730ed6 0x1fac0bb80a90d3e)) (q (w 0x12ec0ed80df01d6 0x19a21aec073060a 0x27441ec838d077e 0x22fc34d81f51672) (w 0x47452186310c6a 0x59c2438073060a 0xefe418835d1052 0x64c1c6836d12a9)))) (q (q (q (w 0x2ce44e881f507ee 0x97c34f86bb01b6 0x20b40d0803d02ee 0xefc3b581730372) (w 0x76c41480930fd6 0x20c41ae83050976 0x1fac25d80a91046 0x11c50d40db8126)) (q (w 0x18440b3825d0b96 0xd4c1e58b6f0982 0xe341b6856b07b6 0x27440fa83f7130a) (w 0x1a7c35d86fd1672 0xc1441481770652 0x1fac25d80a901b6 0x167c2ed40db8126))) (q (q (w 0x37c04987eb00e6 0xc1406d81770e7a 0x5de039886e81b7 0x11941a98afd11c5) (w 0x29820c9cd2b08d2 0x232a1aecd4f066a 0x328c44e820d196e 0x350c38e871b110e)) (q (w 0x2ac21b6c3d70b72 0x1c846c885630676 0x1d243a586590dee 0x14844d5818d0e9e) (w 0x1fc3fc438d8b72 0x2ba439b43bf80d6 0x176e6748465910e 0x16e41c6859f0e66))))) (q (q (q (q (w 0x97c1df85210fe6 0x1c7c4a68b388ccf 0x19a61df85210ac6 0x27f236dc2d70735) (w 0x21ec44389851ac6 0xefc29087f3117e 0x12c436384c08deb 0x6ec18b854309fa)) (q (w 0x292455889d11a86 0x148432886970e3a 0x1bd4363c07304be 0x274c33483bd076e) (w 0x97c1df84bb0fe6 0x5a45a246698b12 0x199c33487f88deb 0x16b433546678fe2))) (q (q (w 0x248433087df0726 0xe3454787fd03ba 0x135c29087f30b72 0x27bc12f83bf0cce) (w 0x199c1df8521169e 0x11443a941dd84be 0xc645b9438d8a56 0x29542ba8b26877f)) (q (w 0x7a458c81bb030e 0x14ae039894d12ba 0x15d62828c950fcd 0x1fbc03587d303fd) (w 0x16b63f88b470aea 0x2d1c2d68cc90fcd 0x8f40b9804a8b5b 0x1d941d984cf1ac2)))) (q (q (q (w 0x156c62585610a3e 0x1f3c0ee87ef04be 0x6ec31983fc8097 0x336427a85f3062e) (w 0x14ac38f804b0a86 0x163412f84b709fe 0x1cc0ee87ef0fce 0x7761eb85ad0f9e)) (q (w 0x221c06288e50b9d 0x11bc442855b0e3a 0x8f62dc88f5042e 0x97c0ee87f10fe6) (w 0x1ff403585ad0f9e 0x24620eec7f703ba 0x16b60ee87eb1926 0x353c0d88311164d))) (q (q (w 0x5e4544832b0daa 0x26240b7843319b2 0x12c3c1854308f6 0x14ac25b82bf0e3e) (w 0x97c2d684ff154a 0x10742c587a10f9e 0x15d40ee87eb0fee 0x12e0ee87eb083a)) (q (w 0xf3c1e6836306b9 0x271c39b41b19886 0xd763f785b9102e 0x50c34b80df1b9d) (w 0x10cc18b8083141a 0x310c0d88a61024e 0x11ec0b884a70766 0x110c3c187ef0f42)))))))) (q (q (q (q (q (q (w 0x1fbc3e0876506ba 0x1fdc20e858b0096 0x12e0ee87eb00d6 0x12c3f6844d00d5) (w 0x266c5d686de8363 0xd76071861a83bb 0xf6412980c31181 0xb5c3308a7d0c76)) (q (w 0x12444cf8c810dbe 0x12c446940c38b72 0x2ec410642538aca 0x16922bac2d704ae) (w 0x17f461b418b8316 0x3144295871e8b4b 0x97c1e18bff0a86 0x5a40a689928b5b))) (q (q (w 0x53602587ed08d6 0x1fda319c92b10b1 0x7743fb414d829a 0x1fb40d8806b02d2) (w 0x5ac3b241dd8096 0x198411282d706ee 0x6c43f987a1173e 0x1fb43c1846300d6)) (q (w 0x5ae3f387cf0096 0x17f46d785ad0f9d 0x7743f787e70fee 0x1ac02587ed0b8e) (w 0xed418c89528ccf 0x279a334c8f70633 0x1fba37ec3b50636 0x17f457641dd83ba)))) (q (q (q (w 0x12c2e387e70a0a 0x30a396c06b03ba 0x1cc4a883bb02d6 0x5a43f9872d0f9e) (w 0x199c3f8804b0fda 0x1ac0a687eb0362 0x1734657861e829b 0xb9423389130e9a)) (q (w 0x5a41dd83370186 0x30e2dc831b0642 0xb5c45f8861081d 0x5a437a89630dbe) (w 0xf0c061416b8b72 0x6c418d832102d6 0x1ac02587ed0976 0x1fc40ee814d0fe6))) (q (q (w 0x143fc404b8cce 0x8b45e5406b8096 0x36440748ce918fe 0x304c2908737144e) (w 0x221c43d87f30b72 0x12c3fc859f0e66 0x81437840c3860a 0x36f46b6824b04f2)) (q (w 0x12dc68086af0a02 0x2ea0a6c1070392 0xf0c02f87ed02e2 0x273463882510766) (w 0xc5c1958a35141a 0x1b94409416b8fee 0x12c3fc87ed0846 0x77606f8b208363))))) (q (q (q (q (w 0xfbc0fa86950886 0x11ec6888d9b0b0a 0x22fc3d0816b0362 0x30243b281070e66) (w 0x1fac2cf873b135e 0x12c3fc87f700d6 0x13f42c08d1082d7 0x7744a342058b22)) (q (w 0x17c16e87b30aa6 0x28344e68d1f0766 0x5c410283170656 0x22fc0e487a108f6) (w 0x1cc444e873310f6 0x76c3f780c30ff6 0x26bc4e98c090eca 0x1fe43fb859f0e76))) (q (q (w 0xf0c5e941dd8096 0x5ac0ee87ed0362 0x1fbc4e980c30ff6 0x1cec4d78783029a) (w 0x1ac3f587f70b3e 0x1ae0ed804b0ff2 0x1f3c3fc807f0fed 0x1d92035c04b00d6)) (q (w 0x10c421c40c39896 0xf2450687650fde 0x1054209857d062e 0x108c454844308c6) (w 0x121c0b483c315c2 0x1cec46289af0f42 0x1fdc2ce87390e42 0x1fe405281070b26)))) (q (q (q (w 0x356a0a6c7830096 0x5ae0b8816106b6 0x2c841338b3701e5 0xf844ee8c430872) (w 0x5ac688858507c6 0x1ff4625876502e2 0x5343f68c9308be 0x1e843fd807f0f9e)) (q (w 0x1fdc2ce87390e42 0x1ac05281070b26 0x1fe3c1804b0ff2 0x28fc3f78ae904a5) (w 0x7bc2728ad909c2 0xabc0dd82c303f2 0x1ff42dc89ab18c6 0x247c39988870fe6))) (q (q (w 0x1fc42ce8731113a 0x29408385930fee 0x1e0c02587f900d6 0x30a0a6c58500fe) (w 0x106c5cf87ed02d6 0x118c4d583dd0cc2 0x5343fe867f0b72 0x2942c9810700fe)) (q (w 0x221c44e87210fee 0x167439987310e72 0x1ac3f887f30f06 0x1732025c04b0ff2) (w 0x1ae227848f06de 0x1a3203fc1131431 0x22fc50681f5062e 0x29639d89af0e66)))))) (q (q (q (q (w 0xef4293897f0b9d 0x173c114855a8187 0x12e02587e6829b 0x1c8a0b5c37113b1) (w 0x167442441b18a8a 0x11dc23e8b7e83bb 0x120423f8b7e83f3 0x3d457c81dc840b)) (q (w 0x12c370891b17ce 0x200c0b489c51636 0x212c22683d708c6 0x20cc10288250122) (w 0x2ae20eec08903f2 0x170c1f2827b027e 0x25c5bf82230da6 0x21c3da809b0132))) (q (q (w 0x4fe0ee80830112 0x48c36981031005 0x5b409f815f02c2 0x212a09fc1dd0106) (w 0x94e41981dd938a 0x200a16ec9c50095 0x271441942e581fa 0x27fc025809b1216)) (q (w 0x56404c82e11096 0xf263da816d0246 0x19ac330818906ad 0x22741fe8a21085e) (w 0xfca217c3d71106 0x1d0c3588bd91566 0xabc15d87d9085e 0x212422488030b1a)))) (q (q (w 0xf5c00285b91276 0x7e44128369079e 0x3444e2883308f6 0x212c1e4814301be) (w 0x2644ff82e10096 0xb940ae815908c6 0x4fc0b687b51086 0x3461688123017e)) (q (w 0x2dfc485846104a5 0x56421a804b0136 0x3540a3889f02ba 0x4fc0b6812301a2) (w 0x1a3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224853684822022),(1,1040433780048076967),(2,991319),(5,127008962437301),(6,119860593524869),(8,163),(9,119860593524871),(10,13577812536933120475216),(11,119860593524883),(12,657604719426961424),(14,126039962567322489535889461),(18,92368641335345),(29,92369580859441),(32,161630893957129),(37,1474612),(42,138555177050236),(43,609136625549358428175966994583),(46,59847953106111429574983815),(53,114860939934234693262360653),(56,911223011752837792163388792849),(60,70124486732194071538958470),(62,8302021208908934291598),(63,12101573072442236346389),(69,9187550532977523703905),(70,62129319895057),(71,10773348932546904498180),(72,2072663),(73,6778429481),(74,999887088878010383),(78,1387176308752261140),(80,4990064567660894356052554785489055),(81,876630),(82,933481146750405752085260402708),(84,1026920227353051177),(86,3726611635445726216212),(87,224857712050225),(88,1441255792191021088),(97,114861530230045053041614881),(98,1878069772278227021),(101,14027366532),(104,1026908136081072228),(105,93091199090315190329311238),(107,4169234399178136928264),(108,100067639189659),(109,117654522871849),(110,139104865665144),(114,16912449623),(118,9187586561773535682741),(133,6715340007592569225350),(134,92915846799412),(135,15827783850135919452181),(143,68727597539398),(144,1022623705040790194349924319251),(148,1121523316177870989),(159,1026908135946821732),(166,940945655644529074519124312109),(167,162737384923174),(168,67405289081771194986889352),(169,68007944116079295816859781),(170,4612194978516762591264),(173,68010268423846432108322958),(181,1711436586065436741),(186,16913375373),(187,3579091739244912443412),(188,8781695141208258961583),(189,1616859344019447902),(190,11342266455),(191,66527702065244),(192,16040698030),(193,1878069771674361916),(194,175929444237329),(197,4612122892333005996037),(201,1010265462141191375150966824992),(202,7261711771709979369294663921811559),(204,15385071001762416197637),(205,10773132750418941878276),(206,10773348923201055662084),(207,10773348927599370608644),(208,12147925126),(209,9445746396616225063057),(214,4169234394229529255944),(216,34155954870293304623628320),(218,810742502202318980),(219,154486887186452),(220,76472970819332340091977876),(223,161630893957126),(224,224856973303814),(234,819750800968704134),(235,1035923583082487942),(236,4169401057655667466281),(238,1135032457134612533),(239,886464203846024866999950450725),(240,1603340847750348851),(241,169328347856932),(243,69822439780767645948068002),(246,33249260523574189116170278),(248,4169464116847886041132),(249,126455716831369),(250,186923755388948),(252,8412728730136951906404),(255,563012082741321798),(256,153935184920598),(257,77379554490089513927573649),(258,8412719718539650654308),(260,195720318345317),(261,4169441594451501350961),(262,1711436586065633325),(263,26374651948),(265,153934379515921),(267,62129319952471),(268,968374537145335967),(270,7139715223469075539847342918565920),(271,824251100919676968),(272,1612356293946564646),(273,102266259734690),(275,13578406981846893895725),(281,130870204740245898366582796),(285,824258248953725061),(286,37783101322572060108185648),(289,1067474069577007252),(292,62870489056614781230874760),(295,9076843046387410649286),(300,1072090230086712564667648114694),(311,1387164214124453908),(314,69217939977471082215030897),(318,837769598330101906),(320,77380587521267891392741535),(321,126035018141776923609833493),(322,15385147566807593926709),(327,117661570228358),(330,1022608294705032921024213737494),(331,188567720722440),(340,968354193227153521),(341,101167352037526),(345,9224385468831423414431),(355,9298226487219660783764),(356,1135045110847193262),(357,564556275180313725687156154429),(358,1585320400987480096),(359,9798992004),(365,9335115471767049961634),(366,12080619617),(367,139102583586856),(368,139100905914530),(379,609134509375722246812889915525),(380,1040432131183206535),(381,80273342496881),(382,1612350795918622807),(385,54500498012690629842802972243997556740),(390,208915598762037),(393,13691822212),(394,15302434948),(396,3579091736498683510792),(399,51682885238791),(402,563012082741321815),(404,37783101304554911678406676),(407,10921436354321060249608),(409,66522601144340),(410,126457663250566),(412,124806919282838),(421,4612194980717128302624),(422,1567320846489067599),(423,940927525705320017646215143444),(424,68010194893606652984156305),(425,1837526928123871308),(427,3025572305851933556756),(429,1013423726283374737),(430,32040334447247783507435524),(432,6789217039385266790497),(433,9076811514592278274183),(434,1035927978242744407),(435,5132058759699407531524040141357188),(437,161085299392611),(438,37783101322572059973967920),(441,13909408043656387338281),(443,67103315912816914985115793),(444,8043708269821393158276),(446,508966138299416617),(447,1153060606586691772),(449,9445872489157440684194),(451,558506283889164332),(454,563017030409273421),(456,210015110176847),(459,4612122919274128080916),(460,1612345298024915023),(461,27448393772),(462,1711436586065551420),(463,126457864577158),(464,9445746396616225054880),(466,7637744768020833730696),(472,1032519373351505834276999733268),(476,4612194981816908087344),(479,1477234009930588168),(482,886430358055515659700877975650),(485,309518863655436418665052487696),(494,13909408048608216727629),(498,1126021967399051411),(499,119861130453138),(500,1711554783766782029),(511,188022797295635),(512,609136020532996765649718132870),(513,124832438024648248009474088),(514,153935184920581),(519,12544263402265765904390),(521,999917878962077846),(523,812120705626194500529724391430),(524,633901773380108981307044020374),(533,1657386792527724561),(534,186923352809492),(537,69823657410009289765150852),(539,504464188006580268),(540,8191129076934062030993),(541,27179261958),(542,9445872501804106473676),(543,7932928714644005372054),(544,623996137298067665865927999656),(562,126035128889808557638795308),(577,69823768090473732022460548),(581,68727597809758),(602,213861857525859),(604,9224480048822248685746),(606,12544240888116188323860),(610,1603338098971279396),(612,968374536474124328),(621,34156213174251582665654304),(625,13208332681416278089735),(627,609138438975003871658447847592),(628,1121523316177617062),(629,436896997912608790),(631,229256563753020),(632,131404995559591),(635,235851082809364),(637,1837526928593756238),(646,1860048775423967270),(650,11843318662559812943920),(651,13577312588992682000429),(652,7748456757111062429843),(653,180326282944580),(654,180333128179791),(661,15533280033379619045417),(662,477437638547398662),(663,13429734148748914294828),(664,13429788193594314162220),(665,22542404452369),(668,115457027882603361803534397),(670,138554371768492),(671,626473226154834526316784681105),(672,138554371571884),(675,37480869849648506075766865),(678,111232539107858675455639597),(680,16040706222),(683,8560329705974398378119),(686,138001058816150),(696,1927607717301207090),(698,4612235513110284541984),(714,1121523315305283753),(721,9150431836806961201300),(722,9298280536465792041176),(726,9187519006122944765993),(729,563012082741321825),(731,633901772789619457335120085040),(738,138555311210682),(745,1711436585126035516),(746,574474001701354503711619473574),(747,14906680648142779400245),(749,8458698249295801120990563201228844),(750,463918594938707988),(751,9335160511064878801074),(759,14056914439506230026321),(765,4169428079254102523912),(768,1031436478075805861),(769,1819512527131058213),(770,216055242866692),(771,218254266122244),(772,563000534983155732),(773,63477289731169140377950607430054363140),(774,222652312633348),(775,3318039),(776,224851335888900),(777,981897982155833478),(778,15385147558008749203476),(779,927853684095934598),(780,9076766459352336187551),(781,32040334447247783507410948),(782,3547445),(783,277331515939669833294834925612),(785,3481873),(786,26106216492),(787,477410151226507282),(788,136901480063111),(789,387322213545590788),(790,1715933587817988144),(793,9187519004480456024233),(795,3514649),(796,3547417),(797,3318043),(799,3252517),(800,7895751446385626710033),(802,3350821),(804,3252519),(805,1139547610023649464),(806,3350823),(809,1720442134777831503),(810,3481897),(812,3547433),(813,732948758531360015135107252228),(814,1387137824704438292),(815,26575978540),(816,27112849452),(817,544968543817842708),(818,1751958535203831884),(820,2150175606767775995443744367443976),(821,1824016129241759820),(822,218259904036963),(824,1265544484197122068),(825,14564376673),(826,633901773859710819173389476008),(828,9187586552425472237727),(829,186923151482948),(830,68727597793372),(831,1720443784716410974),(834,229254952878133),(835,732891332378140449311146688516),(837,3547457),(839,37480611550193827929792590),(840,3252551),(841,3318087),(842,1040432131183337622),(844,1481746407060275241),(845,3481929),(846,8560329707621384003716),(848,9113736533432499347620),(849,626467786025566774630070681732),(850,1783483732595425356),(851,1878068121400131634),(852,3318109),(853,3318111),(854,66524010586144),(857,9335097462319832473769),(858,609138438975003871658649247895),(860,1697907640610619412),(862,463926292795129878),(864,307043285808320561773151920206),(866,188574432346206),(867,8438091531438501581185607918977065),(868,1711436584253612092),(870,756685010740740136),(871,9445872502354197463202),(872,193520556679200),(873,1026900988382969956),(874,67101803230257777208451222),(876,74357498236005668575887494),(877,224858517356605),(883,963850593599782998),(885,100065357119620),(886,139103657795686),(887,8264965591174996852832),(889,13577312605488510509093),(891,3449189),(892,3481957),(894,3800466178930859606048),(895,4169441591702118301745),(897,3449191),(898,3481959),(901,4132561623151150727212),(903,2990429),(904,9335065910729732423820),(906,123157517148213),(907,1040432681274671254),(908,61151140716263221688268882906501062742),(912,3481969),(913,34156213124710336557350944),(916,1860053722890649650),(917,66524480405536),(919,762603102947862040826985103364),(922,563016477431955488),(923,1711436585461653596),(927,762603102947862040828394504198),(928,68915560935102388437680265),(930,9664077865),(931,3579082725447983874068),(936,1711554783767044173),(944,153935184994326),(948,11275493513),(953,12545173129389287055380),(954,1585388571379499040),(958,16040444047),(963,86871217586308),(969,218256615055366),(973,9187491976835109216406),(975,9224493560170953719986),(977,7932928714643804070023),(979,8560329705973257527465),(980,66523205206036),(981,1837528577726980174),(983,229256563826765),(987,9445872500154771898583),(988,68010194893611054184792209),(989,12550807720),(990,139103657705574),(991,9298203974172413665476),(992,68727060865041),(993,110016271317446433922424869),(994,135805122830438),(995,77682819084263437972709545),(997,262474420123940274566078980100),(1007,1711436585126060123),(1012,4612235510914549940284),(1018,1261055727171174407),(1028,186923755388981),(1033,66528037576798),(1034,6493974569610130817105),(1036,846777897163571333),(1037,14094969865704030462000),(1038,10920657159013529616391),(1039,1116972980930379896),(1040,1076474121133744278),(1045,1153058409375268966),(1052,67103352950426848959185046),(1058,945894395664112099661947134046),(1063,123625283092460846325055492),(1070,9445872500152221335700),(1076,1540287703718486098),(1077,6936846558870618714407040178552876),(1078,9261301474976778084557),(1080,1107986675685302422),(1081,846777897163497605),(1083,69219342092158518741434516),(1084,1044961022799282325),(1085,3416421),(1086,34156213174253781957345348),(1087,1771072098454196109320),(1088,3468379737510031573000),(1089,3383639),(1090,563012083143884878),(1091,3416445),(1092,37388999907752435237147534172206727301),(1093,563009333559541792),(1094,37783433323428041827393568),(1095,180871139328008),(1096,66498963579883553704525964),(1097,463918593932075030),(1099,28412966764657727915606036),(1100,186923151450132),(1101,9335097462319832473764),(1102,3383679),(1104,4612194984565821636688),(1105,1612349146651205702),(1106,4464499408394571218964),(1107,2629753),(1108,544997683829129248),(1109,463926293131091990),(1110,37783101313557161385992224),(1111,32040076422541273759072332),(1113,4501501003276764282912),(1114,1724931989905735712),(1115,463918594938552340),(1116,3121461),(1119,3416405),(1121,4612122917624860950560),(1122,3514721),(1123,14020088508101865996339),(1124,186925366075460),(1125,210015110414430),(1126,3449173),(1128,508966688055312462),(1130,13135468944695324999685),(1131,136349106503689),(1132,3579082725450399875092),(1133,3407993),(1134,111225750706035704868872240),(1135,2213848007115335188500),(1136,15237452008780970213426),(1138,4612163452220530589757),(1139,4612194981816908087334),(1140,841831266790481126005603401748),(1141,1112492474403037332),(1142,1585329197751697495),(1144,4990064567963310287404147288637574),(1145,4612194985664729186352),(1146,62128246087728),(1147,477431043759636524),(1148,36876406926329292692013126),(1149,66525017374773),(1151,103366442524819),(1152,1657386790648389669),(1153,202865264607273),(1154,3416373),(1155,37783101291044111051563044),(1157,123709890871443),(1159,1139511873076895892),(1160,828762948495548566),(1161,3514709),(1162,9445854497302006636713),(1165,3449209),(1166,1139548161390158012),(1167,3383655),(1170,9335052421375286984858),(1172,1878038432035807252),(1176,68725987008582),(1177,563016480049553468),(1178,37783433282875301464145940),(1179,208915598639164),(1180,208915598770236),(1181,8389361717),(1182,18135842865286575351300104),(1183,14832082997),(1184,139100570427539),(1185,9076816018191838306482),(1188,33854018603831622046957644),(1189,15436669071),(1190,3449161),(1191,3579091732649654616072),(1192,3579082725450534092808),(1193,3579091732649788833800),(1194,3911083585281550499844),(1195,1711498158918287452),(1196,9298203974172413624516),(1197,76170886956420411069636741),(1199,1107986675685048467),(1200,1333127614860410897),(1202,828762948898160788),(1203,2793801),(1204,139102919516319),(1205,9335097462319832735908),(1206,2695449),(1207,153934379614228),(1208,1265559329550417942),(1209,1603340847750471748),(1210,1878060425020145732),(1211,3911115110478942543921),(1212,9224412492627606724791),(1213,9076816018191838306487),(1214,3121495),(1216,1062977070778040389),(1217,153934379614230),(1218,186925366157403),(1221,1139511873076895877),(1224,414376247842488340),(1226,37783101282034714921107488),(1227,1121498023315537960),(1228,125356540403821),(1229,1585329197751697440),(1230,193521630584924),(1231,37783433305411993916112928),(1232,188023401308247),(1233,4612235516959112167456),(1236,1261037034869424133),(1237,1711436586065731629),(1238,14020088513050473570349),(1239,3514697),(1240,626473226191728011716364353695),(1241,9076784491345179041942),(1243,180325276237865),(1244,84633883999871256225906696),(1245,1657454962584330281),(1246,4501501001627026997318),(1247,186923755470868),(1248,810740300292784168),(1250,8389402677),(1252,1612350795918647383),(1253,1333121018595975206),(1256,180324605132841),(1258,7674638263316085088398),(1259,15302312005),(1261,9150553421901131186296),(1263,12215287829),(1265,1121499673590669445),(1266,194069171585092),(1268,186926976696388),(1271,1616860993286889573),(1272,2629913),(1273,1477242806694625321),(1274,1031425482020004013),(1275,1121496924677243028),(1276,886432171481282684980134993958),(1277,4612235516961729691668),(1278,114861087508179586625601596),(1279,103915996954786),(1280,1711436584052219964),(1281,633900261816965561004399517841),(1282,1914091971422199856),(1283,9445746397711977652305),(1284,1076479072627450006),(1285,92370050818182),(1287,8523409190731657134287),(1288,62127104753681),(1289,89471357796387604540751878),(1290,169876023050248),(1291,12545173116194677620756),(1292,1477242806694608904),(1293,270242368068960276),(1294,66525822763076),(1295,963862685744357416),(1296,14094852772111974023247),(1297,14906410425567597207584),(1298,67707446749699107198189704),(1299,14020088513050473963580),(1300,8191075032088595030158),(1301,14020088513050473963612),(1302,31133566403653505653219348),(1303,563012082607030354),(1304,229252738285621),(1305,34156213174254881670037540),(1306,16040648878),(1307,2582850441485029261320),(1308,68010194893611054185111712),(1309,209463139778628),(1310,1697883450549518372),(1311,210015110160455),(1313,414368551261077512),(1314,216195324652552212),(1315,1040454673789214919),(1316,162730942472230),(1317,1612349146651058246),(1318,1022594089789682370653872382022),(1319,138000991568022),(1320,1720442135448969310),(1322,1121523316177813670),(1323,117658348609669),(1324,187472101801992),(1325,3121509),(1326,4612235519711112560676),(1327,8560329707622524969126),(1328,9076811514592278274246),(1330,563012082606710825),(1331,2810153),(1332,18790645777),(1333,2941257),(1334,1031448570488528965),(1336,15385147569556373078084),(1339,846777897162416149),(1340,116010826260630),(1341,37480869849648506075824209),(1345,9150598493085333971064),(1346,186923755429908),(1347,1108001519159402646),(1348,9076811514592278274198),(1351,1612350795918647366),(1352,1657386792527913008),(1353,1612356294147891270),(1354,13577312605485356417069),(1356,9150598490336890331256),(1358,9445746394416664912032),(1359,9445746396066469306528),(1360,911200342696493398521629089825),(1361,89469587273823422438047785),(1362,1121523316177961144),(1364,1657386792527716400),(1365,11807303344999421444116),(1366,1040432681274720431),(1367,68727597662268),(1370,9150413823507828867192),(1371,10604380193),(1373,846777897163235461),(1374,9150409306713055330424),(1375,117655261208647),(1376,195719848542244),(1377,1022420481855627428),(1378,1477242804748034056),(1379,1022418282630906004),(1380,1333122117302255623),(1381,1720437186975457367),(1382,8523224525002509566087),(1383,1261055727171272711),(1384,8449437547608159715461),(1387,508963388580560913),(1388,1612349146651205670),(1389,1040432681274744982),(1390,101167351906343),(1391,67102172214685994126139542),(1392,66528037576796),(1393,1945608371646890016),(1394,186926976770130),(1395,97318457376933),(1396,563008233779347500),(1397,6494006103054195196039),(1399,9224371956932157210771),(1400,9076770979996205498439),(1401,1130533264211607716),(1402,138553766936645),(1403,89462761392976722774892552),(1404,136901480063126),(1405,1333157302144147492),(1407,1139540462862303411),(1408,13577312605488041173069),(1409,1130522268155822230),(1410,633893310382759229058282627132),(1411,15938495839774628511776),(1412,558504632004280364),(1413,8191322730618527293575),(1414,1441214007192395808),(1415,7674732831760427630725),(1416,8302016720153452175506),(1417,3023129),(1418,118209647992979),(1420,162730942472228),(1421,1585335794821480480),(1422,9076694401208206672007),(1423,186923151482900),(1424,76472675441733133778714769),(1425,544961945942654984),(1426,1720497661390233703),(1427,1121523316177797284),(1428,186923487027268),(1429,193520556793888),(1430,15680241424942858838024),(1431,126035018155287723565793317),(1433,544961945942671368),(1434,62870046294216368882516103),(1436,180326685605929),(1437,8377521586993607936938200231764038),(1438,8818584112559025389730),(1439,11363649242107862130708),(1440,3137817),(1441,13134644792563942072388),(1444,1711436585461653564),(1445,1153058408301519029),(1446,7674638256168252850309),(1447,4169450606049742061616),(1448,25636462686),(1450,121504424468540),(1452,116010826260646),(1453,188022327394323),(1454,1612345298024325127),(1455,153934379614213),(1456,1771072098453525004296),(1457,66522601127944),(1458,66522601144328),(1459,1603340847884836932),(1460,1607818055877165076),(1461,32039854985043494635094020),(1462,515036255277526834930159779856),(1464,14094897806459651350560),(1466,108312969494662),(1467,1333121018260430853),(1468,153941761663008),(1469,186923150925843),(1470,1771072098454196092936),(1472,1657386792527716423),(1474,14094897793815267631136),(1477,103912238424156),(1478,188023401275411),(1479,23891632229),(1480,544996034964373574),(1482,1107986125592780823),(1483,1117016417613045880),(1484,1387137825308483604),(1485,4612122918174616682528),(1486,981902380337037398),(1487,1824016129711661132),(1488,1783483733065326668),(1489,423386195205193736),(1490,53198639737299335484866695),(1491,544997681345667104),(1492,3579091732647238598664),(1493,138550679707741),(1495,1711436585126076507),(1496,209460992016416),(1497,609136625549358428175966994566),(1499,77379554481079565960872095),(1501,4169455111298637054030),(1502,69823657410009289765077124),(1503,62870636662092569238446220),(1504,1032519373351505882108976988180),(1505,9445854497301470036152),(1506,9445872502353861918882),(1507,16040730798),(1508,12987985061900917964832),(1510,99143944944950097314693188),(1511,108211847827261846859669536),(1512,13209345994085242626116),(1514,9298203974172413624452),(1515,162737384923172),(1516,1711436586065690677),(1517,119861130453143),(1518,1477237308465381417),(1519,101167352037399),(1520,8302021209459294158998),(1521,4612194984565821653040),(1522,9335174032859279851704),(1523,29319919527919614859411478),(1525,103915728519336),(1526,1612350795918622799),(1527,34156213124709237045723168),(1528,9335178527112722612397),(1529,8486258947369778995240),(1530,1121526065091354820),(1531,52896666541324006669254792),(1532,6752265023136403062824),(1533,815243901531111464),(1534,1387137825576951828),(1536,1153058409308528824),(1537,1720437186371412047),(1538,76170886956420413485514912),(1540,180327490813969),(1541,1035925232349929606),(1542,9187586560124268249257),(1544,1031425481885761669),(1545,1878069771674361876),(1546,1657386792662171745),(1547,1121523316176773159),(1548,8302034753247350751377),(1549,24696938593),(1550,1044961022799651021),(1551,114860497212376374477168672),(1552,8523368657784918950023),(1553,626467786025566779028117192836),(1555,202863922249760),(1556,226504898805780),(1557,77379554463065167384281233),(1558,8560320698775747829966),(1559,1333125416306974761),(1560,36875853429412795251048468),(1561,1153058409375654104),(1562,36876406957859438624227398),(1563,1153058409308528856),(1564,4169459609949992255536),(1566,9445872500154570563743),(1568,77380403053828803833544864),(1571,1139534415481462938),(1573,202317723713553),(1574,138554371571901),(1575,636377653311096785366848798888),(1576,1657386792661942313),(1577,193520556818512),(1578,154487692648470),(1579,1932166842198655008),(1581,9076798003793396162710),(1582,9187518980837935972488),(1583,62129319977047),(1584,180325276221445),(1585,968374537145335958),(1586,126457663250599),(1587,999919524538212494),(1588,13429788191944442880044),(1589,98967322140813),(1590,828762948092813447),(1592,16040706225),(1594,423386195876298772),(1595,71335183677961894102401192),(1596,1139530566855147724),(1597,3800421137434477248532),(1598,1040457421293019305),(1599,1783494179029753934),(1600,563010433071169568),(1601,1121522215793647785),(1602,9445746397715736690721),(1603,75264155684703894810968198),(1604,37783433377477285139677252),(1605,1720443784515035223),(1606,1035947775090065607),(1607,851279296895164548),(1608,9076843046387410387110),(1610,1121523865061089449),(1611,1873550777609060432),(1612,15906668685),(1613,62126433665041),(1614,77380440041898038435152040),(1615,1540287703248683030),(1616,123709890478204),(1618,10773348927599706152964),(1619,194069976580101),(1620,7464233777429770628539699872514124),(1621,36876406926330942429200416),(1622,1035923583082487951),(1623,1711436586065559597),(1626,93394131746702770099945516),(1627,477433793142685740),(1628,1013429776952729733),(1629,3911115110478472429574),(1631,8560329707621518287023),(1632,210022760947806),(1633,15435948111),(1635,1612345298024448007),(1637,9335174021314206433439),(1638,8412679160296561352741),(1640,762601289891174015509872132102),(1641,477405752441757702),(1642,9335169523762027266236),(1643,1657386792662081584),(1645,1008926177124515936),(1646,123315045764145496264917068),(1649,841883855432555728651830951956),(1650,1153060608667254963),(1651,8707908163811694452869),(1652,1697924137312157775),(1653,1044962114592628775),(1654,990879888884990013),(1655,1031427681043259561),(1656,8560329705974398263431),(1657,135252279746723),(1658,1531268955765899269),(1660,841831266126312761059641966596),(1661,1153060608667295932),(1662,123706333732904),(1664,1071983720276615337),(1667,10920927384338698674184),(1669,9076870068535266394247),(1670,1657386791655301168),(1671,15348082927576656674823),(1672,8191322758108935544991),(1673,1107986675685277735),(1674,1657386792192319536),(1675,12544200348568756731908),(1676,224857241919541),(1677,180325276221481),(1678,153935184838664),(1681,93091199274966624147505158),(1682,16980295862),(1683,4058747605463849050150),(1684,10773389486384832880644),(1686,477434893191184428),(1687,153937466523655),(1688,1477237308465479748),(1689,26642366473),(1690,1657386792527724585),(1691,224855966539780),(1693,115461750888668854173417566),(1694,162738928484393),(1695,1044961022799159429),(1696,13691822229),(1698,13429734148748914294845),(1699,3911173663870832648210),(1700,819750800968704151),(1701,175925887311889),(1704,828762947891486855),(1706,119860593524918),(1710,9187491977934352736390),(1712,71335183677961894102442152),(1714,1603338098971156521),(1715,762659319474213650280250245124),(1716,19663765548),(1717,208915598770267),(1720,101167217795220),(1721,1914091971288031280),(1722,727939876666342372480336977925),(1723,981897982156013608),(1725,8560320698773130354837),(1729,34155954870293305093259286),(1730,1040457421158785193),(1731,222108462850101),(1732,123157382692885),(1733,12080513045),(1734,125356405981205),(1736,13134644792563807584292),(1737,53199193144132843315757192),(1738,837766848812695697),(1739,8302034751047588896913),(1740,14315123785353289572356),(1742,68010268698602297154076817),(1743,1139548160047939757),(1745,68727597793340),(1746,9187509973085166887009),(1748,186923150901267),(1749,1657386792661942333),(1750,32039855025576994484183044),(1751,1153058409173934249),(1752,186923151171603),(1753,436900846270488596),(1754,74357129229051205103542439),(1755,508960088904769556),(1757,886439425257565840973453123667),(1761,968375087236694163),(1764,15385147566807593812028),(1765,1139537714687090857),(1766,1613965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695900 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118c1e182d50fd1 0x90c29e40d58b72 0x11741e7838901e6 0x5b418a80d51066) (w 0x171c13f80d1027e 0x22fc2a98c9681ab 0x363422683f113f6 0x81441988251916)) (q (w 0x9fc23180d503f2 0x23b2121c8470b72 0x8144198825089a 0x231442380d503f2) (w 0x314a06ac2430eb6 0x7e61e188bf0dbe 0x90e23d81691065 0x52c1688aab0e5d))) (q (q (w 0x1ba4345861d01e6 0xfcc18382430926 0xf409f884303f2 0x8141e1846108c6) (w 0x209423d883302da 0x3544258d8d0122 0x211c06886d304fe 0xb4465d892881ab)) (q (w 0x3cc44e814b1806 0x90c24986df0dba 0x11844238d8d0786 0x118c01e813f1086) (w 0x8141ed83d904fe 0x20cc06886d302da 0x3541eb882508f6 0x209423d883303ba)))) (q (q (q (w 0x294206ac0d507ae 0x394418413f9526 0x7e622683f083bb 0xe5a102cb7b0c35) (w 0x11dc159424388d6 0x75c6058d9284a7 0xb9608082ce8567 0x3ac35c43978212)) (q (w 0x13c02682aa8793 0x10c60028826885f 0xb6449c822f0519 0x123e0488788886b) (w 0x209227ec0911045 0x3c643453d800a 0x21e401a81ef01e6 0x139a2e1c4ff096e))) (q (q (w 0x3cc108800f11e2 0x12dc2c48035036a 0x12dc2e1887909fe 0x12dc1fc8d7b09fe) (w 0xa4c16e45c389fe 0x1ffc20e88791002 0x170e27f84b70b86 0x2f424f8879058d)) (q (w 0x1a2c0c2876702e2 0x2f643c281f70e9e 0x30dc2fe85b909d2 0x147c0ba880b0422) (w 0xb540d284cf0472 0x13fc25b86b3101e 0x7de55282bd0096 0xb1e5ec88b90519))))) (q (q (q (q (w 0x177c6aa810b1411 0xcc0a4814b01b2 0x22c1898009006e 0x178c2f0880119e2) (w 0xe042a085f71a4a 0x12dc2c48b27099e 0xaf40fb8c3709fe 0x315c33b410b954a)) (q (w 0x9ac06c828b124a 0x17642f08d550b0e 0x2ea20fbc04b0a6a 0x326c0378d87173e) (w 0x37341b480b70ece 0xf0c0fb84cd0626 0x5a417d8c2d07c6 0x17dc692880119e2))) (q (q (w 0x277c4058c37100e 0x6ac0c382bd0096 0x9441d481fb03fa 0x7bc27a8a55146a) (w 0x162427f8aa50216 0x120c3ff406f896e 0x1d3c4d58785196a 0xb542dc828d0c3a)) (q (w 0x150c037880f0bfa 0x61c0d581ef09ea 0x162440589df0216 0x201c3d284ff096e) (w 0x2a9415e804b186e 0x42e38a880e80df 0x2f1c2a883af13a9 0xafc55241ef8422)))) (q (q (q (w 0xa440a541fb80de 0xe04593829305f7 0xda60ba8541070a 0x120e0b78dcd0295) (w 0xa44241845d0625 0x133426780390526 0xa4655284ff096e 0x13a42a88d491041)) (q (w 0xa441b4821109ce 0x13fc25b858902de 0x7ec3c28aa500de 0x20020fdcc370bfa) (w 0x7ec2fb880b0b5a 0x1be61b806f0fa2 0x177a0fdc5ad0fa1 0x28d46aa821b04fa))) (q (q (w 0x240038bb3148e 0x86e69284b71846 0x14d42a8821118ed 0x86e25b821b06aa) (w 0x22c3d2854f1789 0x295213ec4ff096e 0x36400189250812 0x35542ef83e1058a)) (q (w 0x16242f485e50a6a 0x3666e5806f096e 0x2dc1688c9b0ecd 0x25ac29a81fd0bda) (w 0x31c46aa82510252 0x30b406c85bf0aa2 0x12dc045848704fa 0x32744058c0113be)))))) (q (q (q (q (q (w 0x36669284ff0b12 0x1164230838b1aa9 0xc0431c88bf19c6 0x266c46c86e90dbe) (w 0x202c1e180d90886 0x3664ef8169100e 0x110c2f0898111b1 0x7dc13d8b3c83fb)) (q (w 0x6ac37583e30b0e 0x2fd459385d9030e 0xf0c4ef81690f4a 0x86c6788dcb1016) (w 0x1bc243808b01b2 0x349427f84b70b12 0xc092878483ef 0x35040a4802d040e))) (q (q (w 0x14d42f184cb0626 0x1e12001cdcd1b96 0x1e461680b902da 0x7142a7824b04a2) (w 0x7dc6e6800305b6 0xf0c6e58cf103fa 0x3642d5880b0436 0x121c3d2858913be)) (q (w 0x5a427f84b70116 0x202a001c06f1a4a 0x12dc3e3807983f6 0x16b440540d98006) (w 0x36448a8078838b 0xe27f85890006 0xc400841d1a49 0x6cc63b400380de)))) (q (q (q (w 0x25642a08313099e 0x8440e8828f06aa 0x12dc27384f509e6 0x5cc6e682fa80f3) (w 0x147c3b384cd099e 0x14ac38f855b1896 0x1f4440584b704be 0x200420e80790a86)) (q (w 0x30042e1858909fe 0x366001880f00de 0x1aec45f8d0f04b1 0x133c17f818707e6) (w 0xafa0e8c3d7099a 0x1d9a06ccc0101b2 0x8e40168ac5017a 0x1504189869b05fe))) (q (q (w 0x5d41c286b712b2 0x201c4ef81d11132 0x5d6221880b00e6 0x11742668601099d) (w 0x14ac38f855b0a3e 0x127424c817504be 0x1ffc25b84d701b2 0x1e42a187d11016)) (q (w 0xc0378801083a 0x58206cc58909fe 0x1e146ae825100b2 0x128c22083a9146a) (w 0x162403c80d9092e 0x200420e800309fe 0x10743ff817d00de 0x1e603788071002))))) (q (q (q (q (w 0x162406cc91505b9 0x1e4001880f09fe 0x74627f869c82eb 0x12c03c89c5101d) (w 0x12dc2d5895b03a2 0x1bc001817509fe 0x1be28a82f48007 0x1e20bac96707ed)) (q (w 0xe00187d1038a 0x34b447b83b51b65 0x1ba45cc86d11656 0x4743188639120a) (w 0x1e6039816901d6 0x71633984870b49 0x2f520e8c54118ed 0x9e434a81818302))) (q (q (w 0x7142ab8397059e 0x71627f84b70116 0x268a0fbc9c510c9 0x1f920fdc1690b72) (w 0x940fd821b8b5a 0x31c412880b703ee 0x30b4094808b0aa2 0x12dc27f848706aa)) (q (w 0x6ac0158bf50a3e 0x12c0e28311164e 0x1df404541298016 0xf420fdc4ff096e) (w 0x7ec05b424b8746 0x13fc25b808b0496 0x271410d41fb890e 0x2dd40168c5d03ee)))) (q (q (q (w 0x13fc25b812912b2 0x12c0e280070012 0x175431941298016 0xaec0e48c8318fa) (w 0x17520e2c4ff096e 0x101c38b421b89e2 0x226c125c5d90f3e 0x155c6008b75099e)) (q (w 0x242438aa5083e 0x4a40e2800b1846 0x92a12cc4b709fe 0x36d412c8bf50a6e) (w 0x13e41278355075a 0x2a94600841f0436 0x12dc04584870b12 0x86e0e2812909fe))) (q (q (w 0x1bc16887750bd1 0x92e2af8725118a 0x7ec01283c302d2 0x31ac0158ae703f7) (w 0x150c5fa8b270a3e 0x7140058c230116 0x96625b84ff0252 0x226c28f826903f5)) (q (w 0x2dd40168033099e 0x16ac2be83e304b2 0x28241d6841b1846 0x93c0e782a506aa) (w 0x22c2a1858909f2 0x86c00581c50252 0xce27f84b70aae 0x25a41e1803b0495))))))) (q (q (q (q (q (q (w 0x7ee2df85ab02d2 0x1b8c390803b0abd 0x118c0b483c30926 0xa8c0fd8c5b1366) (w 0x14d4611800d0bbe 0x28d41088c770a3e 0x150c2c480330656 0x4a427f84b70116)) (q (w 0xce10d800b038a 0x71401985ad05bd 0x1e43f040338252 0xee005804b038a) (w 0xea045c2a51411 0x4a404880a30066 0xf8c3cf40338006 0x12dc2ab8b7504f2))) (q (q (w 0x1c36c403b89fe 0x256411f81b506aa 0x12dc2c48bf5164e 0x14ac3a4412989fe) (w 0x20fc2dc825f17b2 0x7ee20e87d71076 0xb5407585b9058d 0x7ec61b85fd00aa)) (q (w 0x2fd40c3851f0096 0x1eda0fdcb270016 0x1db210dc5f7083a 0x3ac05b824b9422) (w 0x94410d883b185a 0x25e41118cbf02f2 0x14d400685bf07c2 0x31ac0258011096e)))) (q (q (q (w 0x2fd411f81b50056 0xc5c27f8b270016 0x14ca0fdc1fb0656 0x10743eb876d01d6) (w 0x9440458aa484a3 0x93c5e383af016e 0x13e427981cf15ce 0x8fc0da802b03f6)) (q (w 0x2fd4593818718d6 0x2c02584b70b12 0x8440e8408b89fe 0xcac00685df146a) (w 0x2a9415182a514aa 0x2c27f84b70b12 0x10743c540b7872e 0x2a9405b86b4839f))) (q (q (w 0xe5c0838311039e 0x22c27f84b70b12 0x177c54485fc816f 0x7ee188800c839f) (w 0x121407581510495 0x8542e285f71076 0xe042c38d6118ee 0x1ec0658bbd07c6)) (q (w 0x37340fd82cf0626 0x30dc55282a1039e 0x2c02585570022 0xc5c27a80b70116) (w 0x13fc2c484f30656 0x1cc51b4151896e 0x10743eb883b04be 0x13cc0dd831702a2))))) (q (q (q (q (w 0x13fc25b858909ea 0x520a8c08b05fe 0xfdc16a83d914f6 0x1a5c45f892907e6) (w 0x151a00ac83b01d6 0x24a41f983f705aa 0x6ec5248651117e 0x346c1a0831709f2)) (q (w 0x1cc295871f002a 0x1f5c41d825f01d6 0x13fc25b8589083a 0x84451a8b02802b) (w 0x12dc2678c770076 0x1e2a01dc00b09fe 0x28d20e7ccdb1366 0x17dc0e8824f0422))) (q (q (w 0x282401d8381039e 0x5442a18015186e 0x28c04582ff016e 0x13fc25b858907f2) (w 0xc019800b0096 0xf9c0048bd4802b 0xa841af803b8b0e 0x85427485510592)) (q (w 0x16242fb81d10422 0x2c27f8aa5096e 0x2442fe408b986e 0x22a0a8c823016f) (w 0x8440c0408b8702 0x22c2678c770072 0x30dc25b81510bee 0x2f62045c00b09fe)))) (q (q (q (w 0xa2428f81518ad2 0x61c30e874d099e 0xfcc1ab86bb1226 0x60616a80eb07ae) (w 0x208a0e7c00b0251 0xea11fc0910bee 0xd7c0e882150b8a 0x74c150828f06aa)) (q (w 0x73c04584f509e6 0x162461b8aa5047e 0xee00584ff096e 0x128c24d81611121) (w 0x161c15082a71802 0x2410a83e70b8a 0xc4c6a08dcd03a2 0xd541af83ab074e))) (q (q (w 0x13cc0058d5d0252 0x162427f84f503a6 0xee01d841f096e 0x4a2045c055107d) (w 0x84463b81d10702 0x73e27f84b7146a 0xd544ac82ff0301 0x162401d81cf049e)) (q (w 0x12c04584ff096e 0xc01980150016 0xcbc60b83408077 0x1cc51886510d2e) (w 0xbfc09441818faa 0x12c01d82d50302 0x22c00180150016 0x1704588403b8066)))))) (q (q (q (q (q (w 0x240a4814b0b7e 0x3504189845f123a 0x37340c082d106fe 0x33b4146400985fe) (w 0x19440b2890508be 0x31ac01a81eb16fa 0x2459386a3030e 0x208c12f80eb00e6)) (q (w 0x24411f882d0faa 0x13fc25b80150076 0xc019800b0096 0x18ca001c003038a) (w 0xaac2c187a7081a 0x72415d8589055a 0x2652004c503192a 0x286200ac2d502d2))) (q (q (w 0xc2407381990d2e 0x5f43ff403380d2 0x16242fe80d88077 0x2440788010a06) (w 0x4a61eb8a2e81b3 0x250417388730551 0x2e7c5114149857a 0x1a0c6c38a308303)) (q (w 0x23642258181173e 0x6660b483050786 0x288c0fa83db0c19 0x18c034868b117e) (w 0x124c4a786e90dbe 0xc140b483c30332 0x201c02589df0333 0x1c620e2c0031006)))) (q (q (q (w 0x26bc38e85eb0a3e 0x236437d887b0886 0xa640c380df1582 0x15ec2c184b11586) (w 0xaf4173814919e2 0x2443ff8305038a 0x200406c83c302d2 0x200c403850309ae)) (q (w 0x366004880b0006 0x201c06c841d0075 0x275c1f9403b8012 0x34bc691414993be) (w 0x275c4b98148838b 0x1d2446686f71006 0x203c2dc852117b2 0xaf40258c330bee))) (q (q (w 0x202c01d80d90b2a 0xc28180091006 0xee1e784ae8013 0x2c6406f818710b9) (w 0x17dc31c865914d2 0x1f04604880f0d3e 0x36612f80930096 0x290c31884431781)) (q (w 0xf3c54e4149823a 0x5cc6158a9f1aaa 0x3643b387ff083a 0x24c02580a91002) (w 0x73e40187d113ae 0xb8c44887690491 0x1174253814b08f6 0x7460b983cf0112))))) (q (q (q (q (w 0x283c209858100ad 0x355202bc32b08f2 0xecc34c41d183a2 0x11d418b84a713a2) (w 0x15c0e8845714c2 0x148419480df02e6 0x73c2fb85a9101e 0x200420e80d90ece)) (q (w 0x275c049804b0152 0x243e888070b12 0x1ffc00188031016 0x8cc5bb808080af) (w 0x6343a781670cb2 0x188416b89ab0aea 0xdb42a4866511ee 0x1144290825f0b72))) (q (q (w 0x20604880e50892 0x39400181291005 0x201c02b80810122 0x1f4440580031006) (w 0x37c16540578012 0x304c4ba817313fa 0x1484363887b110e 0x24c0258305100e)) (q (w 0xf0c40087d11006 0x349206cc3c70ece 0x200406c880f0c96 0x36600185890786) (w 0x24432580a91001 0x14841be41299a4a 0x12c06c8129101e 0x1f4400188030126)))) (q (q (q (w 0x15e02b880b0012 0x36637581051841 0x187437b81e10511 0x2d24182874f0e92) (w 0x5460a882888253 0x148416a80eb0251 0x26ac45c8b988253 0x73e2dc88f511ee)) (q (w 0x1144075825f1086 0x1e320e8c93b0892 0x441cb8bbd01aa 0x41c17b84a681ab) (w 0x3543c681d388f6 0x16240b981d1104a 0x59c03681ac81ab 0x1dbc49f80d4835b))) (q (q (w 0x35607582d5035a 0x1124228825f039d 0x35420e893b104a 0x4a442187d901d6) (w 0x35602b80090006 0x4413881e70531 0x18a40d041ad8572 0x15c06a804b035a)) (q (w 0xec43288d0681ab 0x17dc039845f04be 0x1e320d6c04b01d6 0x6b4412841d187a) (w 0x35da0d6c0910bee 0x30ac25781cf879e 0x18c4534876302e6 0x107410d8305003a)))))))) (q (q (q (q (q (q (q (w 0x1f6416f845f01d6 0xc02585f7035a 0x19d406a80550012 0x17dc02b80090006) (w 0x209206ac0d500aa 0x211a0d6c2df0126 0x1f840e8c04b0126 0x79e04b807a83c3)) (q (w 0x23fc16781031599 0x85655689ff13c6 0xae413880110f2a 0x4410a41e183c2) (w 0x78210ac2710572 0x15c004800301aa 0x1f84054883a81ab 0x171c2fe8bc283c3))) (q (q (w 0x24443282b90b12 0x19a20f0c1e107f2 0x16e45cd888d088e 0x7840e8423388d6) (w 0x15c00480030fc2 0xfec06b41d181aa 0x1cc0ec88c50926 0x2c3441286890786)) (q (w 0x35e0b48a6505aa 0x21fc1fd86e30925 0xf0c03981d9165a 0x97c42588310322) (w 0x6b206bc0d702d2 0x35e02580d70122 0x1a5a0d6c3bf0605 0x4520f0c2d50306)))) (q (q (q (w 0x3dc13680e10ce2 0xf0c0b481e1035a 0x111c290803305aa 0xe6c0c941ad802a) (w 0x7860b486390dd2 0x44469984eb0d49 0x18740e2411181c2 0x45c69b81930dd2)) (q (w 0x148401982d502d2 0x64c05782f48067 0x19dc48288c50d06 0x1f62057c2d502d2) (w 0x27143f241938332 0x12c0758192838b 0x240018781042a 0xfe405181d100ae))) (q (q (w 0x92e054804a847f 0xc05480790095 0x1e611f83f90146 0x240e8827f01ae) (w 0x9bc0f040d78006 0x55422381110066 0x2bc00a82d5035a 0x1f943ea87dd02d2)) (q (w 0x1f640e8807905be 0x56004800301ae 0x287c16f834b0fc9 0x2d2a019c1690fb2) (w 0xcc054841f016e 0xc03c80150096 0x74406a80570012 0xce10a878a802b))))) (q (q (q (q (w 0x12c3eb80931065 0x5400180570066 0x23da001c00901aa 0x117c0d1400987d2) (w 0xce4d688f6802b 0x29c460983eb0509 0x296c39b40578a42 0x5c1548c7880f3)) (q (w 0x2a622d800d0026 0x16e418285211911 0x2de0098612815f 0x35622e890b08ae) (w 0x2da06bc0db1049 0x5cc01d4017802e 0x2a7c61580168077 0x306205bc1730076))) (q (q (w 0x2e0419e40db879e 0x44638e8697076e 0x185c0a1808307a5 0x28ec5154155800e) (w 0x29da0d1c4510616 0x60c6098d9105a2 0x12a0c1c30510f6 0x28427a41ad93fe)) (q (w 0x152444240a189f2 0x7861b88bcc83a3 0x85622c8461002d 0x12a11fc2111921) (w 0xfb42e9424f857a 0x24144438dc90512 0x7c45c088a284a3 0x174c6b5845115d2)))) (q (q (q (w 0xbfc1a741f18a42 0x231c12842599252 0x1052128c521110e 0x16ba07fc3e301fe) (w 0x65c51942698bee 0x298213cc25b0a4a 0x117401d427b8b16 0x20c15982ac84fb)) (q (w 0x21c40818bf91416 0x9c42c6800313ee 0xa3e10b87d4850b 0x50a148c46308f6) (w 0x2fe4093807d0156 0x129c6cb81551aee 0x82c11e40ab86a2 0x2ac20e87d5042e))) (q (q (w 0x1f744e0844308a2 0x151424385f70116 0xc3ed87e10522 0x257c366420b850a) (w 0x9c4079428597f2 0x2fe4142800f055e 0x1d0c01942938b1a 0xc7410b8a4d08e2)) (q (w 0x114422481d30faa 0x12c15989c10886 0x1c078802f0052 0x22c2dc87dd0526) (w 0x1f6c3f084870bee 0x8f2017c58d0006 0x128405e87d504aa 0x1f740178029083a)))))) (q (q (q (q (q (w 0x1f6c2a2808302da 0x17f40b6820b0006 0x34fc0a5402f8b8e 0xce40fecc4f03fa) (w 0x169c07581990fb2 0x41c53c840102d2 0x12c1e18c5f0faa 0x1f942fb898b0fae)) (q (w 0xc3ed87dd005e 0x20c0b680070b1a 0x64a11ec7e1005f 0x5a42c080eb03fa) (w 0x12c2fe81070802 0x16ac15c85a90faa 0x1f6c3ee802f18be 0x5b4003858d0006))) (q (q (w 0x1f843eb83c30106 0x64e0018bf2805f 0x26c5f580d50295 0xb458780bd0132) (w 0x7f6041816d006e 0x150211cc23919cd 0xa40a584d508ba 0x8e412482eb1416)) (q (w 0x9543dd83b90fb2 0xb543f08083000e 0x55c05542398096 0x26c01480d50286) (w 0x7f411c8b4d017a 0x1f620abc16d0106 0xc7462681ff09aa 0x1f5401b8035028e)))) (q (q (q (w 0xf3c0e981550c2e 0x16a40ab849f079a 0x1f8411e85ab0572 0xbc24385f70116) (w 0x1c2c680030fb6 0x94a017c08302da 0x1f64269857b0b02 0xb7c0728129189a)) (q (w 0x3c401b80350096 0x35430b8155028e 0xf341e78cb90fc2 0x1f54041816d000e) (w 0x55e1ac843c806f 0x1f520e9c8190095 0x6543c04239800a 0x15ac25e81e2847b))) (q (q (w 0x22fc39e861d0ada 0x130a149c0eb0e66 0x1ea150c5250de6 0xe7a151c0bb169a) (w 0x21c4ea80b300a2 0xc7420140519296 0x1e0433c87d08167 0x7162c581c50096)) (q (w 0x2aac223856f10d5 0x185444186890512 0x18c43178637120a 0x1f52153c16905aa) (w 0x64e3f281c50326 0x5820e2caf90095 0x1852097c163025e 0x58e31882a7089e))))) (q (q (q (q (w 0x1f844ce83c313c9 0xaa64f1804a854f 0x11ec4d98d971aed 0x4ce09981588567) (w 0x4cc0a3847d1215 0x1b3406680cf1452 0xa60b880b50052 0x5c405e82370491)) (q (w 0x13409940cd8276 0x79c09d81710052 0x4a43ec4029819a 0x2bbc3f28c4d15e6) (w 0x1b34170804b191e 0x57c04b809917f6 0xf343f08d7708ee 0x1e7409e8029079e))) (q (q (w 0x8bc548402982e2 0x5ac1de8344819b 0x4ce14d804a819f 0x12a09ec8710095) (w 0xae402541e78532 0x92614e804a846f 0x3ca14cc29f0095 0x3c402540f384fe)) (q (w 0x3be077804a81e3 0x12a0d3c1a70095 0x9c4025429b856e 0x9ce139804a84e3) (w 0x12a0d4c1a90095 0x6cc02541af835e 0xa7613f82c28367 0x12a0dac27f0369)))) (q (q (q (w 0x243c025429f85ce 0xae613f89c0856f 0x12a15ec98b0095 0x2aec02542bf93ee) (w 0xb16568804a8587 0x12a163cac30095 0x2c5402542c9958e 0xb763a0804a8597)) (q (w 0x12a171c5a30095 0x2fec02542e78c52 0xbde4fa804a85d7 0x12a17dcc110095) (w 0xd84025430392ca 0xc2e13f8d888613 0x12a188cadb0095 0x9fc6c543299b0a))) (q (q (w 0xd2e47f804a868b 0x12a1a7ccef0095 0x35c4025435591d6 0xd86350804a86af) (w 0x12a0dcc1b90095 0x26e402543699282 0xdfe5a5804a86db 0x12a0d0c1a10095)) (q (w 0x2c025427584ea 0xe16388804a8017 0x12a1d1c43f0095 0x3b4025423b8476) (w 0x9fe13f8c2281db 0x285a025c1830095 0x206a0c1c021003e 0x1ce43908731113a))))))) (q (q (q (q (q (q (w 0xe4451f89b6874f 0xe4451f83428753 0xeb61d384728757 0x1cf432c859700e1) (w 0x1ce4390873b135e 0x33a401940718b32 0x16e439988871ad6 0x40c07e86e68067)) (q (w 0xec63458180875f 0x33a42ad87df12ed 0x1c8439988871b46 0x1cc444e88cb0e72) (w 0xefe2dc859b07ba 0x36009800d06f1 0x15a414488b903e1 0x1c743808907032e))) (q (q (w 0x138a0f8c2d504a2 0x2d7432481150082 0x1d3c30e8d230cbe 0x3ac29081f117b2) (w 0x18c448381970966 0x10616a82510e02 0x5cc123824d0175 0x25405340bb835a)) (q (w 0x14a46b48d28812b 0x65c48340a78a42 0x221c0a8411585b2 0x1e45a14151920a) (w 0x1e6401880b101e 0x12520f8c123059d 0x244072425182d2 0xb66005824a81cb)))) (q (q (q (w 0x9c414d829f03a5 0xf4e2bc813286f3 0xf9e48288bf0ee5 0x17445ec83750a5d) (w 0x97c68a43e985aa 0xfee5b888f687d7 0x20c2201c0611645 0x101e16882d519f6)) (q (w 0x15144f78add15b1 0x103637c84c48813 0xad221ec9551011 0x16458e404d809a) (w 0x10fe035853880b3 0x113c223822b07f5 0x24dc5ec81690e56 0x1cc444e85b905aa))) (q (q (w 0xfee2ce873b118a 0x110623384470921 0x187465a874f1359 0x2b5c3b144838b72) (w 0xe7c13d4025804a 0xacc2538d77020a 0x1ee43c0847b1b2e 0x1d8c20e858b02e6)) (q (w 0x166462587d50fc6 0x246c2a284d7042e 0x1f5c3ac87210eae 0x1d544438937089a) (w 0x9c43e842b38cfe 0xb4416a899703ce 0x246c2cd87e30566 0x3b21cfc67f0eae))))) (q (q (q (q (w 0xa443c044858b1a 0x1ee41b18d7701b6 0x312c3ea87630b16 0x15141cf81a1042e) (w 0xacc16a87590e42 0x1f8c2e381930fae 0x19fc3ab891b0b36 0xa4420e828e8523)) (q (w 0x1f8c0c987d719fa 0x1d5c48d85c70b36 0x1534138428f8cfe 0x1f44024821919a6) (w 0x4fc0dd87810ad2 0x2274286872114a2 0x1cc439c861d123e 0xa463ee859b0e7a))) (q (q (w 0x1f5c1e1825b1871 0xf14024841d19a6 0x1f7448f850d027e 0x29442b282910fc6) (w 0x15143e88781020e 0x8bc2ad42b38faa 0xa1e169825b050e 0xbb41fa8c690ab5)) (q (w 0x359c144828b004e 0x1c4c31f80eb050e 0x1c6c143839b0cbe 0x714159866f0d62) (w 0x15a42b387d1020e 0x15143ee8a510f02 0x3943ea82910fc6 0xa1e0248cd2804f)))) (q (q (q (w 0x1f742b2822109be 0x33d46b342218a8a 0x197c31f80eb03c6 0x1f741e2856b0ada) (w 0x71407287d50976 0xf0c0b48caa83c7 0xa443f1841d0fae 0x151411081e30faa)) (q (w 0x18743ea82910fc6 0x1c0c3aa88bf0eba 0xa3c07280270eae 0x39410f41e38976) (w 0xa320f1c28f03c6 0x1e0408381c501d6 0x96c2ad822f0462 0xa443f1854503c6))) (q (q (w 0x1c843ae861d0faa 0xa3c07280270eb2 0x78e3f087d10976 0x87e47b8ae91265) (w 0x29a2110c1050f01 0x3ac12c428f81d6 0x74212cc88705aa 0xcc10f85cb163e)) (q (w 0x232c3a884350a92 0x221c45f873d0c3a 0x1664398889d0e66 0x34cc5b141d181d6) (w 0x16f4353826d05de 0xa46075873307b2 0x23dc2298c0307e1 0x22fc32f866d0522)))))) (q (q (q (q (q (w 0x198435480eb0e66 0xa46398889d05a6 0xd1c18083bd1799 0xb4c33086930522) (w 0xa4639d89af000a 0xa2413586190f01 0x3ac0e8829d0522 0x163c25d87dd0016)) (q (w 0x166439e861d0472 0x121c3ed80030fc6 0x24e4294821e83a3 0x1f840e887d08523) (w 0x3c40a541d183c6 0x204c3eb414b8106 0xc3f187e103a2 0x1f420e8c1e30fb6))) (q (q (w 0x108c21941e38016 0x1e7426684cf0072 0x7443c084b708c6 0x30521a3c003090e) (w 0xd1c28f87e10be6 0x7442ce87390e42 0xca1a3c0030fc6 0x35da019c599023e)) (q (w 0x14dc29a822312f6 0x47e2c784b70f3a 0x5e408f80330fc9 0x1f743f087d10016) (w 0xcac18b80030fc6 0x147c2c784b709e6 0xf1c02f8b6c8067 0x1cec4d7833d0682)))) (q (q (q (w 0x91c12687e10b3e 0x342c00187e303aa 0x47e279831709ea 0x1ccc30e88bf142d) (w 0x2c2cc80eb0e7a 0x61c01c80cb023e 0x133426782ff1b9a 0x12dc00187e30066)) (q (w 0x187412c40338b1e 0x167401cc73d0e66 0xf22065c0030fc6 0x2ff400d86651b32) (w 0x9fc1c783bd14f6 0x147c29a85590ab6 0x18743f284bb0fba 0x10b439c87210e7a))) (q (q (w 0x167439988bf01d6 0xbfc0c38a16823f 0x5e607584cd099e 0x22fc39e861d023e) (w 0x32c3f0859d0e66 0xc3f184b703a2 0x78c0198543068e 0x32e27682aa8067)) (q (w 0x163c0658a870835 0x132401981d108c6 0x1f440058003053a 0xb4c0b4806e8067) (w 0x1be083825b038a 0x1bc47b81690da1 0x1f742ac8725118a 0xf9c0e2406f8786))))) (q (q (q (q (w 0x1b7c19082ed0876 0xc044ce82a717de 0x19841cd838709f6 0x171c1e185450fba) (w 0x335a065c1690326 0x32c12d8231184e 0x1f6c2a2806f02d2 0xfda037c7d1020e)) (q (w 0x112c18086d100fe 0x1c8460a88851952 0x1ce445f89af118a 0x1f8c2ce87330e76) (w 0x119c236878100de 0x1fe3ed85450786 0x15842ac822b041d 0x22bc23983bd0dae))) (q (q (w 0x1c842a283f90fba 0x1f42065c5990e72 0x5c4258887706ee 0xf1c19b876309be) (w 0x37c48f84630f3a 0x19ec17f8781085a 0x7442138733117e 0x15143f185990e62)) (q (w 0x87a08fc0330fb6 0x1564115838705da 0x32c1a4811f0ac2 0x1fc3eb85450fba) (w 0x1ce439084bb03a2 0xcc3ed87e30b32 0x156428f84cc8197 0xe641db82ff0962)))) (q (q (q (w 0x26bc39080cb0a36 0x1cc439d8739123e 0x7443f185090b32 0x32e01987db0a8a) (w 0x107413d83630669 0x6543e8411f8b16 0x36720eac545123e 0x1c6c625876302e2)) (q (w 0x1e0408f8d7703aa 0x1f6c2a284630716 0x73a0eac58b083a 0x5c421284a70f72) (w 0xfe4231878108e6 0x8ac10786d70fae 0x312c2b085590ec6 0x73e3eb841d0fba))) (q (q (w 0x1c6c48f823d0fa1 0x78e2c5841d0a8a 0x73c3b183b31831 0x10740ea81e31896) (w 0x12ec03f87d70196 0x1f6c2a281d108c6 0x21b464640338066 0x1fe2be8411094a)) (q (w 0x652019c0330fc1 0xcc11c40cb8b26 0x21c0148146832b 0x2fe46bb8439024e) (w 0xd4405580db0626 0x5bc3ce84a9005e 0x10e407982f68157 0xa145fc820b001e))))))))) (q (q (q (q (q (q (q (q (w 0x2ac3ce85ab005e 0x5bc00187db004a 0x64c3eb87d50f02 0x6543f1803305be) (w 0x50a007c1d108c6 0x49c04381470052 0x2fe41898d770872 0x12ac01b83cf079a)) (q (w 0x1f6c3ce8025001e 0x1f5c3c0816f0006 0x6543f182df0326 0x74423180330faa) (w 0x1f42007c7d10fc2 0x6543f1800f0b1a 0x965898c4a801f 0xa6001835f023d))) (q (q (w 0xbe082809f02c1 0xb8a019c49d08f2 0xbac36681b31716 0x35dc3c082cb0066) (w 0x1f9415c845d08ae 0x1f54007844308be 0x103a019c7e3000a 0x1f7406f82eb007a)) (q (w 0xf8c080841a806f 0xb2c3c0403d8b26 0x2e2c17181b30d9a 0x1f8c00784430572) (w 0xcb41108412813f 0x22fc01b8033013e 0x1f5423c85990e66 0x35dc1c587e3000a)))) (q (q (q (w 0x1f9415c845d08ae 0xce007844308be 0x1f9415c82e70fa1 0xde007844308be) (w 0x8dc17d82850f01 0x1f9415c858d04e2 0xdc007844308be 0x1c2a019c0330fa2)) (q (w 0x221c0b48ae1183e 0x16741188733117e 0x12ec3ee8aaf0cfa 0x64c3f1800f0886) (w 0xde01987d70b8e 0x9c233806f0f01 0x16643f180030fb6 0x1b74370889d1236))) (q (q (w 0xe2c12880e50faa 0x1f9422c84611aee 0x3c22184bb006e 0x1f8401987d70786) (w 0x9e4f48248801f 0x15142b38b251b75 0xde06f82488067 0x11b458082a111ed)) (q (w 0x2274159872108ce 0x12cc3ee86dd0dc6 0x1be2a2800f0fb2 0x110c22f87370fc9) (w 0x1a3a04fc00f0fb2 0xfdc1f980a5069a 0x2c8433080df0d52 0x41c1bb8211044a))))) (q (q (q (q (w 0x1f743e8878108f6 0x30243b188bf0f3a 0x121c39d89af060a 0x16843998887013e) (w 0x163c2e3800f0fb2 0x26ac2ed409f8fb6 0x1ccc44385210b72 0x66c01181f4814b)) (q (w 0x1304263856b0526 0x8e399887b117e 0x109c3eb82b3013d 0xc141fc867b1652) (w 0x1cc444e8733117e 0x1f642d080a50fca 0x8a055c7dd001e 0x1f742d088d11ad2))) (q (q (w 0x29ea011c00f0fb2 0x5fc2b180db8786 0x1ce4390852504b6 0x2f243eb411f8b42) (w 0x1584159809f05e2 0x8c2a483b70a36 0xc141fc80ab023e 0x23144d78731113a)) (q (w 0x1f9439c87210e76 0x3c3ec85a1014a 0x21ec03740238fba 0x34b4249406f8dbe) (w 0x21f4291852500de 0x1f741e181690a8a 0x1f6c259830507f2 0x1f8c00780030fb2)))) (q (q (q (w 0x3b43e8406f8046 0x162c03787d7083a 0x1f8c00780030a0e 0x4a43f2406f8046) (w 0x162c3ec841d04d2 0x1f8c00780030a0e 0x662011c06f0046 0x1f643ee809f81d6)) (q (w 0x1bc01187d7001e 0xe4450e40238fc2 0x34cc63f406f947e 0xfbc1a08bd101c6) (w 0x22fc34d8705150a 0xf5c07286bf0d86 0x213a055c31d0966 0xe341a9864d1aea))) (q (q (w 0x2d6c2dc846f08e2 0xc7405583fd193e 0xf5c07287dd060a 0x1f8c00187db0966) (w 0x1f6401187d5000a 0x1154054400f801e 0x2a61c580168047 0x110c22d8455081e)) (q (w 0x3b623e82028157 0x1fa08fcb8f1085 0x15f42b98479141e 0x5ee0bd8a8e82ff) (w 0x26fc182840d0d6d 0xd2c0e9881e8327 0x9c43e48911035a 0x8ea0cac29b18da)))))) (q (q (q (q (q (w 0x6560ca8abd01e2 0x151433f83dd196d 0x221c4d58731113a 0x318a0ccc5b90e66) (w 0x3a0cdc109039a 0x16ec1ce41cd869e 0x34c30d8cc6839f 0xa342b6826d031e)) (q (w 0x143ff40d38512 0x123c1d782ae83a3 0x8dc2c682710552 0x11c31541d5853e) (w 0x47457b836c83c7 0x1a2c31c8659161a 0x97c1e18073160e 0xec4393420382d2))) (q (q (w 0x82e12f8c510e46 0x20b42c68203001d 0x97c1e18bee8407 0x20b42a28169001e) (w 0x1c8a107c003104e 0x15140b4825f0786 0x8860018827001e 0xdc4115c94d1a35)) (q (w 0x1224628820b0e3e 0x3c414820f0442 0x209c416854502d2 0x281431a420b8006) (w 0x36dc522811d09ba 0x83e0b4825f00e6 0x80e101820b046d 0x2a44393863912dd)))) (q (q (q (w 0x34a105c003104e 0x1a0c48f89051732 0x209c4148b0d0d02 0x82a110c0eb0006) (w 0x3ac11084070a3e 0x17dc007882d04be 0x82e0ea82031046 0x10e46338cb9075d)) (q (w 0x26410887ad0956 0x7cc026807a8443 0xe2405a80b903fa 0x14d404483cf19ca) (w 0x2641108477002e 0x163400187ad0d9e 0x1dac3c4845f01da 0x17dc105816502ce))) (q (q (w 0xc52026c2031046 0xf3c28f838903fa 0x55c00b8a330112 0x3b40268825199a) (w 0x1dac3c4845f0a8a 0x754105816502ce 0x209c10188230bee 0x20b4007825f0006)) (q (w 0xaa41d7404d8ffe 0x1ee3ff8789038a 0x1ea097c053025d 0x3ac46f407b853e) (w 0x244415680f504d6 0x1ffc2c682bb0386 0x1343d6816905c2 0x2a3a0abc2d100f6))))) (q (q (q (q (w 0x1a143808ad9050e 0x1ffc6d7882504f2 0x20a40ab88230bee 0x20b42a2804d03b6) (w 0xb4403d8003104e 0x107c641882482af 0x20a43ff8487013e 0x27e03d882d009a)) (q (w 0x75604f845f1045 0x743808cd315b1 0x20a40a4806303aa 0x151413c815703b6) (w 0x36bc412830501d6 0x1ffc02688230bee 0xc413807b013e 0xdec5df407b905a))) (q (q (w 0x17b400b8c990706 0x1e246ca845f01da 0x1ec0b281670ed6 0x36bc48e85bf0b82) (w 0x27c41185f70ffe 0x1363d6804d02ae 0xe84140803b002d 0x108427e876b0f12)) (q (w 0x594026816902ce 0x27e1e3842a80f7 0x13042b58ae50a7d 0x21ec45f8825060a) (w 0x2aa41e186c08293 0xfcc1798aa107b2 0x171c075892907ee 0x22fc2ec851f1052)))) (q (q (q (w 0x166439c87210e66 0x134417807b105a 0xad42128bda82af 0xcbc5cc81bb11ee) (w 0x16446808587001e 0x150c19d87bd096e 0x20a42ad85631522 0xbc43ff828904d6)) (q (w 0xbbc144856919d2 0x1c8439e861d0cb2 0x13441785990e72 0x27c3b581490602) (w 0x166439987390e42 0x1764026882f105a 0x59428f807b0bc6 0x3a03dc0eb02ae))) (q (q (w 0x303400741498352 0x75662f880482af 0x336a0f9c207001d 0xe6a0fec48108fe) (w 0x80e68c82f504ae 0x1584103c36f070d 0x247c56c82ed1522 0xc413420b8a8a)) (q (w 0xab40e181ac8443 0x8c614d827119e6 0x1e2a11cc0991959 0x8f6083823b82d2) (w 0x9463b580050ef1 0x4f212cc58d0279 0x1e1c24781090b26 0x9ae3cc8369057a))))))) (q (q (q (q (q (q (w 0x1e5213dc1090279 0xb143c68791014a 0x4f4080878701e2 0x142ce878904f6) (w 0x1e2213dc26b04e2 0x9ee13d8593000a 0xac018888904a1 0x3f400286e702ce)) (q (w 0x9fe2cb81650206 0x6ec2cd82f11479 0xa0648882ab001e 0x61c1408b5504fd) (w 0xd5c0ee82d1035a 0x9ec15b835507a6 0x141d7427f8b26 0xa1600286e68503))) (q (q (w 0x4c09883cf1669 0x94c027835b02b2 0x4e04b85770ae6 0xa140b382510556) (w 0x9fc07880ef0502 0x9ec2cb81650b26 0xb0c0a98140809f 0x289c41641318106)) (q (w 0x16e409e813105a2 0xb1415e882503ba 0x4f20a0c27101e2 0x1ccc4438141075e) (w 0x59412880050b3a 0x59c027827b0b2e 0x54e083813c8283 0x13e13d804f0282)))) (q (q (q (w 0x54a0a0c1690ed9 0x54e027823b0b26 0x5a413dc0051045 0x20f2027c04f02a6) (w 0x54e0278169038a 0x6b40158bf70559 0x3c40f381330106 0x1ec441e86ef0b1a)) (q (w 0x59c0a0815302d2 0x13c0b282710476 0xf3c06a81548057 0x2640788b4d079a) (w 0x40c12382cf02a7 0xb7405a415581fa 0x65407882c50106 0x16341298abd1532))) (q (q (w 0x5541568b590ae6 0x4c20aac2710132 0x40c0d682cf01e2 0x4c60aa801101fa) (w 0xc3c78c7b001d 0x5f413881e701be 0x1e1c084878907ae 0x1e4407a82a90696)) (q (w 0x59401581310f2e 0xecc2fd4155809e 0x1e2415180730f2a 0x1e3c07a87870202) (w 0x32e20bec00f0006 0x5f45a68a570052 0xab41188247049a 0x9c40aa81ad05ce))))) (q (q (q (q (w 0x4c43cb858d0efe 0x4c602781650056 0xafc3b781870d79 0x643b880f1058a) (w 0x40c07e80030ed6 0x59c55b8779020e 0x13c13880f50262 0x59c0e287788033)) (q (w 0x712078c019009e 0x54c40f41318032 0x15dc0eb8c0b0a32 0x4f418882ab032a) (w 0x2ec1aa41538342 0x4f4155842f0026 0x54c04b807d1532 0x3c409887970f92))) (q (q (w 0x594027802b0032 0x318c11c81608027 0x20b43bb847b020e 0x4bc63140198122) (w 0x35a015c10308f6 0xac027c0dd000a 0x3c13881b90342 0x15ec284889a8057)) (q (w 0xac4d8800b035e 0x8dc14d81650422 0x34ea015c45f0026 0x2e743988535113a) (w 0x118c23b80050b3a 0x3741ad84390a8a 0x40c14f845f04a2 0x13c13882f90dda)))) (q (q (q (w 0x3c13882f90032 0x51401881f08033 0xa7c0d0838505c6 0x66c36a403188be) (w 0xc4081801908f6 0xa6c0b2802b04e2 0x440b38013046e 0x41c0938be08033)) (q (w 0xc669e82188057 0x8dc23b802b1881 0xf3c5db84208057 0x35401580170076) (w 0x8d4171402b846e 0x4d421080b906ee 0x57c2568139026e 0x11f404d80ed079a))) (q (q (w 0x4414d81650056 0x4c11b80190bf2 0x1dc4005876e8057 0x34d426e84bf0077) (w 0x13e4db8d1b18a2 0x232c17785531b45 0x13c1d984ab08c6 0x59406a814f17ae)) (q (w 0x227439e86590bf2 0x1c8439d89af0e62 0x643bd859b0e72 0x1de43bb829b001e) (w 0x4c11b81670056 0xecc1778b04809f 0x148401d40b982ca 0x2e46288d350a8a)))))) (q (q (q (q (q (w 0x1ce4390804f08fa 0x1de43bb877b0b36 0x8dc00c85f90056 0x59c009829b001e) (w 0x1401888228033 0x196414d800f04e2 0x6441e859b0e7a 0xbc40b48013046e)) (q (w 0x87c1c88b388033 0x1cc444e879105de 0x221c106873b135e 0x166c39987af0b72) (w 0x1144617870a8057 0xbbc1788aaf1b46 0x1e4414d800f0056 0x1e5c2cd873d0cb2))) (q (q (w 0xae00c8013046e 0xa42018c18705c5 0x1e3c54882ef0a4e 0xe9c052878d0016) (w 0x221c390802b04be 0x3c2cd87330e72 0x643cb87910536 0x2a8a015c013046e)) (q (w 0xee2c9825f072e 0x4b43dd8aeb0569 0xe140a380ef0342 0x1e52027c29f04e2) (w 0x167439e86590076 0xa7c048814b0f12 0x2adc01587991942 0x3c00c823b0f2e)))) (q (q (q (w 0x594009829b046e 0x37c018401384e2 0x3c12f87a91632 0x9ac39e829b0cb2) (w 0x1ee420e87970b32 0x1e6414f845f0026 0x1643c3401982e6 0x311c1f0812b0836)) (q (w 0xe5c2c9827108ea 0xa7c22f81730296 0xa6c3d1402b8f32 0x2241c2804f0342) (w 0xe5c00c802b001a 0x164c13881730296 0x363cc845f053e 0x1e8c1bc83690f0d))) (q (q (w 0x2cca00cc2710536 0x8dc3cb8b65172a 0x64007806d04d6 0x9c4006875f04c6) (w 0x362c987990026 0xde4015c3970279 0x74c01540318b26 0xc40078ba705a2)) (q (w 0xae2c9801304e2 0x2c1c31c8b7904b1 0xc6009825f0786 0x1e5c0188019001d) (w 0x8b410540198056 0x1c84398865903ca 0x97c2d0873d0e72 0x45c0d980368057))))) (q (q (q (q (w 0x6ec63180f5072e 0xb4439e86390056 0xb643c78ba70b42 0x8dc00787970496) (w 0x343c580190536 0x1e64009827107f2 0x363ca8799091e 0x5a400cc1810925)) (q (w 0x231439e868b0786 0x182a015c5990e76 0x28642b3806300d2 0x227439988bf07e6) (w 0x166439d89af0e62 0x112c403802a8063 0x284c024865a8057 0x3294007807313e6))) (q (q (w 0x275c18283070652 0x19343488bcd05fe 0x13ec35288050c8a 0x30542b185490a8a) (w 0x112c00283c3100e 0x3642844037888a 0x2bcc26681a90366 0x15f42bd82ff13ae)) (q (w 0x147c01b403b8bd6 0x203400287ff0076 0x2f245b540378886 0xc403180690226) (w 0x1e1416580371432 0x2314390802b053e 0x1cec39c8659135e 0x11145d585990e7a)))) (q (q (q (w 0x201c2118ae10896 0x203400287ff090e 0xc634b8bdc8057 0xde5b8844111ed) (w 0x7201dc1690f51 0x41c1d7401d860a 0x16623d81fc809f 0x392036c1670281)) (q (w 0x90c07240a59262 0x2ee0b880ec8173 0x1c2a062c0c501c9 0x14444a440d58a1e) (w 0x3b6287861e81b3 0x542078c4690631 0x143c053411385aa 0x43e235810e814f))) (q (q (w 0x60a095c44d0795 0x15cc03f412d81d2 0x8242e4828280ff 0x3c08684b31156) (w 0x1b0c382869b03be 0x131445b84bb023e 0xf5c64f86bf10f6 0x3a086c30501ca)) (q (w 0x1414007411f84ce 0x4c6280800e825f 0x3a09ac2bb001d 0x1dc007413784ca) (w 0x1d603a800e80ef 0x3a09cc1a7001d 0x70c00741418536 0x53e0e5800e828b)))))))) (q (q (q (q (q (w 0x3a0a8c1c9001d 0x6ac0074153834a 0x57e0e3800e82ab 0x75a007c24f001d) (w 0x76c0da417d83b6 0x6560ed82c08307 0x14220cdc1db0a15 0x76c28341a583b6)) (q (w 0x6a60ed829c834f 0x13420b1c2d502c5 0x3443b741ab8292 0x1dc05e40d18f1a) (w 0x1832042c085023e 0x18aa0d7c43b1b52 0x474136803f003e 0x3ac100828d0512))) (q (q (w 0x18e404882d1053e 0xc42641b38c3a 0x11b427d41b590b6 0x33520dcc4950926) (w 0x70e41e88631376 0x4fe3ad8707027d 0x2efa0e3c09702f9 0x57c55a41c9826e)) (q (w 0x5445ef82948397 0x1f2c022868683af 0x2cfc46a811904da 0x21ec30e86390322) (w 0x19644e580730e66 0x9b414541db8e7a 0x11c08c41df81c2 0x2e9c41d40438086)))) (q (q (q (w 0x1065328040808f 0x247c44e80330e51 0x118c0dd89f883cf 0x247c44e88450556) (w 0x252c0b041f18a8a 0x193c0f441fd8826 0x6445b48d648417 0x8e608381c48463)) (q (w 0x88a105c50d0415 0x5241814243828a 0x93e1ba80d4848f 0x9460a8813114bd) (w 0xa3212cc0751749 0x25c43fa4265942a 0x24f2133c0f9064e 0x71a033c067031e))) (q (q (w 0x47c12241c78132 0x133a135c153010e 0x202a13fc53702a6 0xa06400802b8056) (w 0x5040af81090745 0xa0e11485168213 0x2d604180770169 0xa160ce863f0e19)) (q (w 0x2382145c30d10bd 0x5bc3af42958852 0xcec1f9429b82e6 0xa1614283e8853b) (w 0x158a135c53704d5 0x266b58aa90012 0x133c17f8583004d 0x28040fc402789aa))))) (q (q (q (q (w 0x7e622688bf110e 0xe94122837b07a1 0x36a122c087017a 0x36e0fa83f707b2) (w 0x2f202bc30500ad 0x2f60b68087023e 0x53c03a810500b9 0x95440a405d8662)) (q (w 0x5f20a7c55b0ab2 0x1e4c397424d849a 0x23245368d6a8543 0x21e2151c887117e) (w 0x68413a42a7858e 0x9ce139894284eb 0x26dc2b0819b19d5 0x9841e380711492))) (q (q (w 0x26bc39e86590b2e 0x166c39c87210e76 0xd0c1ca8c5080e3 0x9320cdc073076e) (w 0x4c586405380a6 0x1cf4345837305ae 0x173c22880d4849b 0x19465d40d58ba2)) (q (w 0x95c16b872a80cb 0x1d403b82ce84c3 0x1de0288d1080eb 0xace60a83750301) (w 0x18fc699808f03bd 0x4b42368ba1087a 0xcec67c408f80c6 0xad624983b5025b)))) (q (q (q (w 0xade30380c11acd 0xfe445280a3011d 0x1b4439988bf0c3a 0x168439e873b118a) (w 0xad2047c0eb16c6 0x1a4031808f16a2 0x22fc07586d116c6 0x2314398889d0e66)) (q (w 0x23e0b485a10e76 0xdda04ec09d0be9 0x2bac0be42b58902 0xee075803a8573) (w 0x14dc4b482b5002d 0x1d8215ac0110a6a 0xba42f342bb81ea 0x4420c42c18afa))) (q (w 0x5f402d8d108587 0x5f610184fa80b7 0xeec246820306a5 0x1941a1420388ce) (w 0x15945c84065867a 0xb1e329854b0636 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,224853684822022),(1,2040039),(2,991319),(4,7708226876019855663210327116742700),(5,127008962437172),(6,100615918157876),(7,136901613223976),(8,163),(9,12281348129),(10,9445872500154570506385),(11,14631420108),(12,7140200496266596183355417923330080),(14,15385737618081358585909),(17,1139534415615606897),(18,154488967905297),(19,841870561897736527933711548468),(20,136904298946775),(21,16644489313),(23,8191322756457117769863),(24,1873554075673985065),(25,945894397951657019323762663507),(27,7748752016166028355607417730727968),(28,1697984618236452917),(29,66526963474473),(30,999917328065290387),(32,37783101304556012196765728),(33,153936392781831),(35,8264686333357375954976),(37,15385413288532263084084),(38,139104932773974),(39,824246153117728854),(40,8486398587000874860689),(41,126455045546025),(42,138555177050236),(43,1878069771674361909),(44,1004420928095117408),(45,4665503919204838167401599687974953),(46,8523364123394603802664),(50,812120705626203512130515574802),(51,2213848006016427524101),(53,114860939934234693262360653),(54,15033565217),(55,1720443785253085252),(56,1040398041959702545),(58,80274080735272),(59,38219808106126034267362915141748514961),(60,9298185933927125581892),(61,76473302838225805165109281),(62,8302021208908934291598),(63,5192918373956085552022920720220375),(64,4169441597750438977577),(66,7674624745369370665000),(69,138555176222816),(70,62129319895057),(71,968340446848131112),(72,2072663),(73,6778429481),(74,45198254947808023256598462290213347336),(78,115463779462994130882535444),(79,202317723697169),(80,4990047236500344360728703983157407),(81,876630),(82,6510272582),(83,4612194985112154447876),(84,14631403599),(85,102768029733176196190076934),(86,3726611635445726216212),(87,68727060865116),(88,1441255792191021088),(89,15238334719805694337064),(90,7674566190327676313640),(91,9445746396616225120401),(92,53332152680468),(93,9445746396615620681873),(94,7674624744819614875688),(97,114861530230045053041614881),(98,229256362385485),(101,886432171481282703125365244007),(102,13577312601636193280037),(103,114860054490519156277485576),(104,125354191388688),(105,7261865241211832325334428771754004),(106,114852565098908932886724652),(107,125358687567913),(108,4132570628150711140428),(109,841836707583908238185453879316),(110,139104865665144),(114,1015895),(118,33853944789827131569438764),(119,10000425012),(120,436896997912608776),(121,81923415244853),(127,9076798002144061153427),(132,968374534258720808),(133,138553498976309),(134,56631627538454),(135,1932102520768487445),(136,1873559574641500228),(137,1878069771338424340),(138,4612194981816908029997),(143,97318390079528),(144,1022623705040790194349924319251),(148,68727060865077),(149,37783064411062365877551120),(150,6896281733013522326316650929897476),(151,136904835899432),(152,128108608659496),(153,828760198978109492),(154,136901614297128),(155,97318524297256),(156,90718635196456),(158,1107986675685048372),(159,1927602769834524742),(160,101717106917416),(162,100617059360808),(164,125905154768936),(165,8117414157132810461236),(166,940945655644529074519124312109),(167,911172231297010827590720405612),(168,127005875298344),(169,125905692565544),(170,125905155432488),(171,9187586560124268249128),(173,68010268423846432108322958),(175,100616522227752),(177,695760084921420339375214338068),(181,1711436586065436741),(186,180875837341716),(187,3579091739244912443412),(188,102770058924569955711860789),(189,4501514517374651056198),(190,792313665255950391558078275616),(191,633901168511321263677648855247),(192,792315781208194134231807860768),(193,774709854475821097),(194,175929444237329),(197,4612122892333005996037),(201,463926293130674196),(202,136351858475049),(204,13909408043659944583255),(205,1657504990363246633),(206,10773348923201055662084),(207,10773348927599370608644),(208,10000318516),(209,4612235519711112740941),(210,136355080093737),(211,128108541542441),(212,136351857418281),(213,8560320698773867495464),(214,103915527094324),(215,1824144772235837444),(216,34155954870293304623628320),(217,238061247504416),(218,8053940326),(219,154486887186452),(220,15054128489496455020576),(223,161630893957126),(224,224856973303814),(225,911200342622724495456420692009),(226,136901479809076),(227,8486254462465070981161),(228,62870599701049876713406504),(229,74960190042159091649806376),(230,1031427681042202664),(231,208915598630972),(232,14362787961),(233,846777896961876020),(234,1035927977437438039),(235,124830114099735459160317992),(236,4169401057655667466281),(237,113945169663315128516681748),(238,16913186940),(239,169328347742227),(240,812187196989062725698027372621),(241,387348602160300036),(243,8377244298097395200828419550756914),(246,33249260523574189116170278),(247,1076457079575937169),(248,1022603762376912011684035305575),(249,8560118003803140194344),(250,186923755388948),(251,138545982087221),(252,1878069770600284180),(253,1031444175261311109),(254,69521425955105632337256598),(255,563012082741321798),(256,153935184920598),(257,792313665255959400408278278185),(258,6896281739663130698927534067867652),(259,558506283889205292),(260,195720318345317),(261,34155954856757214356750344),(262,1711436586065633325),(263,508963389251592212),(265,153934379515921),(266,16980353230),(267,62129319952471),(268,968374537145335967),(269,1139547610023682263),(270,7139715223469075539847342918565920),(271,37783396452447445976580140),(272,136903559790678),(273,102266259734690),(275,13578406981846893895725),(277,231452566913065),(280,3800484175735437991956),(281,2535563674273743309077527222550536),(283,136901614297140),(284,1121514516997464116),(285,15033679905),(286,1008924526313136161),(287,9076843046387410378918),(289,6863013048720970498088),(290,554653963607405377578008191112),(291,8449437548705657290792),(292,846774597487591476),(293,1026874047126208553),(294,13909669259035871125545),(295,504463088360857644),(296,1040457421293019176),(297,1126023616599310495),(300,53198639737299335484858408),(304,563016476895027232),(306,2213847999418082689032),(307,3800421137434477232135),(308,9335174032859749687512),(309,9335083928977404993576),(311,1387164214124453908),(312,12282388532),(313,9076816018191838306356),(314,8449455563652983562292),(316,4169459613248996679725),(317,123159664599136),(318,1153045214162165905),(319,9335097462319832473640),(320,16644833462),(321,1657386790648520749),(322,63140865403075183619903355176106631172),(323,477420596117176359),(325,208924121587765),(327,18790916113),(328,940872213253372996959999721532),(329,207264720642101),(330,1860040528415645746),(331,188567720722440),(332,846777896022474804),(333,15100813328),(334,1531268958718689289),(335,16980090932),(336,983017482391682253460435156996),(337,15385616006044254707803),(339,70126146993212147130081332),(340,1121499673590276148),(341,101167352037526),(345,61150978456986996937792777346137628704),(346,76473302878758758077685905),(347,65969186995971582951074521176621498372),(348,569505617227557096896641204265),(349,153941761761321),(350,1139511873076502580),(351,1121496923536261172),(352,1153060608667181229),(353,77380587570814084632207510),(354,8449437545956878884916),(355,1720441585022017615),(356,1022418281489924148),(357,118208171499572),(358,1585320400987480096),(359,9798992004),(365,9335115471767049961634),(368,139100905914530),(370,968374535333134468),(381,1031425481684066356),(382,1612350795918622807),(388,6788964835605768577076),(389,123151745196053),(393,13691822212),(399,51682885238791),(402,563012082741321815),(409,66522601144340),(410,126457663250566),(412,124806919282838),(418,7516626965),(425,1837526928123871308),(426,1112492474402766900),(430,32040334447247783507435524),(432,9113736533432499208244),(434,1035927978242744407),(435,5132058759699407531524040141357188),(436,139100570148916),(437,161085299392611),(443,67103315912816914985115793),(446,508966138299416617),(447,1153058408301518900),(451,558506283889164332),(454,563017030409273421),(459,118209782145156),(461,27448393772),(467,1697925786579361840),(468,1720555385951739945),(469,1720555385951739912),(470,7647335016387280775536160260407344),(472,1072090230086690076359009935392),(476,4612194981816908087344),(479,4612231016112089563242),(494,13909408048608216727629),(498,1126021967399051411),(501,1657386792192319529),(509,14020088512500248354869),(511,188022797295635),(512,609136020532996765649718132870),(513,544961945942654983),(514,153935184920581),(516,55617339886212590898831461),(519,12544263402265765904390),(521,999917878962077846),(523,812120705626194500529724391430),(535,101167351799943),(536,126458199482470),(539,504464188006580268),(540,8191129076934062030993),(541,27179261958),(543,63478344985926691656131012606640635965),(562,126035128889808557638795308),(577,765084727379687581946692993077),(578,1121523865061089332),(581,68727597809758),(602,213861857525859),(604,9224480048822248685746),(621,34156213174251582665654304),(629,436896997912608790),(631,229256563753020),(635,235851082809364),(637,1837526928593756238),(638,139103255052384),(646,1860048775423967270),(654,180333128179791),(662,477437638547398662),(664,13429788193594314162220),(665,22542404452369),(670,125358687854692),(683,8560329705974398378119),(686,138001058816150),(696,1927607717301207090),(698,4612235513110284541984),(729,563012082741321825),(731,633901772789619457335120085040),(747,14906680648142779400245),(750,463918594938707988),(759,14056914439506230026321),(769,1819512527131058213),(770,216055242866692),(771,218254266122244),(772,563000534983155732),(774,222652312633348),(775,3318039),(776,224851335888900),(778,15385147558008749203476),(782,3547445),(785,3481873),(786,26106216492),(787,477410151226507282),(789,387322213545590788),(790,1715933587817988144),(795,3514649),(796,3547417),(797,3318043),(799,3252517),(800,7895751446385626710033),(802,3350821),(804,3252519),(805,1139547610023649464),(806,3350823),(809,1720442134777831503),(810,3481897),(812,3547433),(813,732948758531360015135107252228),(814,1387137824704438292),(815,26575978540),(816,27112849452),(817,544968543817842708),(821,1824016129241759820),(822,218259904036963),(831,1720443784716410974),(834,229254952878133),(837,3547457),(841,3318087),(845,3481929),(850,1783483732595425356),(851,1878068121400131634),(852,3318109),(853,3318111),(854,66524010586144),(866,188574432346206),(868,1711436584253612092),(872,193520556679200),(877,224858517356605),(886,139103657795686),(892,3481957),(894,3800466178930859606048),(895,4169441591702118301745),(898,3481959),(903,2990429),(907,1040432681274671254),(912,3481969),(913,34156213124710336557350944),(917,66524480405536),(919,762603102947862040826985103364),(922,563016477431955488),(923,1711436585461653596),(927,762603102947862040828394504198),(930,9664077865),(931,3579082725447983874068),(936,1711554783767044173),(944,153935184994326),(973,9187491976835109216406),(980,66523205206036),(981,1837528577726980174),(983,229256563826765),(991,9298203974172413665476),(993,110016271317446433922424869),(994,135805122830438),(997,262474420123940274566078980100),(1038,10920657159013529616391),(1045,1153058409375268966),(1052,67103352950426848959185046),(1058,945894395664112099661947134046),(1063,123625283092460846325055492),(1076,1540287703718486098),(1084,1044961022799282325),(1085,3416421),(1086,34156213174253781957345348),(1087,1771072098454196109320),(1088,3468379737510031573000),(1089,3383639),(1090,563012083143884878),(1091,3416445),(1093,563009333559541792),(1095,180871139328008),(1097,463918593932075030),(1099,28412966764657727915606036),(1102,3383679),(1104,4612194984565821636688),(1105,1612349146651205702),(1106,4464499408394571218964),(1107,2629753),(1108,544997683829129248),(1110,37783101313557161385992224),(1111,32040076422541273759072332),(1113,4501501003276764282912),(1114,1724931989905735712),(1119,3416405),(1121,4612122917624860950560),(1122,3514721),(1124,186925366075460),(1126,3449173),(1131,136349106503689),(1132,3579082725450399875092),(1133,3407993),(1134,111225750706035704868872240),(1138,4612163452220530589757),(1139,4612194981816908087334),(1140,841831266790481126005603401748),(1145,4612194985664729186352),(1146,62128246087728),(1147,477431043759636524),(1148,36876406926329292692013126),(1149,66525017374773),(1152,1657386790648389669),(1153,202865264607273),(1154,3416373),(1166,1139548161390158012),(1167,3383655),(1172,1878038432035807252),(1178,37783433282875301464145940),(1179,208915598639164),(1181,8389361717),(1189,15436669071),(1190,3449161),(1192,3579082725450534092808),(1193,3579091732649788833800),(1195,1711498158918287452),(1200,1333127614860410897),(1204,139102919516319),(1205,9335097462319832735908),(1206,2695449),(1207,153934379614228),(1214,3121495),(1217,153934379614230),(1218,186925366157403),(1224,414376247842488340),(1228,125356540403821),(1230,193521630584924),(1231,37783433305411993916112928),(1232,188023401308247),(1236,1261037034869424133),(1237,1711436586065731629),(1238,14020088513050473570349),(1239,3514697),(1240,626473226191728011716364353695),(1243,180325276237865),(1246,4501501001627026997318),(1247,186923755470868),(1250,8389402677),(1252,1612350795918647383),(1259,15302312005),(1261,9150553421901131186296),(1271,1616860993286889573),(1272,2629913),(1281,633900261816965561004399517841),(1283,9445746397711977652305),(1288,62127104753681),(1293,270242368068960276),(1296,14094852772111974023247),(1297,14906410425567597207584),(1298,67707446749699107198189704),(1302,31133566403653505653219348),(1308,68010194893611054185111712),(1313,414368551261077512),(1314,216195324652552212),(1316,162730942472230),(1317,1612349146651058246),(1319,138000991568022),(1324,187472101801992),(1326,4612235519711112560676),(1330,563012082606710825),(1331,2810153),(1332,18790645777),(1333,2941257),(1345,9150598493085333971064),(1346,186923755429908),(1348,9076811514592278274198),(1352,1657386792527913008),(1354,13577312605485356417069),(1356,9150598490336890331256),(1365,11807303344999421444116),(1367,68727597662268),(1374,9150409306713055330424),(1375,117655261208647),(1380,1333122117302255623),(1381,1720437186975457367),(1383,1261055727171272711),(1388,1612349146651205670),(1390,101167351906343),(1391,67102172214685994126139542),(1392,66528037576796),(1393,1945608371646890016),(1396,563008233779347500),(1400,9076770979996205498439),(1402,138553766936645),(1405,1333157302144147492),(1407,1139540462862303411),(1411,15938495839774628511776),(1412,558504632004280364),(1413,8191322730618527293575),(1414,1441214007192395808),(1420,162730942472228),(1421,1585335794821480480),(1424,76472675441733133778714769),(1425,544961945942654984),(1426,1720497661390233703),(1429,193520556793888),(1431,126035018155287723565793317),(1433,544961945942671368),(1437,8377521586993607936938200231764038),(1439,11363649242107862130708),(1440,3137817),(1444,1711436585461653564),(1447,4169450606049742061616),(1454,1612345298024325127),(1455,153934379614213),(1456,1771072098453525004296),(1457,66522601127944),(1458,66522601144328),(1459,1603340847884836932),(1464,14094897806459651350560),(1469,186923150925843),(1474,14094897793815267631136),(1478,188023401275411),(1483,1117016417613045880),(1484,1387137825308483604),(1485,4612122918174616682528),(1487,1824016129711661132),(1489,423386195205193736),(1493,138550679707741),(1495,1711436585126076507),(1496,209460992016416),(1501,4169455111298637054030),(1506,9445872502353861918882),(1511,108211847827261846859669536),(1512,13209345994085242626116),(1521,4612194984565821653040),(1522,9335174032859279851704),(1523,29319919527919614859411478),(1526,1612350795918622799),(1527,34156213124709237045723168),(1528,9335178527112722612397),(1534,1387137825576951828),(1537,1720437186371412047),(1538,76170886956420413485514912),(1540,180327490813969),(1549,24696938593),(1550,1044961022799651021),(1556,226504898805780),(1560,36875853429412795251048468),(1562,36876406957859438624227398),(1566,9445872500154570563743),(1573,202317723713553),(1576,1657386792661942313),(1578,154487692648470),(1584,180325276221445),(1585,968374537145335958),(1586,126457663250599),(1588,13429788191944442880044),(1594,423386195876298772),(1599,1783494179029753934),(1600,563010433071169568),(1602,9445746397715736690721),(1605,1720443784515035223),(1606,1035947775090065607),(1613,62126433665041),(1615,1540287703248683030),(1619,194069976580101),(1623,1711436586065559597),(1627,477433793142685740),(1629,3911115110478472429574),(1632,210022760947806),(1633,15435948111),(1637,9335174021314206433439),(1640,762601289891174015509872132102),(1643,1657386792662081584),(1646,123315045764145496264917068),(1649,841883855432555728651830951956),(1650,1153060608667254963),(1652,1697924137312157775),(1667,10920927384338698674184),(1670,1657386791655301168),(1672,8191322758108935544991),(1673,1107986675685277735),(1675,12544200348568756731908),(1676,224857241919541),(1678,153935184838664),(1682,16980295862),(1683,4058747605463849050150),(1688,1477237308465479748),(1689,26642366473),(1691,224855966539780),(1696,13691822229),(1698,13429734148748914294845),(1699,3911173663870832648210),(1701,175925887311889),(1704,828762947891486855),(1721,1914091971288031280),(1729,34155954870293305093259286),(1737,53199193144132843315757192),(1743,1139548160047939757),(1745,68727597793340),(1746,9187509973085166887009),(1749,1657386792661942333),(1750,32039855025576994484183044),(1752,186923151171603),(1753,436900846270488596),(1755,508960088904769556),(1761,968375087236694163),(1766,1613965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695900 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaac11282770485 0x152426d4243855e 0x147c33088f7173e 0xb8411185eb044a) (w 0xaac2bf8277028a 0x6216cc011055e 0x18dc31c86890dd2 0xf0c16c80f50402)) (q (w 0xfe4051859302d2 0x6622584450886 0xc6c0dc88c5027d 0x96c37f839b08da) (w 0xec439141b98786 0xf0c2a281b9160e 0x6cc2318ae28373 0x293c2c285e9082a))) (q (q (w 0x6e442981510432 0x1e5c2ff8169020e 0x110c00c81350846 0x164c2258445090e) (w 0x661e183f90146 0x17ac47b853b0151 0x51411182e1044a 0xabc155857f04ee)) (q (w 0x164c08389690022 0x1e5409a83f90146 0x1114221801910c6 0xc40240198896) (w 0x28c0b481b9101a 0x64225844507f2 0x2f3a00cc0191016 0x1ba4384875d170a)))) (q (q (q (w 0x6422688668153 0xb6609785b08367 0x215442f81690371 0x112c22288650006) (w 0x6600c81b3089a 0x6ce00882430cc1 0x441118277055d 0x97c1e181b08373)) (q (w 0x2c3416881c28363 0x18dc390868910c6 0x5a4243896f0c6a 0x110c226886701d6) (w 0x70427d41c38032 0x29146d983930092 0xf0c12f81691b6e 0x2144426801901d6))) (q (q (w 0x272024c1c30006 0x83a0e0c61d113a 0x2a40be41c381d6 0x5a431b86390d12) (w 0x70c42b816912de 0x66024801901d6 0x644516856f0159 0x2a637688348093)) (q (w 0x862056c1351001 0x1db43c582b519ca 0x16da0bec83b1936 0x82c0dd817d05a2) (w 0x1cc41d880104be 0x1e2c21c876c82fb 0x1c9c31c8a690576 0x171c0be846311ba))))) (q (q (q (q (w 0x84441d825f0616 0x2a40088443178a 0x1c0c1417d8006 0x16a44b5840105d2) (w 0xaac2c1858515fe 0x41c02c8219056a 0x162c64d876d0f16 0x118c10581bb1002)) (q (w 0xc054807304be 0x27408e40079076 0x1c6c31c861d113a 0x1c4c6348a910e4e) (w 0x118c00382d31a32 0x97c41b85c70886 0xc054883b0a8a 0x2fc2003c0731066))) (q (q (w 0xddc20a82e90afa 0x28420c1c011020e 0x60c209876d062e 0x110c003878b020e) (w 0x20cc41d88010b16 0x102c56e820a800f 0x20ec400825f08c6 0x15f402d82b08307)) (q (w 0x2b7c17489b115fe 0xc15a816d0872 0x16e00881070b16 0x1e2a012c025051d) (w 0x60c012876d00b6 0x5f400385ab00e6 0x20042a2830b1066 0xc05484431076)))) (q (q (q (w 0x16e14a8452800f 0x189459f86cb0cde 0x7b41b8830f0f96 0x1c259804904f2) (w 0xc05485c70a8a 0x20ec12f830b106e 0x162c05685b4800f 0x1260038833025e)) (q (w 0x562056c2e904d5 0x26451280750246 0x120429a82db026e 0x102c3c5816d00b2) (w 0x1514012876d015a 0x1e2a02cc0111076 0x1514012876d06ee 0x2b402c88010022))) (q (q (w 0x20cc02480250eda 0x110c41d8545000e 0x5ea024c0030152 0x7d42b383d515e2) (w 0x4d408381f10d62 0xc2c400878b0b16 0xc141ea8c2880b3 0x4d4083841503e2)) (q (w 0x118c400878b0b16 0x211202cc30b00b2 0xaba0acc7010eaa 0xb4428f817b95fe) (w 0x56443d86850412 0x102c4008463026a 0x20ec00180a90b16 0xb3c01a824482b3)))))) (q (q (q (q (q (w 0x51c12c812300ea 0xba4108816d1642 0xd60088087023e 0x1e2c01a83771001) (w 0x164012876d02b2 0xc05485450092 0x4400384431076 0x14d400b40078032)) (q (w 0x24742f6817f006b 0x197c0de82a105a2 0x63c48286551492 0x14cc31886350312) (w 0x1ddc3a2821b051e 0x1262fb841d016e 0x151402cc0250ebd 0x17a434580b082b3))) (q (q (w 0xecc628807f0e4e 0x1fe25484a502ca 0x2dc61e81590f29 0x2a4003841d0bee) (w 0x1e00180190886 0xa3c058c9f11a95 0x2c6058821282b3 0xf8423f807706ed)) (q (w 0xa1203bc01102da 0xedc442417d860e 0x5fe2a28be311e6 0xedc1c989031a19) (w 0xfe40bfc17f115e 0x22c0018835106e 0xb64419418384be 0x200409a81070812)))) (q (q (q (w 0x20d4045858b0bfa 0x20ec0c1878b0006 0x1c04584510892 0x16a460e41838032) (w 0x28e46328c8d1072 0x1e6c54484130b02 0x12a42c58003020e 0x63e23d841d094e)) (q (w 0x6461e683cf002d 0x64407580b10ecd 0x129c16a818f0052 0x32a058c47b083a) (w 0x3144401871b123e 0x63e42388410a8a 0x299442883450461 0x2c40c741c385aa))) (q (q (w 0x107425383b30006 0xc0b781c308f6 0x97c3c8817e8163 0x1e3c05883f90f2a) (w 0x112422180b10006 0x64003808b08a2 0x28e463240b18306 0x4d408388390826)) (q (w 0x63e20e847b0006 0xa40c880250ecd 0x129c40585450387 0x5bc0c7841d08f6) (w 0xc0b7818f100a 0x7b609a8784831f 0x1e341dc82f10081 0x28c0f6815705aa))))) (q (q (q (q (w 0xfe40c7878f0f2a 0x2c420e858b0006 0x110c003808b0306 0x5140dc40078032) (w 0x10619c82ab04fe 0x1a5c3808bd111ed 0x8d415c40b19252 0x2bfc2bd88790562)) (q (w 0xba40438bf11642 0x41c15a837715be 0x9440687790b26 0x218c26b8545034a) (w 0x60e00880931092 0x1c5c174853702f5 0x20342c781a9020e 0x11ec0b7818310a6))) (q (q (w 0x1e5c04988490352 0x110c00c883d02f7 0x41c4064183800e 0x25631a8623012a) (w 0x63e147896d1811 0x2f4028803d00e9 0xf60088377023e 0x2d44ed815b059d)) (q (w 0x5cc04d802f00a3 0x3cc0428222805f 0x2c840a38123024a 0x5c04481c905c2) (w 0x5cc4b48a99005e 0x2e5c3cb802f8022 0x214c2a280250ef2 0x20f40c1844310c6)))) (q (q (q (w 0x14205ac0070032 0x88a028c16f08f6 0x48c0928075017a 0xb8400b8089028e) (w 0x2a6402880990136 0x444b4816f00ba 0xa3c1e38094802f 0x1de446b816704c6)) (q (w 0x218c23d816f002e 0x60c05a8797002f 0x1c00c883d0886 0x350427687be80a3) (w 0x50c04b83350562 0x1f4688857b0afe 0xf3c1f08253024e 0x1de454c80870176))) (q (q (w 0x12ac56f81b902b2 0xb5423d816f020e 0x219c4318a651092 0x17e440687970b26) (w 0x6441e84430352 0x21e203ec00700a2 0x15ec0a180770262 0x49c08f808702a6)) (q (w 0x2a641bb83e104a6 0x326c4248779101a 0x11ec0b784ab0252 0x3ac00c883d0886) (w 0x218c03e886705aa 0x4400380510bf2 0xaaa003c0070f2e 0x4dc6c94019828a))))))) (q (q (q (q (q (q (w 0x1434143813e80a3 0x26b45fe862c80ef 0x149403b407d8a52 0x124c26d86dd118a) (w 0x22d432940778a8a 0xc1c6304089876a 0x2d840c488f6812b 0x23da04bc07301d6)) (q (w 0xf646a340998782 0x15bc668409b87b6 0x26fc08e803f16f6 0x3ac46c820107e2) (w 0x1b7c31c861d117e 0x1c1e1899d0dd2 0x2d641e886302d2 0x1b7c65388bf1a2d))) (q (q (w 0xd619580348177 0x1ba424a83b50405 0x47431b86390d12 0x3ac42d807302ee) (w 0x2d441e800702d2 0xc1c0ba8094816b 0x16140298c6281e7 0x88a029c94b1a22)) (q (w 0x440d6411f8022 0x49e0088bc4824b 0xdda09bc0110871 0x4fe23d80118022) (w 0xbc2a280250ef1 0x117c23d801710a6 0x5e3cb8863016a 0x5c012c93b10cd)))) (q (q (q (w 0x117c0bd4017800e 0x1c0128017016a 0x960298160802f 0x1b7c1dd821d16cd) (w 0x22fc46c86fd0df2 0x26fc18281970d6e 0xb0409b402f8326 0x85419584810836)) (q (w 0x14e2c782b50586 0xfc467181811805 0x18e445f889d0146 0x1ba436f86dd0d16) (w 0xf0c46c84950602 0xfe405ac0eb02d2 0x47403180ba82b3 0x1d1c24a86e90c72))) (q (q (w 0x41c02040bb82d2 0x4bc40581350083 0x5a40178795108e 0x1c0ac8851068a) (w 0x171c00b858b0006 0x4d4020878a805f 0x20cc097858b1002 0x9e41434041883a)) (q (w 0x247c2a288a315b2 0xc141fb815b8d62 0x20d441d80eb0082 0xc003802f106e) (w 0x7da020c017083a 0x1c05ac3f9016a 0x24ec41f41758082 0x5c20e800702ea))))) (q (q (q (q (w 0x41c01240418082 0xed44f8820282eb 0x5a405d8177023a 0xd14039885707f2) (w 0x29641fb40bb82b2 0x29245cc820482b3 0x196430e88bf0ec2 0x3144393871d0c72)) (q (w 0x3ac41b80f304be 0xc20e88350a8a 0x247c52583f081e7 0xcdc318862f117e) (w 0x30d20bbca43023a 0xfc419b85670ad6 0x920bdc54507ee 0x704358402588c6))) (q (q (w 0x8f4012817b0d76 0x5dc0b2823b1002 0x151403980eb01e6 0x107405d88351076) (w 0x26c4db40258006 0x18d445f869b07e2 0x26e03981590c62 0xc845ae8a6b00c9)) (q (w 0x2dec207856b07b2 0x6f4693406587e2 0xedc1fb840f066e 0x1c012804081e7) (w 0xbc05a4025802e 0xbe00380bb000e 0x4bc09a82691001 0x2a2020c58b02ae)))) (q (q (q (w 0xc2c4df40a98006 0x70c00a8766816b 0x275c2fb8545031e 0x5602080a91002) (w 0x2f94419815b0169 0x2a400a81350146 0x1c2c583f90082 0x5600b8025005e)) (q (w 0x20ec2fb8c3d0f29 0xbc0128017002a 0x1cdc2f788a0802b 0x2102020c5450a42) (w 0x24ec04540a9815e 0xbc00a80070177 0x4d40ab4015802e 0x62430e80d282b3))) (q (q (w 0x174449a87010e9e 0x1cfa069c5b90c2a 0x29245cc82ef037a 0x18e432c861d023a) (w 0x56e12f80730d76 0x15ac62881e70e35 0xfc4079856f0ace 0x20ec2a2825f02b6)) (q (w 0x162c41a830b106e 0xc37640f38006 0xecc642817682b7 0xe2c45f806482cb) (w 0x26c011871d0ec2 0x1cc0b2807f18a2 0x16401180b680cb 0xc032847b08f2)))))) (q (q (q (q (q (w 0x15141fc80a30bee 0x5c00380eb02b6 0x3ac22f80488047 0x69c051802310a2) (w 0xc2c583f904d2 0xbc00a80f30052 0x2ec00b8007004a 0x1e00b802f000e)) (q (w 0x247c44e8b250195 0x271442a40158a8a 0x151448f8b3a802f 0x71c0b04023863a) (w 0x114404b4025854a 0x11c447c40298892 0x394417402f8646 0x2a0a02cc0070093))) (q (q (w 0x20f43bc8a0304fa 0x3ac4e284211936 0x1e5c2e385f90886 0x218c02c800705aa) (w 0x225a02cc0591276 0xc7c27583530002 0x54409884f480cb 0x58c4d4407f896e)) (q (w 0x19469b800100d2 0x22418f844f06a6 0x5a42dc846b1736 0xe6a000c8c305aa) (w 0x185408987ab045e 0xb5408c82650c62 0xa34117817c80cb 0x221c08989290d0a)))) (q (q (q (w 0x22ca04bc2d5120a 0x21408f409b886e 0x2de0af82aa810b 0x175c3a881cf0cd5) (w 0x2ee16a874b0d6e 0x562065c4711109 0x35cc05d40f38b1a 0x85c47a846f110a)) (q (w 0x134418411f84be 0xffc202860c82b3 0x1a2c31c88831446 0xc7c24986e90dba) (w 0x56e1e1816908d6 0x34c41ef80210c09 0x2cc4a688690c8e 0xfc36e86e11106))) (q (q (w 0xf0c18e89530926 0xfe18e81d88043 0x58616880df1435 0x1640b1c0e502b1) (w 0x846c14165800e 0x2afc0b480008043 0xc428885702ca 0x20ec003882d00b2)) (q (w 0x113c1dd89508003 0x7fc14388e682ef 0x1ffc0798825022a 0xc0038829104e) (w 0x208a08ac2d500b2 0x5c41a417b938a 0x5a42358020802f 0x20cc079810a8043))))) (q (q (q (q (w 0xc2e380170042 0x5ec02c841f0252 0x47a010c00702ca 0x5c010803f106e) (w 0x164001800702f6 0x600081650b8e 0x1f200bc88f0685 0x139433087090c3a)) (q (w 0x7cc0dd85450b72 0x183409b804f02aa 0x17c0318069017a 0x5e1db831b002e) (w 0x34cc33f8b410231 0x3ac00b8c7f115e 0x5e49d844908a2 0x175c31d83db0241))) (q (q (w 0xa24337861d0e9e 0x1124075801704da 0x2c200bc2d51276 0x21e426a84b105fe) (w 0x48c0a381430482 0x54c04380bd00ea 0x5c07a8137044a 0xb6424b84a10f12)) (q (w 0x1ffc08a858d026a 0x11243b5812f02e6 0x326c412844308a2 0x424381291276) (w 0x209c414816505aa 0x1c07580590006 0x19407a81b2802f 0x19b4618826d1a66)))) (q (q (q (w 0xb542388c7f0cd6 0x112422880eb07ae 0x862dc81291276 0x18c03489ad0e5d) (w 0x13dc5d1874d0cee 0xfe2dc80eb05aa 0x2f403a812302b9 0x8401f80f5026e)) (q (w 0x3cc41584970942 0x4bc402858d026a 0x1e3c42087710536 0xc42681291936) (w 0xbf2010c0eb05aa 0xa2405d856d0e0a 0x151407582d50906 0xfe1eb85b9005e))) (q (q (w 0x144c089870105f9 0xfe075803f0a1e 0x59400080590042 0x11240bf4017802e) (w 0x209c07580d308a2 0xb5424380071052 0x5c12f800102ca 0xa2000c0590006)) (q (w 0x114422480671b5a 0x213449d80eb11ea 0x97c16a8001007e 0x164001801702ca) (w 0x2b2c0658a908003 0x1d2c44e87210cfe 0x34cc19f40178e86 0x4ac07c86a51976)))))))) (q (q (q (q (q (q (q (w 0xa3c5c68c9f1442 0x18c434b86bf0eaa 0xf5c42b8abf012e 0x182422484510b72) (w 0x214416a882d01d6 0x1640b280070006 0x1b1443440218002 0x3dc65d84711986)) (q (w 0x3ac1eb88930bba 0x1824224802104ce 0x215c00188510b72 0x20b416a80eb07ae) (w 0x1640b28001000e 0x1e23680888003 0x11c42a583231379 0xa61148a948043))) (q (q (w 0x18e403180430685 0xfe39d89af0e7a 0x604236869303c1 0x2b840ad88a91446) (w 0x26bc39e868b0786 0x5a4000859d0e76 0x244047882c8087 0x10c1fd805990ca)) (q (w 0x1c8439988871836 0x10e000859d0e72 0x151457082b31151 0x1ce4390873d0d16) (w 0x1640b480010b32 0x306c399888707f6 0x42cc87390e42 0x14409340438086)))) (q (q (q (w 0x7d404184431066 0x2fc06482cf035e 0x1a4315805d02da 0x47408b876d00be) (w 0x1cf431c8a69007e 0x3ac3c58733117e 0x16600084fd0b32 0x3ac5b183d90539)) (q (w 0x1641db83bd0cd6 0x166439988bf106e 0x16604880011076 0x28423181ef0021) (w 0x122c09884b700fe 0x1db42aa883302da 0x6146d18b4904aa 0x16441f82d50e6a))) (q (q (w 0x221c41b8a230f16 0x16442cb85ff0e66 0x166439e81510d16 0x10c40080011076) (w 0x14e083805280b3 0x20cc05a84430039 0x1ccc45f84fd00a6 0x330200ec0010b32)) (q (w 0xe6c1d3807f0f56 0x2d244d682f11066 0xb5449b85b91b46 0x8ec036801d107e) (w 0x20d42c885ff00b2 0x221c41b88010b2e 0x1664398889d0e66 0x7600080431076))))) (q (q (q (q (w 0xfcc452833b1b55 0x108c01980eb16c6 0x165c04884fd0b26 0x227448f8733117e) (w 0x1ce439085450e62 0x166000883b0b32 0xb540cc80eb1149 0x166441b8059107e)) (q (w 0x27202cc83b0002 0x3ac1f882f111ba 0x13f42c984230066 0x247c0008597107e) (w 0xce41d8545113a 0x1b2417886ab0759 0xb540cc867f0bae 0x1c8400e80590066))) (q (q (w 0x187445f8887113a 0x1cf439987310e72 0x20ec40088370b32 0xec00ec0010086) (w 0x1ab400040338002 0x20cc02988008077 0x8ec12f85ff1a0e 0x20d4038876d0076)) (q (w 0x167c39e86590b2e 0x13f441d801d00e6 0xee0008033107e 0x1d8407a81a903e1) (w 0x13f401d88010846 0x1cf431c8597107e 0x20ec00e859f0e62 0xa4201dc0010066)))) (q (q (q (w 0x1ce4390819b05aa 0x26bc3998887019e 0x167c03985b90e76 0x20ec41b80438002) (w 0x7600e80330076 0xa32019c58f0f89 0x4b201dc2831202 0x16a029c3b7077a)) (q (w 0x18f432184b50d52 0xfcc0fa8371033a 0x9b40ef83db1b62 0x1cc404a803f0c56) (w 0x1ccc45f873d0c3a 0x42cc873b135e 0x1a4029405981d6 0x474555805900c6))) (q (q (w 0x18e434580eb0666 0x1ccc45f873d0c3a 0x121c029c0010b32 0xbbc47d405b803a) (w 0x61c32e405d8002 0x275c25b813109a2 0x1874402805d05fe 0x3ac00085990e7a)) (q (w 0x94401a817880cb 0x1cf430e84b70262 0x2f201ac733117e 0xd43b780110322) (w 0xd9a033c47b12d2 0xf842df83e502aa 0x1344195835908ea 0x4c412880350aae)))))) (q (q (q (q (q (w 0xc14033878d096e 0xcc000859905fe 0x347402f805d0dda 0xfc01d80590156) (w 0x1cf430e8639090e 0x1ce43908733117e 0x3ac0b380010b32 0x34403a403b80ca)) (q (w 0x25a403380350ede 0x2742a1807e806b 0x1cf430e80350f1a 0x3ac0b38731113a) (w 0x36a01ac6ed0066 0xef44748035060a 0x3ac032803b076e 0x166439988bf090e))) (q (q (w 0x8fc00840358002 0x203c25b813102a2 0x1742c7847b15ea 0xd442a87990ef6) (w 0x4600e805b02ce 0x14f425b813102f1 0x14c02e807b060a 0x44413883108be)) (q (w 0x1cf430e801d090e 0x42cc8733117e 0x1d84022852c8023 0x62452480a30c72) (w 0x1cf412f86591632 0x2fc201ac0010b32 0x1c5c15882e90afe 0xd4008403b8b22)))) (q (q (q (w 0xdac35340118146 0x9b40ef83db033a 0x47403180690c56 0x18e407580570666) (w 0x16e44d6873d0c3a 0x42cc8733110e 0xe9c10f40358022 0x26b416a80c305e2)) (q (w 0x1ce439088870b72 0x42cc87330022 0x4c401c4035806a 0xd402180108073) (w 0x221c00885c70516 0x4600085990e66 0x6fc1368ad9056d 0x197c31f86491a66))) (q (q (w 0x47408b806300d2 0x247c39e861d0c72 0x151400085990e62 0x1c8407588a50052) (w 0x151400085990e72 0x2ff4066828c806b 0xd601a8010807f 0x10e26f828709c1)) (q (w 0x10c2b682ef0cc5 0x16642a28731123e 0xfa022c0eb0002 0x1874022802901d6) (w 0x166439c87210e7a 0xd400885450002 0xfe014803e806b 0x11619081bd09c9))))) (q (q (q (q (w 0x1f0a01fc545007d 0x97c6288a91077a 0x183c38980fb03be 0xfc39f86610736) (w 0x1cf430e86390232 0x11403987390e42 0x1664398891f0a8a 0x180c58c403f8002)) (q (w 0x39c070860d04be 0x11439e8659007e 0x1664398891f0a8a 0x28c01a80110002) (w 0xd600280008023 0x4fc3ca40118022 0x29a43bb80ad1016 0x42ce873d0c72))) (q (q (w 0x16743428732807f 0x1c3c29840458002 0xfdc260837508a6 0x7d4182829307b2) (w 0x121c01f884704de 0x21ec45f873d0c3a 0x74432859d0e66 0xfe07580110002)) (q (w 0xb540228039108d 0x442ce8851007e 0x13b420d40398002 0x2fc401d81790afa) (w 0x163c22f82b505d2 0xee09f84b708f6 0x21942dc82d501a9 0x24c423880b0076)))) (q (q (q (w 0x2e643bb80f50f2a 0x187431c8a690232 0x1ccc44388bf0e7a 0x3ac00080730b3a) (w 0x742cb80390352 0xe600888510002 0x4401c80351059 0xf44b48190806b)) (q (w 0x202c3ca817308f6 0x135c0758a690eee 0x20b42cc873d0c72 0x440008035003a) (w 0x16e40758096806b 0x1ccc008803510ca 0x400280010b32 0x211c2ae8d9e806b))) (q (q (w 0x3d422f8795027e 0x2e6408c877703b6 0x6a440580eb14d2 0x742cb8091105a) (w 0x187431c801110ae 0x1cc00085990e7a 0x93c30a401d806a 0x1ccc5cc811303b6)) (q (w 0x1cf442b82d50c3a 0x219407580010b32 0x60088035003a 0x4608d81e30681) (w 0x762888c8b106d 0x337201ac47b02e9 0x22741d54039889e 0xee39d89af0e62))))))) (q (q (q (q (q (q (w 0x55a01ec00104e5 0x3b201fc001001e 0x2cc06c404586de 0x7401c84470c9a) (w 0x322c0358491059a 0x1ccc443848708d6 0x1cec4628731113a 0x5a423588a90b72)) (q (w 0x10bc0f940538b3a 0x15e000815f0282 0xd4c69b818b0cc1 0x230c0bb88810cd6) (w 0x1cc0b4846b000e 0x112003c5b9063a 0x2dc4248849508ce 0x221c4ab8026808b))) (q (q (w 0x1732013c001117e 0x35142e84045808a 0xa9c14c40598b9a 0x1364313857080b7) (w 0x3204071810f05ae 0x11ac05c8b9b014a 0x41eb81690b72 0x4bc000805a80bb)) (q (w 0x16e0008149001e 0x4243829f0bf9 0x4bc02d83610b62 0x40158149001e) (w 0x1c7c1f6822a80bf 0x5a46d283eb17de 0x17c107825f0786 0x202c0158003100a)))) (q (q (q (w 0x17e00081328057 0x922031c0010279 0x414c40658002 0x1a6000827080cf) (w 0xa7a036c001033d 0x40e240758002 0x1f600082bc80f7 0xafa03fc0010249)) (q (w 0x415440838002 0x22600082c4810f 0xb2a047c0010591 0x458440918002) (w 0x25e000824a8127 0xbea04ec00103a5 0x418440a18002 0x2ae000865a814b))) (q (q (w 0xd82056c00106a9 0x41b440b18002 0x2d6000837e8167 0x1212005c0010015) (w 0x407740bb8002 0x2fe0008236817b 0x12a061c0010341 0x40a5404b8002)) (q (w 0x29e00080a68193 0x3a065c0010355 0x40a4400f8002 0x36000800c819b) (w 0x4a067c0010271 0x40a040138002 0x34e00081cc81a3 0x8e206cc001048d))))) (q (q (q (q (w 0x408440db8002 0x6000827481c3 0x11240e782d1004d 0x107401f4027910e) (w 0x6f4055403f8b16 0x162055c6450c22 0x16638983530892 0x2ae07480e30155)) (q (w 0x184469b82971719 0x1644be89a081cf 0xc1c18080e706a6 0x16e401082670bba) (w 0xc2073c07307ae 0x213a018c0c502d6 0x3a41eb80ab14ce 0xc402c40eb81c6))) (q (q (w 0x3b6116809280b3 0x532077c00f0c95 0x219a079cae9110a 0x2c2c000408b8116) (w 0x314207dc47b1016 0x3ca084c3b70a92 0x2541fb88c9076e 0x37204ac30701d2)) (q (w 0x20ba06ec1dd02c6 0x4ec04740f38442 0x1474335408f8392 0x10c25882a309a6) (w 0xefc4d5851f0cc2 0x201c2dc867f07ba 0x247c3998887019a 0x202c2a2873b135e)))) (q (q (q (w 0x42e2cf8731113a 0x117c0648b0b059d 0x5c423d809100ea 0x1d9c085880f0123) (w 0x1ce439085451896 0x20343c2880b0b3e 0x3260158801007e 0x7ec1d9803d0109)) (q (w 0x13cc18b832b067a 0x5c4028814f0a86 0x27c1898767005a 0x147c1c082ff1b9a) (w 0x12dc09884cf0196 0x33406488050066 0x1ce4390873b135e 0x20343c2880b0b3e))) (q (q (w 0xb60158801007e 0x23dc1c385bd004d 0x2a441de8187045e 0x97c0848c511646) (w 0x6942a288070976 0x1c8439984d70b2e 0x1674039880b0e72 0x332c4074027805a)) (q (w 0x2a4404a80a68067 0x221c4d7872103d6 0x1cec39c8659117e 0x1514039873d0e66) (w 0x13ba01ec5b904be 0x2c6443f865105de 0x2a4429480a715d2 0xfe12f80730212)))))) (q (q (q (q (q (w 0x46452489ab06b9 0x1c7431c8659110e 0xb3c00d803f0e4e 0x1cc0fe80f5020a) (w 0x11ec2dc825f09ae 0x107407f803302de 0x202c013880d0b16 0x1e1423d802d100e)) (q (w 0x3ea00dc02b1002 0x1e140b8819500ea 0x203401680710ece 0x202c00d88050006) (w 0xa42013c02b1002 0x201c0ca800105a2 0x221c45f87510076 0x203c585859d0e66))) (q (q (w 0x5c423d8073004e 0x203401680710ece 0x202c00d88050006 0x63c2802b1002) (w 0x1fc602808f0ecd 0x126c2508785011a 0x2c42da85b10946 0x334097800f00b6)) (q (w 0x1ffc69288011016 0x7444068003100a 0x239200dc02b0002 0x221400b85cf0062) (w 0x16e410b88f508de 0x201c405801784be 0x2034001880501ba 0x43ff801b03a2)))) (q (q (q (w 0x6e0a2807e8003 0x3440348593055a 0xaaa013c00101a6 0x34c19980f50036) (w 0x4c06880d901be 0x2e441e401b8002 0x2f4167402b905e 0x34406c80690142)) (q (w 0x218a016c0570002 0x15c061401b8036 0x364066801b025e 0x77200dc00101a2) (w 0x9c00080d300ea 0x9ec0fc88da8063 0x36406f80d305a2 0xc4013800101a2))) (q (q (w 0x34406c80df0056 0xae01380010026 0x110c3c484631405 0x1514557876b0916) (w 0x1421885f90c82 0x6c06982d10016 0x171c01380010026 0x30a00dc02b0062)) (q (w 0x36403480a10396 0x6e00d800101a2 0x33400d812f0059 0x5c4012401b8002) (w 0x2a440148206804f 0x1a2c3908b0d0ac2 0x4c25d873d0e72 0x151400d800104be))))) (q (q (q (q (w 0xae08380628053 0x1a4044839700c5 0x792016c0010b26 0x2ac1a9403181da) (w 0x1cc3d482c70da2 0x4c25d883f1656 0x1cf432c83f90146 0x1cec4628731113a)) (q (w 0xce00d80010b3a 0x18ac03281871591 0x2d9406f80e300ea 0x1a401980730f52) (w 0x18e45af865907f2 0x4c00d859d0e7a 0x28c04940338002 0x61c40e403b87f2))) (q (q (w 0x38c03a80650c56 0x1cc3d4898301be 0x19645af803310aa 0x1a42ce873d0c72) (w 0x4009801b0016 0xd2019c86307f2 0x2c006803582de 0xce019801b0002)) (q (w 0x6ec0f2822d0075 0xa432c878f0432 0x1a4395859b0e7a 0x97c00080130016) (w 0x17c400a403b8036 0x108c66b81b10e36 0x97c009883d0f2e 0xec42985450036)))) (q (q (q (w 0x5601980010016 0x5401ac0350f2d 0xcc000800b0076 0x10ec3d440158036) (w 0xbb420140338036 0x18fc03686610066 0x2d7c1fc80a30cbe 0x16e425d80d50c72)) (q (w 0x1cf4399888704c2 0x6c00080130b3a 0x97c20180328077 0x198431f806d0076) (w 0x98431c8b5f0cbe 0x4c25d859d0e7a 0x6c00083f90146 0x5b40124033802a))) (q (q (w 0xbb43bc899f08c6 0x6c2dc801304ba 0x164c03482af0432 0x542268797020e) (w 0x4019883d0016 0x22744628044804b 0x19443278657110e 0x7c036403b8b72)) (q (w 0x18fc01d81e503d2 0x7e00d84bb0cbe 0xee16b8bb1195d 0x8640dd8025003e) (w 0x1a441e844d0f2e 0x16e41fc80a30026 0x7e0198001002a 0x6c000800b004d))))))))) (q (q (q (q (q (q (q (w 0x2c01a801e804b 0x7e019801b0002 0xec23684670131 0x20f42268c8117de) (w 0x1c9c62540278b72 0x943bc89610cb2 0xabc0dd802708f6 0x15143cb81070432)) (q (w 0x6c034801f04be 0xfe405185930026 0x2c0198853002a 0x36c00040158002) (w 0x291200fc0150f2a 0x97c01680df1a26 0x164c00a80bf003e 0x4009801b00d2))) (q (q (w 0x7e03d8000802b 0x105a012c0151059 0x220c4a68acf1342 0x1d3c3a187490c72) (w 0x39c07180eb00b2 0x6c25d8073063a 0x3942dc83d70042 0x4c005885710a2)) (q (w 0xa2010c0250002 0x209c417859d007a 0x54000800b0146 0x392012c01b0042) (w 0x14429885b002e 0x84000800b004a 0x58404440258036 0x3d40278027810e)))) (q (q (q (w 0x4c0348789003e 0x6c010825f002a 0x560008025017e 0x2c3c880170f1d) (w 0x5400d800101ca 0x9c167400b8042 0x7c07a810301fa 0x97c00980690016)) (q (w 0x401280bf0036 0x33c02f40018042 0x3442c9802a8017 0x34052878c802b) (w 0x25c06880150002 0xb3a00bc0010502 0x1e2a00dc0b300fa 0x2bec10c401f802a))) (q (q (w 0x860348257031a 0x960098093008d 0xf6c0638b2f07e5 0x18421d86070666) (w 0x9e45f8b3303ca 0x9c17683a9043d 0x16e43d78c630376 0x84330865f004a)) (q (w 0x20cc034878b020e 0x1cc444e86590e66 0x18e45af873b135e 0x42ce873d0026) (w 0xa0400b801f0146 0x7e00a8796802f 0xa0400b883d012e 0x2940ee40178002))))) (q (q (q (q (w 0x6c02780b68043 0x34401080d100fa 0x208c3c487ff012e 0x400b882f104a) (w 0x6e07a8062802f 0xb92010c0150f19 0x30c0418063019e 0x962c5800f01c2)) (q (w 0x2eac40289d700f1 0x9e0008003004a 0x3cc41285b31059 0x42cb802702b2) (w 0x944004027802e 0x9c00b88230053 0x40128802804f 0x119c2368bba8057))) (q (q (w 0xf0c182807710fa 0x5a4051880b0a8a 0x134012802b0966 0xc4028017004e) (w 0x5c013804d004a 0x5c013804d0052 0xa60008027812e 0x200400b80db0f15)) (q (w 0x9c41140178052 0x6200bc001002e 0x57c6a8401981a2 0x39400b402781a2) (w 0xa402980168053 0x1b740eb88528057 0x3442268b1b00ba 0xac42d880d02d2)))) (q (q (q (w 0xae00b846b0052 0x5c016c3f902c5 0x6c5f340338056 0xd623583d7089a) (w 0xc0b483650b1a 0xac0198017001e 0x22741308036801f 0x1cec462806b0e62)) (q (w 0x167439988870b72 0x1cc444e801d08d6 0x26a00ec0170b3a 0x8cc07886db0072) (w 0x21242ba8073000e 0x11ac0b4801d10b6 0x3c00080170b72 0x2fc01a40078052))) (q (q (w 0x5c0b483650b1a 0x1c00b802d0006 0x2d245d7843e800f 0x33a4443889d118a) (w 0x168439987310e76 0x3e29085b908d6 0x7600080051091 0x3c40680131115)) (q (w 0x11ac014801d0a42 0x752007c007002e 0x3a00ec003016a 0xa600b83f902c6) (w 0x5c1fc841f0039 0xa42e385fd001e 0x3d403d4007800e 0x760028016801f)))))) (q (q (q (q (q (w 0x5c400800f0219 0x7441e8003106a 0x1e00080071066 0x12e2007c001108d) (w 0x4046e1855d02a2 0x38404e82cf07c6 0x4034859301a2 0x203c00a8798802f)) (q (w 0x5e03a8016803b 0xab2014c06f11ed 0x202a015c59102a2 0xb6432882d002e) (w 0x3041828b5f0021 0x202c00987a916ca 0x1cf431c802d00e6 0x3c2cd873b135e))) (q (q (w 0xc143d78028805b 0xb42dc820d130a 0x1ccc44388bf10ae 0x3c2cd8731113a) (w 0x1e5400a880a8053 0x69c05d4015905a 0x107400180151016 0x1c416802910c6)) (q (w 0xa600280158002 0xb601480d11019 0x2af2019c3f90091 0x2b40338063019e) (w 0x2af201ac0270186 0x30c03f80190016 0x20340348027006a 0x2e014802d0f2e)))) (q (q (q (w 0x46a00cc0291019 0x6dc5af402798aa 0x3dc21d860d061e 0x10ea016c3d701f2) (w 0x9e0138c7500c2 0x26443188acf0875 0x11c465b8ae9018a 0xf5c330802d004e)) (q (w 0x5407285b90aea 0x216c00c8013001e 0x152005c00b0052 0x37c54240199a4a) (w 0x3c00d810c8053 0x163405f800310a2 0x2e00a800b1016 0x30243b380910f09))) (q (q (w 0x1cec4d7880f13ae 0x400580070b36 0xb5c232400f901a 0x166c6d18ce90e66) (w 0x28c4018999002b 0x3c00085b90016 0x89c021400f901a 0x1ccc43d85450966)) (q (w 0x1ce43908731123e 0x7200dc00b0b36 0x1964018401d802e 0x8642cd81bb0e7a) (w 0x7412f8b0d001a 0x28c00980690016 0x42006c8a7001e 0x3a40718637135e))))) (q (q (q (q (w 0x29241828a450cae 0x1e5c10c81bb00e6 0x1a4005801704be 0x22c424800f0026) (w 0x40038487001a 0x460008020801b 0x148439b8ce915d1 0x1ccc44389ab0022)) (q (w 0x3c051800b0b36 0x2c62008c00d0b72 0x18e40048b5f014e 0x221c45f873d0cb2) (w 0x167c39987390e42 0x97c2cf824d0016 0x28c009800b0022 0x281a004c00d001e))) (q (q (w 0x11ec1be80af02de 0x2124290801f0f2e 0x342e385f90012 0x40058007001e) (w 0x3bc0d382688013 0x10742c5800300aa 0x200a006c001000e 0x96c574400f8002)) (q (w 0x27bc0208b4f17da 0x28c40289d70966 0xc005800f0a42 0x360008009001a) (w 0x3405d81a70049 0x1c0048003083a 0x363ff80098002 0x20bc00d802b104d)))) (q (q (q (w 0x24414882502b2 0x400680d100d2 0x16e44148014801f 0x2094005800f0a42) (w 0x2b62008c0010012 0x16342a289ef1a26 0x3c008882f01e6 0x24412800b01a2)) (q (w 0x35c000800d00d2 0x394004c0010012 0x160028008801b 0x3e00483250015) (w 0x1a008c0051019 0x1e00483f90032 0x2c40183251009 0x4400380030012))) (q (q (w 0xcc00440078002 0xac4294011800a 0x34402587011392 0x212400380690012) (w 0x40058011000a 0x68c47288ac802b 0x1984040802d004e 0x216c00380130aea)) (q (w 0x2c00885210b72 0x241eb80151092 0x32008c001000a 0x26ac47b400f801e) (w 0x11bc3a186b10ea2 0xbc42182170046 0x342dc80bf001e 0x2c008800707ae))))))) (q (q (w 0x20a007c0010012 0x1d240c388cd0052 0xd4c36d8b4914ba 0x12c1c684490222) (w 0x21040548521060a 0xc002800f036a 0x2c00685b9017e 0x24008800707ae)) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h58 h59 h63 h64 h78 h96 h100 h106 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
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
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695900 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4056 u27 27),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1033,(R (R Z2194 u44 44) u59 59),Z3317⟩,⟨(R (R Z269 u5 5) u14 14),Z1293,Z2426,Z3614⟩,⟨Z554,(R u42 (R u36 Z1723 36) 42),Z2677,Z3786⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R u121 Z2942 121),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1073 85),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3372⟩,⟨Z346,Z1369,Z2478,Z3661⟩,⟨(R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29),(R u36 Z1775 36),Z2764,Z3829⟩,⟨Z920,(R u101 Z1986 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4141,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1111 85),Z2325,Z3493⟩,⟨(R u1 Z408 1),(R (R Z1445 u76 76) u96 96),(R (R Z2562 u52 52) u58 58),Z3719⟩,⟨(R u78 Z718 78),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2803 u120 120),Z3868⟩,⟨(R (R Z962 u23 23) u27 27),Z2025,(R u121 Z3138 121),Z4008⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4159,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1201,(R u78 Z2375 78),Z3524⟩,⟨(R u12 Z462 12),(R u78 Z1536 78),(R (R Z2616 u52 52) u59 59),Z3760⟩,⟨(R Z775 u95 95),(R u101 Z1896 101),(R (R Z2884 u52 52) u64 64),Z3899⟩,⟨Z1001,(R u121 Z2102 121),Z3198,(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4060 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1040,Z2201,Z3322⟩,⟨(R u78 Z288 78),(R (R Z1311 u28 28) u58 58),Z2437,Z3618⟩,⟨Z558,(R u36 Z1728 36),(R (R Z2698 u100 100) u120 120),Z3792⟩,⟨Z894,Z1957,(R u121 Z3027 121),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4127,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R u37 Z2281 37),Z3425⟩,⟨Z382,Z1387,Z2484,Z3668⟩,⟨(R u78 Z650 78),(R Z1791 u33 33),Z2768,Z3833⟩,⟨Z924,(R u101 Z1996 101),Z3096,Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4145,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1158 85),(R u42 Z2335 42),Z3501⟩,⟨(R u1 Z421 1),(R u85 Z1482 85),Z2580,Z3735⟩,⟨(R u78 Z722 78),(R u37 Z1875 37),(R u63 Z2814 63),Z3876⟩,⟨Z971,Z2031,Z3166,Z4012⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z1230 u96 96) u120 120),Z2387,Z3559⟩,⟨(R u42 (R u12 Z474 12) 42),(R u78 Z1546 78),Z2626,Z3764⟩,⟨(R u32 (R u12 Z796 12) 32),Z1905,(R u57 Z2925 57),Z3905⟩,⟨(R (R Z1014 u28 28) u52 52),(R u42 Z2122 42),(R Z3207 u122 122),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),Z2217,Z3327⟩,⟨(R u78 Z293 78),Z1325,(R (R Z2458 u44 44) u64 64),Z3645⟩,⟨(R u12 Z567 12),Z1757,(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨Z898,(R u37 Z1961 37),(R u121 Z3040 121),(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u37 Z2291 37),Z3433⟩,⟨Z396,Z1391,Z2488,Z3707⟩,⟨(R u78 Z702 78),Z1811,Z2777,Z3858⟩,⟨Z928,Z2009,(R Z3100 u122 122),Z4000⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4150 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),(R u42 Z2346 42),Z3509⟩,⟨(R u65 Z440 65),Z1500,(R Z2591 u122 122),Z3746⟩,⟨Z759,(R u37 Z1885 37),(R (R Z2856 u120 120) u127 127),Z3880⟩,⟨Z981,(R (R Z2058 u100 100) u120 120),(R (R Z3181 u58 58) u64 64),(R Z4018 u27 27)⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1265 121),(R u63 Z2399 63),Z3564⟩,⟨(R u78 Z502 78),(R u32 (R u31 Z1614 31) 32),Z2639,Z3774⟩,⟨Z812,(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3911⟩,⟨Z1020,(R (R (R u42 Z2140 42) u44 44) u58 58),(R u63 (R u31 Z3227 31) 63),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4093,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),Z2221,Z3335⟩,⟨Z334,(R Z1337 u122 122),Z2472,Z3654⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u36 Z1770 36),(R u101 (R u85 Z2742 85) 101),Z3825⟩,⟨Z903,(R u37 Z1972 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),(R u101 Z2316 101),Z3439⟩,⟨Z403,Z1424,Z2537,Z3713⟩,⟨(R u78 Z707 78),(R u36 Z1822 36),Z2798,Z3862⟩,⟨Z932,Z2019,(R u63 (R u57 Z3106 57) 63),Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4155 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1195,(R u78 Z2365 78),Z3515⟩,⟨(R u65 Z449 65),Z1518,Z2606,Z3755⟩,⟨(R Z771 u95 95),(R u101 Z1891 101),(R (R Z2880 u52 52) u64 64),Z3884⟩,⟨Z988,(R u57 (R u42 Z2070 42) 57),Z3186,Z4026⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u121 Z1277 121),Z2413,Z3570⟩,⟨(R u12 Z521 12),(R u101 (R u65 Z1698 65) 101),Z2644,Z3780⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),(R u121 Z2938 121),Z3915⟩,⟨Z1024,Z2170,(R (R (R Z3312 u96 96) u120 120) u127 127),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4057 u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,(R (R Z2195 u44 44) u59 59),Z3318⟩,⟨(R u78 Z284 78),Z1296,(R Z2429 u127 127),Z3615⟩,⟨Z555,(R u36 Z1724 36),Z2682,Z3787⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),(R u121 Z2943 121),(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4124,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R Z1075 u69 69) 85),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3395⟩,⟨(R Z349 u69 69),Z1370,Z2480,Z3663⟩,⟨(R u78 Z645 78),Z1782,Z2765,Z3830⟩,⟨Z921,(R u101 Z1987 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),Z2329,Z3495⟩,⟨(R u1 Z411 1),(R (R Z1446 u76 76) u96 96),(R (R Z2563 u52 52) u58 58),Z3721⟩,⟨(R u78 Z719 78),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2806,Z3873⟩,⟨Z967,(R u36 Z2028 36),(R u121 Z3150 121),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R Z4162 u120 120),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u32 Z1202 32),Z2382,Z3525⟩,⟨(R u42 (R u12 Z463 12) 42),(R u78 Z1543 78),(R (R Z2618 u52 52) u59 59),Z3761⟩,⟨(R Z776 u95 95),(R u101 Z1898 101),(R (R Z2885 u52 52) u64 64),Z3900⟩,⟨(R Z1010 u28 28),(R u121 Z2106 121),Z3199,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4061 u27 27) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1041,Z2203,Z3323⟩,⟨Z289,(R (R Z1312 u28 28) u58 58),Z2439,Z3619⟩,⟨(R Z559 u76 76),(R u42 Z1729 42),(R (R Z2699 u100 100) u120 120),Z3810⟩,⟨Z895,Z1958,(R u121 Z3028 121),(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4128,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u37 Z2284 37),Z3427⟩,⟨Z383,(R Z1388 u95 95),Z2485,Z3670⟩,⟨(R u78 Z651 78),Z1808,Z2770,Z3835⟩,⟨Z925,(R u101 Z1997 101),Z3097,Z3997⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4146,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),(R u42 Z2340 42),Z3505⟩,⟨Z429,(R u85 Z1490 85),Z2586,Z3742⟩,⟨(R u78 Z723 78),(R u37 Z1876 37),(R u63 Z2823 63),Z3877⟩,⟨Z972,Z2035,Z3178,Z4013⟩⟩,⟨⟨(R u36 Z157 36),Z1235,(R u63 Z2388 63),Z3560⟩,⟨(R u42 (R u12 Z475 12) 42),(R Z1548 u96 96),Z2627,Z3765⟩,⟨(R u32 Z797 32),(R u37 Z1906 37),(R u57 Z2926 57),Z3908⟩,⟨(R (R Z1015 u28 28) u52 52),(R u42 Z2124 42),(R Z3209 u122 122),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),Z2218,Z3328⟩,⟨(R Z296 u69 69),Z1328,(R (R Z2460 u44 44) u64 64),Z3649⟩,⟨(R u12 Z576 12),(R (R Z1760 u100 100) u106 106),(R u37 (R u21 Z2719 21) 37),Z3817⟩,⟨Z899,(R u37 Z1969 37),(R u121 Z3041 121),(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4133,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1102,Z2299,Z3434⟩,⟨Z400,(R Z1392 u95 95),(R u57 Z2490 57),Z3708⟩,⟨(R u78 Z703 78),(R Z1813 u100 100),Z2778,Z3859⟩,⟨Z929,Z2011,(R Z3101 u122 122),Z4001⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4151,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1180 u95 95),(R Z2353 u14 14),Z3510⟩,⟨(R u65 Z441 65),(R u32 Z1511 32),(R Z2592 u122 122),Z3747⟩,⟨Z761,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2862,Z3881⟩,⟨Z982,(R (R Z2060 u100 100) u120 120),(R Z3182 u64 64),Z4021⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u121 Z1268 121),(R Z2404 u15 15),Z3566⟩,⟨(R (R Z509 u76 76) u106 106),(R u32 Z1620 32),Z2641,Z3775⟩,⟨(R u78 Z818 78),(R u37 Z1911 37),(R u121 Z2935 121),Z3912⟩,⟨Z1021,(R (R (R u42 Z2141 42) u44 44) u58 58),(R u63 (R u31 Z3231 31) 63),Z4044⟩⟩⟩,⟨⟨⟨⟨Z35,Z4094,Z35,Z35⟩,(R u85 Z1066 85),Z2222,Z3337⟩,⟨Z335,(R Z1338 u122 122),Z2473,Z3656⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u36 Z1771 36),(R u101 (R u85 Z2745 85) 101),Z3826⟩,⟨Z904,(R u37 Z1974 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨Z87,(R Z4137 u120 120),Z87,Z87⟩,(R u85 Z1107 85),(R u101 Z2317 101),Z3447⟩,⟨Z404,Z1429,Z2541,Z3715⟩,⟨(R u78 Z714 78),(R u36 Z1831 36),Z2799,Z3863⟩,⟨Z936,(R u36 Z2022 36),(R u57 Z3111 57),Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1197 32),Z2369,Z3517⟩,⟨(R u65 Z450 65),(R (R Z1525 u14 14) u29 29),Z2607,Z3756⟩,⟨Z772,(R u101 Z1892 101),(R (R Z2881 u52 52) u64 64),Z3885⟩,⟨Z989,(R u57 (R u42 Z2074 42) 57),Z3187,Z4027⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u121 Z1280 121),Z2415,Z3598⟩,⟨(R (R Z538 u15 15) u27 27),(R u101 (R u65 Z1703 65) 101),Z2645,Z3782⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),(R u121 Z2939 121),Z3916⟩,⟨Z1026,Z2188,(R (R Z3313 u96 96) u127 127),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z4058 u27 27),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1038,Z2198,Z3319⟩,⟨Z285,Z1305,(R Z2432 u127 127),Z3616⟩,⟨Z556,(R u42 (R u36 Z1726 36) 42),Z2688,Z3789⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),(R u121 Z2944 121),(R (R Z3965 u15 15) u27 27)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4125,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,Z2276,Z3401⟩,⟨(R Z352 u69 69),Z1375,Z2482,Z3665⟩,⟨(R u78 Z647 78),Z1783,Z2766,Z3831⟩,⟨Z922,(R u101 Z1988 101),Z3086,(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1128,(R u42 Z2330 42),Z3496⟩,⟨(R u1 Z414 1),(R u85 Z1478 85),(R (R Z2565 u52 52) u58 58),Z3722⟩,⟨(R u78 Z720 78),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u63 Z2811 63),Z3874⟩,⟨Z969,(R u36 Z2029 36),(R Z3155 u127 127),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4163 u120 120),(R u36 Z151 36),(R u36 Z151 36)⟩,Z1214,Z2383,Z3534⟩,⟨(R u42 Z469 42),Z1544,(R (R Z2619 u52 52) u59 59),Z3762⟩,⟨Z777,(R u101 Z1901 101),(R u57 Z2923 57),Z3901⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2109 121),(R Z3205 u122 122),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4062 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1048 21),Z2205,Z3325⟩,⟨(R u78 Z290 78),(R (R Z1314 u28 28) u58 58),Z2444,Z3620⟩,⟨(R Z560 u76 76),(R u42 Z1730 42),Z2700,Z3813⟩,⟨Z896,(R u37 Z1959 37),(R u121 Z3029 121),(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4129 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),(R u37 Z2287 37),Z3428⟩,⟨Z384,(R Z1389 u95 95),Z2486,Z3680⟩,⟨(R Z670 u69 69),Z1809,Z2771,Z3840⟩,⟨Z926,(R u101 Z1998 101),Z3098,Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),(R u42 Z2341 42),Z3506⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),(R Z2588 u122 122),Z3743⟩,⟨Z751,(R u37 Z1879 37),(R Z2829 u23 23),Z3878⟩,⟨Z979,Z2046,(R (R Z3179 u58 58) u64 64),Z4014⟩⟩,⟨⟨(R u12 Z158 12),(R u57 Z1245 57),(R u63 Z2390 63),Z3561⟩,⟨(R u42 Z479 42),(R u32 (R u31 Z1608 31) 32),Z2630,Z3769⟩,⟨(R u78 Z805 78),(R u37 Z1907 37),(R u57 Z2927 57),Z3909⟩,⟨Z1016,(R u42 Z2135 42),(R Z3210 u122 122),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),Z2219,Z3331⟩,⟨Z300,Z1331,(R (R Z2461 u44 44) u64 64),Z3652⟩,⟨(R (R u12 Z586 12) u28 28),(R (R Z1762 u100 100) u106 106),(R u37 (R u21 Z2720 21) 37),Z3820⟩,⟨Z900,(R u37 Z1970 37),(R Z3050 u127 127),(R (R Z3977 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),(R u101 Z2304 101),Z3436⟩,⟨Z401,(R Z1393 u95 95),(R Z2511 u33 33),Z3710⟩,⟨(R u78 Z704 78),(R Z1814 u100 100),Z2796,Z3860⟩,⟨Z930,(R u36 Z2016 36),(R Z3102 u122 122),Z4002⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2358,Z3512⟩,⟨(R u65 Z443 65),(R u32 Z1513 32),(R Z2593 u122 122),Z3749⟩,⟨Z763,(R u101 Z1889 101),Z2863,Z3882⟩,⟨Z983,Z2064,(R Z3183 u58 58),Z4024⟩⟩,⟨⟨Z173,(R u121 Z1271 121),Z2409,Z3568⟩,⟨Z512,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2642,Z3776⟩,⟨Z830,(R u37 Z1913 37),(R u121 Z2936 121),Z3913⟩,⟨Z1022,(R (R u42 Z2142 42) u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4096 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),Z2255,Z3339⟩,⟨Z343,(R Z1339 u122 122),Z2474,Z3658⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u36 Z1773 36),(R u101 (R u85 Z2746 85) 101),Z3827⟩,⟨Z906,Z1983,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨Z88,Z4138,Z88,Z88⟩,(R u85 Z1108 85),(R u101 Z2320 101),Z3488⟩,⟨Z405,Z1435,Z2551,Z3716⟩,⟨(R u78 Z716 78),(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2801 u120 120),Z3864⟩,⟨Z946,(R u36 Z2023 36),(R u63 (R u57 Z3117 57) 63),Z4006⟩⟩,⟨⟨⟨Z139,Z4157,Z139,Z139⟩,(R u32 Z1199 32),(R u78 Z2370 78),Z3519⟩,⟨Z455,(R u78 Z1532 78),Z2613,Z3758⟩,⟨(R Z773 u95 95),(R u101 Z1894 101),(R Z2882 u52 52),Z3886⟩,⟨Z990,(R u57 Z2076 57),Z3188,Z4028⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1282,Z2417,Z3604⟩,⟨Z550,(R u101 (R u65 Z1704 65) 101),Z2646,Z3783⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1935 101),(R u121 Z2940 121),(R Z3961 u15 15)⟩,⟨Z1029,(R (R Z2191 u44 44) u59 59),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z4052 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4059 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1039,Z2200,Z3321⟩,⟨(R u78 Z287 78),(R (R Z1310 u28 28) u58 58),Z2435,Z3617⟩,⟨Z557,(R u42 (R u36 Z1727 36) 42),(R (R Z2696 u100 100) u120 120),Z3791⟩,⟨Z883,(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4126,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R u37 Z2278 37),Z3410⟩,⟨Z378,Z1381,Z2483,Z3666⟩,⟨(R u78 Z648 78),Z1785,Z2767,Z3832⟩,⟨Z923,(R u101 Z1995 101),Z3095,Z3990⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4144 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),Z2332,Z3500⟩,⟨(R u1 Z420 1),(R u85 Z1481 85),(R (R Z2567 u52 52) u58 58),Z3724⟩,⟨(R u78 Z721 78),(R u37 Z1873 37),Z2812,Z3875⟩,⟨Z970,(R u36 Z2030 36),Z3158,Z4011⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4165,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1220,(R u63 Z2385 63),Z3557⟩,⟨(R u12 Z473 12),(R u78 Z1545 78),(R Z2620 u59 59),Z3763⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),(R Z3902 u27 27)⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2112 u106 106),(R Z3206 u122 122),(R Z4034 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4063 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R u21 (R Z1059 u5 5) 21) u23 23) u29 29),Z2211,Z3326⟩,⟨(R u78 Z291 78),Z1316,(R (R Z2456 u44 44) u64 64),Z3644⟩,⟨(R u12 Z566 12),(R u42 Z1732 42),(R u37 (R u21 Z2710 21) 37),Z3814⟩,⟨Z897,(R u37 Z1960 37),(R u121 Z3039 121),(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4130,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1083 21),(R u37 Z2290 37),Z3432⟩,⟨Z389,(R Z1390 u95 95),Z2487,Z3689⟩,⟨(R u78 Z698 78),Z1810,Z2776,Z3854⟩,⟨Z927,(R u101 Z2000 101),(R Z3099 u122 122),Z3999⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4149,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),Z2343,Z3508⟩,⟨(R u65 Z437 65),(R Z1496 u95 95),(R Z2589 u122 122),Z3745⟩,⟨Z757,(R u37 Z1880 37),Z2851,Z3879⟩,⟨Z980,Z2052,(R (R Z3180 u58 58) u64 64),Z4017⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1256 u27 27) u29 29),(R u63 Z2394 63),Z3563⟩,⟨(R u78 Z491 78),(R u32 (R u31 Z1609 31) 32),Z2636,Z3773⟩,⟨(R u78 Z807 78),(R u37 Z1908 37),(R u57 Z2928 57),Z3910⟩,⟨Z1017,(R (R (R u42 Z2138 42) u44 44) u58 58),(R u63 Z3225 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),Z2220,Z3333⟩,⟨Z331,(R Z1336 u122 122),Z2467,Z3653⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z1765,(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨Z901,(R u37 Z1971 37),Z3052,(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4135,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1104 85),(R u101 Z2310 101),Z3437⟩,⟨Z402,Z1422,(R u121 Z2516 121),Z3712⟩,⟨(R u78 Z706 78),(R u36 Z1819 36),Z2797,Z3861⟩,⟨Z931,(R u36 Z2017 36),Z3105,Z4003⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4154 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1193 32),(R u78 Z2359 78),Z3514⟩,⟨(R u65 Z447 65),(R u32 Z1515 32),Z2594,Z3752⟩,⟨Z765,(R u101 Z1890 101),Z2869,Z3883⟩,⟨Z985,(R u57 (R u42 Z2067 42) 57),(R (R Z3184 u58 58) u64 64),Z4025⟩⟩,⟨⟨Z179,(R u121 Z1274 121),Z2412,Z3569⟩,⟨(R u12 Z516 12),(R u101 (R u65 Z1692 65) 101),Z2643,Z3778⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R u121 Z2937 121),(R Z3914 u120 120)⟩,⟨Z1023,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3302,(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4098,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1069 85),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3341⟩,⟨Z344,(R Z1340 u122 122),Z2475,Z3660⟩,⟨(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29),(R u36 Z1774 36),Z2753,Z3828⟩,⟨Z908,(R u101 Z1985 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3983⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4139,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),(R u101 Z2322 101),Z3491⟩,⟨Z406,(R (R Z1441 u76 76) u96 96),Z2560,Z3718⟩,⟨(R u78 Z717 78),(R (R u36 Z1840 36) u44 44),(R Z2802 u120 120),Z3866⟩,⟨(R (R Z957 u23 23) u27 27),(R u36 Z2024 36),(R u121 Z3137 121),Z4007⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,(R u32 Z1200 32),(R u78 Z2371 78),Z3521⟩,⟨Z459,Z1533,(R (R Z2615 u52 52) u59 59),Z3759⟩,⟨(R Z774 u95 95),(R u101 Z1895 101),(R Z2883 u64 64),(R Z3897 u15 15)⟩,⟨Z992,(R u57 Z2080 57),Z3193,Z4029⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1288,Z2421,Z3613⟩,⟨Z551,Z1712,Z2675,Z3784⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),(R u121 Z2941 121),(R Z3962 u15 15)⟩,⟨Z1032,(R (R Z2193 u44 44) u59 59),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4055 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
