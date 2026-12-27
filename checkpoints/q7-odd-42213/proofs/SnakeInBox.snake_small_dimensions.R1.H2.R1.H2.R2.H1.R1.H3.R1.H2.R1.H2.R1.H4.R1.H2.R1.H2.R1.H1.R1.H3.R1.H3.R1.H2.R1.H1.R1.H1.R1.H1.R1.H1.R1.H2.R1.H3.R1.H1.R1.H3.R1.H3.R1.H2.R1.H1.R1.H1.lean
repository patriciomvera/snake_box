import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2543215 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1564859) (lf 9372026984762365821102) (lf 117661971955796)) (node (lf 7674638256168252850316) (lf 13758931085) (lf 141304358887615) (lf 7674638256168252850316)) (node (lf 10805780625) (lf 1540278906820018198) (lf 3408193) (lf 10805780625)) (node (lf 16040583343) (lf 129757942939812) (lf 3187075) (lf 16040583343))) (node (node (lf 13221568645) (lf 811075) (lf 1007699) (lf 16644882534)) (node (lf 14295408773) (lf 7583965263) (lf 141303956250849) (lf 14295408773)) (node (lf 12148056197) (lf 123709622493337) (lf 3244363) (lf 12148056197)) (node (lf 1080961229026328744) (lf 62129454243881) (lf 10201726992) (lf 1080961229026328744))) (node (node (lf 13355835527) (lf 5839052807) (lf 2056315) (lf 13355835527)) (node (lf 14429642887) (lf 132506252353681) (lf 3482023) (lf 14429642887)) (node (lf 10920940892388331929608) (lf 68725987057749) (lf 3473751) (lf 10920940892388331929608)) (node (lf 846776247694688404) (lf 1941613) (lf 15033630816) (lf 846776247694688404))) (node (node (lf 13758472325) (lf 745551) (lf 1711436586065690684) (lf 13758472325)) (node (lf 103364831690900) (lf 1744981) (lf 3408169) (lf 103364831690900)) (node (lf 11611185293) (lf 1585320401457348640) (lf 3457383) (lf 11611185293)) (node (lf 12550824091) (lf 62129856897103) (lf 2031779) (lf 12550824091)))) (node (node (node (lf 1597573) (lf 17114325167) (lf 13577312605488510992464) (lf 16644735060)) (node (lf 3422724115) (lf 5302181903) (lf 140754603163838) (lf 3422724115)) (node (lf 319523) (lf 118211661586583) (lf 3522881) (lf 319523)) (node (lf 3288719401) (lf 13208337187768711561254) (lf 3416479) (lf 3288719401))) (node (node (lf 13221666949) (lf 1613893) (lf 679987) (lf 2031851)) (node (lf 152837887811590) (lf 62128917192781) (lf 1157564758855909600) (lf 152837887811590)) (node (lf 56627600613383) (lf 1008925627905638552) (lf 3359055) (lf 56627600613383)) (node (lf 3557187603) (lf 16712016103) (lf 131951059927056) (lf 3557187603))) (node (node (lf 7305658333200028598407) (lf 127007486173319) (lf 8523833435) (lf 7305658333200028598407)) (node (lf 14563877013) (lf 1728595) (lf 3457297) (lf 14563877013)) (node (lf 483373) (lf 12839492374438441861196) (lf 3277149) (lf 483373)) (node (lf 1368215) (lf 13429788191944845393964) (lf 16107372656) (lf 1368215))) (node (node (lf 9731956871) (lf 1794253) (lf 140754468946156) (lf 9731956871)) (node (lf 104464343318678) (lf 1531274456545771540) (lf 3522857) (lf 104464343318678)) (node (lf 15906218125) (lf 140752589619408) (lf 3309933) (lf 15906218125)) (node (lf 4094124085) (lf 69826438291535) (lf 139649252048936) (lf 4094124085)))) (node (node (node (lf 1597587) (lf 4228259873) (lf 13577312604388730732592) (lf 126458870415456)) (node (lf 1220629) (lf 14027448519) (lf 141304359002353) (lf 1220629)) (node (lf 1351717) (lf 118761685827734) (lf 3375433) (lf 1351717)) (node (lf 7583703085) (lf 127008828350631) (lf 3539325) (lf 7583703085))) (node (node (lf 1543577607) (lf 14295867589) (lf 1859795) (lf 16913465468)) (node (lf 1253527) (lf 62128917192721) (lf 3195139) (lf 1253527)) (node (lf 15503581351) (lf 6376104027) (lf 3391829) (lf 15503581351)) (node (lf 1482805) (lf 1117024664621465768) (lf 1245219) (lf 1482805))) (node (node (lf 2751602697) (lf 4765294601) (lf 16980598971) (lf 2751602697)) (node (lf 155037179789339) (lf 6107619411) (lf 3211543) (lf 155037179789339)) (node (lf 1053944579064430754) (lf 69825498701911) (lf 3408225) (lf 1053944579064430754)) (node (lf 1384601) (lf 139104396091597) (lf 11275624488) (lf 1384601))) (node (node (lf 13892706439) (lf 6241787981) (lf 140754468831420) (lf 13892706439)) (node (lf 6509830161) (lf 119311307415701) (lf 3326251) (lf 6509830161)) (node (lf 7449468967) (lf 1859683) (lf 3408241) (lf 7449468967)) (node (lf 68723570810925) (lf 132507192058063) (lf 138550545711156) (lf 68723570810925)))) (node (node (node (lf 2483200005) (lf 175925887369248) (lf 8892402629997261095088) (lf 16644833376)) (node (lf 10268876947) (lf 13893165199) (lf 141304358904033) (lf 10268876947)) (node (lf 11611218085) (lf 136904298930391) (lf 3490121) (lf 11611218085)) (node (lf 7583703057) (lf 1044962122311188646) (lf 3441023) (lf 7583703057))) (node (node (lf 4765048839) (lf 1630279) (lf 17249018089) (lf 4765048839)) (node (lf 1237139) (lf 132505178595473) (lf 3326211) (lf 1237139)) (node (lf 1384489) (lf 53332555817045) (lf 3539285) (lf 1384489)) (node (lf 1387137825643986964) (lf 1007723) (lf 1245251) (lf 1387137825643986964))) (node (node (lf 9731940485) (lf 1477237857080344584) (lf 9372081034554964132026) (lf 9731940485)) (node (lf 12684845197) (lf 14295916691) (lf 3326241) (lf 12684845197)) (node (lf 12685025453) (lf 1843297) (lf 3514795) (lf 12685025453)) (node (lf 136351522816152) (lf 139104127393965) (lf 1335403) (lf 136351522816152))) (node (node (lf 82209907429036952849055752) (lf 7315628109) (lf 1720444884832075838) (lf 82209907429036952849055752)) (node (lf 1843361) (lf 118761551593620) (lf 3506485) (lf 1843361)) (node (lf 12819226791) (lf 129757943185604) (lf 3506545) (lf 12819226791)) (node (lf 1135011022429913260) (lf 140203773452495) (lf 16107044931) (lf 1135011022429913260))))) (node (node (node (node (lf 1106053) (lf 17114325179) (lf 9372022478413690945710) (lf 123159530176596)) (node (lf 7674638256168252850312) (lf 15906480269) (lf 140204578824383) (lf 7674638256168252850312)) (node (lf 15100813465) (lf 1540282755446259734) (lf 3440961) (lf 15100813465)) (node (lf 16040452239) (lf 1892455) (lf 3219847) (lf 16040452239))) (node (node (lf 11074117765) (lf 1614019) (lf 1007667) (lf 139653412798566)) (node (lf 7822230218758660702340) (lf 62128917192783) (lf 1157564759124410608) (lf 7822230218758660702340)) (node (lf 6641602578041397330052) (lf 136903762026649) (lf 3260747) (lf 6641602578041397330052)) (node (lf 1080961229026295952) (lf 7047274537) (lf 92368640737296) (lf 1080961229026295952))) (node (node (lf 11208417415) (lf 6912794631) (lf 8523849851) (lf 11208417415)) (node (lf 1761431) (lf 1080987069898670284) (lf 3514795) (lf 1761431)) (node (lf 10920940892388331913224) (lf 68725987057741) (lf 3490135) (lf 10920940892388331913224)) (node (lf 1466535) (lf 68727060930637) (lf 15436284006) (lf 1466535))) (node (node (lf 13758734477) (lf 12175328519692063703106) (lf 1711436586065559612) (lf 13758734477)) (node (lf 103364831641740) (lf 51132995625029) (lf 3424553) (lf 103364831641740)) (node (lf 15906218149) (lf 1585320401457250336) (lf 3506535) (lf 15906218149)) (node (lf 16845856923) (lf 62129856897071) (lf 16912769148) (lf 16845856923)))) (node (node (node (lf 1204359) (lf 2089151) (lf 13577312605488510992432) (lf 123159664394326)) (node (lf 82814444134824463330082835) (lf 7449862223) (lf 140754603065534) (lf 82814444134824463330082835)) (node (lf 1351843) (lf 118761685926086) (lf 3547567) (lf 1351843)) (node (lf 7583703087) (lf 13208364209916567142438) (lf 3441021) (lf 7583703087))) (node (node (lf 13221798021) (lf 5704884293) (lf 2056419) (lf 16644964464)) (node (lf 10268893331) (lf 7584096337) (lf 1157563659344281824) (lf 10268893331)) (node (lf 10846892702916925472774) (lf 1117012018962530456) (lf 3178833) (lf 10846892702916925472774)) (node (lf 1482931) (lf 15638257833) (lf 16644177936) (lf 1482931))) (node (node (lf 1122313) (lf 127008023044231) (lf 8523833403) (lf 1122313)) (node (lf 14563942553) (lf 5839167571) (lf 3522833) (lf 14563942553)) (node (lf 10994736881380318609442) (lf 53332690034775) (lf 3342685) (lf 10994736881380318609442)) (node (lf 104465551376534) (lf 16980517101) (lf 2031768) (lf 104465551376534))) (node (node (lf 11745239183) (lf 1695939) (lf 1153060609606910140) (lf 11745239183)) (node (lf 104464343285902) (lf 1531270608053633044) (lf 3162411) (lf 104464343285902)) (node (lf 1433647) (lf 123709555343520) (lf 3211631) (lf 1433647)) (node (lf 68723570860085) (lf 69826438291503) (lf 123157382692916) (lf 68723570860085)))) (node (node (node (lf 873787397950718084) (lf 175926021685296) (lf 141303419363565) (lf 15033262176)) (node (lf 46732801122323) (lf 16040730831) (lf 141304359002337) (lf 46732801122323)) (node (lf 29140078370853) (lf 118211594469526) (lf 3408201) (lf 29140078370853)) (node (lf 3288670225) (lf 131407143297191) (lf 3359103) (lf 3288670225))) (node (node (lf 4764803079) (lf 13758931077) (lf 1859763) (lf 17047683198)) (node (lf 14429659287) (lf 101553901350691461298487312) (lf 3227907) (lf 14429659287)) (node (lf 127005338427527) (lf 6376087635) (lf 3424597) (lf 127005338427527)) (node (lf 33538661720085) (lf 893035) (lf 1335448) (lf 33538661720085))) (node (node (lf 84122371432583) (lf 5436383241) (lf 17114816731) (lf 84122371432583)) (node (lf 1269907) (lf 5839151123) (lf 3326231) (lf 1269907)) (node (lf 1417261) (lf 69825498701903) (lf 3440993) (lf 1417261)) (node (lf 2039977) (lf 16980484301) (lf 1597603) (lf 2039977))) (node (node (lf 13892968591) (lf 7315529805) (lf 2089087) (lf 13892968591)) (node (lf 158336117121040) (lf 118761551708356) (lf 3375413) (lf 158336117121040)) (node (lf 12819243183) (lf 1892579) (lf 3441009) (lf 12819243183)) (node (lf 16980091067) (lf 132507192058031) (lf 15033172035) (lf 16980091067)))) (node (node (node (lf 4630683653) (lf 565315) (lf 9445818464106941382832) (lf 139653010145376)) (node (lf 14295408787) (lf 16040714383) (lf 141304224751857) (lf 14295408787)) (node (lf 11342749829) (lf 123709622509721) (lf 3539273) (lf 11342749829)) (node (lf 132503030849681) (lf 1071983720075411622) (lf 3473791) (lf 132503030849681))) (node (node (lf 9597689991) (lf 5839118407) (lf 17249018073) (lf 9597689991)) (node (lf 14429642899) (lf 132506252353741) (lf 3350935) (lf 14429642899)) (node (lf 57727649128457) (lf 68725987057755) (lf 3359063) (lf 57727649128457)) (node (lf 11363464594523139899412) (lf 1941739) (lf 1597592) (lf 11363464594523139899412))) (node (node (lf 11611021453) (lf 1477237857751449608) (lf 2072701) (lf 11611021453)) (node (lf 12684894357) (lf 14698602707) (lf 3227941) (lf 12684894357)) (node (lf 11879686285) (lf 53332690051105) (lf 3539297) (lf 11879686285)) (node (lf 4094124059) (lf 9298240007368015970476) (lf 1925283) (lf 4094124059))) (node (node (lf 6493974569610265067656) (lf 14027432133) (lf 1720444884831944766) (lf 6493974569610265067656)) (node (lf 10805780625) (lf 1761367) (lf 3522869) (lf 10805780625)) (node (lf 11745419407) (lf 129757943185572) (lf 3539313) (lf 11745419407)) (node (lf 1564735) (lf 140203773452463) (lf 2031683) (lf 1564735))))) (node (node (node (node (lf 1204357) (lf 17114325179) (lf 1974385) (lf 126458065109076)) (node (lf 7674638256168252833928) (lf 1062963875027648652) (lf 140754603163886) (lf 7674638256168252833928)) (node (lf 15100813457) (lf 119311441748167) (lf 3473729) (lf 15100813457)) (node (lf 8781505959783715618958) (lf 13208364209916567371846) (lf 3375485) (lf 8781505959783715618958))) (node (node (lf 13221601413) (lf 1630403) (lf 811091) (lf 16107044971)) (node (lf 1237015) (lf 6510223437) (lf 1157564759124410592) (lf 1237015)) (node (lf 1368103) (lf 136904298930329) (lf 3293515) (lf 1368103)) (node (lf 1466419) (lf 7584161833) (lf 98965710602256) (lf 1466419))) (node (node (lf 13355901063) (lf 56630687948871) (lf 8389615707) (lf 13355901063)) (node (lf 14429642887) (lf 1080987069898670224) (lf 3547567) (lf 14429642887)) (node (lf 11342766245) (lf 68725718556749) (lf 3539287) (lf 11342766245)) (node (lf 1564839) (lf 68727060930605) (lf 1245291) (lf 1564839))) (node (node (lf 918828891648401540) (lf 1695949) (lf 1711436585126035516) (lf 918828891648401540)) (node (lf 855771900466610318) (lf 51132995510293) (lf 3457321) (lf 855771900466610318)) (node (lf 12684992653) (lf 1585320401323032608) (lf 3539303) (lf 12684992653)) (node (lf 9224227824150620029082) (lf 69826572574799) (lf 98967321215016) (lf 9224227824150620029082)))) (node (node (node (lf 1597575) (lf 17114325167) (lf 13577312605488510795824) (lf 131955757547606)) (node (lf 14161240211) (lf 7449731087) (lf 140204511707326) (lf 14161240211)) (node (lf 1368227) (lf 118761685926038) (lf 3178821) (lf 1368227)) (node (lf 3288703017) (lf 131407277777095) (lf 3473789) (lf 3288703017))) (node (node (lf 7231862348606289805445) (lf 5704818693) (lf 2056403) (lf 138554572243056)) (node (lf 10268893331) (lf 6510223377) (lf 3162371) (lf 10268893331)) (node (lf 127005338443943) (lf 1117015867454570648) (lf 3342673) (lf 127005338443943)) (node (lf 1532083) (lf 136905372803303) (lf 138548129792016) (lf 1532083))) (node (node (lf 2751537159) (lf 963883583311200390) (lf 17114833147) (lf 2751537159)) (node (lf 14563877001) (lf 6107603027) (lf 3358995) (lf 14563877001)) (node (lf 1433773) (lf 69825498701915) (lf 3318163) (lf 1433773)) (node (lf 1482905) (lf 16175177933) (lf 16912679036) (lf 1482905))) (node (node (lf 13892722831) (lf 1794255) (lf 140754468946108) (lf 13892722831)) (node (lf 104463940632718) (lf 1531274456545656852) (lf 3244331) (lf 104463940632718)) (node (lf 4228259887) (lf 140752589619360) (lf 3285391) (lf 4228259887)) (node (lf 4094074925) (lf 110620845065368920025317422) (lf 131953475846196) (lf 4094074925)))) (node (node (node (lf 1409359877) (lf 175926021685280) (lf 9445818464107210014928) (lf 15772418144)) (node (lf 46732801122309) (lf 14027448463) (lf 141304358969585) (lf 46732801122309)) (node (lf 29139809902597) (lf 136903762043093) (lf 3424585) (lf 29139809902597)) (node (lf 7583703081) (lf 1071984270166999238) (lf 3383707) (lf 7583703081))) (node (node (lf 2617434119) (lf 14295801989) (lf 1728691) (lf 2617434119)) (node (lf 10268893319) (lf 132506252353743) (lf 3252619) (lf 10268893319)) (node (lf 15503515783) (lf 14698569883) (lf 3473749) (lf 15503515783)) (node (lf 1387141674136125476) (lf 909419) (lf 11275534376) (lf 1387141674136125476))) (node (node (lf 84122371432581) (lf 1477237857751449668) (lf 17114816699) (lf 84122371432581)) (node (lf 1532059) (lf 14430150867) (lf 3326235) (lf 1532059)) (node (lf 7315267629) (lf 69825364451415) (lf 3473761) (lf 7315267629)) (node (lf 2039961) (lf 16980484269) (lf 15033720928) (lf 2039961))) (node (node (lf 927837190414786694) (lf 6241755205) (lf 69826438225983) (lf 927837190414786694)) (node (lf 1319065) (lf 118761551708308) (lf 3391797) (lf 1319065)) (node (lf 11879702671) (lf 15638225093) (lf 3457393) (lf 11879702671)) (node (lf 16980091061) (lf 140203907735759) (lf 15033983072) (lf 16980091061)))) (node (node (node (lf 9463472261) (lf 581699) (lf 9445818463007429755056) (lf 15435915366)) (node (lf 10268876933) (lf 1712209) (lf 141304224751841) (lf 10268876933)) (node (lf 12148121765) (lf 136903762043033) (lf 3162443) (lf 12148121765)) (node (lf 132503030833297) (lf 1908841) (lf 3506559) (lf 132503030833297))) (node (node (lf 13355786375) (lf 6912860231) (lf 16712016089) (lf 13355786375)) (node (lf 14429642899) (lf 123709085556881) (lf 3416479) (lf 14429642899)) (node (lf 10920940892388331929636) (lf 68725718605909) (lf 3408215) (lf 10920940892388331929636)) (node (lf 1387141674136010772) (lf 1958123) (lf 14228324436) (lf 1387141674136010772))) (node (node (lf 13758505101) (lf 1477237857751433224) (lf 68726792364093) (lf 13758505101)) (node (lf 846764701211852940) (lf 14430134419) (lf 3227943) (lf 846764701211852940)) (node (lf 15906250925) (lf 53332689952801) (lf 3359079) (lf 15906250925)) (node (lf 12819341499) (lf 1957999) (lf 16107462768) (lf 12819341499))) (node (node (lf 7674566190327676371080) (lf 15906513101) (lf 1720444884026638398) (lf 7674566190327676371080)) (node (lf 15100813465) (lf 1540282755446358086) (lf 3350935) (lf 15100813465)) (node (lf 16040452263) (lf 127558517031076) (lf 3252619) (lf 16040452263)) (node (lf 8523341883) (lf 131407143362735) (lf 2031811) (lf 8523341883))))) (node (node (node (node (lf 1335429) (lf 1564847) (lf 62129856946225) (lf 131955623329876)) (node (lf 1543675923) (lf 1695823) (lf 1153061709118554302) (lf 1543675923)) (node (lf 303139) (lf 119311441649815) (lf 3506497) (lf 303139)) (node (lf 1450033) (lf 13208364209916567371814) (lf 3391869) (lf 1450033))) (node (node (lf 11074183301) (lf 1728707) (lf 811059) (lf 2031723)) (node (lf 152833659912198) (lf 7583965261) (lf 1157564759124345056) (lf 152833659912198)) (node (lf 56628003282983) (lf 1117015867454570708) (lf 3342667) (lf 56628003282983)) (node (lf 3959857203) (lf 16175145191) (lf 123154966773776) (lf 3959857203))) (node (node (lf 13356032135) (lf 127008023109831) (lf 8389615675) (lf 13356032135)) (node (lf 14563877015) (lf 1080987069898653840) (lf 3383707) (lf 14563877015)) (node (lf 385069) (lf 12839366271999406669900) (lf 3178845) (lf 385069)) (node (lf 1564823) (lf 13429734148749316948012) (lf 1925272) (lf 1564823))) (node (node (lf 1171471) (lf 1679555) (lf 141304224768237) (lf 1171471)) (node (lf 87971266216078) (lf 1531274456545771588) (lf 3506473) (lf 87971266216078)) (node (lf 15906349229) (lf 141302345441489) (lf 3178861) (lf 15906349229)) (node (lf 1548349) (lf 69826572574767) (lf 16644374568) (lf 1548349)))) (node (node (node (lf 1335443) (lf 4228358177) (lf 13577312605488242360368) (lf 16644751446)) (node (lf 7748434236364146507923) (lf 100949364644900102929432590) (lf 141304359002361) (lf 7748434236364146507923)) (node (lf 1859747) (lf 972895731106496662) (lf 3227973) (lf 1859747)) (node (lf 62125695672361) (lf 128108608413863) (lf 3506557) (lf 62125695672361))) (node (node (lf 1105927) (lf 11953868503918561476612) (lf 2056371) (lf 139654083887216)) (node (lf 118207768879251) (lf 7583965201) (lf 3187075) (lf 118207768879251)) (node (lf 15503532199) (lf 1794139) (lf 3375445) (lf 15503532199)) (node (lf 1466515) (lf 16712081641) (lf 139647641436176) (lf 1466515))) (node (node (lf 2751537157) (lf 1035941177349128326) (lf 16980599003) (lf 2751537157)) (node (lf 7969714099905612644488) (lf 5704933395) (lf 3178773) (lf 7969714099905612644488)) (node (lf 1532077) (lf 53332690001999) (lf 3375457) (lf 1532077)) (node (lf 2039989) (lf 16175177901) (lf 17046896766) (lf 2039989))) (node (node (lf 11745222791) (lf 1053962173398220994) (lf 139105000063164) (lf 11745222791)) (node (lf 1318945) (lf 119311307530437) (lf 3309867) (lf 1318945)) (node (lf 7449485359) (lf 140752589553824) (lf 3375473) (lf 7449485359)) (node (lf 8389107765) (lf 140203907735783) (lf 16644472884) (lf 8389107765)))) (node (node (node (lf 4630585349) (lf 175926021586976) (lf 9445818464107210014896) (lf 131956428636256)) (node (lf 1243039678052057092) (lf 16040714439) (lf 141304358969569) (lf 1243039678052057092)) (node (lf 10773096719422698307588) (lf 119311441764505) (lf 3457353) (lf 10773096719422698307588)) (node (lf 62125695639569) (lf 1071984270166999206) (lf 3408255) (lf 62125695639569))) (node (node (lf 4764917767) (lf 954875284410613892) (lf 137454121795762) (lf 4764917767)) (node (lf 14429659287) (lf 123709085573265) (lf 3293443) (lf 14429659287)) (node (lf 8486285992611741450374) (lf 137453652033690) (lf 3490133) (lf 8486285992611741450374)) (node (lf 1387141674136125460) (lf 876643) (lf 12080840756) (lf 1387141674136125460))) (node (node (lf 1155085) (lf 1477224662940811272) (lf 16846119099) (lf 1155085)) (node (lf 1794203) (lf 14698586323) (lf 3293473) (lf 1794203)) (node (lf 11879686309) (lf 69825364418639) (lf 3490145) (lf 11879686309)) (node (lf 16711491737) (lf 15906480301) (lf 15436374118) (lf 16711491737))) (node (node (lf 82209907429036952849072136) (lf 7315497029) (lf 1720444884832075870) (lf 82209907429036952849072136)) (node (lf 1319057) (lf 117112082825364) (lf 3424565) (lf 1319057)) (node (lf 16040468655) (lf 15906709701) (lf 3482023) (lf 16040468655)) (node (lf 16980091053) (lf 140203907735727) (lf 15435874371) (lf 16980091053)))) (node (node (node (lf 11074084997) (lf 680003) (lf 1007715) (lf 131956831289446)) (node (lf 14295441557) (lf 6510223439) (lf 141304224686305) (lf 14295441557)) (node (lf 11611185285) (lf 136904298930389) (lf 3195211) (lf 11611185285)) (node (lf 797232803100295312) (lf 7584161895) (lf 3539327) (lf 797232803100295312))) (node (node (lf 11208351879) (lf 6912925767) (lf 140754200363224) (lf 11208351879)) (node (lf 1237127) (lf 132505178579089) (lf 3449251) (lf 1237127)) (node (lf 10920940888539839889416) (lf 53332555767885) (lf 3424599) (lf 10920940888539839889416)) (node (lf 12685058213) (lf 2056427) (lf 14362542166) (lf 12685058213))) (node (node (lf 11610988677) (lf 647245) (lf 1711436586065690716) (lf 11610988677)) (node (lf 87971266199692) (lf 8043744303020015894674) (lf 3375401) (lf 87971266199692)) (node (lf 12684992677) (lf 1585320401457348688) (lf 3424615) (lf 12684992677)) (node (lf 12685107355) (lf 69826572574823) (lf 2031651) (lf 12685107355))) (node (node (lf 7674638247921714299016) (lf 15906480325) (lf 141304358985967) (lf 7674638247921714299016)) (node (lf 15100813457) (lf 1540282755446358038) (lf 3375425) (lf 15100813457)) (node (lf 12819226767) (lf 129757540286628) (lf 3449251) (lf 12819226767)) (node (lf 8523341871) (lf 8855513644349823500462) (lf 16913031292) (lf 8523341871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf231ac23f05f9 0x11ea31bc245069e 0xb2c17f46398886 0x57c0b080dc8c77) (w 0x117c21082e681bb 0x18fe210847a8c7b 0x1444320c5950a75 0xe8c12c83030c87)) (q (w 0x16242c34645847e 0x117c324c5510c8f 0x19361ef84788c97 0x11a2327c42d0909) (w 0x26c00946518796 0x194e17982f50052 0x11a432ac42d05e9 0x196622684688caf))) (q (q (w 0xc3232dc2cb05d1 0x16542c9465d8166 0x198632385708cbf 0x14ba331c40908be) (w 0x1402332c53b0b2a 0x160c28f46678b12 0x19ae226846c8cd3 0x164c336c5950a9d)) (q (w 0x19c607e80ce8cdf 0x13da339c48f087d 0x15dc2a046758afe 0x162429846778ac2) (w 0x14ea33dc5510cf3 0x19f617e866d8cda 0x141c33fc5590aad 0x13d2341c3630d03)))) (q (q (q (w 0x15fc29946858cce 0x1a2621084768d0f 0x1134235468b85fa 0x1a3e2ca84fe8d1b) (w 0x29a348c4930cd5 0x3d4072469389a2 0x39e07a80e68d2b 0x157434bc5950add)) (q (w 0x1a6e1e584708d33 0x98c277854d0a49 0xa34345469d8296 0x12ec27842898512) (w 0x7d4236428d8296 0x134e25d84d289e3 0x4a345c58909e9 0x11c22fec5e10bfa))) (q (q (w 0x19ec1b2469f87a2 0x80e10181508d43 0xbb2347c68f0b25 0x156429b46a18d42) (w 0x1a962ca855c8d47 0x52a353c42905d5 0x1a5c2c944ef89de 0x118c33a858a8b27)) (q (w 0x4441e0837a8d2f 0x9ec13e83788d53 0x16da356c2c30d57 0x16f2357c1d5039e) (w 0x1aa420846b183aa 0x199c2c346a9827a 0x13d42c484e08ccf 0x138c2bf85028d67))))) (q (q (q (q (w 0x1a5e34b81b48d6b 0x194a35bc429036d 0x11c0868225085a 0x98c334856a8d73) (w 0xd0c19d81ff07da 0x1664231863908ee 0x14fc26384bf0b0a 0x110c20282fd0a76)) (q (w 0x12342e784a706a2 0xb542df824d050e 0x7140e184370592 0xd6411c822503de) (w 0x17342dc85c5008e 0xb5432943ed8b6e 0x11c0868225049a 0x144411482548ad7))) (q (q (w 0xaac1d284c705f2 0x4c2e4853b0142 0xb6424d835105fa 0x10dc1f685cf0592) (w 0x8940e281c3091a 0x11c08683830472 0xe3c21f83910726 0x15ac12385bf0d72)) (q (w 0x3bc04185a087db 0xfb409785b48ad7 0x194e2bf853e87db 0x1aba334c2fd0b32) (w 0x3aa1f6c3ed0362 0x5740cf86b981ee 0x1aa20cfc41b082a 0x12fc26084e30aea)))) (q (q (q (w 0x1452260c5030a0a 0x154e2a984e38afe 0x1af61b186bb84b6 0x1ae42d080f100a2) (w 0x67c2e482ab074a 0x74c09881c50b6a 0x122a0cfc3510392 0x67c2e786bf838a)) (q (w 0x1b062268484833f 0xd8c02580510ad5 0x15ae288854f04b6 0x16820cfc43b033d) (w 0x15f425946c380a2 0x1b1e00084ed0d8b 0xf04364c22906f1 0xdf40b183da8d97))) (q (q (w 0x1b1429046cd86f2 0x1162362c2630002 0x192c1af46cf83c6 0x10bc246464b8686) (w 0x12f42c384628da3 0x1b5632484628da7 0x8d436646d786ca 0x1b6e2be85208db3)) (q (w 0x93414c8291033d 0x8941f683150b7e 0xe4c1c780470472 0xfb61a882fc833f) (w 0x161417386cb08bd 0xbf429d84c70a5e 0xd0416583510886 0x168407883648a5f)))))) (q (q (q (q (q (w 0x57425e807f0aa2 0xb9c1bd853107b6 0x8dc01280210056 0xd042e386cd0452) (w 0x144a36ec5bd0b9a 0x1b722c4c5310b12 0x173c24a85c90556 0xb2c11285cd0a5e)) (q (w 0x68a297c2390b7a 0x131c1d2856b0d72 0x4c40e2853b0b6a 0xaac17e81c903a6) (w 0x126c2e785c906a2 0xa64148852f091e 0xbec165824d04ca 0xe3c0238239044a))) (q (q (w 0x68e0cf85bd0722 0x113c19bc0d7066d 0x894137852f85b6 0x68c2df82470b8e) (w 0x95436584108ad7 0xde235cc3a5032a 0x1aa2365c22907a6 0x12fc261857309ce)) (q (w 0x65412a85150a32 0xf4c1bd46a9874a 0x1aa42da81450dbb 0xe441c781250472) (w 0xe441c7856b0d96 0x51624d85c90556 0x7ce0f981f702a1 0xc3225cc4bb0971)))) (q (q (q (w 0xb9c16480c30876 0x7bc35744bb8682 0x1aa60d684368ad7 0x9bc0a882db08ae) (w 0x8a41bc83cd079e 0x14cc25d44578b8e 0x15ac231858b097e 0xd0424a85cf0886)) (q (w 0xe3c086822508ae 0x16f42df82470722 0x5142e681a3033e 0x19fc1af41a38262) (w 0x15c435c44578b3a 0x1b2417344bb8a26 0x118c23284210782 0x12ec25e85310b0e))) (q (q (w 0x68c2e482ab0ad6 0xd041c8838f0472 0x16d40cf85bd0b9a 0x16120a2c145025e) (w 0x15642a141a38c82 0x118c10786388977 0x153c2c2859906c2 0x14ec29f84c7097e)) (q (w 0xd0422182cb05fa 0x9bc1ec8150898f 0x11c4236844f08a2 0x43409883d983e6) (w 0xca421f453b8b8e 0xbec0a2838f06b2 0xf642e64543833e 0x118a35cc5c703de))))) (q (q (q (q (w 0x130410c46c98886 0x13060ca82ab074a 0xd0422f864906c9 0xf04137844f0b9a) (w 0x106c20b829d04fa 0x173220bc4410b8e 0x8941b283410a76 0x54422885cc8837)) (q (w 0x10541e0815d08c2 0x161c2ab841b053a 0x140428384bd0986 0x172420b81870432) (w 0x171c1c981250982 0x4bc2da819f0b7a 0x91c35781310d72 0x10dc2208225021a))) (q (q (w 0x51421f83050386 0xe442a185bf071e 0xf6406b86ce82bb 0x10dc0ae80ef01d2) (w 0xc1c09881c50386 0x434112843f060a 0x5142e38391071e 0x1afc2a185bf048e)) (q (w 0xd820a2c1450726 0x894126415d8cfa 0xc161558364833f 0x10fa183c6d506c1) (w 0xe4c35f438f862a 0xf6622a81508723 0x7bc10c866708c1 0x106e2ac8518882f)))) (q (q (q (w 0x50412d845589ce 0x13060ca83a50556 0xba2273c6870b15 0x162c29b84630842) (w 0x13dc27c84bf0986 0x12d425980008987 0x12fc29982e88967 0x118c0db858b0852)) (q (w 0x4441c044b58986 0x19941f644bf8782 0x3a227bc2cb05d2 0x9dc22f450781aa) (w 0x12bc2b383c684ef 0x13a2299c2630a3a 0x4b40a844e9898a 0xaac1d2825a825b))) (q (q (w 0x13ee26284fa8a6f 0xd9229dc6c70295 0x130c0db45438aa6 0x13b40a545538846) (w 0x1486290826289db 0x161c173842108c5 0x15d22abc4bd0a62 0x161e2aa85758aee)) (q (w 0x702332c3650822 0xcda333c4f1085e 0x70c21b433788a6 0x14c435381b88cfb) (w 0x15ea0dcc4bd09ea 0x12f62848411098a 0xbaa262c5770a2d 0x16407144f58b12))))))) (q (q (q (q (q (q (w 0x14c61ea846e8a2f 0xbaa35cc3d506f5 0x11ea35fc37d0452 0xcfc17346c78846) (w 0x12bc25680008d97 0x12be2bb84e4895b 0xf62263c351098d 0x35c13743d9877e)) (q (w 0x1b3e226848689cb 0xdf236fc2d50619 0x82c24646e1846a 0x1b9602d80808dc7) (w 0xfb2373c19d0101 0x8d417c46e98cda 0x1bb604882f68dd7 0x1bbe16c81af086d))) (q (q (w 0x23e04d80d3011d 0x936112838f0499 0xb0a378c423036d 0x40403d808300ba) (w 0x1bce34083648107 0x137a0a2c1d50289 0xb6417a46f58b2a 0x1be607a80ea8def)) (q (w 0x7860f181e1086d 0x78e1e281f108c1 0x7e2336c66d06bd 0x5ec03a46fb83be) (w 0x1bfe0c982188dfb 0xe460ea83910b9d 0x3ac074829909c9 0x7542e744e5844a)))) (q (q (q (w 0x1c0e148836a8e03 0x514382c1d50b81 0xe461c88701092e 0xe12273c4e708c5) (w 0x1c261808707884a 0x11da273c4e705d1 0x164c207470b87be 0xe62387c4770e1b)) (q (w 0x1c4e1d4871186e6 0xc2a38ac3fb02a1 0x166431c471785b6 0x158a29fc53f0afe) (w 0x100228cc5190ab2 0x5840714559852e 0x1c6e21283888e33 0x15ca38ec373072d))) (q (q (w 0x15bc207471f8afe 0x1c8e20f83848e43 0x1582387c4430e1d 0x1bd42ae45618aee) (w 0x1bd611c839a8abb 0x61228ac71f0a29 0x3540f2418580d6 0x1c7e1e0837e83cb)) (q (w 0x18322aec55d0715 0xabc12e4725847e 0x12e625c80008e4f 0x3aa394c05104b9) (w 0x824101472b80d6 0x103c28a825a8407 0x962396c2af07be 0x64c2d444f589ea))))) (q (q (q (q (w 0x142c284472f832a 0xb0616080848a13 0x1722398c1570341 0x157a0cbc5a1032e) (w 0xabc2d0455f8afe 0x1cce1b983948aff 0x11e239ac3dd0735 0x1b6c28747378886)) (q (w 0x10ac1bf46db84c6 0x122239dc4690e73 0x1cf61ec8151040a 0x116237ec03f0df9) (w 0xef420143bf877e 0xffe1de83fe8807 0xb7a127c225049d 0x88c11b42df844e))) (q (q (w 0x4de0868136846f 0xf6a200c3bd0801 0x42c09143bb8776 0xf6e1de85588247) (w 0xf1a1e4c3b30791 0x42409543c78766 0x4ae10d822e8213 0x1392083c107022d)) (q (w 0xd5c144411781f2 0xa261cf872c845f 0x222cc4b70001 0x133404540018962) (w 0x52e275814a8117 0x98a258c51d04c5 0x148c13144b78a3e 0x13962928262899b)))) (q (q (q (w 0xa3a131c52704c5 0x1654045428f8a52 0xa3e2ca828e8117 0x132a264c5770991) (w 0x16040a544cb8a16 0x12c62c084b08297 0x12da000c5830001 0x15f426d44b78b06)) (q (w 0x13762be84dc89b7 0x1332275c57d0a1d 0x153426b44cd8ada 0x11662a6845889af) (w 0x1352272c54d09c9 0x13f426c44d589fa 0x9ae135801289b3 0x4a113c2270025))) (q (q (w 0x89400942238446 0x99e1338012844b 0x4a27ec5ff0025 0x17d4009450b8b76) (w 0x46008826e8027 0x9ba287c5d304dd 0x3413740098012 0x9be2ed850e801b)) (q (w 0x142a27ec5e309f9 0x1754009450b8b66 0x6a40d3853a8027 0x6f40db81150a1f) (w 0x3400885fc8a3b 0x17f228fc6290012 0xe62056c0b5015a 0x1ad409e4523825e)))))) (q (q (q (q (q (w 0xb3c16686c48a4b 0x14a6155825c8a4f 0x50a2a1c54304b9 0x1a9c0db454d89d2) (w 0x12d22acc68b0cf2 0x4a429d44b58aa6 0x1134244453b824e 0xa8c15482628aa7)) (q (w 0xaa6216830e8547 0x102a187c1950431 0x98a2b6c3b3076a 0x15a41e445778672) (w 0x5dc398457d89ca 0x160603480ea82ef 0x11e22c1c44708c5 0x7020b6c16d02de))) (q (q (w 0x12c4295416f8356 0x61610381848357 0xe220e0c20b0aa5 0x11da01bc035006e) (w 0x11ea295c3b9076a 0x88a2cac1fd0896 0xc422ddc10b0056 0x112c23c45d38472)) (q (w 0x1b415c80808897 0x178e22284628bb7 0x17d60c4818d09dd 0x17fe1f98131072d) (w 0x1a72353c6bb06c9 0xb3417345958b2a 0x1aee32f847a8d6b 0xb9a362c44f0a3d)))) (q (q (q (w 0xf7423b472d8592 0xd4c1a684e48e7f 0xd4c1a685208e83 0xb5418a82f48e87) (w 0x1d1e247868c8e8b 0x1d261b0867b05d1 0x89a3a5c18107fd 0x19bc23b474d85ba)) (q (w 0x110c23b436186c2 0x1d4602e80e28e9f 0x2060cd806b0101 0x10023a9c495087d) (w 0x86c12a47558526 0xe441cb4757843a 0x11823acc473072a 0x110c331475b83de))) (q (q (w 0x8fc144466387be 0x110c36985968513 0x66415886648ebb 0x1996114871e8563) (w 0xd9238fc2dd0619 0x18d23afc40f0b0e 0x5141cb471b8e36 0xdcc1bd4761872a)) (q (w 0xea41b983788ec7 0x1d9e09a87128ecb 0x1da61d483730ec1 0xf9411d822f051d) (w 0xe12117c65f0c82 0x19dc1c4428f8cee 0x190435287088cef 0xc1432484648e13))))) (q (q (q (q (w 0xba2182c3430786 0x10da198c3310666 0x3f41b6433386e6 0x3aa3b5c3250c93) (w 0x1dbe245876d8306 0x19723b8c07301d5 0xdaa3b9c2d5062e 0x11343284775853a)) (q (w 0x1de61fa848a8eef 0x48a14ac29501d5 0xfe41cd477b82c6 0x38c00e80ce8efb) (w 0x834244401d813a 0x1e0618a830c8eff 0xc323c1c2bf0839 0x123c2a947858632))) (q (q (w 0x1e1e1ee83848aa7 0x10fa3c4c497087d 0x114186478b8752 0x1a7c11b478d8616) (w 0xc64250843e8d3f 0x1e461e5837a8f1f 0xdb23c9c3d70245 0x6fc1bd479581f2)) (q (w 0xbe41bb843e837f 0x1d2c24446578cae 0x27c17a4485890a 0x1e66216878c8f2f) (w 0xdf23cdc1690775 0x3e41b5479d86e6 0x664157840e8f3f 0x1e3616d878c8f43)))) (q (q (q (w 0xe142b1841b0ead 0xf7c110821d073e 0x8860ca840e843b 0x2122b1c5750819) (w 0x1a6a3abc2bf00ba 0x93c18547a383ea 0x1e9e16d830c8f4b 0x1ea61be877b06f1)) (q (w 0x72a3d5c1d50bf5 0x127c34d47ad8416 0xf2c24884688f5f 0x124c32c47b1889a) (w 0x1ece0b081228cb3 0x1d32368c6d10f59 0x1d36188830d0496 0x10fa3dac05d01bd))) (q (q (w 0xac09147b7863e 0x1eee1bc815f0f73 0x1a6c234842b06f6 0x4223dec49b0796) (w 0x4261c2838902e2 0x12e20b8c3730a45 0x1222291c093012a 0x1efe226820d091e)) (q (w 0x2400680110a15 0x7740a847c18b8e 0x11b423481670f87 0x143e28781b68f8b) (w 0xffa0b8c3ab02e1 0x1c723e3c1830536 0x30c189471d8262 0x1a2634482fe8f93)))))))) (q (q (q (q (q (q (q (w 0x1f2e246842d0625 0x1f36221835108ed 0xd923e7c3410cb5 0xfbc3ac47d1855a) (w 0x1f4e24f865087df 0x1eda2d8c1d50b61 0x79c23647d5893a 0x7960d681e48faf)) (q (w 0xfba2d8c5b10bbd 0xb543cb43ad875a 0x16e63d585b887df 0x1e022efc2830f35) (w 0x4143da478185aa 0x15f61d9857c8f2f 0xb12117c357045d 0x1ef2162c2c704ca))) (q (q (w 0xa8411742c7875e 0x148c2bb82e6845f 0xa9414f804d0a4e 0x16c404a825504b2) (w 0xce419f82628aef 0x13c622784f08f37 0x7d43d5c49b0d35 0x1ef610584888f6b)) (q (w 0x10da1c2c23f0709 0x8fc18047d9889a 0xd1413b82e68fb7 0x12323eec6470cf2) (w 0xef438a47df87f6 0x123c36043bd8736 0x1c5615d836e8d83 0x102420781550af9)))) (q (q (q (w 0x5fc0b287c28fc3 0x3a407380df01c2 0x5fe386847c82cb 0x1126224835508ed) (w 0x16c41aa83570d39 0x1f0e24981c08e1b 0x14ea28ec5b10a39 0x16c4256453b8b62)) (q (w 0x62d88000895b 0x12e2293c5b10a4d 0x16c425944b98b62 0x11662d884588967) (w 0xa32277c5b109dd 0x16c4276428d8b62 0x52e2d8814a89db 0x1a722cac5b10b29))) (q (q (w 0x16c42fa469d8b62 0x143e2d8850e8beb 0x183a291c5b10a45 0x16fa2d8c5cb062e) (w 0x16c62d883150646 0x1806300831d0b79 0x1f8e2e483230c0d 0x1f9604c809d0bf9)) (q (w 0x18023f3c2430711 0xeac1cb45b18b62 0x98a097c373025e 0x100c20c46018a46) (w 0x1fae155817e8fd3 0x1d223f6c2ab081d 0x4a3f7c34b0672 0x18540088009001a))))) (q (q (q (q (w 0x185625c82628027 0x1fc614f823b04a9 0x17223f9c42f08d1 0x59c071457f8afe) (w 0x434096416782d2 0x12c42a38346821b 0x60008692825b 0x5a61a7834b0a41)) (q (w 0x18521a3c27d06d5 0x8dc1bf45478456 0x1bd609286f48d27 0x19323fac19f0735) (w 0xf1434e47f78886 0x1fee11f82548ff3 0x8da359c6b30285 0x1ee41bc40298052))) (q (q (w 0xfc37c47b986f6 0xc640cf47fd8086 0x7a40f6828c8fff 0x197c31f86349003) (w 0x1a14109463f8c82 0x36606c80e48d0b 0x117a072c23f0e35 0xc4238dc445067a)) (q (w 0x14ec09e48038166 0x201e0498000900b 0x39632086a501c9 0x1a72404c047049d) (w 0x6cc10c480b87c6 0x203e08881bc901b 0x157c31a84250709 0xd443e685990ca6)))) (q (q (q (w 0xaac1a8835e9023 0x1a6634c83849027 0xe1240ac6690e15 0x20542cc84250abe) (w 0x109611f83df0e16 0x157e3fb868f0425 0x171a3fbc041049d 0xfa423b45c783aa)) (q (w 0xcf435a481586a6 0x205e0a585668d6b 0xaca1c4c53b0711 0x2e404741ab8356) (w 0x112a047c2d9035e 0x7ac230444b83fa 0x1140cf4447888e 0x206e221870a9033))) (q (q (w 0xd2240ec2a306c5 0xd5c266c4cd0a92 0x7fc0fe84ee8a93 0x208637e80ea903f) (w 0x1f72326c7230c99 0x28437547dd8596 0x208e028825a8dd7 0x12ca412c22d05d9)) (q (w 0x171c3144827812a 0x98613083488b8f 0x11da1a4c039027d 0x1e8a314c46f0882) (w 0x110438547a3893e 0x20ae20486249053 0xee61d983b90eb5 0x1856116823b0c29)))))) (q (q (q (q (q (w 0xe62416c4b90f35 0x640a1482f826a 0x14c0244831802a 0x7b40de483380d2) (w 0x25440348358226 0x5540a148078b72 0x62dc800082ab 0xf22024c0690091)) (q (w 0xcf429043c984f2 0x7a44024837868a 0x97c130480583da 0x21e043800084bf) (w 0x1cea130c29d1045 0x127c407c1e7101e 0x1a6a411c3cb0f5e 0x1852407c3cb101e))) (q (q (w 0x123230ac22b0482 0xd2241cc0eb0536 0xc409f43498066 0xd261a48301006a) (w 0x96241dc0230f65 0xde241ec241009a 0xf54091483f874e 0x210e0ca84109083)) (q (w 0x54241fc373107d 0x171c36c41518b8e 0x7ce2e381f28db3 0x45a366c5c70d99) (w 0x171c10141178b8e 0x1cf62e3873c8407 0x32004c5c70011 0x171c008400d8b8e)))) (q (q (q (w 0x1f162e387c48023 0x4320b2c5c702c9 0xfcc0c2410d8b8e 0x102a0c2c1310336) (w 0xf5434643f38aea 0xde01b81088b8f 0x1192084c0590059 0x108c0da468d83de)) (q (w 0x1e761d5879c908b 0x13be0f481ed09dd 0x1dba422c84508c5 0x8343ef476f841a) (w 0x21261ee848a908f 0x542335c1f30cd5 0x38c070805b01aa 0x8040a8484b83e6))) (q (q (w 0x59c2374201840e 0x213e2178488909b 0x1e82428c0d302c9 0x2ac428485387ba) (w 0x151e11685468157 0x201a007c00f0155 0x84a055c38b006a 0x78c40f8479080e)) (q (w 0x101e22181ef08c2 0x214624f82b506dd 0x2156100850702a1 0x21320b6c16d0425) (w 0x72c103820103e6 0x17f2219c42b0866 0x103a05cc0bf0172 0x46435c45878b0e))))) (q (q (q (q (w 0xadc15e851e909b 0x1f4607887d090af 0x542391c3df0e45 0x124c367485987aa) (w 0x216e284857a8d9f 0x204a33dc67b1025 0x1b7411b46e98dd2 0x1fe61e187f88dbb)) (q (w 0x133242ec2370d99 0x7fc0b644cd8456 0x3ac3e3848c82db 0x217e06985fc8f8f) (w 0x18ea33ac6750ae5 0x68e1a886c90346 0x952158c0f10561 0x205c1e346438c86))) (q (q (w 0xaac3368634902f 0x18d420f828e8cdb 0xd44147c425047e 0xaec11b486187be) (w 0x816102850690c7 0xdbc06b82b50a3d 0x40c38a85e102ca 0x219610381ca8a0f)) (q (w 0x84a433c0d701bd 0x133417444bd897a 0x15d420844cd85d6 0xa343f7881c90d3) (w 0x207616581ed041e 0x21443e982bb0d89 0x11b43bf81f28d8b 0x7cc2e381508eff)))) (q (q (q (w 0x18ca2e3c76f040a 0xa220e0c3510382 0xf7c14742898332 0x19ae2d9866a851f) (w 0x1afa39fc73f0ec1 0x1040cf46bf8222 0x1c9e02887268edf 0xba23e9c2ad0e51)) (q (w 0x21a233dc2cb0cf6 0x86c2a348698782 0x8043b688548437 0x1ed63da82c68edb) (w 0x542435c15f0245 0xf9c34e486d80de 0xde4420837c90df 0x4341fd83969083))) (q (q (w 0x7940a8410d82a2 0xdec0ab841c83cb 0x55c1bd48718f72 0x75419448738f72) (w 0xe2243bc43f10eb 0x6dc21381a9034e 0x21e60ea85c28713 0x1a7a43dc20101d5)) (q (w 0xde41bd815f0056 0xf2c1d383730f72 0x21f605880ce8d3f 0x48c048801f0b96) (w 0xf2c2f7873b101e 0x19e42bb8558901f 0x21fe2a084c50a7a 0x8a440780f50b95))))))) (q (q (q (q (q (q (w 0x151427d81f710fe 0x189c16581c10c6a 0xbec19386190bf6 0x79c310823f0746) (w 0x179c170869f0d36 0x20b20e0c2c70bde 0x25404982410476 0x194c17582e707da)) (q (w 0x18a42cb85990cf2 0x8dc13d841907ba 0x21cc0fb82290056 0xdcc3dc837906f6) (w 0xf2c16582e1074e 0xce42ca423b86a2 0xd4427b8835067e 0x38c00e87b289ef))) (q (q (w 0x8a4058837f01ea 0x13dc04885770b96 0x18a421583e907d6 0xb8419383cb08de) (w 0x13ec11f83a305f6 0x131429e86790a8a 0x18d425d859d0a82 0x17bc2f3823b0c42)) (q (w 0x18cc1a886270bf6 0xb1c30c81c10922 0x108c40a401d8596 0x20227bc4f7036e) (w 0xa742d5806b01b2 0xd7c05880f501e2 0x13dc17285cb02ba 0x7cc43f816b0402)))) (q (q (q (w 0x167400e81e703ee 0x190425d84fb0a9e 0xe8c11f86350a8a 0x18cc1a8823b0c42) (w 0xb2c30c81c10922 0x179c2f085fb0c4e 0x152200ec2c70bde 0x1a8c17e865b0662)) (q (w 0x208c27984f90c82 0x116c16582290456 0x20d428e40d986b2 0x13d429c804d09f6) (w 0x36616580d905d6 0x1b1442882850a3d 0xf2c39d81230046 0x57624f8651089e))) (q (q (w 0x7063ed80a50a0d 0x14b42a5825f0565 0x954291805104e2 0x1314173883d04b2) (w 0x70429e85410cf2 0x172c081815d0452 0x188411f80d90122 0x10ac3dc839d074e)) (q (w 0x1ddc328816b0c66 0x116c16581f703e6 0x17842fd8627080a 0x79c24f83590796) (w 0x17bc2f3801d0f5e 0xe9c3b1401d858e 0x10ac220873e81b3 0x13a4320834882bb))))) (q (q (q (q (w 0x5d40d0416b8a46 0x84a0bac08500fa 0x114442c41c18a02 0xf540f987468477) (w 0x97e2a9820d0e7a 0x11bc1ea820103c9 0xf7c3b485c283cb 0x10ac3dc427187ba)) (q (w 0xf7c1f942b388d2 0xf242b143318742 0x1d242b382a30aaa 0x52c146881d0fde) (w 0x116c16581ff041e 0x7a40f685b906a2 0xf943cd87488297 0x7b40a5820f051a))) (q (q (w 0x7f42dc83510596 0x9cc2be414b83fe 0x171a151c2210816 0xea421f80cb018e) (w 0x79c1c440c78bba 0x20d4175822d08da 0x150427d86790ac2 0x8fc31a85450a7a)) (q (w 0x1724063861f0746 0x18942fc862f089a 0x21a423440c78596 0x11342e186350a82) (w 0xbec19485cf0f16 0x21da1a4c2ab06b2 0xe2617d82e10752 0x13ec41a43c986b2)))) (q (q (q (w 0x6540ea8348887f 0xb2c17080c7074a 0xd260ea85c8818f 0x8fc31a82e50c85) (w 0x113e15582cb0cda 0x113c31185d704bd 0x31c1a483a50792 0x177412f862e818f)) (q (w 0x85c1ad865a8793 0x15ec2b885090cf2 0x154c1ee81fb0442 0xf5439e444f8d82) (w 0x50c02685470bb2 0x79c0d982e70e8e 0x19e410b821306b6 0x15ec2b8850909d2))) (q (q (w 0x113c38044918442 0x113e0ca82ab074a 0xf740fd81810921 0x16e438086c10aa6) (w 0xaac0ca844f0126 0xd3c1a583c9074a 0x17a2063c2cb018e 0x31e06385d104be)) (q (w 0x11c212fc3250f15 0x8ee0f9846d0476 0x31c30d876b0b9d 0x1d1c1ea82028793) (w 0x1b042a9818103e6 0x31c1e487c30baa 0xf261e08842818f 0x113e1d288610b85)))))) (q (q (q (q (q (w 0x20d434e44918b92 0x7f427ac4fb045e 0x210c25e857b0ade 0x11a423683c103ce) (w 0x124227bc195074a 0x12461c482cb03aa 0x13ec2ba88350545 0xa8e0ca85390a6a)) (q (w 0x141e1ab8355099a 0x184428ec3df051e 0x184c1d283890a5b 0x116c24886170be6) (w 0x2192248c2cb018e 0x1b7442045498262 0x2102003c0070216 0x67c001854b846e))) (q (q (w 0xacc38983fd07a6 0x8ec0a681310e3a 0xea41b980070567 0x67a003c2fb05c2) (w 0x158e1cb8395026a 0xa8c28484750425 0x1872151c1950a72 0xed41db856d0d32)) (q (w 0x16e428e85c2876f 0x17241d28195076e 0x7541ac82cb08b6 0x1e0638491000e) (w 0x90432088070c75 0xb2c40986e90a9e 0x113c2e0449186a2 0xe240ea82cb0b92)))) (q (q (q (w 0xdcc1594389818e 0xbec17085b30752 0x1c2212fc38904be 0x8842b786a50156) (w 0xf7c07c836f053a 0x17242e183a5047e 0x1c1c4825f03aa 0x7542da4007818e)) (q (w 0x1c02003c0070157 0x1fc430040c7891e 0xb9419f8339107a 0xace026853684bf) (w 0xd3c1a585470c2a 0x19fc12f82e706be 0x15cc2bc867909c6 0xaac1d282cb0ae2))) (q (q (w 0x7fc27a43898126 0x5fc2bd856f03fa 0xe942e282710fda 0x9c61a882ab032a) (w 0x13942be881f0979 0xce40ea8270889f 0x9c62dc867b067e 0x197c11784490999)) (q (w 0xb2c2b8856f0cf2 0x12c2a68538897b 0x8a4088808505d6 0x1ee4439810100b6) (w 0xf042d3876506f6 0x88420587a1053a 0xe9422d82cb097a 0xea430985f3032a))))) (q (q (q (q (w 0x112434e44f586e6 0x197c11788350456 0x7f40ff84fb0ab2 0x5fc2bd85710ade) (w 0x5fe0ca83a5081e 0x4f227ac27109e9 0x14f427486790d7e 0x47c35c451d8a8a)) (q (w 0x34c0bc826b10aa 0x175407a80e701d6 0xc040528299008e 0x11c0cf81250a3a) (w 0xf741ca83970472 0xea41b985c109ea 0x9c40ca83a505f6 0x11e165849d018e))) (q (q (w 0x103c227843f0af5 0x11c29640e7832a 0xb2c13885f30c26 0xe94063849d08b6) (w 0x1444089816a808f 0xf942be82630a36 0x104419f833904be 0xb2c1c484910442)) (q (w 0x16e40ca83a508b6 0x164c2b6416b8556 0xe941a8816b0a56 0xf94390416b832a) (w 0x1ee2117c2a1045e 0xa9c1e0857d02a6 0x6541d282210816 0x11c0b5870484bf)))) (q (q (q (w 0x1c063849d0692 0x11e0c584ee800f 0x154a003c0070155 0x115429440ab8416) (w 0x1aba063c0151062 0x7542db4007800e 0x1e00e80068317 0x202a135c3fb0e39)) (q (w 0x2c43e3427187c2 0x1a0c10c43018416 0x10fe08981b48713 0x145a0d9c1b31009) (w 0x1a140de444f813a 0x116c16585068923 0x178442381e489eb 0x79c3198507889a))) (q (q (w 0x80c3ef4517800e 0x178428381f703e6 0x1c3198007089a 0x172c07a83008a0f) (w 0x743198507089a 0x21bc3f54507800e 0x19ec0a5833f0672 0x7a40f6822f06a2)) (q (w 0x147600381d88297 0xe6c1ee84bd0815 0xf4c1038131022e 0x116c23781e50782) (w 0x17c349440b86e6 0x19a225ec06302c2 0x7ec1cd847b0472 0x4d41b581cb0eaa))))))))) (q (q (q (q (q (q (q (q (w 0x12f407187e50192 0x152411d815108ce 0x102c217844108a2 0xb8407c851d0162) (w 0x18640f384730bc2 0x6541d285070296 0x189c2fd801d0c56 0xb2c2f785e706e6)) (q (w 0xcd416f4529800e 0x1ca4079408d811a 0x135c11582a7042e 0x13bc3868509098a) (w 0xf9c23a85390a6a 0x116c1aa84f5099a 0x52c0f481ed045e 0x52e0ca83a50596))) (q (q (w 0x7431585070a52 0x189c2fd85ef0bce 0xa3c3104335800e 0x189c165814b066a) (w 0x179c1d285ef0bf6 0x74003862b0a0e 0x2c421785488297 0x172c11d83e709ee)) (q (w 0x12a40bf833f0672 0xd641a882ab0cf6 0x11cc2f085fb0c4e 0x1cd4224417f8c56) (w 0x1a8c17e84cd0472 0x13cc27c86410cbe 0x4c42a481a5036e 0xb2c058840b03e6)))) (q (q (q (w 0xcd61b9822f08b6 0x197c34586c7036d 0x102e10984ff0a02 0x119c25e87e501c5) (w 0x8ec0f98151026a 0x10bc22885490396 0x102c0fd80b1066a 0x189c170851d0206)) (q (w 0xe940ca85e10bf6 0x5fc30c83730c56 0x17bc2f385070296 0x133219ac007003a) (w 0x116c19a83550546 0x8bc16585fb0c4e 0x5fc3158195074a 0x17bc2f385070296))) (q (q (w 0xfca0bfc01d000e 0x84c08985050afa 0x20d219ac1950922 0xcd440f81130d66) (w 0x8ac27280e704a6 0xa3c1aa82a305d6 0x52c0bf862107be 0x116c1658507045e)) (q (w 0x6542f785fb0c4e 0x1c31585e7074a 0x13426040e7803a 0x13bc34884590c32) (w 0x137c352838b07c6 0x188411f81b30a76 0x17ec31386330a2e 0x18ac2f383a5032a))))) (q (q (q (q (w 0x39c0498095003a 0x17bc0f481ed03ce 0x1dc428f414b800e 0x11bc0f283d3040e) (w 0x119c25e417f8bc2 0x10bc2a4823b02a2 0x14c2fe42a386e6 0x35c151817e85d7)) (q (w 0x38407185e10162 0xdcc0f0817f8206 0x172c08180e1011a 0x18ac0b5861903ce) (w 0xb8417d80910bce 0x6cc29d855c83c3 0x784310823f07be 0x189c0f681e90296))) (q (q (w 0x179c1d281950bf6 0x24c04a801d0c56 0x52e00385ef01ce 0xb8407080d502fd) (w 0x60c3fa417f8206 0x3ac039c07300de 0x7cc10081310866 0xbec058817f03ee)) (q (w 0x186408180910bc2 0x179c31585cb02d6 0x17bc0738507003a 0x87c293417f800e) (w 0x7861d287268367 0x9c20f4c3b30ff1 0x5ec03941ed876a 0x59607a816480e7)))) (q (q (q (w 0xa3a10fc39f0849 0x2640074271873e 0x7960f981e4801f 0x1a087c10f0865) (w 0xe8c30f4007839e 0x74c003428f874a 0xcd621781ca8547 0x7441f9c2a30b95)) (q (w 0xa5c40c40e781ce 0xfcc0e680e68817 0x804395885481cf 0x3460ed80d087e7) (w 0x3a20edc1cd0b95 0x5ac315442581ae 0x179c07385ef003a 0x186431985cb039a))) (q (q (w 0x73c283416b800e 0x10be2e5816b08e6 0x10ba219c055019d 0x5ac2398507039a) (w 0xea41fc875882d7 0x3e41b741cd86e6 0x114615b836e885f 0x7222cc0070b95)) (q (w 0x200ec16b0f46 0x1a94384838b006a 0xa74110856f08eb 0x188411f83df06de) (w 0x141c0bf8093012a 0xe9407e80e70bde 0x5ac2f3801d0c56 0x147a00ec459000e)))))) (q (q (q (q (q (w 0xf4c032842f056e 0x199c23880e30242 0x8ec0fa84f1029a 0x24407e801d0bc2) (w 0x1164003816b01ce 0x3ac0bd81e4803b 0x97c0fd842b021e 0x11d427f856f0426)) (q (w 0x17842fd845b0162 0x179c1d285cb032a 0xf7c1388355047e 0xe9411786210762) (w 0x244165814b02fe 0x179c0ca84930c66 0x24c00e849f0c56 0x172c0b58103012a))) (q (q (w 0x7600380e70bde 0x1bc2f080b910f5 0x34c06a85fd02a2 0x47409080f901c2) (w 0x39c04881f502de 0x74003816b0bc2 0x1e15185cb03a2 0x36200ec20f0de1)) (q (w 0x173a032c3730f76 0xd8c0fd83510aa6 0x5343b6406f842e 0x1a240ae80a503ca) (w 0xf742d985cf06a2 0xea43ea85c10ed2 0x19aa05cc0070b7a 0x3bc05c826b091e)))) (q (q (q (w 0x190432f867f00de 0x15ec2b785790a12 0xe9415583dd081e 0x17042e48769032a) (w 0x16f41d487d5058e 0x1be00385cb0b6a 0x1bda05cc58706c5 0x9c17c40e18136)) (q (w 0x85a073c2350dc2 0x11e40f8215008e 0x3aa08ec1310475 0x8c41bf412180da) (w 0x5cc0a8414b87a6 0x8640c8881e82bb 0x51c277416b842a 0x72a023c04702d6))) (q (q (w 0x6da0a3c203035a 0x74c2e5416b834e 0x44111406f80de 0x8d4118826f001a) (w 0x1e4265855a82df 0x5ce406814280f3 0x86410a81fd0be9 0x1424274817282ff)) (q (w 0x12b4267809682e7 0x3dc42540978b72 0x21c16982fe8323 0x6c0634087812e) (w 0x6541c4401b874a 0x27c03740c78556 0x12c3ba825c83cb 0xbe411480b5019e))))) (q (q (q (q (w 0x8443e41f58642 0xf742bc82208447 0x16ac1cd841b055e 0xe94029803d03ea) (w 0x17f42f380cf026a 0x88c0e88431015a 0xbe417a82d90206 0x168a0fac62b0642)) (q (w 0xcd20ccc1950332 0x88e236823b040e 0x7cc100807301d5 0x474087822303ee) (w 0x2c42ea82fb01ea 0x79403781f50952 0x1f6034807c821f 0x47624f832106d9))) (q (q (w 0x1864037810f01fa 0x43e11481e081fb 0x3f603781d501f9 0x1e2a0f2c0070c12) (w 0x180c0f28325093a 0x3f6037800701fa 0x1d4a0f2c2d705e9 0xb5c17941f5875e)) (q (w 0x1961d380648447 0x6fa12fc3ab0219 0x194434d82c70856 0xbca0dfc3af0796) (w 0x1b0c0a1426f885a 0xc7c32b41438e5e 0x11b41bb826e8547 0x62410b426f88e2)))) (q (q (q (w 0x66c0a8418983fe 0x87c21082708337 0xecc1da882a842f 0x95400b812a843f) (w 0x13ac0b4401784b6 0xb5c19b412b802e 0x4d405f81ca84e3 0xb6611882f6856f)) (q (w 0xffa0c2c1850321 0xc4c0be8393052e 0x1224245842d066a 0x1894155821e85ef) (w 0xbfe24987c4843f 0x1cca192c1d50c4d 0x93c189433787e2 0xe2635b82e886ef))) (q (q (w 0x25a192c3250b89 0x25e2dc84b3106e 0x1fb214ac29506d5 0x2dc0e54393874a) (w 0xed607883628763 0x1ee21ffc85b0819 0xcd20b0c37b02c2 0x34127440d8dfa)) (q (w 0xf9423e442f8522 0xe7c3fd445986a6 0x11bc22684a888eb 0x7c421f449188e2) (w 0x894113830a83e3 0x10fe250878a844b 0x13fa24fc351042d 0xea41be44ad8d76))))))) (q (q (q (q (q (q (w 0x132e0f78212897b 0x157a204c1ed0811 0xd5431a44cd832a 0x9ec3f442d185a2) (w 0xebc3d444cf84ca 0x16cc0ea85e089af 0x3661e580d889bf 0x4b2278c2bd0f3d)) (q (w 0xa6c3e5412d84f2 0x209a27ac0eb0532 0xfd41bb44f78126 0xdde244848b085a) (w 0x1f82148c291049d 0xf0c31e43f58aea 0x12ac24344f98456 0xe5c3c483da8a0f))) (q (q (w 0xdb228bc3a90e26 0x1f5413782a301b6 0x1eb206dc31f093a 0x30c1f9426f8186) (w 0x147618d88028547 0x1fcc238854903e5 0x14a619e84628a4f 0x13e2295c48f071d)) (q (w 0x5f420044f9868a 0x1c620bec399072a 0x59c1bf852d82be 0x142e0ea850a8a73) (w 0x17f22a3c32105f1 0xe94315450b8a16 0xb9c2c484748a9b 0x125c3ca44758596)))) (q (q (q (w 0x108c21484e68aa7 0x1bfa0ddc4c30376 0x191c422442381e2 0x91c19b44c38d16) (w 0xebc1e6837889cf 0xab437984228abb 0x15b60ca84ca8acf 0x3a2bbc2970621)) (q (w 0x1bec071400f81ea 0x25c2f1458781be 0x12cc15082a70a42 0xa861b984bc812f) (w 0x7e2153c09f0a8d 0x38c14281df07ae 0x77e02e8797057a 0x7e607880510a85))) (q (q (w 0x1d3406080bb0449 0x8960c981408177 0x10d414c88090395 0x12f6186831101d6) (w 0x150e07c81fb0186 0xe2a2a3c2990fed 0x1b541af438b8a32 0x10422c4c3410a33)) (q (w 0x93a0c7c3a5031e 0x5a127c7170f1a 0x197c32644eb89d6 0xa122c9c3df0d4a) (w 0x8ac365406180c2 0x139e1d384e68b2b 0xa8a03ec05300f9 0xa7c1af42a381ee))))) (q (q (q (q (w 0x27c338459986a6 0x121622984848b47 0x1dfa2d3c2c50509 0xeac42645b3889a) (w 0xa0411b45b786e6 0x9e427245c7804a 0x11842318357103e 0x1644224874f08f2)) (q (w 0x110c27984fb0cbe 0x7740ac815c8893 0x1c740c081ca82bb 0x73c0ed41818262) (w 0x76e125882e839f 0x10020eec0bd0625 0xc3a23cc3bf04da 0x1c2df45d183ce))) (q (q (w 0x12042d945d58b7a 0x52c435846e8b67 0x16cc1cd824b05be 0x1f640e582030b6e) (w 0x113409a81cf06e6 0xbfc19345d787a6 0xea4237886b0296 0x80c2db85b3072e)) (q (w 0x11340e783730412 0x1b3c193420987a6 0xdec0a583a9071a 0x11ba0a5c3d306e6) (w 0x57c12f42ff889a 0x8240a582ff10d6 0x4d40e783730496 0x7dc17f414b87a6)))) (q (q (q (w 0x175c0d6814b077a 0x341e9813506e6 0x1c4c32c832c8297 0x52c02280b5018a) (w 0x2d6006813507a6 0x7620a5c20b109d 0x5c40e781350e26 0x10dc24181ca8413)) (q (w 0xa1441982c484bf 0xdfc41d82090642 0x5c400681cf02de 0x142c05f813506e6) (w 0xb160d287ac8413 0x88400c8093012d 0x191c2ba81b7036a 0x7bc28085050d16))) (q (q (w 0x138c08785388033 0x1242d587a10ae6 0x76406680c9077a 0x7ec07781cb035a) (w 0xb1400c84cb0432 0xbc26f819503de 0x17ec1cd83dd073a 0xe640b885e70c4e)) (q (w 0x17bc318862b06e6 0x18240e781350e26 0x2fc10481350e26 0x6628584df016a) (w 0x54410181ad056d 0xe6c1fd801907ae 0x142c006813506e6 0x5bc1bc401989be)))))) (q (q (q (q (q (w 0x4640a38150821f 0x51e1d5879d04d6 0x73c195816f03b2 0x5c609a824b008a) (w 0x1d6416f814b04bd 0x5c418f84970752 0x92c26f813506e6 0x52e2858019008a)) (q (w 0x5c6150877b0ec9 0xcb419481d302de 0x6412581cf0296 0x20c2d3414b8a16) (w 0x20ec091815707ae 0x10401e800d039e 0xc840b7850b0032 0xcd428340838296))) (q (q (w 0xdf41eb838d0406 0xc8c190808306fe 0x3409a837302de 0x6402284df016a) (w 0x179a041c14b0a16 0x21ac07141578a9a 0x5441eb837b02c2 0x1eb40e78373035a)) (q (w 0x4d413580cb0192 0x52c02284df001a 0x16aa065c50b0032 0x96c114805103be) (w 0x244049809704aa 0x138c0da81b7022a 0x1404281868b0c8e 0x18c40f786270b72)))) (q (q (q (w 0x6542658103058a 0x18242f3862b0c62 0x73c19381570bde 0x32c1c686d103f6) (w 0x3409a802f0106 0x92c11c84df016a 0x640a581d5008a 0x660a581d10a16)) (q (w 0x114020820b0df1 0x1c30740838a16 0x5c40ec40978c12 0xaac0fc40b5839e) (w 0x17ac2d283a50682 0x32e2f885ed0bca 0x16841a081ef0acd 0x32c2e085b50b9a))) (q (q (w 0x1fc07580ef0b7a 0x1e2424788730902 0x7643c583a90eb2 0x9ec11481cf06e6) (w 0x3405a828104fe 0x104022803d0032 0xbca020c0830a16 0xf5c3b240b5886a)) (q (w 0x2d40e5820303b2 0x137c0e7804102de 0x11400c800d026a 0x51a00cc0830a16) (w 0x464086404182de 0x97c13f81ad06f6 0x4bc1d58373028e 0x11400c804105be))))) (q (q (q (q (w 0x3409a84df0496 0x9243be40198a16 0x1e4c1504041826a 0xea41b9816f021e) (w 0xa0c1408764808b 0x14dc28a83928107 0x2d62e486c3032e 0x16d405a817700fd)) (q (w 0x1e1c24640b587ba 0x113a065c441083e 0x3fc090410d8202 0x4be1d383368233) (w 0xc2a0a3c3210b45 0x3dc1f94157848e 0x5de1b9851682e3 0x159a0cbc27f099d))) (q (q (w 0x12fc26141ad81e2 0x191c11482e50d1a 0x57c07141b583de 0x161a0ecc83b0b0e) (w 0x142a0efc5df02ce 0x35c06981f98012 0xa0618f85528413 0x1e52141c3af0f1d)) (q (w 0x1e9215bc319093a 0xb1621682650f32 0x1732179c0f50849 0x125c3de42ff83aa) (w 0xcb60cf817c8657 0x18c219bc4530911 0x13f21bec5cd03aa 0x86a1c6c05500a6)))) (q (q (q (w 0xbb417482cd059e 0xb3e1678594859b 0xe1a0f6c1ed0709 0x66a093c3e3024e) (w 0x1084369419b833a 0x16c37343878aa2 0x5441ec86a8873b 0xbde06182f68757)) (q (w 0x10ca1dec44d0955 0x9cc22f43e3813a 0x63a139c34306be 0xd0c25b418f878a) (w 0x10ce136848487e7 0x17ba220c0b3019d 0x9d413b418b8316 0x9de0e7818a84eb))) (q (q (w 0x142a227c7230e15 0x142a04dc0a10136 0x218a05ec0c5017a 0xffc10c40c58056) (w 0x624277817e87ff 0xdec17881d882ff 0x16841e080f706f2 0x142432384230eb6)) (q (w 0x110c3e6859f0b2e 0x7bc19185b50b9e 0x16c435881d98316 0x173c3ae87cc85e3) (w 0xea43b083dd03aa 0x62c0f78373075a 0x38a22fc341039e 0x1961b9806502c2)))))))) (q (q (q (q (q (q (q (w 0x3dc03283cf0545 0x16d42df81ad0b42 0xd0425a809109be 0xbc422f818b03de) (w 0x74c0e783dd075a 0xbfc1d483730ec2 0x2ec2df406583aa 0x7bc26185970f9a)) (q (w 0x16fc22481bc82c3 0x16ec17a81db0122 0x16f4087808f05ae 0x17142e781610682) (w 0x73c0c581ef0b72 0xdec01581110216 0xde43dc815306e6 0x74c0ea878b0826))) (q (q (w 0xeb41f882ff00ca 0xdcc3b083dd039e 0xdcc07340658752 0x1bbc285810b8752) (w 0x6d42ab410f86e6 0xe4c25a857102c3 0x16f41a0819503de 0x62c1ee810f036b)) (q (w 0xdcc3b0847f039e 0x17241ac878b094e 0x7542da85cd00ca 0x95216bc1d30752) (w 0xeb62b9822909c6 0xaac1d283930446 0x1d9c0da82390032 0x65416b800b0006)))) (q (q (q (w 0x7342e485cd0b6a 0x74c0ea878b094e 0xf741ac81cf0316 0x1941d483730ec2) (w 0x8841d686cc8447 0x52c15583a504d2 0xc8c3f182f10b6a 0x1d841ee81cf05c2)) (q (w 0x88c03283a906e6 0x1d9c11c82490016 0x52e111835910ea 0x114c0e680450f81) (w 0xca42df86ef03b2 0x73c0a5850b03aa 0xdcc3b083dd06b2 0x74c17f82230752))) (q (q (w 0x82c21d8336808b 0x7661dd87b88297 0x100412f81450625 0xb740c0885d04ca) (w 0x76c05e850b035e 0xdcc3b08045062a 0x11611180650752 0xf64101843b0911)) (q (w 0x5161d4826b017b 0x5f40c182390169 0x1d8418e81450802 0x1ab4041822309be) (w 0xdcc1d4835904ca 0x7c3b283d700ca 0x11411982a10236 0x5f409880bc8107))))) (q (q (q (q (w 0xf5c041819f0732 0xdcc13282330eca 0x88c03284df0752 0x1002041c0450006) (w 0x1d8414d80090296 0xb0a05ac3a906e6 0x2d403f40bd8526 0xea41b98761017a)) (q (w 0x6d42da407f86b2 0x1d841ee85c905fe 0xdcc04181d30db2 0x62c02280650752) (w 0xeaa022c1d5039e 0x1f5c1ff406584d6 0x20c07788548107 0x1fe03f81990556))) (q (q (w 0xf5441d801f0e62 0xf743b282a10782 0x73c2a584df0ec2 0xdcc1d4804503a6) (w 0xf040d0807e8107 0x84012837b0d72 0x10b416e80830b76 0x15dc189854b0876)) (q (w 0x5f409881c904ca 0x137c3b083dd0732 0x76c0e781d3008a 0x22010c3a906e6) (w 0x1ee41e9854b0a5e 0x8412383db029a 0x1141d483730ec2 0x1d1a010c1cf03a6)))) (q (q (q (w 0x51435c83d502be 0xdcc2ea80210ce6 0x8602284df0752 0x1722012c1c90aed) (w 0x142a010c1d50042 0x1ee423386ef01ce 0xb540ab8401029a 0x74c18a838f03b6)) (q (w 0x1fe1b983a9039e 0x114041c06f0b7d 0x14ac03f40b5839e 0x1d8401081d5016a) (w 0x8602283a906e6 0x8424d81d3037d 0xb741994021808a 0xdcc0ed85bb035e))) (q (q (w 0xc19640458752 0x1b340b1812304ca 0xea41b987650542 0x2d618c85c080ff) (w 0x3bc27481750285 0xe9423084170b22 0x173c2b581950886 0xdcc366827d1076)) (q (w 0x48c00f82ff0b92 0xf04150811102c6 0xea40ea818b0eca 0x7e0ea85b5039e) (w 0x2f60ea82b70b81 0xe4421a83090395 0x11cc13583ab0406 0xea41b980bd003e)))))) (q (q (q (q (q (w 0x1d94150816309be 0x5140e48310803f 0x2f61b983a90732 0x2f40be80b50049) (w 0x58c00f8399072a 0x137c1b987650542 0x2200fc3a903aa 0x1e9c3a680258466)) (q (w 0x91c061801f09be 0x2d41b983a9072a 0x11fc1ed40bd83aa 0x1ee4022814d0552) (w 0x73c1d4837306f6 0x1e9c00940458f16 0x5f40a683da8027 0x4c24e878903b2))) (q (q (w 0x1e2c2bb804504fe 0x7c06180bd016a 0x73c1d4837303aa 0x23407640138042) (w 0x71414d810f086e 0x100423c87670386 0x5340a783db02ee 0xdcc24e81d9003f)) (q (w 0x1163c581cf0752 0x236305806f094d 0x1ee2022c27f0089 0x23424e8045003e) (w 0xea40ea878b06e6 0x125c2e0401f839e 0x7e3c581d5003e 0x7c0e4840b0e25)))) (q (q (q (w 0xb7c032807e803f 0xdcc366810b04d2 0x48c00284df0752 0xa840e7876502c6) (w 0x1bc24e860a808b 0xb7c002885c80cb 0x53c1df8437021e 0x67c132826d03b2)) (q (w 0xe543ac81350386 0x194022801f072e 0xea41b981d50f16 0xefc33e401f839e) (w 0x764002814f05be 0x1fc132826d046e 0xe540e7831f0ffe 0xdcc1d48397026a))) (q (q (w 0xccc0a783be808b 0x99413682ef03b2 0xea41b9824d00fe 0x11425381c30652) (w 0x4d41ca81cf003e 0x1161b983a9072e 0xcca032c2970ffd 0x1423c82df0386)) (q (w 0x9b40ec885d029e 0xe640be813104ca 0xc7c0e783a906e6 0x1ee413f81d8800b) (w 0x1fc00283db029a 0x17040e783a906e6 0x62002c01f008a 0x2c001885d04d2))))) (q (q (q (q (w 0xdcc3ac81cd00ca 0x2172001c31f0752 0x149418740098012 0x16d42b583a5032a) (w 0x4441b780ef0b92 0xf5c1bc837b04f6 0x125c26f848907b2 0x4940e283370012)) (q (w 0xc7c24b80030732 0x140e6826b0b82 0x4c00f83a906e6 0xe0ea802105fe) (w 0x4c00181d50105 0xc7c2e04003839e 0x3e42c3400583aa 0xf3c41d80270e0a))) (q (q (w 0x73c3b282a109ae 0x21c2004c7b506e6 0x161a005c37b018a 0x171c3da80f9039e) (w 0x2c1e783cd0052 0xdcc1d481cf0942 0x1600480050e0a 0xc002843f0e09)) (q (w 0x11a001c1d30042 0x5cc28d40058e82 0x2602880f10fa6 0x2e00387cf06f9) (w 0x33c1f18053044d 0xcec22285188027 0x7bc0b084b48033 0xfe4245401f8682)))) (q (q (q (w 0x9e07d807c8043 0x36008800d03f1 0xb32008c3e503d1 0xebc3db40298cf2) (w 0x11e0018432808b 0x5a032c4571035 0x10841b0406f8786 0x1ec01e829080fb)) (q (w 0xf62a3805b0dca 0x12d203dc23105f1 0x30c3c0407f83de 0x236009830c8107) (w 0x1de205ac32903e9 0x1a410440bd892a 0x46407480eb09e2 0x39e1058336818b))) (q (q (w 0x48a051c1b10145 0x6c416340ed8362 0x3f60d880fc8217 0x77a087c1b10b0d) (w 0xc30241198362 0x1bd412d411b8c12 0x27408441238282 0x1628480048213)) (q (w 0x4c624683bd0915 0xdf20a1c0f90e29 0x19e41c44145800e 0x44c0aa414b8d16) (w 0x53e0598312829b 0x26604e809904cd 0x118c3ad8279078d 0xf7c110409d83de))))))) (q (q (q (q (q (q (w 0x55e0ea860e82ab 0x45421381270a1d 0x49e0de81b70226 0xbf20afc57d0821) (w 0x91432086a50e0e 0x1de20b0c34f07c2 0xcc25c41638932 0x5d615683b48067)) (q (w 0x5de2da81d50bcd 0xc24881f702e1 0x5e60bc839a82fb 0x10ba0c0c319049d) (w 0x10b41858369058a 0x205c145844a8307 0x9b40c0418b8a66 0xb740ee41818006))) (q (q (w 0x67e27b82cc8333 0xc3a08ec11d012d 0x6862e485cd03de 0x1f9a0d7c4450a51) (w 0x6a408a81270a76 0x6dc0de8427034e 0x193c18641278746 0x69e24b8319038e)) (q (w 0x69c0e385770e95 0xca0d3c0030632 0x5612e8255002a 0xc31883410235) (w 0x10ac23540338706 0x42e09c810a8237 0x88405c80050af5 0x1f43a44005832a)))) (q (q (q (w 0x2e60ab85be80fb 0x2b62fe80ad0b01 0x1c7a0abc6b10c11 0xa32057c31d015e) (w 0x85410c81fd031a 0x217a0c4c1891002 0xd0c331418d80d2 0xaf41b741b18786)) (q (w 0x6fe39c846e836b 0x11a022c4a10089 0x131c0a24047892e 0x71608083e28387) (w 0x1142084c0550211 0x1f740a240ff81fe 0x7261d98816838f 0x4c20e6c3b30a65))) (q (q (w 0xf9c00841318006 0x5b6221816c8023 0x22009c1010025 0x75c0bb40098326) (w 0x74e0e98176839f 0x4da0bbc1d102ed 0x4e407641378272 0x4e637681bc81db)) (q (w 0x2082082c1050581 0x30c3d6820b09ea 0x8341fd8130837b 0x124415583c88263) (w 0x53a0e8c6190c56 0x3ac21681d78a8e 0x76607a80b30f8e 0xe020eec3410d19))))) (q (q (q (q (w 0x4da0efc3cd0462 0xc842e541f980d2 0x8c0764209863e 0x8662e98592842b) (w 0x142a111c6750441 0x2863a280e10142 0x34c06a886d0a15 0x118a11bc0e901d6)) (q (w 0x75430c40cb8196 0x5ae0f5816a8493 0x9360ff83eb0e6d 0x7e2127c02b01d9) (w 0x82c3e341f980d6 0x97e10582f684bb 0x99e04982e50029 0x12640b183370019))) (q (q (w 0xd0c22e840882c7 0x12ac12f42698676 0xbcc090800c84bf 0xf0c23240fb81f6) (w 0x9ae41b81af0a42 0x32e32386a50195 0xaca124c2490b81 0x7e437e426d8486)) (q (w 0x97427a80eb066a 0x4da0fcc20b0186 0x3ac3fe825d82f6 0x9e618080b1066a) (w 0x1c6a13dc1010ea1 0x191c33c86b50cca 0x9fe418882484fb 0x9da12ec03f04b9)))) (q (q (q (w 0xfc09b428b8ada 0x10d4246826f07ee 0xec201fc1d7085a 0x7c409e81a5024a) (w 0xd140e441378226 0x58a09ec46308c2 0x13410d41438286 0x7c0f781c082c7)) (q (w 0x40401f80ea8383 0x7ac2c1403f816e 0x7ae0f7869683af 0x34c04280550a15) (w 0x18c15f819b00d2 0x814075817101d2 0x66e07b80b101f6 0x50a07dc0b101f5))) (q (q (w 0xc4a0a1c4990416 0x111a021c8090086 0x1f220a4c149039a 0x9a4093403d807a) (w 0x49e0b582ab031e 0x7623b801d08f9 0xaac0aa416b86b6 0x137c1ea82a282ab)) (q (w 0x9be26f852684d3 0xa3626f81f70545 0xae4036839d10f5 0x1b626f80f70186) (w 0xd6c148c1890f35 0x624131429786a6 0x6261a682a506ba 0x171c29c8215037d)))))) (q (q (q (q (q (w 0x6fe23780e30856 0x151c0e58435029d 0x2dc10380eb02f6 0x9540b1825a829f) (w 0x5ee10d872c82c7 0xafc13d80270131 0x264071421580ba 0x17fc0ed85c703e6)) (q (w 0xf441b983a7107e 0x14bc273800d09be 0x4fc08881088133 0x9440178039044e) (w 0xb2417382290436 0x58c11c83130332 0x137c05b834d0312 0x134094813e8073))) (q (q (w 0x22c06881b6816f 0x90c25c80a90352 0x1f4c12d822d05c6 0x134c26a833900a2) (w 0xc4a045c2ad04ce 0x2a611c824302f6 0x1b414682150019 0x722068c4df0a5e)) (q (w 0x5dc2e5410983e2 0x17da0bdc1d3027f 0x80c11b4199843a 0x6a626f805900b6) (w 0x18ba0edc6ab0019 0x73c2e141f18156 0x8763b985ca842b 0x73c2de42278c12)))) (q (q (q (w 0x10b4021833484a3 0x30c05e848906ee 0x10e24a80030416 0x89c0abc08302ad) (w 0xf4c0be42558682 0x5e2133c4df0166 0x147c37c824707fa 0x2cc0c8806b04ce)) (q (w 0x1ae26f83730a5e 0x24417280090b56 0x172c12a863106b2 0x18ac0bd83a5044e) (w 0x15542ba81d082f3 0xd64063836303ce 0x31e31582ab074a 0x1a2c2ba883502bd))) (q (q (w 0x57e0ca85010a0a 0x8140f9853102a1 0x4c626f844d0262 0x18cc14b835302bd) (w 0x17ec31383590262 0x18ac19f83390c62 0x8ec09884a883a3 0x92c02980490266)) (q (w 0x3c42d5806b0fca 0x3d405981d1018e 0xd641d282ab02f2 0x172c12a863102f6) (w 0x188426f862b044e 0xac0fb80ec80a7 0x3641e5883f037e 0x244170863101ea))))) (q (q (q (w 0x89c2e5825502f6 0x16ac08080988057 0x14042a8829702ea 0x44431982290372) (w 0x3643d883cb107e 0x18c42fd862702f6 0x89c17085cb04aa 0xae31080530056)) (q (w 0x11a2029c20d03b1 0x9a432f835b1052 0x5541ef856f000a 0x64402986330952) (w 0x24417280090b56 0x18c42fd862706b2 0xe0c19f85cb04aa 0x89c015817b0742))) (q (q (w 0x1ae26f862b0556 0x14c10181f30a61 0x14e26f844d03b2 0x1427d865f02d5) (w 0x5541ef857b0ade 0xaac03580530c66 0x95431885fb0c4e 0xe0c113833f0b96)) (w 0xac0bd862b0742 0xa7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645591728132),(1,2040039),(2,1416251146015577968654431459434129191506092064),(3,16979255381),(4,31435650284604572666339345),(5,1531277205459083284),(6,14631420108),(7,1253523),(8,314474553079813667132507963450),(9,534853873785703163543575216273),(10,1012734087889932557149410598930),(11,99143871166979902219583558),(12,4612122919274396909628),(13,4169401036213244305413),(14,945879281988109298831223693332),(15,15385629461313302994997),(16,1153061707843231934),(18,119860593467525),(19,936832844864520327),(20,126034427818946618084982790),(21,9150553390561425596469),(25,1135034113918247005),(27,886453928013460644046087454743),(28,9387480521103750007809394935962821901732067524548509692228450918697607186),(30,69521167673645563034992785),(31,631422266302646373896481284137),(32,1148544913740783751),(33,140204444623063),(34,136905372737749),(35,1148554810285105371),(36,7305658333200229924999),(41,9150666042674516828213),(48,1062963875027648645),(50,314474553079777631738687881296),(54,132505581248657),(55,6653432572926306143540192748372038),(57,1040455773099253903),(60,106690655276233193636855816),(61,118761551667348),(62,314470019017617731374547206164),(63,563000536660877332),(64,8892267488468502978700),(65,16711868629),(67,103366625956796000312016900),(69,309080653516789136394647026660796116115536795079614481),(70,4381532837573052866720097826390161),(71,1745043),(75,139104865665236),(76,76473450461718548955005081),(77,14295408774),(78,114861382656092463297896492),(80,1121515068901204102),(81,7822104116319625445429),(84,462819745057486944893587281489280857858066),(85,17114833145),(86,74960411299515081279283332),(87,136903627317395),(90,77078208564471987105857688),(91,10920940922624901677063),(92,1753174),(93,1040450275608117380),(94,1148554810352066750),(98,8302007715153153540241),(99,76473708756603098429202464),(101,69294386546861896639126117735903838268),(104,1139543211305541777),(109,139104932864213),(110,779213455983067284),(112,14497259667),(114,15237479035876493942822),(115,17181958363),(118,774709854475821097),(125,112162937970833),(126,9372085527150213128245),(127,140752589545617),(130,8892344050210917417096),(131,1315075283132653572),(132,51177813416251232398275582572271878185),(133,1139547611096064041),(134,103364361855109),(135,9297933720256385220661),(139,1013422079700615318),(140,9298240007363049455669),(141,1153060608667312316),(142,76473708761177074854789273),(144,932349587208978577),(145,54504352009753514187822073206347735048),(147,275402997032959603723732355320020881688228911336726548),(149,446468079780826202061856875920495798173762),(150,269902968640626434002379194434),(151,132506654990534),(152,77078356133924826116259990),(155,419277061843628757120237297551784349638697),(156,93095147369165524635656228),(158,7707625171273826057926338605858860),(159,2031656),(161,17114734817),(162,8322211925),(163,1013427024415604872),(164,7707625168250699820634121687228469),(165,15384998935372755279892),(166,89464532510094128935411720),(167,1035946123540562073),(168,102266259734690),(170,111225861386504545709596713),(171,16711868500),(174,105016045478050),(175,3579438403195612833608465560850840842483867668),(176,124825760307802113252712527),(177,54500498020118270004728277602044026898),(178,729667812298244244),(179,130303739035796),(180,119687567288493311217205314),(182,14094753694022233456687),(183,119861063303365),(184,94568872853649),(185,1072087508048020365558646218760),(186,193520556818449),(187,1253416),(189,40),(190,626470204135482954310445351057),(191,122113314269300151107788832),(192,136904298946775),(193,77380513756812893360947415),(194,9335137995811695263889),(196,53171695959888906963168605208242987049),(197,519972560421526836289109555002274209972268),(198,1116977929470992516),(199,13577366650331427348521),(200,1139506374109200529),(203,628946386297930151885222052014),(204,1035897740867534915),(205,9408924949566545141905),(207,8052958443916356020440079561826310),(208,96723363809130960600244256),(209,314474552489432276285918773270),(211,9408961005855583166655),(212,1148505875977216141),(213,2271892347914856037619194541916176),(214,436899745416683537),(215,1711436583985127484),(216,314474553079782138637051363405),(217,32039670540121858879045636),(218,1153045213423599761),(221,37782326446705681499455508),(222,1148536114426151056),(224,70122309660562816781164592),(225,572010484829167686),(226,972861642219069573),(227,1878068120661958733),(228,4132561606655657492524),(230,33853944744784538091667500),(231,16711360552),(233,2039848),(235,1711436584052023349),(236,9408920467960707399833),(237,1044959372995338446),(238,14020088505352818696245),(239,1085495067840979108),(240,1477242804748230673),(241,14020088513050473570349),(242,120411020501140),(244,309519165997544756919495245870),(245,4612235508163019161636),(246,487303126885849985666127102890797844348972),(248,1139547611029553264),(249,139100905914530),(250,140204444623064),(252,9408920467960707153961),(256,12819202210),(260,15101272277),(266,136904633532456),(267,572019281996005463),(268,8377170021390408568896684271919166),(269,32039855016569794759639046),(270,16644759765),(271,1657456611449176161),(272,13577312605488242360361),(273,11400596804790515269673),(274,10920940888539839733768),(275,16644759636),(279,4685981958660562739248),(283,7010537456216717836420),(292,1835104),(294,1720444885033345071),(295,887303695665373225),(296,136903425425448),(298,118205889388637),(302,126455045546025),(303,9408974521053518495959),(304,12102005421854888894481),(305,15053020595190753755202),(308,139104127475857),(309,8032775075259019681438149892390972),(310,12101573075742717452295),(311,1153060608667345046),(312,17114554581),(313,114860939934234693262360653),(314,1711436586065436741),(315,52),(316,77077876473520369110818857),(318,15385602461157894611029),(319,841888691062047214720103292933),(320,140204444491989),(321,136905372737751),(324,4685981958110806417416),(325,1441220607819104297),(326,139102650867857),(327,131956831232041),(328,435582533303409925237961878011201638965280),(330,8302007724501015724182),(331,53171695959888906963222652252062130217),(337,118209044037777),(339,123709353918617),(344,4169450606599229636625),(359,1531277205324800019),(360,1540300898462031959),(364,117112082899092),(373,9150274191577006022788),(377,120409275179158),(383,16913473660),(384,9408965509455545630873),(386,4612194978516762591264),(387,37783433305411993916112928),(391,1441214007192395808),(402,107),(405,140204511797473),(408,128453054316015210472013865),(410,138001461330070),(419,1067476821242126496),(420,16712073328),(450,13208364209916567371863),(451,1589839394113216572),(453,12138453053641413148710),(454,9297848144166682435708),(457,13577312605487772336169),(475,8486011239495138730032),(476,208915598762037),(502,12618144956902162448454),(503,118761685950617),(505,973058653721318497156032217154),(506,70617752574672206731010799249809571906),(513,1144045712428351662),(515,8195039380925048233427537897537589),(518,9261193370989105381519),(525,3514697),(529,1441205211099373585),(530,120409275236502),(535,1035947775090065607),(544,7969961801733610045576),(551,945894393560867997995703713862),(554,2695465),(556,14093884491595690663998),(570,34155954847771458531885124),(591,572019281996030039),(598,1445725307562344510),(599,3481897),(600,14352044320389790793794),(601,1787965337157812228),(605,3514711),(606,8486475169636157751446),(608,4169401048307872350216),(610,3481929),(612,3481873),(614,38388006967746290587762729),(620,3350817),(621,3252517),(622,3252519),(623,163),(625,3449161),(626,14942340130748496445506),(627,132506655056079),(628,3547433),(629,119997989129284845159678022),(630,1783483730447679532),(635,14647097636781151133702),(636,14021056788619625930829),(637,3547445),(644,3547457),(645,9798992004),(654,123709488152729),(655,136354073264332),(656,14610298737421724516418),(657,15089819494550180372486),(662,95118830076052),(668,1017921279536398484),(669,2150190453584585897409895756611588),(671,1544804499565822014),(673,1035951623850614847),(675,15436669071),(676,127005539819670),(681,140204444491992),(684,15384967400829514850324),(686,1121528813534683332),(687,38388006967746290587762736),(688,3481959),(689,8781695141208057888974),(698,3481969),(703,131951597060177),(708,37783433305411993446514748),(716,1585336894333091919),(732,67),(744,1441255792191021088),(746,139102583947416),(749,8892262985418631422092),(766,136349240836228),(767,1085495069049110703),(795,12618036870511105556559),(796,1720444885033271358),(799,15237582618667923464254),(800,3383639),(802,31133308234813112372609032),(803,3416445),(804,140752589619353),(805,37783433354953239219011661),(808,140754468946161),(810,138003206545556),(814,118761685926041),(815,3383679),(816,3121521),(820,1724930340168548422),(821,1153061709319356568),(822,34155954870293305429254226),(823,3137889),(827,12654934865557425012774),(828,3416405),(831,3514721),(832,2892097),(835,3449173),(837,3416373),(838,1711436585126035509),(839,3137857),(842,855768601864618126),(846,262470492037476332793191841836),(848,29319845709414273399390228),(849,3514709),(850,3383655),(851,31435650392705809076453384),(853,127558517137613),(856,16711843924),(862,31435650401713008331194376),(868,1711437685778513980),(875,37783433305410893599178784),(877,11990861078954968186946),(879,118761685950614),(881,17114808558),(885,14497259653),(889,1445708812874547232),(892,104463873523854),(894,113260906021007),(896,17047691390),(897,1013428677307326624),(898,16711942240),(903,314474553079809160784370073648),(904,127558852591782),(911,118761685434515),(914,1080981565830127687),(917,855780147206471825),(923,1720444885033402430),(929,119688342092277903713206338),(939,8892253978219376681096),(941,1711436586065690677),(943,279807698175895011507852148768),(951,117661570228367),(952,932349588215693462),(953,14430150809),(961,77380144848956864352092305),(962,1121520016703504534),(968,1139543212446990500),(973,123314344747336099095494722),(976,1657386792662138897),(979,120411020517526),(981,139104932995260),(982,140199679279254),(984,17114833137),(990,17181958394),(991,140204713124015),(996,14430126278),(1000,193520556802065),(1005,1540287703248683030),(1010,136349710721158),(1027,382835106928304134),(1032,38388006954236044213231703),(1034,14093884496543895789647),(1050,1387137825308483604),(1051,119688268305299409180672066),(1052,9408965491310919418006),(1054,12101532534548031938567),(1057,13577312604388730732585),(1059,140204511649967),(1060,140754602672239),(1065,1657456062096015377),(1066,783720904035401878),(1067,1117016417277452433),(1075,120407261872268),(1084,16711991398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543215,get4 s2543215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x57c2ba83e10441 0xa42035c3a10a0a 0x1af42ad823d0a12 0xab402883a302ea) (w 0x1a2c271808a81b3 0x13fc28085030f36 0x16ac06c829706a6 0x17ec31382fb01a2)) (q (w 0x18cc01583a30b96 0x14c0bd82270f62 0x16aa015c2550c62 0x18c401580f101a2) (w 0xae02985cb04aa 0x14e08080b30119 0xac045c00310f1 0x1e441278378811b))) (q (q (w 0xebc1e586510856 0x4ce0ab802a81b3 0x16b4080838d0881 0xc7404880af0012) (w 0xb942e6862d0742 0x2402985ae82af 0xc741d08091015e 0xb9405585cf09be)) (q (w 0x260ab81f102ae 0x113c00a823d0f35 0xd6c352865f09c6 0x554002856f0ae6) (w 0xb94049833f0556 0xc941ef83a10b72 0x173a004c3490012 0xbfc0ea80158156)))) (q (q (q (w 0x13ec32f801c80a7 0x15ec2b78005052e 0xe84155815500d6 0xc9419c833f07be) (w 0xd242dc800900a6 0xac12a817b0266 0x126c06c4005811a 0x75408585cc8013)) (q (w 0x5ec12a802b000a 0x60c0d38488800b 0x1c1200ec497008e 0x14242e8402b800a) (w 0x8840c1857b08da 0xdb41b480ef053a 0x674051810e80a7 0x20414281970466))) (q (q (w 0x341e682bf00ba 0x1c7c3d3806d01ee 0x1ae1d780030186 0xf3404084030829) (w 0x20607b82bf00ba 0x3dc16d803d0545 0x10e4355403d89be 0x1e9c1888431085e)) (q (w 0xdb400180c30f0a 0x23607c831906d6 0xaa00ec0030039 0x2362e5802b811a) (w 0x53a051c8350139 0x128c23781f30a92 0x19742168435037a 0xaec1a384df0166))))) (q (q (q (q (w 0x1c0c3d38857001a 0x1474059836d06d6 0x234057c1030636 0x16002802b0c32) (w 0xae31683410c0d 0x23625784c50245 0x62206cc5db0a3d 0xc1c2c8829f0a12)) (q (w 0x7bc22186c90dae 0x10d412e81ca81ef 0x542085c5470f92 0x137c0b2412389be) (w 0x53e26f82008267 0x5c20a8c4df10a9 0x137c0c8415789be 0x59626f818482bf))) (q (q (w 0x2ea0b5c4df0545 0x137c0ae40bb89be 0x4e26f801282bb 0x8da0b8c4df02f9) (w 0x137c0cd417989be 0x42e08580ea82f7 0x16ac29082cf0071 0x1f44304819f069a)) (q (w 0xc5c2cc835f04da 0x172c31385fb000a 0x15ec27485090556 0x15cc27185710cf2) (w 0xe7c0aa85790cfe 0x8640fd810a82fb 0x4fc0aa856f02fa 0x172c31980f50166)))) (q (q (q (w 0x18643158621073e 0x172c10581d88217 0x19bc2cc410b8216 0xbcc28f417d902a) (w 0xc3416e80128307 0x8f40b980288027 0x1a9c2ad85510486 0xab40c980f10fa2)) (q (w 0x172a014c3a300a2 0x189c01485ab01a2 0x1340cf40d1800a 0x4dc29d84ed0282) (w 0x11ec0fd81fd0422 0x1a1c271824d0072 0x142427484fb0cbe 0x2542c885850b16))) (q (q (w 0x3dc364817d0126 0x18c40f7844300fe 0xe8c01485ab01a2 0x1418b8609027e) (w 0x18cc2e586270bf6 0xfbc2e540958c42 0x1fc048801281ef 0x3442d586310166)) (q (w 0x4fc07b86090052 0x172c3138005012a 0x82c01f40138c42 0x189c00280290b56) (w 0xc5c30480130c42 0x12f201fc13f0b96 0x172c07a80b30416 0x1864085803f0026)))))) (q (q (q (q (q (w 0xfe05785ca8027 0x4e2e580af0025 0x23204ac26904dd 0x1f443af855507ba) (w 0xe94155805101e2 0x9a40b840af832a 0x18ac1b980af0b56 0x2cc00280130c32)) (q (w 0x138c01c40d18b96 0xd4c28484e90d0e 0x1b242c485910b16 0x24c12f86330886) (w 0x34431881ef00fe 0xe9415586270bf6 0x2bc2d583170c12 0x186431585cb06e6))) (q (q (w 0x25201cc0050026 0x2562e580130166 0x2bc0f383c10235 0x2542d581ad0562) (w 0x14009862b074a 0x10d40e281bc812b 0x2cc07a865d0176 0x16ac0e280ba815f)) (q (w 0x25431881ef035a 0x1405980af0952 0xe430c80130b96 0x2cc0c14039827e) (w 0xe404c8012812b 0x2662e5877301ea 0xa740b1813b04ad 0xe0420e82390452)))) (q (q (q (w 0x35c1e780dd0626 0x147c0ab832f05b6 0x1e0a057c1870c4e 0x2be0c380af079a) (w 0xafc20e819d02d5 0x7040fd8095079a 0x11cc2cc84a5015e 0x139c04980b301ea)) (q (w 0x16ac00f85510a26 0x1fc04881ef035a 0x87430480050c32 0x4c1d386310b96) (w 0x7e105817a8027 0x6b42d580130c66 0x1404c863103de 0xe409f86190b96))) (q (q (w 0xd341fa4013807e 0x1f4115855506a6 0xfe0e980128073 0xaac1b280390d41) (w 0x9b411581b28073 0xbb4174820f08b2 0x52c32f84e304fe 0x15bc2b984e90cf2)) (q (w 0x6540aa857b0ae2 0xf7c22d80390b8a 0x16f414780030b86 0xe600182ab0332) (w 0xd7c1a680a902c5 0x19e4271867f0b32 0x15c42b985790186 0x24c2e282ab02aa))))) (q (q (q (q (w 0x16f401cc28f0072 0x1f600185c3062a 0x90c13681290715 0x6c43a1807f09ee) (w 0x1f42e6806580ca 0x6642e285c307be 0x16f4001828f0556 0xc642e085c9062a)) (q (w 0x4c002803f0b9e 0x123c3df866a80fb 0x26637981a0812b 0x138427b864704d5) (w 0x13040a08243047a 0x7e2054c19503de 0xaac04cc09901de 0x170400180950b92))) (q (q (w 0x1418c807d007e 0x30436f407d8026 0xe42e140958142 0x2542de85c90006) (w 0xf7c0324015802a 0xaac2e185c50b72 0xe404c85ce8073 0x2542de80150b9a)) (q (w 0xfc14785c90556 0x1f40098003000a 0xa3c24e8052802b 0x541ef85c10302) (w 0xc2e1803f00fa 0x157a01cc5c90026 0xe417f81ef0a86 0x17242e085cf032a)))) (q (q (q (w 0xfc00a807d0b86 0x170201cc0130006 0x1f401c801d002a 0x5600981d50026) (w 0x55a00ec28d0f55 0x1aa01cc03d033a 0xe400680810876 0x168400e80c300da)) (q (w 0x170404185bd0052 0xebc0e985c50b86 0x4c00280030506 0x4c00a8043002a) (w 0x43a002c01303aa 0x8d41bf85390046 0x4e04d850b0232 0xa1200ac20900f5))) (q (q (w 0x147a00ec06307ae 0xdcc00a80130082 0x5610387708027 0x110c364812d08c1) (w 0xe6047850a8047 0xf607582990edd 0xfe423842b00e5 0x103c03783e10db5)) (q (w 0x19840c740418822 0x68c319404383c6 0x9cc08440538682 0x1614279854f08c2) (w 0x19610d847480c7 0xaac1af83870cd9 0x1b6334847680d7 0x1be11f83a30d79))))))) (q (q (q (q (q (q (w 0x2b2039c3a301c9 0x63203dc00f021a 0x1f607580e9038a 0x59c07881570b55) (w 0x12a41a8826f018e 0x3d4058849f0c42 0xd64307862b0c66 0x12b41454081813e)) (q (w 0x4432540838886 0xf9c04181fd0d3a 0x110c021870f0032 0xe940ca82ab03de) (w 0x18c404080968023 0x6541d2822f0022 0x189c2fd862b02ee 0x183c31983510b96))) (q (q (w 0xab40374011800a 0x1a04211404380a2 0x4d4024406f82ea 0x20602a82ea8093) (w 0xcc120880700fd 0x25c0a280530386 0x18cc002860f0c12 0x6743ab80d88067)) (q (w 0x172c04f8867021e 0x53c01e804880a7 0x14c02c805b0bfa 0x27c04781650102) (w 0x3d42d580110066 0x183c1a8813f00de 0x172c31980b1000a 0xf6103872a8067)))) (q (q (q (w 0x48c03480d50d29 0x16402d85fd029e 0x20401e815f00a6 0x70c304809f011e) (w 0x2c40198621047e 0x172c03785ab01ea 0x14307863306a2 0x1e2019c13f0022)) (q (w 0xab407881750326 0x38c2d5805700a2 0x18cc1a880f502ca 0x183c0f3813f0022) (w 0x7bc3188097013e 0x462e580050066 0x57a021c0f10085 0x27c05880f5007a))) (q (q (w 0x188402185ab012e 0xcc0f786310022 0x18cc1a885cb027e 0x147a008c0050c1e) (w 0xce138809f05b2 0x3d405881310601 0x442e5844d06b2 0x82c4248392807b)) (q (w 0x65418785050aea 0x10b401983268087 0x2c4090848900fa 0x3bc07885ab0416) (w 0x18c425581ef0086 0x172c315813f007a 0xce1ac80050022 0x172c02a805900a5))))) (q (q (q (q (w 0x1ec407885ab01de 0x1da01ec0110066 0x141407584c900ce 0x14415681930846) (w 0x20402e80528087 0x23c02185ab01f6 0x172c07a820b0162 0xcc3d8863103de)) (q (w 0x16aa021c13f0022 0x7bc09f81ad003e 0x10c30481450682 0x1430780110b96) (w 0xf401c401f8066 0x3ec15f805d004e 0x16ac01980110416 0xe62e5801f01e2))) (q (q (w 0x33c04080d301bd 0x9c3f28039064e 0x2c407d805d057e 0x3bc07885ab0416) (w 0xd642e58033003e 0x172a008c0050022 0x740bc401f8192 0x35c099402780c2)) (q (w 0xec01f80748067 0xce019851e8073 0x16ac14480fd0c41 0x23c1b680810946) (w 0x18cc190862b0c1e 0x172c00886190206 0x2c40a3804b000a 0x182400886190b96)))) (q (q (q (w 0xf6249836c8077 0x3840f280130601 0x40c04f803d0caa 0x172c30483210076) (w 0x1392009c0110c32 0x166c20384f9035e 0x7bc282858d0a6a 0xdcc429808c8077)) (q (w 0x14415782890c42 0xf62ba8195074a 0x3fc00f81b50065 0x8bc01d803d0b56) (w 0x17ec05884a3032a 0x40c00383a50c4e 0x4fc31581450c66 0x1864002860f0026))) (q (q (w 0x192201ec5cb0022 0x18642e5803d0946 0x183c00980070022 0x842064007800a) (w 0x782010c20b0f7a 0x494114814108aa 0x1441d283350a72 0x8a427181e0807b)) (q (w 0x147c110801d0ae6 0xf4371883907ba 0x16ac01082af06ce 0x10940758195074a) (w 0x21200ec3730416 0x2040d4807b02b2 0x34c212801d10ae 0x2c4105810301d2)))))) (q (q (q (q (q (w 0x82c13c862b0192 0x88c0db401d8206 0xe6c04881a507ba 0x1dbc37e80cf0f5a) (w 0x2c410580eb0072 0x1f42d582af052a 0xdcc01f8151003a 0x2c4105827901d6)) (q (w 0x1c0f78103074a 0x18ac2e580110c32 0x143078013028a 0xad41b54007827e) (w 0x27c05882310066 0x1c0818321054e 0x4e2e580110c32 0x197c0a4816d0279))) (q (q (w 0x9f42848647038e 0xdd428d85130a22 0x564114841904b2 0x47c06680e3005a) (w 0xa6c3f2850b00be 0x8fc20286f900e2 0xa1c0f7844300a2 0xf3c0a9800f056a)) (q (w 0x40c058801502a2 0x172c0088619000e 0xe8c0098609028a 0x183c319813f0c42) (w 0x1d6a00ec5fb000a 0x191c0e382d1039a 0x84c27f85010c82 0x5440a9801d03f6)))) (q (q (q (w 0x40c2028287002a 0x7bc22185fb0326 0x1c002860f028a 0x182405880110c32) (w 0x18cc09f86210026 0x201c3ed40158b96 0x144401785590c82 0x9412c85fd0a26)) (q (w 0xaec1e680270452 0x8fc08182f30a3e 0x7bc165813f0746 0x1c002860f028a) (w 0x3c05880110c32 0x62c3ad401d8b96 0x191c0e382d1049a 0x1404320865f0c7e))) (q (q (w 0x53c109815309fe 0x5140f7844303f6 0x7400a82948043 0x8405880510206) (w 0x1c20285cb0326 0x1430780110c32 0x4c30485fb0c4e 0x4e3198621027e)) (q (w 0x20402d819d0209 0x172c058800f02ae 0x186400985ab001f 0x38a009c0070022) (w 0x106408b815b02ba 0xe9c09783cf003e 0x9942e580b10206 0xfc40088619056a))))) (q (q (q (q (w 0xad41b58013000e 0xe9c1b985ff02a2 0x18640818013000e 0x562e580b10022) (w 0x76109868f0e6d 0x3ac3b786fd0e21 0x158c1ee801d03f6 0x7bc1d38373002a)) (q (w 0x16ac05881930026 0x14081811d0c62 0x4430c813f000e 0x186400785cb0c66) (w 0x1a007c0070022 0x4430c800f0286 0x7a4198803a800f 0x7fc0fe822f06aa))) (q (q (w 0x6540f78217099a 0x74c003400f8742 0x4e04580068023 0x127c0558701000d) (w 0x92400380b90026 0x5600382ff000a 0xd2200ec1d50ba9 0xbfa00ac007002a)) (q (w 0x5417f801d01b6 0x87a00ac007000a 0x85200ec3b90cc2 0x138c275401f8006) (w 0xc3c182850302d2 0x32c28840218556 0x198434640258a26 0x9409583c31086)))) (q (q (q (w 0x8fc155802106b6 0x584258402183de 0x5c020850d0ade 0x21a00bc23f0556) (w 0x15e409381290036 0x13ec32086a500e6 0x5c28d85110836 0x8400c806b0686)) (q (w 0x173c15585b90416 0x17140ca81ef093e 0xc14780050172 0x22c0ea8015000e) (w 0x9240088017800e 0x66003834905c2 0x31200dc2810b9d 0x3b2010c0f9017e))) (q (q (w 0xdb421c837b0a5a 0xc7c17a84310dd6 0x9604f81030232 0xd541ab86470045) (w 0x15fc3d0870f0ae2 0x13340fd80210b42 0x16e41ac82e107be 0x142c00d819503de)) (q (w 0xedc18f80e10dd6 0x94001828f032a 0x1400880b90116 0x64003801508b6) (w 0x4401285c88037 0x1c00c801508b6 0x82c13c40198036 0x7e00f80068037)))))))) (q (q (q (q (q (q (w 0x41c2c783c503b9 0x7bc00581bb0d46 0x107c0f6400b8682 0x77423181d7078a) (w 0x14f42a086470ac2 0x11d4115839f03de 0xb2c336834b0556 0x107c01b40218682)) (q (w 0x144432386a508c6 0x1f6c018825b0a26 0x137400585230042 0xd3c0b4826309b6) (w 0x19b4115822d0696 0x944165834108ea 0xe7c11f82ab003a 0x6400385b903de))) (q (q (w 0x1405c8249002a 0xd4054400b803e 0x24c1a580650062 0x1fc33686370fb6) (w 0x5c16583410042 0x1405c85b90556 0x1c001828f003a 0x9240058013002a)) (q (w 0x17240e780068017 0x40400d40178016 0x70c014862f0b52 0x1c001861f0e4a) (w 0x1834303802b0c4a 0x116c30b85c9000a 0x5c0058019002a 0x6541db800e8017)))) (q (q (q (w 0x5400c80130d62 0x1c0018011051e 0x3e00280b90b72 0xdbc215829303b5) (w 0x125c195848b087a 0x3e42a9820b008e 0x2c003800f0e02 0x1572005c0070692)) (q (w 0x22007c00d02de 0x1c24d847103ee 0x19da004c00b0796 0x10a40e583ed024a) (w 0x722009c1a5084e 0x5b431c814d03fa 0x191c2ce875b04ea 0x14f425d850909d2))) (q (q (w 0xe8c32283030a8a 0x5622181ef047e 0xd5c1f4824500d9 0x18c0448834802f) (w 0x14840a481cd0966 0x118c23082730676 0x190427d86470a9e 0x13402785450a7a)) (q (w 0x2c20280150606 0x110c0f783510b72 0x8fc40883e907d6 0x561d180050172) (w 0x45426883f303d5 0x62dc8001014e 0x153c03182730291 0x409480730b0a))))) (q (q (q (q (w 0x101416883ed05a6 0x7bc1a885b90016 0x20441f483eb0886 0xe8c00280b9047e) (w 0x7f431c4001802a 0x190425d80630b3a 0xd4400584050002 0x20441f5844303de)) (q (w 0x61d180050172 0x4c1f681fb0a7d 0x5405280010852 0xe8c11f80090b9a) (w 0x1c00185c30b8a 0x1405c83510022 0x1a000c00703aa 0x4380400983aa))) (q (q (w 0xc8c0fa4001800e 0xc2e186050027 0x5600380010016 0xe142b284fb0271) (w 0xdc4088848707ba 0x3c0ef842b0862 0x39c05e816f001a 0x125400280b90416)) (q (w 0x7bc0058007075e 0xe8c00587b10b9a 0x1c000800b0026 0x1c35880150022) (w 0x924022800a801b 0x1a006c00d000e 0x2d2006c00d0d62 0xb840058007000a)))) (q (q (q (w 0x341ac80010012 0x2632380a28003 0x110c28d851309f6 0x110c3458008801f) (w 0x3cc130836e8013 0x3c004850102fe 0x3e41d1823f080a 0x92400584a10022)) (q (w 0x15a413184d90002 0xb2c00b833d09ca 0x110c00380030b86 0x5141a285c50b72) (w 0x2600680050172 0x191c05b81130139 0x20f428d851309d2 0x15a400482e509ee))) (q (q (w 0xd1419e883709ca 0x17142dc800b080a 0xb2c00b80110746 0x110c00380030b86) (w 0x1405c800d028a 0x6ac09482248013 0x58c403822b04a6 0x138c16887db05ce)) (q (w 0x24c27486410d0e 0x1fc2c885850b16 0x110c00b80090d92 0xb2c2dc800b080a) (w 0x340a281ef0002 0x1405c823f0b8a 0x1c00185c30746 0x50c2e740038022)))))) (w 0x4124800b0006 0x13b800703aa 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h27 h28 h32 h36 h44 h58 h59 h64 h78 h79 h91 h92 h100 h110 h111 h114 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543215 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 (R u79 Z1591 79) 91),Z2856,Z4114⟩,⟨Z403,(R u101 Z1938 101),Z3246,Z403⟩,⟨(R u78 Z814 78),(R (R Z2194 u44 44) u59 59),Z3615,(R u78 Z814 78)⟩,⟨(R u85 Z1170 85),(R (R u114 Z2593 114) u122 122),Z3866,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u37 (R u1 Z1678 1) 37),(R u57 Z2924 57),(R Z4151 u60 60)⟩,⟨(R u78 Z503 78),(R u36 Z2017 36),Z3307,(R u78 Z503 78)⟩,⟨(R u114 Z929 114),Z2262,Z3665,(R u114 Z929 114)⟩,⟨(R Z1230 u96 96),Z2654,(R Z3895 u12 12),(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u36 Z1774 36),Z3105,(R u65 Z127 65)⟩,⟨(R u79 Z556 79),Z2057,Z3335,(R u79 Z556 79)⟩,⟨(R Z1014 u28 28),Z2341,Z3721,(R Z1014 u28 28)⟩,⟨(R Z1339 u122 122),Z2753,(R Z3931 u12 12),(R Z1339 u122 122)⟩⟩,⟨⟨(R u78 Z291 78),(R u37 Z1879 37),(R (R Z3180 u58 58) u64 64),(R u78 Z291 78)⟩,⟨(R (R u78 Z720 78) u110 110),Z2117,Z3509,(R (R u78 Z720 78) u110 110)⟩,⟨(R u85 Z1108 85),(R (R Z2458 u44 44) u64 64),Z3789,(R u85 Z1108 85)⟩,⟨(R u85 Z1490 85),Z2812,(R Z4012 u60 60),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1597 91),(R Z2880 u64 64),(R Z4121 u60 60)⟩,⟨(R u1 Z414 1),(R u37 Z1971 37),(R (R Z3260 u111 111) u123 123),(R u1 Z414 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2211,Z3619,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 Z1187 32),(R Z2618 u59 59),Z3875,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z70 65),Z1712,(R u57 Z2928 57),(R Z4157 u60 60)⟩,⟨(R (R (R Z537 u12 12) u15 15) u27 27),Z2025,(R Z3315 u96 96),(R (R (R Z537 u12 12) u15 15) u27 27)⟩,⟨Z946,(R Z2271 u100 100),Z3680,Z946⟩,⟨(R u57 Z1245 57),(R u114 Z2675 114),Z3914,(R u57 Z1245 57)⟩⟩,⟨⟨Z139,Z1810,(R u57 Z3117 57),Z139⟩,⟨(R u92 Z607 92),Z2064,Z3395,(R u92 Z607 92)⟩,⟨(R u21 Z1046 21),(R Z2353 u14 14),Z3746,(R u21 Z1046 21)⟩,⟨(R u92 (R u91 Z1375 91) 92),(R Z2778 u50 50),(R Z3936 u12 12),(R u92 (R u91 Z1375 91) 92)⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1891 101),(R (R Z3205 u110 110) u122 122),(R u79 Z331 79)⟩,⟨(R (R u79 Z773 79) u111 111),(R (R Z2140 u44 44) u58 58),Z3515,(R (R u79 Z773 79) u111 111)⟩,⟨(R u85 Z1112 85),(R (R Z2482 u110 110) u111 111),Z3816,(R u85 Z1112 85)⟩,⟨(R u32 Z1501 32),Z2823,Z4033,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1614 32),(R Z2885 u64 64),Z4134⟩,⟨Z459,(R u101 Z1985 101),Z3292,Z459⟩,⟨Z883,(R (R Z2221 u111 111) u123 123),Z3652,Z883⟩,⟨(R u32 Z1197 32),Z2636,Z3879,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z90 1),(R u114 Z1755 114),(R u121 Z2942 121),(R Z4165 u60 60)⟩,⟨(R u91 (R u79 Z544 79) 91),Z2031,Z3319,(R u91 (R u79 Z544 79) 91)⟩,⟨(R u91 Z980 91),(R u37 Z2278 37),Z3708,(R u91 Z980 91)⟩,⟨Z1288,(R Z2698 u100 100),(R Z3920 u12 12),Z1288⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z1822 36),(R u121 Z3138 121),(R u36 Z160 36)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u57 Z2076 57),Z3424,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2388,Z3759,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u92 (R u91 Z1428 91) 92),Z2793,Z3982,(R u92 (R u91 Z1428 91) 92)⟩⟩,⟨⟨(R u79 Z344 79),(R u37 Z1907 37),(R (R Z3210 u110 110) u122 122),(R u79 Z344 79)⟩,⟨(R u32 Z797 32),Z2158,Z3525,(R u32 Z797 32)⟩,⟨(R u21 Z1142 21),Z2488,Z3827,(R u21 Z1142 21)⟩,⟨Z1518,Z2838,Z4048,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2908,(R Z4138 u60 60)⟩,⟨(R u78 Z486 78),(R u101 Z1997 101),Z3298,(R u78 Z486 78)⟩,⟨(R u114 Z922 114),Z2255,Z3658,(R u114 Z922 114)⟩,⟨(R u32 Z1202 32),(R Z2644 u123 123),Z3883,(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z104 1),Z1765,(R u92 Z3096 92),(R u1 Z104 1)⟩,⟨(R u91 (R u79 Z550 79) 91),Z2047,Z3327,(R u91 (R u79 Z550 79) 91)⟩,⟨Z989,Z2330,Z3715,Z989⟩,⟨(R (R Z1312 u28 28) u58 58),(R u37 (R u21 Z2720 21) 37),(R Z3926 u12 12),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u78 Z284 78),(R (R u36 Z1842 36) u44 44),Z3155,(R u78 Z284 78)⟩,⟨(R u78 Z705 78),(R u121 Z2100 121),Z3475,(R u78 Z705 78)⟩,⟨(R u85 Z1104 85),Z2435,Z3763,(R u85 Z1104 85)⟩,⟨(R (R u92 Z1446 92) u96 96),Z2799,Z4007,(R (R u92 Z1446 92) u96 96)⟩⟩,⟨⟨Z379,(R u37 Z1913 37),(R (R Z3233 u59 59) u64 64),Z379⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R Z2169 u110 110) u122 122),Z3569,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1166 85),(R (R u114 Z2588 114) u122 122),Z3831,(R u85 Z1166 85)⟩,⟨(R Z1548 u96 96),Z2849,Z4095,(R Z1548 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z1592 91),Z2858,Z4115⟩,⟨Z404,(R u101 Z1941 101),Z3252,Z404⟩,⟨(R u78 Z816 78),(R (R Z2195 u44 44) u59 59),Z3616,(R u78 Z816 78)⟩,⟨(R u85 Z1171 85),Z2594,Z3868,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u101 (R u65 Z1692 65) 101),(R u57 Z2925 57),Z4153⟩,⟨Z509,Z2019,(R Z3312 u96 96),Z509⟩,⟨Z930,Z2265,Z3666,Z930⟩,⟨(R Z1233 u96 96),(R u36 Z2657 36),Z3900,(R Z1233 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1775 36),(R u57 Z3106 57),(R u65 Z128 65)⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z2058 u100 100),Z3337,(R u91 (R u79 Z557 79) 91)⟩,⟨(R Z1015 u28 28),Z2343,Z3722,(R Z1015 u28 28)⟩,⟨(R u92 (R u91 Z1369 91) 92),Z2767,(R Z3933 u12 12),(R u92 (R u91 Z1369 91) 92)⟩⟩,⟨⟨(R u78 Z293 78),(R u37 (R Z1888 u5 5) 37),(R (R Z3181 u58 58) u64 64),(R u78 Z293 78)⟩,⟨(R (R u78 Z723 78) u110 110),Z2122,Z3510,(R (R u78 Z723 78) u110 110)⟩,⟨(R u85 Z1109 85),(R (R Z2460 u44 44) u64 64),Z3791,(R u85 Z1109 85)⟩,⟨(R u85 Z1493 85),Z2813,Z4014,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 (R u79 Z1598 79) 91),(R Z2881 u64 64),Z4124⟩,⟨Z429,(R u37 Z1972 37),(R (R Z3262 u111 111) u123 123),Z429⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2217 u111 111) u123 123),Z3620,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u32 Z1191 32),(R Z2619 u59 59),Z3876,(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z71 65),(R u36 Z1723 36),(R u121 Z2939 121),(R Z4162 u60 60)⟩,⟨(R u79 Z539 79),(R u36 Z2028 36),(R Z3316 u96 96),(R u79 Z539 79)⟩,⟨(R Z957 u27 27),(R Z2273 u100 100),Z3689,(R Z957 u27 27)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u114 Z2677 114),(R Z3915 u60 60),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z141,Z1811,(R u57 Z3118 57),Z141⟩,⟨(R u92 Z610 92),(R u57 Z2067 57),Z3399,(R u92 Z610 92)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2383,Z3749,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R u91 Z1393 91) u123 123),(R u114 Z2790 114),(R (R Z3937 u12 12) u60 60),(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1894 101),(R Z3206 u122 122),(R u79 Z334 79)⟩,⟨(R (R u79 Z775 79) u111 111),(R (R Z2141 u44 44) u58 58),Z3517,(R (R u79 Z775 79) u111 111)⟩,⟨Z1129,(R (R Z2483 u110 110) u111 111),Z3820,Z1129⟩,⟨Z1507,Z2824,Z4041,Z1507⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2887,Z4135⟩,⟨Z469,(R u101 Z1987 101),Z3293,Z469⟩,⟨Z894,(R (R Z2222 u111 111) u123 123),Z3653,Z894⟩,⟨(R u32 Z1199 32),Z2639,Z3880,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u114 Z1757 114),(R u121 Z2943 121),(R Z4166 u60 60)⟩,⟨(R u79 Z545 79),Z2035,Z3321,(R u79 Z545 79)⟩,⟨Z981,(R u37 Z2287 37),Z3710,Z981⟩,⟨Z1305,(R u37 (R u21 Z2710 21) 37),(R Z3921 u12 12),Z1305⟩⟩,⟨⟨Z172,(R u36 Z1831 36),(R u121 Z3143 121),Z172⟩,⟨(R u79 (R u78 Z645 78) 79),(R u57 Z2080 57),Z3430,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1076,Z2390,Z3760,Z1076⟩,⟨(R u92 (R u91 Z1429 91) 92),(R u114 Z2796 114),Z3992,(R u92 (R u91 Z1429 91) 92)⟩⟩,⟨⟨(R u79 Z346 79),(R u37 Z1908 37),Z3211,(R u79 Z346 79)⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R Z2164 u110 110) u122 122),Z3563,(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨(R u85 Z1157 85),(R u121 (R u114 Z2516 114) 121),Z3828,(R u85 Z1157 85)⟩,⟨(R u78 Z1536 78),Z2839,Z4085,(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 (R u1 Z1666 1) 37),Z2910,Z4140⟩,⟨(R u78 Z492 78),(R u101 Z2000 101),Z3301,(R u78 Z492 78)⟩,⟨(R u114 Z925 114),Z2256,Z3660,(R u114 Z925 114)⟩,⟨Z1218,(R Z2646 u123 123),Z3884,Z1218⟩⟩,⟨⟨(R u65 Z115 65),(R u36 Z1770 36),(R u92 Z3097 92),(R u65 Z115 65)⟩,⟨(R u79 Z551 79),Z2051,Z3328,(R u79 Z551 79)⟩,⟨Z1008,Z2332,Z3716,Z1008⟩,⟨(R Z1313 u58 58),(R u101 (R u85 Z2736 85) 101),(R Z3927 u12 12),(R Z1313 u58 58)⟩⟩,⟨⟨(R u78 Z287 78),(R (R u36 Z1843 36) u44 44),Z3158,(R u78 Z287 78)⟩,⟨(R u78 Z709 78),(R u121 Z2102 121),Z3491,(R u78 Z709 78)⟩,⟨(R u85 Z1105 85),Z2439,Z3764,(R u85 Z1105 85)⟩,⟨(R u21 Z1455 21),Z2803,Z4008,(R u21 Z1455 21)⟩⟩,⟨⟨Z400,(R u101 Z1932 101),(R (R Z3234 u59 59) u64 64),Z400⟩,⟨(R u79 Z808 79),Z2170,Z3570,(R u79 Z808 79)⟩,⟨(R u85 Z1167 85),(R (R u114 Z2589 114) u122 122),Z3832,(R u85 Z1167 85)⟩,⟨Z1553,Z2850,(R Z4097 u60 60),Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u79 Z1595 79),Z2859,Z4117⟩,⟨Z405,(R Z1957 u110 110),(R (R Z3258 u111 111) u123 123),Z405⟩,⟨(R u78 Z818 78),Z2198,Z3617,(R u78 Z818 78)⟩,⟨Z1180,(R Z2615 u59 59),Z3873,Z1180⟩⟩,⟨⟨(R u65 Z68 65),(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57),Z4154⟩,⟨Z512,(R u36 Z2022 36),(R Z3313 u96 96),Z512⟩,⟨Z936,Z2268,Z3668,Z936⟩,⟨Z1235,(R u36 Z2666 36),Z3901,Z1235⟩⟩,⟨⟨(R u65 Z129 65),Z1782,(R u57 Z3111 57),(R u65 Z129 65)⟩,⟨(R u91 Z558 91),(R Z2062 u100 100),Z3339,(R u91 Z558 91)⟩,⟨(R u92 Z1017 92),Z2346,Z3724,(R u92 Z1017 92)⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2768,(R Z3934 u12 12),(R u92 (R u91 Z1372 91) 92)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1889 101),(R (R Z3184 u58 58) u64 64),(R Z296 u69 69)⟩,⟨(R u79 Z771 79),Z2135,Z3512,(R u79 Z771 79)⟩,⟨(R u85 Z1110 85),(R (R Z2461 u44 44) u64 64),Z3792,(R u85 Z1110 85)⟩,⟨Z1496,Z2814,Z4017,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u79 Z1599 79),(R Z2883 u64 64),Z4129⟩,⟨(R u65 Z450 65),(R u37 Z1974 37),(R (R Z3263 u111 111) u123 123),(R u65 Z450 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2219 u111 111) u123 123),Z3632,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u32 Z1193 32),Z2626,Z3877,(R u32 Z1193 32)⟩⟩,⟨⟨Z87,(R u36 Z1727 36),(R u121 Z2940 121),Z4163⟩,⟨(R u91 Z541 91),(R u36 Z2029 36),Z3317,(R u91 Z541 91)⟩,⟨Z969,(R Z2274 u100 100),Z3696,Z969⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2678,Z3916,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1813 u100 100),(R u121 Z3132 121),(R u36 Z151 36)⟩,⟨(R u92 Z611 92),(R u57 Z2070 57),Z3401,(R u92 Z611 92)⟩,⟨(R u85 Z1060 85),Z2385,Z3756,(R u85 Z1060 85)⟩,⟨(R u92 (R u91 Z1423 91) 92),(R u114 Z2791 114),(R Z3938 u12 12),(R u92 (R u91 Z1423 91) 92)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1895 101),(R (R Z3207 u110 110) u122 122),(R u79 Z335 79)⟩,⟨(R (R u79 Z776 79) u111 111),(R (R Z2143 u44 44) u58 58),Z3521,(R (R u79 Z776 79) u111 111)⟩,⟨(R u21 Z1131 21),(R (R Z2484 u110 110) u111 111),Z3823,(R u21 Z1131 21)⟩,⟨(R u32 Z1511 32),Z2829,Z4046,(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2906,Z4136⟩,⟨Z479,(R u101 Z1988 101),Z3295,Z479⟩,⟨Z897,Z2252,Z3654,Z897⟩,⟨(R u32 Z1200 32),(R Z2641 u123 123),Z3881,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z102 1),(R u114 Z1758 114),(R u121 Z2944 121),(R u1 Z102 1)⟩,⟨(R u91 Z546 91),Z2045,Z3322,(R u91 Z546 91)⟩,⟨(R u91 Z982 91),(R u101 Z2320 101),Z3712,(R u91 Z982 91)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u37 (R u21 Z2716 21) 37),(R Z3922 u12 12),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z178,(R (R u36 Z1839 36) u44 44),(R u121 Z3144 121),Z178⟩,⟨(R u79 (R u78 Z647 78) 79),(R u121 Z2093 121),Z3449,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u21 Z1080 21),Z2394,Z3761,(R u21 Z1080 21)⟩,⟨(R u92 (R u91 Z1430 91) 92),(R u114 Z2797 114),Z4000,(R u92 (R u91 Z1430 91) 92)⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1910 37),Z3231,(R Z349 u69 69)⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z2166 u110 110) u122 122),Z3564,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1158 85),(R u114 Z2570 114),Z3829,(R u85 Z1158 85)⟩,⟨(R u78 Z1545 78),Z2840,Z4086,(R u78 Z1545 78)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u37 (R u1 Z1672 1) 37),Z2911,Z4148⟩,⟨(R u78 Z496 78),Z2011,Z3302,(R u78 Z496 78)⟩,⟨(R u114 Z927 114),Z2259,Z3661,(R u114 Z927 114)⟩,⟨Z1224,Z2647,Z3885,Z1224⟩⟩,⟨⟨(R u65 Z118 65),(R u36 Z1771 36),(R u92 Z3098 92),(R u65 Z118 65)⟩,⟨(R u91 Z554 91),Z2052,Z3331,(R u91 Z554 91)⟩,⟨(R Z1011 u28 28),Z2335,Z3718,(R Z1011 u28 28)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),(R Z3929 u12 12),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u78 Z288 78),(R (R u36 Z1844 36) u44 44),Z3178,(R u78 Z288 78)⟩,⟨(R u78 Z718 78),(R u121 Z2106 121),Z3501,(R u78 Z718 78)⟩,⟨(R u85 Z1106 85),Z2444,Z3784,(R u85 Z1106 85)⟩,⟨(R u85 Z1475 85),Z2806,Z4010,(R u85 Z1475 85)⟩⟩,⟨⟨Z401,(R u101 Z1934 101),(R (R Z3236 u59 59) u64 64),Z401⟩,⟨(R u79 Z810 79),(R (R Z2191 u44 44) u59 59),Z3613,(R u79 Z810 79)⟩,⟨(R u85 Z1168 85),(R (R u114 Z2591 114) u122 122),Z3854,(R u85 Z1168 85)⟩,⟨(R u32 Z1557 32),Z2851,(R Z4098 u60 60),(R u32 Z1557 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u91 (R u79 Z1596 79) 91),Z2863,Z4120⟩,⟨(R u1 Z408 1),Z1958,(R Z3259 u123 123),(R u1 Z408 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2205,Z3618,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1182,(R Z2616 u59 59),Z3874,Z1182⟩⟩,⟨⟨(R u65 Z69 65),(R u101 (R u65 Z1703 65) 101),(R u57 Z2927 57),(R Z4156 u60 60)⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R u36 Z2023 36),(R Z3314 u96 96),(R (R (R Z533 u12 12) u15 15) u27 27)⟩,⟨Z943,(R Z2270 u100 100),Z3670,Z943⟩,⟨(R u57 Z1242 57),(R u114 Z2674 114),Z3909,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z130 65),Z1808,(R u57 Z3112 57),(R u65 Z130 65)⟩,⟨(R u92 Z601 92),(R Z2063 u100 100),Z3341,(R u92 Z601 92)⟩,⟨(R u21 Z1044 21),(R Z2351 u14 14),Z3742,(R u21 Z1044 21)⟩,⟨(R u92 (R u91 Z1373 91) 92),(R Z2776 u50 50),(R Z3935 u12 12),(R u92 (R u91 Z1373 91) 92)⟩⟩,⟨⟨Z300,(R u101 Z1890 101),Z3186,Z300⟩,⟨(R (R u79 Z772 79) u111 111),(R (R Z2138 u44 44) u58 58),Z3514,(R (R u79 Z772 79) u111 111)⟩,⟨(R u85 Z1111 85),Z2478,Z3810,(R u85 Z1111 85)⟩,⟨Z1500,Z2815,(R Z4031 u60 60),Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1609 32),(R Z2884 u64 64),(R Z4130 u60 60)⟩,⟨Z455,Z1983,Z3291,Z455⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2220 u123 123),Z3635,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1195,Z2630,Z3878,Z1195⟩⟩,⟨⟨Z88,(R Z1737 u50 50),(R u121 Z2941 121),Z4164⟩,⟨Z542,(R u36 Z2030 36),Z3318,Z542⟩,⟨(R u91 Z971 91),Z2276,Z3707,(R u91 Z971 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u114 Z2684 114),Z3917,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1814 u100 100),(R u121 Z3137 121),(R u36 Z157 36)⟩,⟨Z613,(R u57 Z2074 57),Z3412,Z613⟩,⟨(R u85 Z1062 85),Z2387,Z3758,(R u85 Z1062 85)⟩,⟨(R u92 (R u91 Z1424 91) 92),(R u114 Z2792 114),(R Z3939 u12 12),(R u92 (R u91 Z1424 91) 92)⟩⟩,⟨⟨(R u79 Z343 79),(R u101 (R Z1904 u69 69) 101),(R (R Z3209 u110 110) u122 122),(R u79 Z343 79)⟩,⟨Z777,Z2145,Z3524,Z777⟩,⟨(R u21 Z1133 21),(R (R Z2485 u110 110) u111 111),Z3826,(R u21 Z1133 21)⟩,⟨(R u32 Z1513 32),Z2837,(R Z4047 u60 60),(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2907,Z4137⟩,⟨(R (R Z481 u12 12) u14 14),(R u101 Z1996 101),Z3296,(R (R Z481 u12 12) u14 14)⟩,⟨(R Z906 u50 50),Z2253,Z3656,(R Z906 u50 50)⟩,⟨Z1201,(R Z2642 u123 123),Z3882,Z1201⟩⟩,⟨⟨(R u1 Z103 1),(R Z1760 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u1 Z103 1)⟩,⟨(R u91 Z548 91),Z2046,Z3325,(R u91 Z548 91)⟩,⟨Z985,(R (R Z2325 u110 110) u111 111),Z3713,Z985⟩,⟨(R (R Z1311 u28 28) u58 58),(R u37 (R u21 Z2719 21) 37),(R Z3923 u12 12),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z247,(R (R u36 Z1840 36) u44 44),(R u121 Z3150 121),Z247⟩,⟨(R u79 (R u78 Z648 78) 79),(R u121 Z2096 121),Z3473,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1103 85),Z2399,Z3762,(R u85 Z1103 85)⟩,⟨(R u92 Z1440 92),(R u114 Z2798 114),Z4004,(R u92 Z1440 92)⟩⟩,⟨⟨Z378,(R u37 Z1911 37),(R (R Z3232 u59 59) u64 64),Z378⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z2168 u110 110) u122 122),Z3566,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1159 85),(R u114 Z2579 114),Z3830,(R u85 Z1159 85)⟩,⟨(R u78 Z1546 78),Z2841,Z4089,(R u78 Z1546 78)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 (R u1 Z1677 1) 37),(R u57 Z2923 57),Z4150⟩,⟨(R u78 Z498 78),(R u36 Z2016 36),Z3304,(R u78 Z498 78)⟩,⟨(R u114 Z928 114),Z2261,Z3663,(R u114 Z928 114)⟩,⟨(R Z1229 u96 96),(R u36 Z2653 36),Z3886,(R Z1229 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u36 Z1773 36),(R (R Z3099 u122 122) u123 123),(R u65 Z126 65)⟩,⟨(R u91 (R u79 Z555 79) 91),Z2053,Z3333,(R u91 (R u79 Z555 79) 91)⟩,⟨(R Z1013 u28 28),Z2340,Z3719,(R Z1013 u28 28)⟩,⟨(R u92 Z1325 92),(R u101 (R u85 Z2746 85) 101),(R Z3930 u12 12),(R u92 Z1325 92)⟩⟩,⟨⟨(R u78 Z290 78),(R u37 Z1873 37),(R (R Z3179 u58 58) u64 64),(R u78 Z290 78)⟩,⟨(R (R u78 Z719 78) u110 110),Z2112,Z3508,(R (R u78 Z719 78) u110 110)⟩,⟨(R u85 Z1107 85),(R (R Z2456 u44 44) u64 64),Z3787,(R u85 Z1107 85)⟩,⟨(R u85 Z1481 85),Z2811,(R Z4011 u60 60),(R u85 Z1481 85)⟩⟩,⟨⟨Z402,(R u101 Z1937 101),Z3239,Z402⟩,⟨(R u79 Z812 79),(R (R Z2193 u44 44) u59 59),Z3614,(R u79 Z812 79)⟩,⟨(R u85 Z1169 85),(R (R u114 Z2592 114) u122 122),Z3861,(R u85 Z1169 85)⟩,⟨(R u32 Z1562 32),Z2855,Z4100,(R u32 Z1562 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
