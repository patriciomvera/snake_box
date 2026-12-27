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
private def s2610774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362173526) (lf 57349) (lf 57349)) (lf 3288719399) (lf 119311441748167) (lf 1157563659344281824)) (node (lf 9731940485) (lf 1564823) (lf 1153045214162190496) (lf 3408193)) (node (lf 1237127) (lf 13758931077) (lf 16175177901) (lf 3178861)) (node (lf 11611218085) (lf 7449731087) (lf 1859795) (lf 1335403))) (node (node (node (lf 2483200005) (lf 16644882534) (lf 2483200005) (lf 2483200005)) (lf 8781505959783715618958) (lf 1794139) (lf 3211535)) (node (lf 927837190414786694) (lf 1548349) (lf 61029808136231) (lf 3490121)) (node (lf 12550627475) (lf 1035945575865442498) (lf 69826438291503) (lf 3449251)) (node (lf 11342766215) (lf 7584096337) (lf 16980598971) (lf 126455112319016))) (node (node (node (lf 1543626759) (lf 139654889193596) (lf 1543626759) (lf 1543626759)) (lf 132503030849681) (lf 105181121531399715726983244) (lf 3178789)) (node (lf 1812111379) (lf 1564735) (lf 7584161895) (lf 3490133)) (node (lf 12819112091) (lf 745551) (lf 9372022478413690945710) (lf 3539327)) (node (lf 11342749833) (lf 6107603027) (lf 140754468946108) (lf 16644472884))) (node (node (lf 1122313) (lf 1532083) (lf 1843297) (lf 3260715)) (node (lf 10182981059645083369476) (lf 175925887369248) (lf 893035) (lf 3318163)) (node (lf 15100813457) (lf 7315628109) (lf 9445818464107210014928) (lf 12080021539)) (node (lf 4094042157) (lf 12544200348022960848916) (lf 140754603065534) (lf 2031811)))) (node (node (node (node (lf 1335429) (lf 138552827412566) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 118761685926038) (lf 3227907)) (node (lf 13758472325) (lf 2039989) (lf 15235326117) (lf 3522881)) (node (lf 2214780949) (lf 5839118407) (lf 16980484301) (lf 3211631)) (node (lf 12148121765) (lf 14027448463) (lf 17249018089) (lf 2031651))) (node (node (node (lf 10000343173) (lf 16108052592) (lf 10000343173) (lf 10000343173)) (lf 7583703087) (lf 8255168603) (lf 3522833)) (node (lf 82209907429036952849072136) (lf 4094074925) (lf 13208364209916567142438) (lf 3244363)) (node (lf 12684894363) (lf 5436399685) (lf 132507192058063) (lf 3391869)) (node (lf 15503581351) (lf 132506252353743) (lf 9372081034554964132026) (lf 16644374568))) (node (node (lf 79187223900077411688054791) (lf 132503030800529) (lf 12839492372788973043788) (lf 3227943)) (node (lf 14161191059) (lf 1564859) (lf 16175145191) (lf 3424599)) (node (lf 104464343318678) (lf 1794253) (lf 62129722695729) (lf 13087408144)) (node (lf 876603) (lf 14430150867) (lf 69826438225983) (lf 14228676692))) (node (node (lf 2751537157) (lf 33538661720085) (lf 1585320401457348688) (lf 3211569)) (node (lf 12147925125) (lf 680003) (lf 1941739) (lf 3440993)) (node (lf 417827) (lf 13758931085) (lf 9445818464106941382832) (lf 1335363)) (node (lf 7315365933) (lf 119311307415701) (lf 141304359002337) (lf 17047249022)))) (node (node (node (node (lf 1597575) (lf 15772418144) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 123709622509781) (lf 3326211)) (node (lf 9731956871) (lf 4228358203) (lf 15906414757) (lf 3260741)) (node (lf 153933104447496) (lf 6912794631) (lf 9298240007368015970476) (lf 3408241)) (node (lf 1368103) (lf 1071971074416623758) (lf 2056315) (lf 17046683683))) (node (node (node (lf 13221601413) (lf 16913358972) (lf 13221601413) (lf 13221601413)) (lf 7583703085) (lf 137453652033690) (lf 3326231)) (node (lf 114910844559503) (lf 12685107381) (lf 127008828350631) (lf 3359055)) (node (lf 12684796045) (lf 1477237857751449668) (lf 132507191861423) (lf 3506557)) (node (lf 10920688686960707141640) (lf 123709085556881) (lf 1711436586065690684) (lf 13087703092))) (node (node (lf 13355786375) (lf 1080961228892078224) (lf 53332690001999) (lf 3408169)) (node (lf 1220629) (lf 17114325167) (lf 132506789404841) (lf 3359067)) (node (lf 1318945) (lf 1794243) (lf 13577312605488510795824) (lf 126453501706256)) (node (lf 1532077) (lf 14430134419) (lf 1720444884026638398) (lf 15033983072))) (node (node (lf 2751602697) (lf 1387141674136010772) (lf 1585320401323032608) (lf 3424565)) (node (lf 954862087049461892) (lf 1728707) (lf 1941613) (lf 3539297)) (node (lf 1466531) (lf 5436465223) (lf 1007667) (lf 14362001443)) (node (lf 12684992677) (lf 117112082825364) (lf 141304224751857) (lf 14227955796)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 123159866687700) (lf 3514795)) (node (lf 13892722831) (lf 16845889723) (lf 129757540286628) (lf 3375433)) (node (lf 155035032051730) (lf 127008023109831) (lf 62129856897071) (lf 3506545)) (node (lf 10846892702916925472774) (lf 62128917192783) (lf 8523833435) (lf 13087604776))) (node (node (node (lf 7231862348606289805445) (lf 138554572243056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7583703057) (lf 53332555767885) (lf 3473689)) (node (lf 7674638256168252850316) (lf 139100905971885) (lf 1044962122311188646) (lf 3375445)) (node (lf 103364831690892) (lf 1477237857751449608) (lf 140203773255855) (lf 3408255)) (node (lf 10920940892388331913224) (lf 1008921229322190992) (lf 139105067180221) (lf 126455917625396))) (node (node (lf 11208417415) (lf 11289668610479358230546) (lf 69825364418639) (lf 3522857)) (node (lf 3556941829) (lf 4228358177) (lf 16712016041) (lf 3277149)) (node (lf 6509830161) (lf 6241787981) (lf 132507192107217) (lf 138548129792016)) (node (lf 1532067) (lf 51132995510293) (lf 140204578824383) (lf 1597547))) (node (node (lf 92368171745412) (lf 1564851) (lf 140752589619408) (lf 3162431)) (node (lf 1252047976952643590) (lf 5704818693) (lf 13429734148749316948012) (lf 3424615)) (node (lf 24741763391493) (lf 6375989319) (lf 1666398938913718322) (lf 15435874339)) (node (lf 15906349229) (lf 1540282755446358086) (lf 1157564759124410608) (lf 138552693194836))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772336214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 119311441649815) (lf 3162371)) (node (lf 95117487743109) (lf 1368215) (lf 1859683) (lf 3440961)) (node (lf 14429642887) (lf 14295801989) (lf 139104396091597) (lf 3244397)) (node (lf 12148088997) (lf 100949364644900102929432590) (lf 1859763) (lf 1925283))) (node (node (node (lf 4630683653) (lf 138553901154406) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 6376104027) (lf 3293455)) (node (lf 1187857) (lf 4094124085) (lf 13208364209916567371846) (lf 3539273)) (node (lf 14698111123) (lf 963883583311200390) (lf 69826438094895) (lf 3187075)) (node (lf 15503532199) (lf 6510223377) (lf 17114816731) (lf 11275165736))) (node (node (lf 2617434119) (lf 97318390276241) (lf 12839366271999406669900) (lf 3227941)) (node (lf 5570224147) (lf 8523341883) (lf 62129454243881) (lf 3539285)) (node (lf 12819062927) (lf 12175328519692063703106) (lf 1974385) (lf 10939924496)) (node (lf 8560081976655523119240) (lf 5704933395) (lf 139105000063164) (lf 138550545711156))) (node (node (lf 2751537159) (lf 1466515) (lf 53332690051153) (lf 3309867)) (node (lf 12147925139) (lf 1597507) (lf 909419) (lf 3342687)) (node (lf 1335331) (lf 14027432133) (lf 9445818464107210014896) (lf 12080930868)) (node (lf 7315267629) (lf 1531274456545656852) (lf 140204511707326) (lf 16912449603)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (lf 4228243471) (lf 972895731106496662) (lf 3252619)) (node (lf 13758734477) (lf 2039977) (lf 15906709701) (lf 3547567)) (node (lf 1543675913) (lf 6912860231) (lf 16980484269) (lf 3285391)) (node (lf 11611185285) (lf 16040714439) (lf 17249018073) (lf 2031779))) (node (node (node (lf 11074084997) (lf 2031723) (lf 11074084997) (lf 11074084997)) (lf 3288703017) (lf 104576584825608357357961242) (lf 3277077)) (node (lf 82209907429036952849055752) (lf 8389107765) (lf 131407277777095) (lf 3260747)) (node (lf 12684845205) (lf 4765294601) (lf 132507192058031) (lf 3416479)) (node (lf 15503515783) (lf 123709085573265) (lf 2072701) (lf 138549740404776))) (node (node (lf 9597689991) (lf 797232803100295312) (lf 12839492374438441812044) (lf 3309863)) (node (lf 14161207443) (lf 17114325179) (lf 16712016103) (lf 3473751)) (node (lf 104464343318670) (lf 1695939) (lf 13577312605488510992464) (lf 116557896908816)) (node (lf 10994736881380318609442) (lf 14698586323) (lf 1720444884832075870) (lf 14362001475))) (node (node (lf 73733) (lf 1387141674136125476) (lf 12986944728738600452128) (lf 3309875)) (node (lf 14295408773) (lf 811075) (lf 1958123) (lf 3473761)) (node (lf 811043) (lf 15906480269) (lf 9445818463007429755056) (lf 1597603)) (node (lf 11879686309) (lf 118761551708356) (lf 141304358969585) (lf 117661971955796)))) (node (node (node (node (lf 1335443) (lf 131956428636256) (lf 1335443) (lf 1335443)) (lf 11879702671) (lf 136903762043093) (lf 3350935)) (node (lf 96216999387271) (lf 12819341499) (lf 129757943185604) (lf 3293509)) (node (lf 153933775552520) (lf 56630687948871) (lf 1957999) (lf 3441009)) (node (lf 25841275035655) (lf 1712209) (lf 8523849851) (lf 17046986878))) (node (node (node (lf 11074183301) (lf 17046683755) (lf 11074183301) (lf 11074183301)) (lf 3288670225) (lf 53332555817045) (lf 3375385)) (node (lf 6493974569610265067656) (lf 139100906021045) (lf 131407143297191) (lf 3457359)) (node (lf 846764701211852940) (lf 1477224662940811272) (lf 140203773452495) (lf 3539325)) (node (lf 10920940892388331929636) (lf 132505178579089) (lf 1711436586065559612) (lf 116560312827956))) (node (node (lf 10134610055) (lf 1466419) (lf 69825498701911) (lf 3424553)) (node (lf 3556941843) (lf 2089151) (lf 136904835915945) (lf 3391835)) (node (lf 270353) (lf 1053962173398220994) (lf 13577312605488242360368) (lf 9664552976)) (node (lf 1925293) (lf 14698569875) (lf 14093884496544365527102) (lf 15435874371))) (node (node (lf 335881) (lf 12685058213) (lf 141302345441489) (lf 3473717)) (node (lf 1237015) (lf 1859779) (lf 68727060930637) (lf 3342691)) (node (lf 1859747) (lf 6376005711) (lf 811091) (lf 14362632278)) (node (lf 11611185293) (lf 118761551593620) (lf 141304224751841) (lf 15772319828)))) (node (node (node (node (lf 1409359877) (lf 15435915366) (lf 1409359877) (lf 1409359877)) (lf 12819226767) (lf 136354006221012) (lf 3547567)) (node (lf 11745222791) (lf 12550824091) (lf 129757942939812) (lf 3408201)) (node (lf 1269907) (lf 118211393151111) (lf 69826572574799) (lf 3539313)) (node (lf 10847144907794593103878) (lf 6510223437) (lf 8523833403) (lf 116559507521576))) (node (node (node (lf 1105927) (lf 139654083887216) (lf 1105927) (lf 1105927)) (lf 91882494582086001678942224) (lf 68725987057749) (lf 3490073)) (node (lf 7674638256168252850312) (lf 16980091061) (lf 1071984270166769830) (lf 3391829)) (node (lf 103364428988556) (lf 1477237857751433224) (lf 9372026984762366017710) (lf 3441023)) (node (lf 11342766245) (lf 1080978823360118928) (lf 141304224653501) (lf 12080472116))) (node (node (lf 13355901063) (lf 1482931) (lf 12913153249393756520526) (lf 3162411)) (node (lf 5704425477) (lf 175926021685296) (lf 136905372803241) (lf 3293533)) (node (lf 1319057) (lf 7315529805) (lf 132507192107185) (lf 139647641436176)) (node (lf 1053944579064430754) (lf 1531274456545771588) (lf 140754603163886) (lf 16107044931))) (node (node (lf 92368641532038) (lf 1466535) (lf 123709555343520) (lf 3277119)) (node (lf 1237139) (lf 11953868503918561476612) (lf 13429788191944845393964) (lf 3457383)) (node (lf 29139809902597) (lf 7449731143) (lf 2056419) (lf 15436374118)) (node (lf 15906218125) (lf 1540282755446358038) (lf 1157564759124410592) (lf 139652204838996))))) (node (node (node (node (node (lf 1106053) (lf 131955757547606) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 118211661586583) (lf 3187075)) (node (lf 11611021453) (lf 104465551376534) (lf 13060772241828601151522) (lf 3473729)) (node (lf 1761431) (lf 954875284410613892) (lf 139104396091565) (lf 3309933)) (node (lf 11342749829) (lf 14027448519) (lf 1728691) (lf 16107044899))) (node (node (node (lf 4630814725) (lf 139653412798566) (lf 4630814725) (lf 4630814725)) (lf 3288719401) (lf 6241869907) (lf 3440913)) (node (lf 44533509398537) (lf 8389107771) (lf 13208364209916567371814) (lf 3162443)) (node (lf 14698373275) (lf 1035941177349128326) (lf 110620845065368920025317422) (lf 3219847)) (node (lf 127004935774343) (lf 7583965201) (lf 17114816699) (lf 15771959336))) (node (node (lf 4764917767) (lf 132503030833321) (lf 12839492374438441861204) (lf 3309861)) (node (lf 10134659219) (lf 8523341871) (lf 7047274537) (lf 3359063)) (node (lf 855771900466610318) (lf 1695949) (lf 62129856946257) (lf 92368640737296)) (node (lf 385069) (lf 6107619411) (lf 140754468831420) (lf 139650057355316))) (node (node (lf 73735) (lf 1482805) (lf 53332690051105) (lf 3326251)) (node (lf 14295408787) (lf 565315) (lf 876643) (lf 3375457)) (node (lf 303139) (lf 15906513101) (lf 8892402629997261095088) (lf 548899)) (node (lf 4094009381) (lf 119311307530437) (lf 141304359002361) (lf 16913031292)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 118761685827734) (lf 3260675)) (node (lf 1171471) (lf 16711590057) (lf 15906709669) (lf 3178821)) (node (lf 2214764553) (lf 6912925767) (lf 15906480301) (lf 3342703)) (node (lf 12148056197) (lf 13893165199) (lf 16712016089) (lf 16912449571))) (node (node (node (lf 13221568645) (lf 2031851) (lf 13221568645) (lf 13221568645)) (lf 62125695672361) (lf 14698569883) (lf 3211543)) (node (lf 114908697059469) (lf 8389107757) (lf 131407277777063) (lf 3293515)) (node (lf 12684845197) (lf 5436399625) (lf 140203907735759) (lf 3441021)) (node (lf 8486285992611741450374) (lf 132505178595473) (lf 68726792364093) (lf 139649252048936))) (node (node (lf 10134560903) (lf 1080961229026328744) (lf 53332690034775) (lf 3326247)) (node (lf 14161240211) (lf 17114325179) (lf 15638257833) (lf 3490135)) (node (lf 104464343285902) (lf 1794255) (lf 13577312605488510992432) (lf 117657408552976)) (node (lf 1433773) (lf 14295916691) (lf 1720444884832075838) (lf 14362894422))) (node (node (lf 2751602697) (lf 1387141674136125460) (lf 1585320401457348640) (lf 3375413)) (node (lf 14295670933) (lf 1614019) (lf 1925347) (lf 3490145)) (node (lf 1351843) (lf 1062963875027648652) (lf 1007715) (lf 14227767331)) (node (lf 12685025453) (lf 118761551708308) (lf 141304358969569) (lf 123159530176596)))) (node (node (node (node (lf 1597587) (lf 16644833376) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 136904298930391) (lf 3416479)) (node (lf 113809185431687) (lf 12685107355) (lf 129757943185572) (lf 3342661)) (node (lf 153933775536136) (lf 56630687883271) (lf 69826572574823) (lf 3457393)) (node (lf 56628003282983) (lf 6510223439) (lf 8389615707) (lf 98967321215016))) (node (node (node (lf 13221666949) (lf 17047576702) (lf 13221666949) (lf 13221666949)) (lf 7583703081) (lf 68725987057755) (lf 3408153)) (node (lf 7674566190327676371080) (lf 16980091067) (lf 1071984270166999238) (lf 3178833)) (node (lf 87971266199692) (lf 12101532530699875680264) (lf 140203773452463) (lf 3359103)) (node (lf 10920940888539839889416) (lf 132506252353681) (lf 1711436585126035516) (lf 117659824472116))) (node (node (lf 11208351879) (lf 3959857203) (lf 69825498701903) (lf 3457321)) (node (lf 5704425491) (lf 17114325167) (lf 16712081641) (lf 3178845)) (node (lf 6509830161) (lf 1679437) (lf 13577312604388730732592) (lf 131951059927056)) (node (lf 1433763) (lf 8043744303020015894674) (lf 141304358985967) (lf 15436636262))) (node (node (lf 92918464454791) (lf 12148056213) (lf 123709622460577) (lf 3506485)) (node (lf 5838659603) (lf 1613893) (lf 68727060930605) (lf 3359079)) (node (lf 1351717) (lf 7449747535) (lf 811059) (lf 15033172003)) (node (lf 15906218149) (lf 1761367) (lf 141304224686305) (lf 131955623329876)))) (node (node (node (node (lf 2483101701) (lf 15772467302) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 136354476007638) (lf 3358983)) (node (lf 13892706439) (lf 16845856923) (lf 1892455) (lf 3424585)) (node (lf 1532059) (lf 127007486173319) (lf 69826572574767) (lf 3359091)) (node (lf 11745435815) (lf 7583965261) (lf 17114833147) (lf 117659019165736))) (node (node (node (lf 1543577607) (lf 16913465468) (lf 1543577607) (lf 1543577607)) (lf 97318524493969) (lf 68725987057741) (lf 3522841)) (node (lf 7674638256168252833928) (lf 16980091053) (lf 1071983720075411622) (lf 3424597)) (node (lf 103364831641740) (lf 647245) (lf 8855513644349823500462) (lf 3473791)) (node (lf 97318121824393) (lf 1728595) (lf 140754468946156) (lf 15772057652))) (node (node (lf 13356032135) (lf 12550840499) (lf 12913288357932669026382) (lf 3195179)) (node (lf 5704687637) (lf 175926021685280) (lf 1117024664621465768) (lf 3342685)) (node (lf 1843361) (lf 6241755205) (lf 141303419363537) (lf 11274616867)) (node (lf 1417261) (lf 1531274456545771540) (lf 1153061709118554302) (lf 16107724912))) (node (node (lf 92368641532036) (lf 1466519) (lf 140752589619360) (lf 3350935)) (node (lf 14429642899) (lf 14295867589) (lf 16980517101) (lf 3506535)) (node (lf 10773096719422698307588) (lf 5302181903) (lf 2056403) (lf 876579)) (node (lf 8707709976289488437388) (lf 1540278906820018198) (lf 1157564759124345056) (lf 123159664394326))))) (node (node (node (node (node (lf 1204357) (lf 16644751446) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 118761685926086) (lf 3195139)) (node (lf 13758505101) (lf 1482921) (lf 1892579) (lf 3506497)) (node (lf 14429642887) (lf 1630279) (lf 132507057627309) (lf 3342701)) (node (lf 99517413499013) (lf 16040730831) (lf 137454121795762) (lf 16107462768))) (node (node (node (lf 9463472261) (lf 16107044971) (lf 9463472261) (lf 9463472261)) (lf 62125695688745) (lf 6376087635) (lf 3457297)) (node (lf 82208726765350394861289480) (lf 68723570860085) (lf 13208337187768711561254) (lf 3195211)) (node (lf 10805797013) (lf 1035945575395639430) (lf 140203907735783) (lf 3375485)) (node (lf 11745419399) (lf 101553901350691461298487312) (lf 16846119099) (lf 131952670539816))) (node (node (lf 4765048839) (lf 132503030833297) (lf 12839492374438441861196) (lf 3326245)) (node (lf 10403094675) (lf 1432213954964701230) (lf 7584161833) (lf 3408215)) (node (lf 87971266216078) (lf 1679555) (lf 62129856946225) (lf 98965710602256)) (node (lf 368675) (lf 5839151123) (lf 2089087) (lf 14227767363))) (node (node (lf 2751537159) (lf 29140480991253) (lf 53332689952801) (lf 3178801)) (node (lf 117110136283283) (lf 581699) (lf 1007723) (lf 3408225)) (node (lf 319523) (lf 15906480325) (lf 9445818464107209818288) (lf 1597475)) (node (lf 7315234853) (lf 117112149942421) (lf 141304359002353) (lf 17046683715)))) (node (node (node (node (lf 1335431) (lf 15033262176) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 118211594469526) (lf 3293443)) (node (lf 1216014783430647814) (lf 16644473000) (lf 15637979301) (lf 3227973)) (node (lf 153933775552532) (lf 5839052807) (lf 139104127393965) (lf 3375473)) (node (lf 6641602578041397330052) (lf 16040714383) (lf 140754200363224) (lf 16912769148))) (node (node (node (lf 11074117765) (lf 16912449643) (lf 11074117765) (lf 11074117765)) (lf 3288702993) (lf 16846119067) (lf 3277079)) (node (lf 114908697059465) (lf 68723570810925) (lf 128108608413863) (lf 3342667)) (node (lf 12684894357) (lf 5436383241) (lf 140203907735727) (lf 3473789)) (node (lf 1384489) (lf 132506252353741) (lf 1711436586065690716) (lf 12080144436))) (node (node (lf 11208302727) (lf 1080961229026295952) (lf 69825498701915) (lf 3375401)) (node (lf 7748434236364146507923) (lf 1564847) (lf 136905372803303) (lf 3539287)) (node (lf 104463940632718) (lf 1925327) (lf 111225344864161882050265136) (lf 123154966773776)) (node (lf 1417379) (lf 14698602707) (lf 1720444884831944766) (lf 15033172035))) (node (node (lf 139273) (lf 1387137825643986964) (lf 1585320401457250336) (lf 3391797)) (node (lf 117110136283269) (lf 1630403) (lf 2056427) (lf 3514795)) (node (lf 1368227) (lf 1695823) (lf 1007699) (lf 14228414548)) (node (lf 15906250925) (lf 972894631594852500) (lf 141304358904033) (lf 126458065109076)))) (node (node (node (node (lf 873787397950718084) (lf 138553498501216) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745419407) (lf 136904298930389) (lf 3449251)) (node (lf 11745239183) (lf 16845873339) (lf 127558517031076) (lf 3293511)) (node (lf 1269787) (lf 98531217821735768159698950) (lf 62129856897103) (lf 3482023)) (node (lf 56627600613383) (lf 7583965263) (lf 8389615675) (lf 11274838056))) (node (node (node (lf 13221798021) (lf 16644964464) (lf 13221798021) (lf 13221798021)) (lf 62125695639569) (lf 68725718605909) (lf 3424537)) (node (lf 7674638247921714299016) (lf 12685058221) (lf 1071984270166999206) (lf 3342673)) (node (lf 103364831690900) (lf 1477237857080344584) (lf 131407143362735) (lf 3383707)) (node (lf 10920940892388331929608) (lf 1080987069898670284) (lf 141304224768237) (lf 123157382692916))) (node (node (lf 13355835527) (lf 3557187603) (lf 69825364451415) (lf 3506473)) (node (lf 46732801122323) (lf 4228358193) (lf 16175145129) (lf 3244381)) (node (lf 794657) (lf 5436448837) (lf 141303419363565) (lf 16644177936)) (node (lf 1532079) (lf 1744981) (lf 141304358887615) (lf 1925187))) (node (node (lf 92918464454789) (lf 846776247694688404) (lf 141302345441441) (lf 3522869)) (node (lf 5838659591) (lf 5704884293) (lf 68726792233005) (lf 3408231)) (node (lf 29140078370853) (lf 5436465167) (lf 679987) (lf 15033720928)) (node (lf 12684992653) (lf 52232641372183) (lf 141303956250849) (lf 16644735060)))) (node (node (node (node (lf 4630585349) (lf 131956831289446) (lf 4630585349) (lf 4630585349)) (lf 16040452239) (lf 136354476007636) (lf 3383707)) (node (lf 13892968591) (lf 9224227824150620029082) (lf 61029808365607) (lf 3457353)) (node (lf 1794203) (lf 127008023044231) (lf 69826438291535) (lf 3252619)) (node (lf 127005338443943) (lf 62128917192781) (lf 16980599003) (lf 123156577386536))) (node (node (node (lf 4764803079) (lf 17047683198) (lf 4764803079) (lf 4764803079)) (lf 132503030849705) (lf 68725718556749) (lf 3293467)) (node (lf 1543675923) (lf 1135011022429913260) (lf 1908841) (lf 3473749)) (node (lf 10805797015) (lf 745549) (lf 9372026984762365821102) (lf 3506559)) (node (lf 11879653541) (lf 5839167571) (lf 1153060609606910140) (lf 131953475846196))) (node (node (lf 7305658333200028598407) (lf 12148170899) (lf 12913288357382577635406) (lf 3244331)) (node (lf 46732801122309) (lf 175926021586976) (lf 1925227) (lf 3211615)) (node (lf 15100813457) (lf 7315497029) (lf 141303419347121) (lf 11275624488)) (node (lf 3288703013) (lf 1531270608053633044) (lf 140754603163838) (lf 2031683))) (node (node (lf 1155085) (lf 1564839) (lf 140752589553824) (lf 3375425)) (node (lf 14429642899) (lf 117111747289221) (lf 16175177933) (lf 3539303)) (node (lf 10773132750418740527108) (lf 7449862223) (lf 2056371) (lf 1925155)) (node (lf 1433647) (lf 1540282755446259734) (lf 1157564758855909600) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfe2421c30d07f1 0x170a422c31308a2 0x1c8437448478542 0x212e23688498c6e) (w 0xfea426c5930b9d 0x15bc1ed484f877e 0x15bc2e748518b5e 0x187c36283fe90a7)) (q (w 0x9b242ac1130c66 0x1cdc362485781ba 0xffc42dc69910b3 0x217618684c5066e) (w 0x1b9c42fc72b0e51 0x18c034800290c3 0x21962c184b690c7 0x176a433c5150b99))) (q (q (w 0x13f42de48698afa 0x21b642c863290d7 0x15dc1fd486f87f6 0xd4072801690e3) (w 0xfb2439c3eb07da 0x21de2de88758afa 0xf7243cc59d0b79 0x1cdc39a487b877e)) (q (w 0x4ca43fc72710fb 0x1c42099c11b01c6 0x179443c488190be 0x1fd427e87f89107) (w 0x1b1439b86b8910b 0x22263958680910f 0x1702445c7250d4d 0x1cdc372488d8b3a)))) (q (q (q (w 0x11bc448c735111f 0x225644383de9127 0x15e630f871d0af1 0x19c238ec5e50b1d) (w 0x1c5c36548978e42 0x1cac35d48998df6 0x1b1244ec6e71137 0x227e1fc888f911e)) (q (w 0x1bb2450c61f0cd9 0x229634388a38dde 0x222433748a788de 0x22ae39086bc9153) (w 0xfe4456c56f0b95 0x22c630c873e915f 0x19fa459c59d0b7d 0x17a444648b58e6e))) (q (q (w 0x22e639b8726916f 0x15c412a85cb058d 0x22f639b870e9177 0x13f42e248bf8dea) (w 0x198c37086ac9183 0x22ba461c1cb0686 0x19921bec37d0702 0x17021c0c1cb0c26)) (q (w 0xb0416f46658576 0x18c63098630915f 0x5a462c72b0cdd 0x17123f0c78b0fc2) (w 0x1bbc33a48c78a06 0x9bc465c6c11193 0x227423848cd87be 0xb2e16581da919f))))) (q (q (q (q (w 0xb7c45ac8b50e69 0x233e46783e291a3 0x102a469c6ef0d81 0x1cdc37a48d58b0a) (w 0x23662cc85ce91af 0x10c246dc4fd0ac1 0x15dc1ef48dd8b3e 0x198e33181ca91bf)) (q (w 0x51a45ec8bd0e69 0x48c21848e1823e 0x22d443348e387a6 0x239e181801691cb) (w 0x9b444bc8970e59 0x9c444b85b291d3 0xd8c1b2849291d7 0xb72477c3b711db))) (q (q (w 0x222439448f18cfe 0x1942479c2dd1113 0x1a0a47ac66f0e56 0xb8447bc6530e42) (w 0x23ee2d3858691f3 0x53a47ec57704d9 0x222c38448ff84fe 0x240616285250686)) (q (w 0xbbc19183c910e5 0x1252481c05d02de 0x1c84364490582ea 0x24261fc873b120f) (w 0x7bc125815b0299 0x1a72485c5690ac2 0x243e374890d8e42 0x244e23789118672)))) (q (q (q (w 0x176a48ac27f0bc1 0x1c7c30449178b3a 0x246e001865f1233 0x124c24b81f50a21) (w 0x247e15c81da923b 0x247a490c7210ca5 0x2464354491f8566 0x16c248cc3430006)) (q (w 0xa742d4492389e2 0x249e2bf85e2924b 0x11c4494c8610b65 0x24b6181891c9257) (w 0x124a497c45307f1 0x1cac34d493189e2 0x7bc24a49338d76 0x10c608f8430926b))) (q (q (w 0x125249bc3cf0b3e 0xaf40ed49398a12 0x22442e742b5856a 0x184630986109277) (w 0x161a309c25f019d 0xf3c2d3893d84c2 0x250642c8726927f 0x21324a1c6ef0d99)) (q (w 0x1cec23685b305b2 0x187c30b86e50e4e 0xefc1fc86c50d92 0x462364c43b0b26) (w 0x5d424b40c18182 0x167c2c3411984d6 0xd4c28781da928b 0x17142e0859f0b42)))))) (q (q (q (q (q (w 0x10642c74947856a 0x252e17a84969293 0x16ca4a6c50906a5 0x5d4137494f8b26) (w 0x254e1d0846e92a3 0xc8a44fc89f08d9 0x22a416e495585de 0x11c24abc26d1153)) (q (w 0x141c1a949598742 0xbbc2b48563070a 0x24a6494846c92b7 0x25762b481ef0ac1) (w 0x163a4afc88f08d9 0x24c42d849618826 0x24c634086150e52 0x76a48ac4b31229))) (q (q (w 0x22242d849638b4a 0x259e15582e112cb 0x13c414487b502ae 0x25a62b485610446) (w 0x8d415588f9036d 0x1ed403984c702ae 0x20140d182890f3a 0xe142c9819112d2)) (q (w 0x174177880b0646 0x16c247cc4af0966 0xe340a7496989ea 0xef42c385a9053a) (w 0x1b9430f86c507f2 0xc8c237834d069e 0xc1c17781570742 0x76a4b5c4530b56)))) (q (q (q (w 0x56c08e875512ba 0x15a411182e092db 0x11bc1d1896c92df 0x24942c3496d8dca) (w 0x1b141fc83bd124b 0xe140a7896d0c3e 0xbbc191834d069e 0xe340a685ab060e)) (q (w 0x9ec4b581570646 0x114c0d4827f0506 0x12c402e816f05de 0x23e625784b311f2) (w 0x83c4b5c11d03b5 0x20d40b7856912ba 0x25ce37786a092e3 0x6dc19c89758cae))) (q (q (w 0x25de11a84c70742 0x20ec4b8828311fd 0xe341c2807312ee 0xbbc47c87ad0646) (w 0x12cc02e8191060e 0x52247cc1a3095e 0xee421788ff82b6 0x15a42b1836506a6)) (q (w 0x9aa4b8c7f308c2 0x1a0430a866f120a 0xaac4b382e109e2 0x454068813a92f3) (w 0x76c31a808503f2 0x1ca42d3842f0c2a 0x13c41b285b106a6 0x8cc2b485630e96))))) (q (q (q (q (w 0x55c3f989790446 0x186c31e497b8556 0x6c24bec1150c7b 0x18dc329811504ce) (w 0x88c17086830c2e 0x1ecc155897b12e2 0x9fc13d82890b0e 0x55c4bb87f50352)) (q (w 0x6440b7830705de 0x164c25884b3095e 0x1fec0d1879b00e6 0xc644b084010806) (w 0x2454257858f11f2 0x23e6079811284cf 0x16bc1f188ab0e59 0x125424b84f105ea))) (q (q (w 0x16cc2b783dc9157 0x185c30c872d0d82 0xa30cc6710cea 0x22aa338c60b0c12) (w 0x9b4138857102ea 0x1b0621d82ab0c32 0x15dc30b86bd07b9 0x18642d9826d0e5a)) (q (w 0x22ae31a81148d7b 0x1b024b8c61502a2 0x25ee06e84b1095e 0x221c497497f84ce) (w 0x1af24c0c3bf07ba 0x15dc1ee49838556 0x261633786bb04de 0x4524c3c4c70369)))) (q (q (q (w 0x10bc067484b9096 0xd240e885a89313 0xc142c387bd031e 0x124c01b827b0512) (w 0x164c2d784f1092a 0x1f124c5c5ab02de 0x1ca44c5898d8512 0x5224c5c43b07ae)) (q (w 0x76c0ad898f823a 0xe4c1d1895d0e8e 0x55c4bb84710f7e 0x6a4144827f0f7a) (w 0x10ec0c8816f00e6 0x100c4c586150dce 0xf5c2c784190802 0x68c4bf830708c2))) (q (q (w 0x12cc258891504ce 0x1e52133c2ef095e 0x25fc133898b8512 0xd8c18242678346) (w 0x25fe24a8565006e 0xd4c4c8c3cf11f5 0x13a428084ff03b6 0x25fe4bf84929327)) (q (w 0x5bc0d4827b1326 0xdc0c7499587ae 0x1254249828903d6 0x17f40b789950abe) (w 0x157e23085c70b56 0x1c324c1c0dd1305 0x13c42b249958702 0xbbc2af49978726))))))) (q (q (q (q (q (q (w 0xc6425884b3095e 0x16ba2afc1a304ce 0x1c0427c499986be 0x266e1a186a50c0a) (w 0x76a32cc61b0cb1 0x131c19c499d833e 0x2686039899f8742 0x19da4d1c11d0271)) (q (w 0x246c0e5461b8c36 0x269634d83309237 0x1b024d3c90f08e1 0x2612360c7c501ba) (w 0x25dc3df498581ba 0x5d44a549a980e6 0x1aec4c283e31297 0x55c08a498581ba))) (q (q (w 0x3744c286150c6a 0x261621d80731352 0x18662b8861904d9 0x260e4c182ab01ba) (w 0x17ac4c289ab8f2a 0x68c360c43b0d82 0x644183855f0512 0x157e13384b1095e)) (q (w 0xcda4c2c65f0395 0x1aa41a149ad80e6 0xadc15881da935f 0xe8403987a69363) (w 0x1c5638b87149367 0x269c4cf49b58dd6 0x243c19849b78742 0x17942f588389373)))) (q (q (q (w 0x21042f8883a9377 0x15fc13b49bd9376 0x168c21849bf8cca 0x270e03989769383) (w 0x2716337872b0c69 0x171413981f1031d 0x6ec0b78493006e 0x271e13d85868377)) (q (w 0x13a428483530b3e 0x163c20082ef0376 0x6ee18c84b1095e 0x1aec4e4c8df04dd) (w 0xa0c20449cb8cde 0x124a4e6c1bb0b16 0x27341e88017006e 0x12bc02e816f05de))) (q (q (w 0xf3c4a649cd8962 0x273427485b70b0e 0xc6425882ef04f6 0xac03c41bb8376) (w 0x273606e826e929b 0x18e434fc7170d3d 0x161c2db8494939f 0x274e04281fc93a3)) (q (w 0xd4a4eac9cf0229 0x24cc1ef49d79272 0x276e28585c293b3 0x1e9417783cf13ad) (w 0x6a44a3827b13a2 0x12c418c816f05de 0x6444e187a5095e 0x251e0d181bb060e))))) (q (q (q (q (w 0x2746039806f0e89 0x275603989d5133d 0x277608a884908e1 0x12524efc59f13ad) (w 0xbd41ef49e18a16 0x17124f2c49713c7 0x256e287895b03da 0x9ec2c384ef13bd)) (q (w 0xc6425884af05de 0x17c441489d693bf 0xbbc1e784010b1e 0xc6425884af13be) (w 0x277e2b885ce93af 0x6ee0dd894713ad 0xf7c4a3c89b0c69 0x279e21c83da93af))) (q (q (w 0x180e30286030005 0x272c0ba89930929 0x124a302c0dd05de 0x185430282f51326) (w 0x1f0c06e81150c6a 0x5bc177828904f6 0x68c0d487ab00e6 0xc6425884af02ae)) (q (w 0x270c3d546059072 0x6ec30281a31397 0x6ee0c883070abe 0x19522afc8590cd9) (w 0x27a631c86058e2e 0x21042f089c31379 0x12cc0c88307125e 0x27b6039811493d7)))) (q (q (q (w 0x27ac362861f0c66 0x68c13f87ab02ae 0xff24f5c0dd077e 0x27ac3e149ef90da) (w 0x27ae0dd88090512 0x9c40ed82a11345 0x24740ba81f5010e 0x172a4d1c4970926)) (q (w 0x1b22366c6cd1162 0x3cc1ff46c988a6 0x258e27789629163 0x1efc4f8c9c30f29) (w 0x6442f581a30512 0x43a4f9c98d060e 0x27ca4fac3dd128e 0x2732364c3070d92))) (q (q (w 0x1b024f9c16502d2 0x12c42578191060e 0x99406e89810346 0x1b0621d83070d92) (w 0x1ed2364c43b1305 0x99c360897b0512 0x1e72360c1bb13d6 0xc1c0d1897b9386)) (q (w 0x27de4e187ac93d7 0x6444fcc9bd0346 0x27ee18385e50b56 0x4541ef832f08dd) (w 0x187c31986b90dca 0x27ec229892f0d8a 0x3740ab8307077e 0x27ee08f8352865f)))))) (q (q (q (q (q (w 0x1a0c4fec7210c6d 0x2012500c10f13ff 0x17c40c8832f13d6 0x1efc0d189f0865f) (w 0x43a4f5c191060e 0x27aa4f8c0f301a2 0x1b042f8832f0512 0x257c497432f8376)) (q (w 0x16742ee46c188a6 0x27ae1df892e92bf 0x2522501c5710b95 0x11841eb81bb065e) (w 0xad42e041bb895e 0x14941618994865f 0x26562e585cf041a 0x265439a861f12d9))) (q (q (w 0x16442d081db03ba 0x114c0a6814f065e 0x15a441387851076 0xd3c1b7838d070a) (w 0xfd424e82ef0646 0x6a413f895f0506 0x12cc257805d02de 0x1b944a9432f82ae)) (q (w 0x364035811492db 0x185c0018637140b 0x11bc30586e90c12 0x1e540e583a10cbe) (w 0x76c0ee89c30eba 0xb1427785a109c6 0x3dc2c385cb0586 0xef42b783c710a6)))) (q (q (q (w 0x1cd41fc83ff05d2 0x114c4b6861f0d8a 0xa242588191060e 0x27dc0ab816f04f6) (w 0x257c0c88307065e 0xcbe25981a904fe 0x236c12681eb13c1 0xfd41778323070a)) (q (w 0x12bc0d484b100ba 0xcbe0d1832f0966 0x16841a9895b03b5 0x270c2c387f50b3e) (w 0x1e6c20c83190802 0x118418382ef0fe6 0x12c425984af0322 0x20124adc16f04f6))) (q (q (w 0x25541c289c311b6 0x68c4ad84130f3a 0x64418381a9065e 0x163c0dd84b300ba) (w 0x270c3cd432f895e 0x236e0c883070346 0x6ec19785f10fea 0x25ee4bd880492b7)) (q (w 0x10224fbc191060e 0xa0c4fb8a078792 0x104c4bd49f78346 0xc1c22981a313ee) (w 0x4f24bdc5f10322 0x1d5415a808502b6 0x45423780d10746 0x2652504c6330dca))))) (q (q (q (q (w 0x1b1439a892f0ade 0x28260ee8a090c3e 0x2822505c58b065d 0x25ac0ab8785104e) (w 0x25ae3d38073029e 0x1b1449783bd10e5 0xe8423786e50c3e 0x25ac177830702ae)) (q (w 0xc8c1a7836f071a 0x127418382ef07ea 0x17c402e816f13ee 0x68c197895b12f6) (w 0x282c13f82830352 0x21ce2098902869f 0xd3c4fc49038632 0x17942d58191060e))) (q (q (w 0xc0c24b432f865e 0x256e4ff8112869f 0x270a4b5c8f70361 0x6ec46d497b860e) (w 0x27de11a896691b7 0x4524fcc2d30bc5 0x218c31b8a0981b2 0x1ba430486170006)) (q (w 0xdd432f846f0c16 0x25e411589950396 0x21342e582c3058a 0x1fc43e3876d093a) (w 0x17ac3fd859302ae 0x88c4cb460b8fea 0x1c9c170846f0b62 0x182a31bc67f0dca)))) (q (q (q (w 0xffc2bb83c701ee 0x187c362873507f2 0xaac2c984530c6e 0x1fd42f587fb02ae) (w 0xc1c0d1879b11b6 0x1ecc25884b3095e 0x6ec3fc82670512 0xbbc4bf460b865e)) (q (w 0x5bc13d89928c6f 0x24140d8465f8352 0xb8434186170ca6 0xaac32f86370446) (w 0x1cc4bd87f502ae 0x12cc257819105de 0x1fe414487b30962 0x182c3f58319065e))) (q (q (w 0x68c3cd460b8376 0x25520ddc1bb0c16 0x46c09b460b80ba 0x18de04280b88c2f) (w 0x1ca413685710b65 0x182a32fc6150cde 0x2324136486390e6 0x223c23748738c76)) (q (w 0x44a46dc3ff1193 0x91c05c4905939e 0x25ee18183f292f3 0x187c319811501a2) (w 0xf3449780170d8a 0x1cc18382ef077a 0x9fc13d814f124a 0x114c42a80f30b16)))))))) (q (q (q (q (q (q (q (w 0x270c03989bb137a 0x5bc183834d071a 0x6ec258805d0322 0x68c3d5883102ae) (w 0x6ec431832f1012 0x6ea30fc1bb1206 0x31c0a749039206 0xbbc1f68035002e)) (q (w 0x9fc1f5805d02de 0xe342be858b0506 0x182e0dd89030c16 0x11842fe827f0bc5) (w 0x185433781189207 0x16c42b881188c2b 0xb84111856509e2 0xaac336867f0e4e))) (q (q (w 0x5340ad875a8233 0xb7417082c10466 0x19bc30a86808cdf 0x15bc2b883fd01e6) (w 0x1cac39484931246 0x5a30ac2ab0d02 0x3ec05c80bb004e 0x1d6c111866f02b6)) (q (w 0x202c30a82e10466 0x1b14155816f0f5a 0x9e0ab81190e6e 0x56c08980f30299) (w 0xfc230ac74d00e6 0x15dc1de826d01a2 0x1ccc3458677125e 0xe3411986148cdf)))) (q (q (q (w 0x1cac31a81570632 0x159427885b10e52 0xcbc2fe84af0446 0xaac259838508c2) (w 0x19bc3ce861f0b26 0x88c2b284f10b62 0xaac16e82e10582 0x55c08c87370d8a)) (q (w 0xcbc2fe80270b26 0xe141c6831908c2 0x12bc25884b30376 0x187c18382ef00ba) (w 0x17f401385931262 0x12bc02e82ef060e 0xcbc23084b30962 0xaac18c838d070a))) (q (q (w 0x182c48140278c3e 0xcbc25980270bd6 0x1e7422987ac804f 0xf3413185868233) (w 0x9c30588e70c2b 0x12c402e82ef02de 0xf1436040278376 0x1cfc4ca460b886a)) (q (w 0x1bb449486ef055a 0x187e229859308da 0x394337c11b019d 0x1bb61e682630cef) (w 0x18240018019002e 0x10f41a186a90e3e 0x3d407b860b0c3e 0x1f14229885501e6))))) (q (q (q (q (w 0x26a44e180730bd6 0x1d843d787bb0f2a 0x55c01387b50f86 0xc1c24e816f0322) (w 0xa24197805d05de 0x9e18c836f0376 0x9a304c2cd0bc5 0xa2c4e540278346)) (q (w 0x182c48588388c17 0xa2c0d4827f0506 0xe141c6802704ce 0x12cc25783070322) (w 0x25841914027865e 0x25f4378426785de 0x6ec0138862865f 0x6ee2b8826c804f))) (q (q (w 0x2cc05d8087076d 0x187e45284708c17 0xfb2354c7370c9d 0x47c09b4729879a) (w 0x239e0638146914b 0x161a454c8a904d5 0x16c214dc29d0536 0x11a214ec4f5055e)) (q (w 0x222c36f4903911e 0x117e22f888b8686 0x182214ac295057d 0x85c05045a58b4a) (w 0x242e11982e08c13 0x248e2e588bd0a99 0x2d2492c15108fd 0xb401886bb12e2)))) (q (q (q (w 0x24c617a830507be 0x5d413888f50361 0x21041558931092e 0x1584111824b09fa) (w 0x1fec06e856912ba 0x452125c7ad00e6 0x195438b8639124a 0x20ec11a84c7036e)) (q (w 0xe3406e80730496 0x1fec1df8345070a 0x105420b880b0646 0x1eb414487c50b1e) (w 0x245440c81a30352 0x12bc02e82ef0322 0x92e01384b30962 0xc8c17a83451239))) (q (q (w 0xbbc1838415066e 0x5241c689fa8cab 0x11ea48ac2ef029a 0x195414189150762) (w 0xb040a881530eb6 0x1a0c35082db05c2 0x194c32b87210dde 0x17403984c7036e)) (q (w 0x1eb411a82ab106a 0x12bc0c8883b1082 0x20642f985f70962 0x194e0d1824b004e) (w 0x195624b83670929 0xfca498c975066d 0x194c4c6497185ea 0x12c4257891c8ca7)))))) (q (q (q (q (q (w 0xbd41a285e51022 0x195c37786a1066e 0x131c11a8073036e 0x64418385eb1026) (w 0x92c32985ed004e 0x162c20483228d43 0x17417785e30afa 0x1a8412586530966)) (q (w 0xc8e32982d301e6 0x9c06e88630fd9 0x25fe50082e092fb 0x9b44d1857713c5) (w 0x1bbc39586750d76 0x44235dc63b0c6a 0x218c3f686bb00e6 0x25fc0a881530e9e))) (q (q (w 0x12bc0b782ab12fa 0x179440b88110962 0x17b42f58813046a 0x1a84013824b0ca6) (w 0x1eda191c3230352 0x194c2f683230512 0xfba191c0270496 0x68c3cf44b18792)) (q (w 0x92c32985ed0646 0x54416e424b804e 0x6dc4f481148647 0x6da329c073098e) (w 0x1aee26386a180e6 0x174e251856d0ba5 0xff4431c5730945 0x264e1d2833892fb)))) (q (q (q (w 0x172a4cac0970175 0x22f42a949978a2a 0x1c8439d49a38b96 0x26ee24384b89353) (w 0x24cc19d49c38996 0x27ee0c687e09397 0x1b12500c3cf080d 0x221c1ee46c58d52)) (q (w 0xbd424c4a0b909e 0x283e26a87be941b 0x22e625188b90de9 0x4f2508c38b0a7d) (w 0x14844614a1383e6 0x22fc2514a158a3e 0x121c25b4a178a9a 0x286e39087129433))) (q (q (w 0xff250ec70f0aa5 0xefc186887b110e 0x287e2b684a2910f 0x1be239ac8a10e69) (w 0x164c4d148a19352 0x1bee38b86fa9347 0x12f2354c6a90de9 0x1a7237ac513060e)) (q (w 0xcec2aa869d9436 0x12e24d4c071074a 0x47414f4a1b860e 0x288e2088a069443) (w 0x16fa512c11d026d 0x16fc4184a2789fa 0x1fd428a87ee9453 0x28b618688049457))))) (q (q (q (q (w 0x1552517c0510971 0xcea440c5af1102 0xe9419d4a3185ea 0x184630880029467) (w 0x1262440c5931101 0x1c419d4a3583de 0x28e618684a8946f 0xb2a51dc0970299)) (q (w 0x22d42e842cb85a2 0x28fe34e8338947b 0x29061d285150aa6 0x1532521c9d9066d) (w 0xa5c2c34a458a2a 0x1a263458688948f 0x4f2524c3b50179 0x7ac1264a4b805e))) (q (q (w 0x293e45085d0949b 0x12d237cc7210df1 0xefc5054721890e 0x29462c985cc9417) (w 0x17842ef852f12c5 0x29562bd849894a7 0xb342ef4a578b7a 0x182252cc96303b6)) (q (w 0x13bc2d4460980aa 0x150627585408b53 0x14ea29ec4eb0a79 0xbbc190453b89d6) (w 0xc9617783248643 0xc121eac2f107a9 0x5bc0d6430585da 0xc9e1778326835b)))) (q (q (q (w 0x144229fc4eb0a7d 0x5b40c7451189d2 0x28462758a10831f 0x13e227dc4e109f5) (w 0x59c0cc44f989c2 0x66e0b3819a8333 0xbea12cc16904b1 0xb9c18b42fb85ca)) (q (w 0x14962718524862f 0x5f2242c4e50909 0x5940bf417d82ca 0x24560ae891482ff) (w 0x26a21bec45906f9 0x138c50a49a9846e 0x29062608a40942b 0xa307c60f0005))) (q (q (w 0x183400146078c0e 0x12630e80488007 0x72a306c65b0395 0x19840e5461d8cba) (w 0x96633582588397 0xd0a32dc6a50685 0x1aac1a1465d8d4e 0x19ae35683428cc3)) (q (w 0xe0a1a1c6af0685 0x1acc1c146a58d62 0x1a9e368842a8707 0x1212215c6d30855) (w 0x1cdc02444858de6 0x1a9639b86a48093 0x10aa353c7370d4d 0x1c5c313442b8e56))))))) (q (q (q (q (q (q (w 0xe0e38b83828c4f 0x18a231dc6ef0c75 0x1c8c33c46298d16 0x1836391860c8cf3) (w 0x181a32dc7230cb5 0x1c9430e46078e4a 0x1976392865c8c3b 0x1922321c71f0c85)) (q (w 0x1c7c34746498e3e 0x1a3e38586908d17 0x72a001c70b0005 0x1c2c33041cb8e16) (w 0x188e37086228cc3 0x1a4a31fc6e10c7d 0x1b8434b46918dc2 0x1a5e37086da8d27))) (q (q (w 0x19aa307c6e10c1d 0x19f4323466b8dc2 0x193633e864c8c8f 0x5a1a5c34b002d) (w 0xbb400b42f185e2 0x19f63b3801685db 0x5a355c7d9002d 0xbbc00b42e385c6)) (q (w 0xbce179801685df 0x5a1a3c347002d 0x1e6400b435186a2 0x1abe3e480168d5b) (w 0x5a358c7e5002d 0x1f7400b46b38fd2 0x1b4e3e680168da3 0x5a36dc7d5002d)))) (q (q (q (w 0x1ec400b46e18fa2 0x5e3a480168ddf 0xd4a00ac01506a5 0x2c1a946f38ed6) (w 0x4600883528017 0x19f21a9c7830de5 0x1e04355467d82c6 0xb8e3b482e28d57)) (q (w 0x1212179c17305e5 0x1d7c356448582d6 0x1abe3b786ae8d5b 0x1aca358c78f0d61) (w 0x1e1c36846b38f26 0x1b4e3b986d28da3 0x1b8236dc77b0db5 0x1d8c37746e18eee))) (q (q (w 0x5e3a180168ddf 0x246a379c4c71351 0x5ec385c25704aa 0x1f8238bc27104da) (w 0x20b40058011002a 0x1c8e0d184b88e3f 0x19c2392c30d0f71 0xfec1ff83c7061e)) (q (w 0x1efc28a87b88e57 0x149c0d184b68e6f 0x1d260ab89588e87 0x1d9e1e183c11231) (w 0xf8a3b5c3a10675 0xcea3c1c115128e 0x237c1364799934e 0x1af23d8c8c51136))))) (q (q (q (q (w 0x65c48d46198c32 0x16742ef46bd832a 0x1f36289854c8f93 0xd0a3e8c44f11b1) (w 0x102a3eac399073e 0x97451047d98afa 0x1f9628985da8fbb 0x1fa62a985c908dd)) (q (w 0x153246cc23505c1 0x6ca46fc4e109c6 0x10c248cc16702ca 0x18f438d491b879e) (w 0x269e07e80ce928f 0x38c08d825f07a2 0x296e21983429353 0x1fa6378871b0fd1))) (q (q (w 0x18be07c80030c5d 0x2976335870509f5 0x113c3e8889108d9 0x113c2364a5f8866) (w 0x2440a64a618866 0xe001862a94c7 0x20d400580110d65 0x299628a84a28c57)) (q (w 0x299e04880850165 0x152a534c39f08e1 0x44a535c4e109c6 0x10ec2384a6d80e6) (w 0x139c2d8882e94df 0x3441f64a7189c2 0x29d627385ae94e7 0x1f822cbc5970b65)))) (q (q (q (w 0x173253bc0fd0206 0x45253cc203040a 0x96c13b4a7b81a2 0x1ad632d86b494fb) (w 0xd0a53fc2d30f91 0x138453a46318c62 0x2a060f085b494eb 0x382541c2a50b2d)) (q (w 0x36c08a40038006 0x12431940e180d2 0xde41bf84a28093 0x2a1e03981b4950b) (w 0x19c436c80d50891 0x172a544c9af0cc2 0x173a545c4e709c6 0xfc2546c2c30b36))) (q (q (w 0xa8416e4a8f8792 0x2a4e03983389523 0x11bc54ac3750b95 0xb0c16e4a9788aa) (w 0xe05f80029533 0xa1205fc03705d9 0x30c1ee4a9b8352 0x13e42d740c381aa)) (q (w 0x2a060f18a80953b 0x6e254fc2f5151d 0x2a8e08a8aa193d2 0xfc2552c56d152d) (w 0x2fa553c3c901da 0x41414240bf82da 0x2aae183840c9553 0x2e2556c59b0b99)))))) (q (q (q (q (q (w 0xe42557c099075a 0x2641d685290632 0xd5c1ad88509563 0x2ad62d08a209567) (w 0x2a6255bc8490225 0x8ac3314a99854a 0x6a425b4ab9844a 0x443694abb8a56)) (q (w 0x200e40180150016 0x243e237890f0675 0x6da163c67b058d 0x103a33dc2df11ee) (w 0x24442384abd8792 0x2afe0cb84a69223 0xbd431e8a7b151d 0x29ee237890f0de2))) (q (q (w 0xb72546ca8d1185 0x452560c9fd0d06 0x28f416f4ac393fe 0x2b1631e80e0947b) (w 0xcea563c5a10b85 0x6d2564c6390d3e 0x21f42e74acb8d52 0x2b3e28985ca959b)) (q (w 0x76a568c0f31555 0x168425c84b50432 0x17142e085050af6 0x2b5604080b895a7) (w 0x2641d6815b0169 0x23ce479894e95af 0xcda56cc52b0975 0x164c4944adb85ea)))) (q (q (q (w 0x2b7e00880be95bb 0x149c2ed857b096d 0x12d2570c4cf0bd6 0x149c01385db0af6) (w 0x2b862f584cf15c2 0xb72529c2d514a5 0x113c335496592ca 0x113c4d74ae388aa)) (q (w 0x543154ae588aa 0x104c1f6462b906a 0x17944594ae78792 0x27a64f481129167) (w 0xe2c2f14ae9836e 0x2bb621d846c95d7 0x13ac27785db1069 0x20d6183840e89d7))) (q (q (w 0x454577c84908dd 0x103c2c084b895e3 0x2bd607382ee95e7 0x9da444c88905c1) (w 0x22741ee425d84ba 0x21f42e6489d88da 0x2be610e853c95ef 0x23962c988e505bd)) (q (w 0x172a57dc3d105e1 0x172a448c46d1122 0x21c09e4afd8b26 0x2c06281887895ff) (w 0x904581c0970171 0x14bc16a85dc960b 0x23e631e88f8960f 0x163a584c0910165))))) (q (q (q (q (w 0xe1c29f4b0b8bd6 0x2c3e0768276961b 0xcca588c307080d 0x2a142374b13860e) (w 0xdd41b884a2950b 0xb941984a85950a 0x8bc1704b1585ce 0x1d0e2688742962f)) (q (w 0x2c6625a824b096d 0xaac2d84b1b8b8e 0x32e06583d4963b 0x2c7e0aa83a308dd) (w 0x5240a3821b0141 0x164c49140a1869a 0x17d42de421b8a2a 0x2c861c289549247))) (q (q (w 0x126a591c30d1481 0x13c5174b2589e2 0x11b444783fa945f 0x2c9e2b78928911f) (w 0x1022594c8591085 0xc2c2514b2b87a2 0x14542e84b2d8a2e 0x154c4da8470965f)) (q (w 0x2cce02686ac9663 0x2cd628081890929 0x12da59bc49107e1 0x125259cc4b5004e) (w 0x121c2494b3b890e 0x4043564b3d8996 0xf242054b3f81f6 0x2d0e07186ac9683)))) (q (q (q (w 0xffa5a2c1ab1385 0x24ec2364b47861a 0x132c2438b389277 0x2d2e28d85ca9693) (w 0x1cac07a80f70c21 0x1a92395c9af0686 0x216428d830906fa 0x2264251437d90fa)) (q (w 0x2d3617a83ea8d4b 0x25f25a7c06f1645 0xce24bec85911ae 0x41c5a04b518d32) (w 0x2d0e0748b429683 0x13cc4ac88610b69 0x2a041704861887a 0x109c1ee4a81855a))) (q (q (w 0x121c2c344278846 0xfac01a83ec96a7 0x2d5e2898b4896ab 0x17825acc8cb04d9) (w 0x87c0a6452f8a5e 0x2d760af847a96b7 0x5325afc3b508fd 0xe4c23d4b61813e)) (q (w 0x2d962ce886a96c7 0x5325b3c52d0bc1 0x7d40c74b698712 0x2db629984bc96d7) (w 0xb825b7c61b04d9 0x16745834b718d12 0x2dce16a85de960f 0x10225bac5f30b3a))))))))) (q (q (q (q (q (q (q (q (w 0x54409e4b778826 0x2dee2f985c096f3 0x2df62bc866d04d9 0x1f225bfc4150811) (w 0x17b42c74b818bca 0x265c45084a29707 0x2e16265858e9143 0x2e1e203805b0811)) (q (w 0xc125c4c3c90826 0x40c2074b8b918e 0x10542fb858e971b 0x2e4627e8494971f) (w 0x102a5c9c305092d 0x14340c74b9580b2 0x2e660ae847c972f 0xb9417480dd07bd))) (q (q (w 0x2e7613984949737 0x21dc1f9848b0b1d 0x2e7e037811290ef 0x2e862ed8af90bbd) (w 0x2e8e160808d0299 0x2e1a5d2c31b081d 0x7ec2884ba78afa 0x2eae24384969753)) (q (w 0xbba5accb5907bd 0x13642c74bad970e 0x2ec60ae8480975f 0x11ea4b4c2ad12d1) (w 0xe942a94bb382ba 0x7e42884bb58472 0x2ee61e78b86976f 0x128c37e89731629)))) (q (q (q (w 0x145417582e70982 0x2eee4868682962b 0x9aa5dec2350aa5 0x224c2e84bbf8556) (w 0xecc04380bc9783 0x2f1615d88c09787 0x2f1e2ce82bb144d 0x76a5e4c325080d)) (q (w 0x10225e5c91f13b6 0x2dac2494bcd879e 0x2f462c08bcf892e 0x16145e9c2d30509) (w 0x22be457828497ab 0x16f25ebc5f51181 0x2f662ce84fd0bce 0x299243cc5e910f1))) (q (q (w 0x63a532c2eb05ce 0xaec13b4bdb83e6 0x249e4938bd297bb 0x129c25181910a26) (w 0x2f8615582dc97bf 0x4400580150d5d 0xb343ee47f38fe6 0x102418f8afa8fbb)) (q (w 0x85429f4afb881a 0x14ac11f856297c7 0xd0a5f2c5c5056a 0x12ea5f3c3610846) (w 0x105c2c74be98a4e 0x2fb601b818e97d7 0x12545f7c49303e2 0x13f446085bd0af6))))) (q (q (q (q (w 0x8240cc4bf18be2 0x1c8a5f9c4a3094e 0x164c4484bf5890e 0x13045964bf78876) (w 0x76c15a8ac6965b 0x35c06f8610958f 0xf34073861297f3 0x239e06288e697f7)) (q (w 0x2f2e16782c91795 0x76a5fec2cb12bd 0x17042de81f90526 0x1c2e385826c97ff) (w 0x2fd2600c50d0931 0xe3c29e4bf5899a 0x5a45df4c03843e 0x2b040874bbf82ca))) (q (q (w 0x301626587789583 0x126a603c3a11221 0xc342534c0985ea 0x235c602816b02ce) (w 0x5940b38a86980b 0x302e1448788950f 0x103a50cc1a91431 0x22b41fd4c0d820a)) (q (w 0x303e0368114915b 0xc12608c2351231 0x6244f04c13831a 0x305e293895e982b) (w 0xc12527ca4f0949 0x15f42074c1986ce 0x30143274c1b8bc6 0x265c5ab8778980b)))) (q (q (q (w 0x114c2e54c1d8b96 0xe8c2384c1f8b26 0x2b660cf8ad89843 0x12dc611c38b12a9) (w 0x309e5fa8778984b 0x30a66058bbf0ec1 0x30a2615cc250e45 0x2b843c24c29918a)) (q (w 0x30b626284c70ef2 0x1de2617c605150d 0x2fac3ba84c515c2 0x12fc26387850bd6) (w 0x19445434c31950e 0x116454a83329867 0x2cf432d82f50612 0x131c27c87790e02))) (q (q (w 0x1d940e38073098a 0xd8461984f10efa 0x253c2bc85b1084a 0x5a461887910b26) (w 0x1ce434d865102d6 0x186c399866d0556 0x1d846148789177e 0xa2c3ae876d1816)) (q (w 0x131c60841c78f12 0x1d962938b1a884b 0x13143c28779090e 0x1d7454384bf098e) (w 0x27cc33986050516 0x27ca3becc0b0ec2 0x2a5660587610cda 0x15e42c9877d0f21)))))) (q (q (q (q (q (w 0xefc0b58169152a 0x29a20e3c789038e 0x179c513477d8872 0x131c27e8784944f) (w 0x18142c885bd150e 0x27cc33686730af2 0x1d741df816b02d2 0x1e240e3878d0516)) (q (w 0x1d820b5cc0b0ec2 0x2462534cc0b13e6 0x29a43398605098e 0x309a48cc785046a) (w 0x21644f583071086 0x114c1df8a690cda 0x1dd43c889190eba 0x5ac2f985e50be2))) (q (q (w 0x5ae0e3878d0f12 0x1db448cc5f317d5 0x5ae0e3878d02d6 0x268254ac2a10b81) (w 0x14d43c28779061a 0x17742e082b5160e 0x1dfc0b1897305a6 0x58e0e3878d0b3a)) (q (w 0x58c32b8c2d150d 0x1dfe5f8878482c7 0x1d746058a87098e 0x11bc1d0877e960f) (w 0x114c58386571146 0xa2c3ae81630f22 0x71c3c68c0b02ae 0xfc20b1c16b0eea)))) (q (q (q (w 0xc1c497477f8afa 0x1d740858986960f 0x15bc145826f07f6 0x186c42c887d183a) (w 0x59c37886e50cb2 0x302c3b0816502d2 0x1e4422985f10f0a 0x71c3c681630bca)) (q (w 0x1e144a9816b0eea 0x17943c884530be2 0x55c0e3878d02c6 0x13640b1c16b0eea) (w 0x1d746028a8682cf 0x58e0b184bf02ce 0x11220b3c23d1329 0x15bc497416b86b2))) (q (q (w 0x28820e3ca9706e2 0x58c3c4498784c2 0xffc37a88ac82c7 0x22b617a8b3c8deb) (w 0x27b23b2c4cf0ec9 0x10543ba80dd02ae 0x302c3b081630ee2 0x301626a858e977f)) (q (w 0x1d7433a863b177e 0x302c3b089f30516 0x164c39985b293e7 0x1e4430d82ab0876) (w 0x17ac534878d0eea 0x1d844f985f10bee 0x131454347759816 0x19f45a0831f0ef2))))) (q (q (q (q (w 0x19445738b5501ca 0xf242f8878d1852 0x1dc43ba876d0826 0x13544b0467d82c6) (w 0x1dc43ba876d0cfa 0xa2c3ae467d82c6 0x29ca33ec67d0ebb 0x1dc43bac4130792)) (q (w 0x5940b4826f02c6 0x19ca0b1cc0b0ec2 0x1e142638163185e 0x1e120b1c75d0cfa) (w 0x19cc302867d084a 0x5a621d861882cb 0x1db20b2c1650eb9 0x58e0b2816314d2))) (q (q (w 0x158c2b583870a81 0x109601b830482cb 0x19f628183af0ad5 0x1d761e4841107d9) (w 0x12120b1c1630f11 0xdac5d4448585d6 0x1db61e48b768ec3 0x2f1a3b8c5e7182d)) (q (w 0x13845f347798bce 0x1e262688ad88f0b 0xdf23c6c4e114b9 0x13445f2437d88b2) (w 0x1ec002807c8f23 0x93c0e6825080f7 0x93e2f2888c80fb 0x2aca128c4d517e1)))) (q (q (q (w 0xe5c1be49f3887e 0x2fe452d83da86fb 0xe6c1ca80670ece 0x58c06f8331066e) (w 0x10cc21c834294b7 0x26fc2be8b3694bb 0x3b415d85c10b8a 0x29a600a8ade937f)) (q (w 0x6d24e5c9cb07b5 0x245a539c19700c6 0x17bc5af4a878bd2 0x2b66123856a9567) (w 0x2302465c8cb04e1 0x2cde15d8adf8be2 0xff25a0c3670b89 0x2d7e18683c701ea))) (q (q (w 0x177a5bbc41b08f9 0x21b44274ba985a6 0xc342514bbf821e 0x2f962ce8586978f) (w 0x11725f3c0f507f5 0xff222ec65d0dbe 0x3bc57a465d861a 0x10fc4cc83da95eb)) (q (w 0x5fa5f8c85f1136 0xc8402f4bf983be 0x161a605c21f0a62 0x14d42f14c118baa) (w 0x30762f28916982f 0xf741f182f90ecd 0x309e0b185ad09e6 0x154a614c3af08fd))))))) (q (q (q (q (q (q (w 0x2d2a616c2010412 0x10441f54b4b8ade 0x154c0f1878c985f 0x224c4cb4c318a96) (w 0x30d615685b29867 0x103258bc153162d 0x103261bc05900ba 0x172a61cc04d00a2)) (q (w 0x51a61dc59908ae 0x11644614c3d82be 0x215a61fc16308ae 0xeac0054c4184aa) (w 0x17a453f4c438762 0x311e28585bc988b 0x11b2624c58107e1 0x163a625c46f06b2))) (q (q (w 0x58c50a4c4d8be2 0x1c5e0b18716942b 0x180a35ec1630d79 0x58c303460382c6) (w 0x1d9e0b187668c0f 0x19c2308c1630c21 0x58c307467182c6 0x198e0b186628c1f)) (q (w 0x26121c0c1630701 0x58c306498582c6 0x18760b1861c8c1b 0x18ba0e5c1630395) (w 0x58c546462f82c6 0x230e0b188c2951b 0x2a2255cc1631571 0x58c0014a8982c6)))) (q (q (q (w 0x1cae0b1872a8007 0x230a0b1c1630e15 0x394356470b872a 0x3146155894e989f) (w 0x314e28d851f103d 0x5ac62ac6610db1 0x315e18884a682d7 0x121c0d184cd096d)) (q (w 0x316e2a0856498b3 0x191262ec3a1106d 0x66262fc17d0c1e 0x17420ccc9850c92) (w 0xe842a9464988b2 0x1134219889c98c3 0x2c00886e098c7 0xd0a632c811002a))) (q (q (w 0x15d42524c678c22 0xf4407f840898d3 0x31b62bf85bc98d7 0x31be0fd81f90279) (w 0x110a4cec16f1339 0x317a32dc65b0daa 0x31c6135826d0042 0xb1a639c18b0935)) (q (w 0x11344d741cb8396 0xb2c2f142c788a2 0x31de17b8c6698eb 0x126263cc0ef07e1) (w 0x64425e4c7b860a 0x31fe028895498fb 0x2e32640c4cd0929 0x255425e4c83863e))))) (q (q (q (q (w 0x321e2c98866990b 0x442506c1751419 0x18f40884c8981ba 0x2e241e48bc89917) (w 0x323e27a88c2991b 0x9b244cc8991085 0x23d41354a039406 0x324e03681b69923)) (q (w 0x22c264ac0731461 0xc12458c285060e 0x2fb42494c97806a 0x13a40e98c99892a) (w 0x3a417741d389da 0x326e20a895489db 0x2d52617c3c9185d 0xaa41c04c9d8792))) (q (q (w 0x214c4214c9f8546 0x1af2650c85910fa 0x2b92651c25504ae 0x4142064ca58ce2) (w 0x32a60ab82de994f 0x32ae2ca84370b5d 0x6e2656c25304d5 0xaac5144caf80e6)) (q (w 0x28a627484ef0542 0x13e02781bd0359 0xc920dec05d1729 0x9a41704b9580ba) (w 0xa2414581d284d3 0x15b446b8bc683a7 0x13042378c330dca 0x32c622985150742)))) (q (q (q (w 0x192a659c8590cb9 0x28525f9cbf30c1e 0x132c0e94cb5886a 0x32e60ba8270996f) (w 0x1be44218573178d 0x114c60f873b120e 0x74c26a88289977 0x32f606e87b09053)) (q (w 0xb8245fc8bf178d 0x24244cb4ac39586 0x330634e8a92997f 0x15cc661c6f9178d) (w 0x14544cb8cbf0e76 0x16242754cc5861a 0x23dc0dc44eb83a6 0x2562664c2e1198f))) (q (q (w 0x13bc2de4ccb865e 0x13a60e9858909d2 0xb8447286890fd1 0xb6a277c1570742) (w 0x1e12666cc87116a 0x265c4a78553072e 0xe0443e885f0e2a 0x13d433f86810d0a)) (q (w 0x1f5c26f896705c2 0xb0c28a8593097e 0x1ef45148ccd058a 0x20740e985890512) (w 0xa2c3d28235196e 0x13ac41484e91062 0x20442c6847c89bf 0xa243de8a2909de)))))) (q (q (q (q (q (w 0x8d465b881d0b12 0x13a4418828b0f4a 0x74c25f84eb1052 0xc920e9c4df02a2) (w 0xb043e844df80ae 0x13ae12a826a89d3 0x1e9622a851f0b95 0x1c023dec0230005)) (q (w 0x1af425347018c1a 0x1ad635a83a68faf 0xf3413180fb0ced 0x3d406a81108cef) (w 0x115c22c89ae9023 0xd74238481d8ce2 0x2ab2414c39b0676 0x30c31748318586))) (q (q (w 0x32de039833a9453 0x1842667c3c70ce1 0x2552668c0f501ee 0x164c4cb4cd380b6) (w 0x2f860ab8be099ab 0x198633086d9088d 0xc3c3384cd788b2 0x336e1ae866099b3)) (q (w 0xfb266ec43908e1 0xd642aa4cdf883a 0x338e0828a2299c3 0x339616282c30cc5) (w 0x219a673c6090299 0xefc5f84ce9943e 0x25ee075897a97e3 0x9aa675c1910951)))) (q (q (q (w 0x15b42524ced83be 0x33c628a899719df 0x4420e9c1d31059 0x154a416c06301ee) (w 0x1f221bfc37f06e6 0xc541fe4cf38bd2 0x6b267accd10c22 0xb4c0a68055042e)) (q (w 0x192267bc15d17a6 0x17d4332464999ca 0xfe41bd8afc99f3 0xd04223437b88b2) (w 0x33f603681b899f7 0x33fe2e185910b95 0x66a5e2c5f51789 0x8d40db4d01838a))) (q (q (w 0x6d45fc81b69a07 0xff4195811097f3 0x1552682c3bf07be 0x139c58e4d078472) (w 0x183c12c4d0989c2 0x342e0ae8b7684b3 0xb544af4d0d87ae 0xc24633495f8a6a)) (q (w 0x6544614c6785f2 0x34462c182849a1f 0x12e2689c61114b9 0x840dc4d158356) (w 0x5845594d178036 0x139c27285789567 0x5dc15482709a33 0x34762cc83429a37))))) (q (q (q (q (w 0x121268fc1e30371 0x24402f44858c22 0x6dc104854e9a43 0xd8427d4227844e) (w 0x13ae15384ea9a47 0x66a67dc33d19f5 0xc341a18d258c9a 0x82c0474d278612)) (q (w 0xa8465c8a569a53 0x13f45eb85f51a57 0x13f469588c09a5b 0xbdc1878c669a57) (w 0x19841b08ce098cf 0x2f6e0178bda99c3 0x33861bf842319c1 0x2a1a697c57b0925))) (q (q (w 0x13242494d318a6a 0x34d6285818e9a67 0x34ca69bc2350aa9 0x74c0ed4d33890e) (w 0x24b60e9892c83b7 0x26c215ac1d30569 0x74c48e49b183a6 0x24560e98914923b)) (q (w 0x247a165c1d30595 0x74c52c491f83a6 0x2e0e9800a94b3 0x52008c1d30021) (w 0x74c569401583a6 0x2f2e0e98bca95a7 0x2ff25ffc1d317fd 0x74c3c84bfd83a6)))) (q (q (q (w 0x2b1e0e98ac68f23 0x29a2621c1d31885 0x74c63a4a6983a6 0x74e0e9899c98eb) (w 0x13e24cec1e702fd 0x2c3774d3983d2 0x34f600a86b09a77 0x34ee00a80111a75)) (q (w 0x135c0c085010935 0x350638a854c9a7f 0x350e00580150d59 0x16f2297c2d50a5d) (w 0x20401c4d4586ca 0x352615585b49a8f 0x9aa6a5c03f07f9 0x13345d54d4d8ae2))) (q (q (w 0x2c0088d3c9757 0xa8c15486629a7b 0x354606e87b69a9f 0x126a6a6cd4d0b65) (w 0x300c0a64d5389fa 0x3743df4d558bc2 0x356616a8c169aaf 0x17a4446c2b51119)) (q (w 0x8fc12281da9ab7 0x21408e81da9abb 0x357e15a813d026e 0x358616782c903b5) (w 0x358e330835d07bd 0x17126b2cc6f0b85 0x15fc2ef4d6783e2 0x10ae2ca842a9ad3)))))))) (q (q (q (q (q (q (q (w 0x158a6b5c2bd0b85 0x35b62688527048a 0x350a6b7c3b11a79 0xaa462f4d438022) (w 0x14642a94c5f804a 0xad451281da9ae3 0x1e4627e8790944b 0x312c66883710685)) (q (w 0x42406d846f14c2 0x76a6b9c2e708a6 0xbe463b4d75853e 0x3ec08086e098ef) (w 0x35406d86109aef 0x35ee28e85cc9af3 0x35f65e3856d10cd 0x35fe5fa8a1118b1))) (q (q (w 0xb6a6c0c1e704d5 0xa7467285cd0a8e 0x151e2c982ab0b62 0x17d46c1c3a908fd) (w 0x35844c781da9b0b 0x29e653c82da9b0f 0x35926c4c51d0a99 0xa141678d61056a)) (q (w 0x2d6a6b2c57b0b06 0x1c8c25b8a11059e 0x135c27e8d2e9b17 0x7940be4d2f90d6) (w 0x363e1ac83309b1b 0x1f826c8c2890f15 0x12e26c9c10101f6 0x36562698c25984a)))) (q (q (q (w 0x183a4dac9b50aa5 0x35cc1fc4d9781ee 0xefc4a188a3109e 0x366663b83de9ae7) (w 0x1ee26cdcc030295 0x36764cb85cb16ae 0x1f026cfc18113c1 0x12da6d0c28b050e)) (q (w 0xec438f4da38a56 0x258c3ee4da58756 0x56461047dd83b6 0x299e03a8a669843) (w 0x369e1be830916a1 0x76a6d4c515143d 0x306424a4dab8a16 0x19c41634dad892e))) (q (q (w 0x36c6344871a9b5f 0x1b3a6d9c9390609 0xd460c4c8b9916 0x299a60cc497092a) (w 0x10ec4fa4a678486 0x323e2798c8e9b6b 0x1c7a6dbcdb105bd 0xac413b4db9823e)) (q (w 0x36f615b82769b77 0x1c7c6dfc5390bc5 0x44a6e0c5851382 0xc1448e4ac99592) (w 0x371617b86609b87 0x2e826e3c69f0671 0xeac48e857b090e 0x356a6e4c5ed0762))))) (q (q (q (q (w 0x294c52c4dcb843a 0x3736299871e94a7 0x362253cc2c514f1 0x33441a14d898452) (w 0x2c7417a8b249b9f 0x32e4155885f197a 0xaac36786c70c36 0x32f44d24b2581ba)) (q (w 0x116423d8c770726 0x19745af83f901ee 0x32e60a98756934b 0x15d412b8b2d18ed) (w 0x1bec088826d00ca 0x1b2c31e861b197a 0x208432e86cf0d8e 0x2cb606e87df077e))) (q (q (w 0x316402d853312a9 0xfd40798b2d17ea 0x53460185e2965b 0x374e1bf845c9ba3) (w 0x26961df830d1349 0x208462c855d08f5 0x135c592815d134a 0x1f7c41f85f90b26)) (q (w 0x36844c184370556 0xf5c1fa841b107a 0x15fc3048bd28abb 0xe2438f85e30762) (w 0x53423d811f1806 0x2696169815d0292 0x76c0c089350385 0x14d41428c7f04c2)))) (q (q (q (w 0x68c62c85d70a66 0x26945fa8487099a 0x15742f78837165a 0x1e2c1fa83d70836) (w 0x36844c184370556 0x46c3f041c3907a 0x21c6438826c8abb 0x341249ac45918ed)) (q (w 0x19d442c863b11a6 0x330c39d49a58cda 0x2bde1608af6964b 0x6620e1c28b0385) (w 0x1b2440a4b2d858a 0x70e0e18da1107a 0x70a601c85b0661 0x269413641c38516))) (q (q (w 0x3ec08086b09987 0xc344be8b509a0b 0x10dc4614b518a2a 0x2fd44104dd5887e) (w 0x1c0638084f89baf 0x240e1d089031085 0xc34421856d0d49 0x145422986a5998a)) (q (w 0x376e1d783049bb3 0x2b0a166c2cd131d 0x263e0a9806f0472 0x35fc561c2cf0509) (w 0xfd46864d7f8346 0x1b240e188151bbb 0x12020e1c83d1b42 0xa2c0e14ddf875e)))))) (q (q (q (q (q (w 0x378608f81348387 0x378e2e185090e3d 0xf7234ec69d0a95 0x5f26e2c3df1b8a) (w 0x3796136826f0552 0x18d43638d4b0221 0xc1c6eb4d4b81ee 0x37126ebc3fd0cba)) (q (w 0x375c3638de79136 0x3743ef85ab077e 0x20fc22b84591b42 0x375e0e188150bd2) (w 0xcc45b1c15d16c5 0x106c1ef86bf0d3e 0xefc1fa83d718ee 0x37a66d080dd0fbe))) (q (q (w 0x3741368c5f1399 0x115c22c8de898bf 0x70c40a85e9107e 0x375e6eb83f701ea) (w 0xcdc1ce806b1b9d 0xf7c35f869f0662 0x37a607a83bf18ee 0x115c6eb8de71a95)) (q (w 0x20542f4883f08b2 0x3743ef85ab077e 0x27e26ebcda10386 0x118c38a8c310a26) (w 0x43c4fa86390872 0x3743ef85ab077e 0x55c22684511b42 0x20fc2f388370b3a)))) (q (q (q (w 0x27d60e18dd708a6 0x3dc6f5c3f71bd1 0x20fc2f3883713ea 0x375c2298451089a) (w 0x368406e87df0386 0x146c34b864893eb 0x280a324ccdb088e 0x336c324851b0552)) (q (w 0x226c39f83df06ba 0x282c4d286c71286 0x192606e83bf109e 0x20845978b2d19e1) (w 0x21f41fc830717ea 0xa8c35c885911ae 0x317c13683df0552 0x368406e81af077e))) (q (q (w 0x17a441f85f5106e 0x1f7c4fa81c3102a 0x20824d2c0f701ea 0xc1c5fa8cdb0626) (w 0x234c1fc83df07ba 0xefc336867510b2 0x1ce2501c0dd0fbe 0x32fc4cb83131bce)) (q (w 0x94c2b88d7f1042 0x19240798a03134a 0x368406e85ab077e 0x17a441f85f5106e) (w 0x1f7c4fa81c3102a 0x144c62c88208c93 0x26962cc8c3b132e 0xc1c5fa8cc51041))))) (q (q (q (q (w 0x269439d890707f2 0x20fc41b86490b32 0xefc40a85e90bea 0x2efa324c9f50386) (w 0x11ba4d2c0dd02ae 0x1b9c08a89eb065a 0x1ae444d863d10b2 0x6741424a038d86)) (q (w 0x124c6b08ac70b06 0x280c1ef82f51a7e 0x179c26b84fd107e 0x254a505c78b077e) (w 0x2322596c89b0dce 0xcac66883f90faa 0x319c1fc47d5803e 0x1f5408a863310b2))) (q (q (w 0xf7c07a87df077e 0x282c3eac837165a 0xefc06e815718c6 0x1924464c9a501e6) (w 0x19260e18da113ea 0x4f24fac59d188d 0x2dcc15a4a0b8542 0x16743c58b2d8b82)) (q (w 0x9846d181da96e7 0x336e6b082850b06 0x377269fcb710e35 0x20fa6bfc8150c92) (w 0x278a53fc45314fe 0x1f541df8d2f1406 0xefc5b9883f18c6 0x29fc4d2815701ba)))) (q (q (q (w 0x19240e18d7f0fab 0x5d44e641c39b42 0xdf45cd8d988c93 0x11bc37386e51136) (w 0x26961df8c630742 0x1e263c482b515a5 0x2c8a330c39d0cc1 0x145435249e38472)) (q (w 0x226c5cd8d628d4b 0xefc32e88870d8e 0x2df417c8484910f 0x16c48a448596b2) (w 0x3d407b89a49407 0x356a4d2c157177e 0xad42e04ad396ea 0x2b3e5678b3896eb))) (q (q (w 0x28ca5bec38508fd 0xe8c51b4a3380e2 0x356e2ba84a29a5f 0x14fc4aa82191385) (w 0x35fe38a8c609ac7 0x270a6cccc8b109d 0x19726ebc3070322 0x2a840884ddd9916)) (q (w 0x379e1728c769543 0x36626f6c5131671 0x37be06e845300e6 0x2a226f8c5090b79) (w 0x1df453080630732 0xefc089888f08de 0x1b94367863d01b6 0xe66229884f10b2))))))) (q (q (q (q (q (q (w 0x361a447ca2103b5 0x442510cd6116b6 0x2cdc1284a89938a 0x37ce0f8818e966f) (w 0x125a6fac09b03b5 0x12da69ac4931a6a 0x21f46784df78a6a 0x85450c4cf191ae)) (q (w 0xa140d4888e842b 0x21945ad81da911f 0x223c5adc26104f6 0x37e62438c990b6e) (w 0x20824e2c9c504e1 0x14146b64dfb8982 0x76c0e98df69adb 0x331e1198cc69bef))) (q (q (w 0x37f629385290c55 0x76a447cd61111d 0x2aec2e28dff8a0a 0x38062e0857b0b42) (w 0x336a4cac2411329 0x6a46c284bb19a6 0x158a701c2b502ba 0x277c1374e05841e)) (q (w 0x38264c381da9c0f 0x3812705cb7b1019 0x22d44ef4e058432 0x12540f5856a9c1b) (w 0x7ac24a4e0f9932 0x9543eb4e119932 0x2ce23ebc57504ae 0x20741fc4e139bfa)))) (q (q (q (w 0x18f442c8d4b1022 0xefc36186b91136 0x168455d81da9023 0x14ac701481d8af6) (w 0x24d2701c2b5057a 0xefc1fe83f901ee 0x35840a6493598ce 0x7c401b8b8a98cf)) (q (w 0x121c64c8493092a 0x34aa5c5c4fd0992 0x1ec2695c7c101ba 0x1a7c363889b14b6) (w 0xbd46954a5b8d96 0x210c367861b14b6 0x1f7c41583bf14fe 0x208418684c5102a))) (q (q (w 0xf5c5c588c10542 0x296e12887c10f52 0x35c18783091a25 0xf7c1ed892f01be) (w 0x1ce439d889b120e 0xd8c2b2851319fe 0xaf417a8037060a 0x326424984951c22)) (q (w 0xefc1eb84c9090e 0x2a3206bc45309fa 0x260468d84390866 0x148406e80df88a6) (w 0xc3427e8cff0a3e 0x250c39f86cf0c36 0x1ea406b88211086 0x114c41587df0f82))))) (q (q (q (q (w 0x205452d85e7107e 0x1e924c0c3bf04a2 0x37406f826d0ae2 0x260415082b503fe) (w 0x1b3c4a1861b0e7e 0x35c410830d1086 0x296c2f3883f08a6 0x1f7c41583bf102a)) (q (w 0x9443e087a90f16 0x21ec2138cd681af 0x19d442c88d307f2 0xbd417b8d2d0cda) (w 0x37e23085ab077e 0x186c4c0cd1b0e2d 0xf7c52186c300ce 0xc3406e83bf01be))) (q (q (w 0x326425f84c91042 0x21ac0ff883f0af6 0x20ac15e82b516ca 0x17d427e878b0fbe) (w 0x1ea406b8bd70542 0x2cea033c2510f82 0x358454d40d78992 0x15ec2c88ace81bf)) (q (w 0x2d4109824c94b7 0x35845ad4213817a 0x1b40a98aa2951b 0x2a6e2d08daa80db) (w 0x296428582b51165 0x3822567cb8105aa 0x2cee2e1850b1ac2 0x32625adc66b19c9)))) (q (q (q (w 0x35025b2c5bd0af6 0x36625c5c4c30a2a 0x330a66bc0f700c6 0x1e32661c25701ea) (w 0x344e5de854d06b6 0x66a695c0630225 0x7940d881b90986 0x183c162864b19ca)) (q (w 0x3dc08582df05c2 0x36c1cc86870cae 0x16ac0ab8d7301aa 0x18ca1ccc453046a) (w 0x2e1408a881f1652 0xfd420c815700e6 0xefc1eb8d2d88c2 0x55c0398af09ae7))) (q (q (w 0xf5c26589489b57 0x3826230894987ea 0x35cc70ac3a11b55 0x385e4af82b49ae7) (w 0xc3442183d91805 0x240e1d083bf1206 0x240c412877b159d 0x35cc6ab84c71c12)) (q (w 0x1e1c567883a9207 0xb7c232887a9807 0x1c6c38886891136 0x2e0428982c1177a) (w 0x55c4ea4d73983a 0x35cc412830d1c33 0x37411a83a1098e 0x240e4818c031c12)))))) (q (q (q (q (q (w 0x1eb2601ce170b81 0x240e481875f159e 0x240c41d8c451025 0x76c29b8a189ae7) (w 0x1684284850b0c56 0x1e4c2e085c50b3e 0x153a315c793056a 0x144c2788307147e)) (q (w 0x6a450c8c991386 0x153e24384cb039a 0x1d6c51fc1610175 0x87c1c983a518fe) (w 0x8542a789c30a6e 0x1cc31581a91432 0x8d426383f50996 0x153e6b989031032))) (q (q (w 0x245a9830517a1 0x2dd4315c4cb02e2 0x2c6c29a859d1be2 0x153c1eb84cb090e) (w 0x170454d85c48a9f 0x14245b24a9b856a 0x25c04f858d0776 0x5746b0814d08fe)) (q (w 0x1cc6ee80f31732 0x1e4c54d81cd077e 0x153c41289031032 0x142c165454f81ba) (w 0x2e0410e82b51166 0x31143bb8b75983a 0x1f5e17c87d69ae7 0x153e4818d730a9d)))) (q (q (q (w 0x240c3cf875f15a5 0x34da2a7c54f0f5a 0x3854696490389e2 0x2b4e1eb83bf08a6) (w 0x186c38a8d1b1a25 0x371411a86c30d7e 0x1454352845908ae 0x131c4a48d13901a)) (q (w 0x2b4c40987cf101e 0x2b4e1df854f0b56 0x14dc4e18a031ac5 0x34b60d48ac29407) (w 0x35840d48a031431 0x17043158c47056a 0x358a315c4cb1be2 0x286414285370202))) (q (q (w 0x280e26581a9059e 0x240b68db31a69 0x358e1828d34988f 0x14dc2848955000a) (w 0x6a450c8b651386 0x121c6238a9b039a 0x2d961fa83d70996 0x19644e181910d75)) (q (w 0xf7c52186c3060e 0x25526b9c073098e 0x36ce25b84b50356 0x359e2858d6713c1) (w 0x111c33684571651 0x353c36b887b1302 0xbe430786711022 0x290c07b80f505ee))))) (q (q (q (q (w 0xc3403981ff1bba 0x1f6c40f8a9b098a 0x16ac1df8787104e 0x1b5e07b8de8888f) (w 0x1a946ee845908ae 0x1da43c0877b061a 0xca41ef4811877e 0x1c5446983f91a6e)) (q (w 0x19b4339867510b2 0x16f415084f11302 0x1f4c26383bf1c16 0x310c56a46739036) (w 0x54c08d87510db6 0x83c0d38653028a 0x167c1428191042e 0x5746b086730afe))) (q (q (w 0x1a9466b8d9901e6 0x204411a8461077e 0x7fc0e684c700e6 0x237c45f881a8ce7) (w 0x44245fc4e309ca 0x226c31e8d4b1bd6 0x26061df8dc50d86 0x260417382e51485)) (q (w 0x2a6c339845908ae 0x16ac1df80731022 0x131c11a88bf08c2 0x2b4c5b28461088e) (w 0x18aa223c0dd0a9e 0x18ae54d8a030afe 0x171c339c3f507ae 0x153c22389490ebe)))) (q (q (q (w 0x115c36b88869023 0x13046ec86a508b2 0xefc40887a1061a 0x1e9c3cb87a30b56) (w 0x111e06e854f088e 0xc340c889c31049 0x55c70c8653060e 0x20642d589bd046a)) (q (w 0x153e06e85e50be6 0xe5407a8c7713ad 0x37bc66b8c63022a 0x114c03981571b56) (w 0x209c3ed8813077e 0x111c2a785f31aae 0x20462298e148daf 0xbc0198b791545))) (q (q (w 0x125c69a85bb02ea 0x1cc6b982f5167a 0x121c2658235098e 0x1f3c4078d13077e) (w 0x17cc2d583bf1022 0x28722a7c4c70a9e 0x221e1cb837d0a36 0x111c36b80dd0a9d)) (q (w 0x1b5e22989a48a9f 0x353a4a4c2f51a69 0x1b5c3cf49818452 0x1e9c2f287ad0be6) (w 0x3742a784470f46 0x153e3b1888c888f 0x1f1436bc2d31701 0x1efa446c067088e)))))))))) (q (q (q (q (q (w 0x25d43b548119022 0x204200dc01b1a2e 0x1efc3d787bb0732 0x171c3b186728ed7) (w 0x1e543b587b70be6 0x33045de4673888e 0x57c23f83931023 0x1ee43928b4f0e8e)) (q (w 0x1edc2f986730e6e 0x131c11a888d0ed6 0x19c22387bf0f2a 0x111e29a8a1880cf) (w 0x19ce2dd82bd1931 0xdb23b5c4a11779 0x229c170488d810e 0x2a6c54680de934b))) (q (q (w 0x255a06fc4871ace 0x356459d49d79c1a 0x25fa521c59d0f16 0x55c70c8dab07ee) (w 0x305a569c3a1046a 0xaf415a8b298596 0x290e2ce878b1486 0x2d9640a85e916e5)) (q (w 0xf525b9c067051d 0x9b2066c0cd085a 0x1a0443e88c513be 0xa7a216c2db0cfe) (w 0xa7e130893d019a 0x27c04d821f1909 0x13e107804e96f3 0x19f2107c4111939)))) (q (q (q (w 0xba43b3467d8bea 0x2e062098c8c8ecf 0x28ca3eec9b10fb9 0x13846474a33898e) (w 0x2de610b8b78982f 0x3312605c52b1815 0x13043524c638982 0x31de1cb8da68d4b)) (q (w 0x3722642c30f1a4d 0x15fc6e04c8d876a 0x237e46f8ce0991f 0x299a3c4c4d10f11) (w 0x8646054a6782b6 0x32161738c849817 0x2cea647c2d5191d 0x5cc6b24b3b856a))) (q (q (w 0x13be26084ee993b 0x19a613c4e1184d 0x34c45ff40678512 0x6246b04cc58f92) (w 0x33862788d4099af 0x207a689c3850969 0x19a68bc4c7098a 0x16846ff4d278516)) (q (w 0x34c615a85c10b8a 0x15ec2d08d9f03b5 0x1bc08a4d419676 0x115c6f34d4b82a6) (w 0x1c8c583883e9acb 0x68c6c54b078e86 0x362e2bf82849ae7 0x5340a4809f1b71))))) (q (q (q (w 0xb3c6c585c30a12 0xa840ae8d41033a 0x111c6a04d998f16 0x20da6a0c4bf0f16) (w 0x350441084c117b2 0x350641581c3107e 0x350422988c90fa9 0x20ac5b987c1102a)) (q (w 0x157c49a47d59a4e 0x12145ac826d0b32 0x36641428cc304a6 0x25546b0803b0202) (w 0x3164243838b1b3e 0xfd424e81a317ea 0x12fc3c587df077e 0x311441f882b0386))) (q (q (w 0x17d468544859a4e 0x208426088370abf 0xfd41eb87d5090a 0x20ac5b981c30f82) (w 0x14bc69844859a4e 0x23261c58cd28fab 0x20746b0829f03b5 0x121c6968c15123e)) (q (w 0x24d641084c904b6 0x45431988591086 0xefc1eb83f500e6 0x55c22984850f16) (w 0xb599a4e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25389877416324768745963524),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,279805884528780543951089344517),(19,1121523314164293729),(36,84929621543246900267909127),(39,126455716831369),(51,1139547606197395541),(54,3837138962656104972305),(61,11275468937),(62,131953274978448),(80,8080394564897625735302),(95,108312969494662),(96,155035032051733),(97,1531274456545288211),(101,981902380739747991),(102,117661972979867),(107,132506990731428),(111,77380587552799682230222998),(112,1261054627659644933),(140,9371909852130196578344),(153,846776246486589580),(177,51177427936563469212387987540404125700),(178,633902075796053850299794063534),(179,7674633757517434462344),(180,4612122914324513988628),(181,2515281262251981731508037960171586),(190,1315075283132653572),(191,1315079681447600132),(199,810742502202318980),(204,32038674249289998237229062),(205,1324114368627269638),(214,1035923583082487942),(221,1387176309222187028),(222,972895731106242695),(225,9150346227178059522133),(227,7748752081750438496603893685411872),(229,4649056922773817245740),(233,1040433780048076967),(237,102266259734690),(263,123709488275589),(265,594274089346039146732810502280),(266,127558852419759),(269,314474553079800153585719427120),(275,7464659628803211030386869069488136),(293,1121523314164293758),(295,140204713124028),(296,1139547611097104552),(300,19949416080169151068422148),(302,846779546430898324),(307,77380439978837199902269574),(308,11806154924345126027285),(330,1135011022027194523),(333,124258908332187),(334,14020088513050473570349),(335,75566202618122521378521275),(346,139100905914530),(355,119687567288493311217205314),(357,140200551743650),(358,140200283209878),(369,80273342496835),(374,887298196832829572),(375,896305396087570564),(376,950348591616016516),(377,124804368744580),(381,1459212463857246212),(386,116561924366468),(395,12027736550504854511622),(400,126458200178887),(401,175932665479228),(402,126457663250566),(403,126458200121478),(407,194065949949960),(417,15053020595190753755202),(419,923326993851793540),(421,932334193106534532),(423,1044959372659425413),(424,986377388634980484),(425,119860593524899),(445,115465033918169381509677135),(446,1860056472676393039),(447,13577312602189103489072),(448,1842030525603495980),(449,128452427041132916653998094),(460,42039411512524117234502679583518957589),(490,981902380739747986),(530,116561924366501),(531,1531276106215890964),(533,126035128804232467466305562),(534,38386863039906499495591956),(536,16779010258),(547,140203303690415),(558,311992929976338370547801489474),(559,311992929939422362203222278210),(578,1139509667610402836),(600,972895731307806868),(623,126457663250575),(628,1720480069539602523),(629,1387177408666705956),(630,7342619381939397869702),(631,38388006967746292936572976),(636,1639371844329504812),(637,1639378441399271468),(648,1135039063399170220),(658,13503521126143398363182),(663,140754603090095),(669,1144046262788341934),(670,1080995317645164718),(671,1144046262788145326),(672,1144045712428351662),(675,8195039380925048233427537897537589),(679,9445881522744571838516),(686,136349844816004),(687,9335169526510873395412),(700,1860053722890649650),(715,1711436584052031547),(722,17114710203),(724,1144052860663316666),(745,7748766872050519959116362566647870),(769,1751936540138848260),(770,3481897),(771,1769950938648330244),(772,113260906021007),(773,594278926303732231058777817224),(774,1751958533056086060),(775,1823994134176776196),(776,1842008532686258180),(777,7748447747163028619411),(778,137454121820307),(779,103364831641747),(780,4612100396326377136148),(781,3547445),(782,1769972931565568044),(783,1445708812874547232),(785,3318031),(787,3481873),(788,3547409),(789,2854841154338597716565767099082598932492386466),(791,3173137230899041058820),(792,10293760624173689438274),(795,7674638263316085088398),(797,3514649),(798,3547417),(799,3318043),(801,3252517),(803,3350821),(804,1387199400644091954),(806,3350823),(809,4169180355983011217428),(810,127558517104804),(812,3547433),(813,262472305979671137239970709570),(814,1540287703248683030),(815,15385147558008749203476),(816,2515298597341762042045660530327618),(817,1819512527466643500),(818,140754468946101),(821,14942340130748496445506),(823,945853788350218387),(824,1787965337157812228),(825,77682819007700592556933288),(827,1745043),(828,3187007),(829,31434358922440823179313160),(830,9335137996365679403184),(836,3547457),(837,3252549),(839,3285317),(840,3318085),(841,3318087),(843,3318109),(846,12138466567739165966416),(847,3481929),(848,1333122667527872550),(850,4685981958111276752978),(851,124826092304153396034289690),(852,2941225),(853,80273342496875),(854,756685010740740136),(855,954843394345042004),(856,1134987379439861884),(857,1143994578694602878),(858,2271892347914856037619194541916176),(861,1333127615330197542),(862,2150190453584585897409895756611588),(864,38386973855493775927328800),(866,2810153),(868,68725986992181),(870,1544804499364626526),(872,1080944183911415920),(873,963850593599782998),(875,17114833145),(877,1035908187637710950),(880,1008886589873487968),(886,14295416979),(887,810728206269186100),(889,508966136084504593),(890,7748727289405614060789395989651478),(892,3449191),(893,3481959),(896,33853944816841031409844268),(901,2150175605558518084890695901233196),(906,3481969),(907,51177427936563469212387987541813526534),(910,1148557009912398040),(911,136354073264332),(912,130857454854342),(913,1044962122311188649),(914,1035926876180766772),(916,118761551200403),(917,6936846556150277352341345514569732),(922,3137845),(923,8855473082259450224692),(929,1148550411634622633),(932,193521630584924),(942,123709488275604),(944,138554573168781),(946,1148554810352263394),(947,32039670540121858879045636),(949,911158024905830677678376951847),(950,136903627808918),(952,1148557009375518910),(954,136903627808789),(956,140204713058485),(958,12987016787981436035104),(959,138003005079700),(961,3394583752916426981384),(962,15053034108739421585474),(964,77380587593332081292550306),(966,37480722203628425615786028),(968,9445872508951669842082),(972,31435650392705808942235656),(978,14093884496543895789647),(984,15384967400829514850324),(990,25389988159855548839403526),(996,140754603188414),(998,13577880060690827116592),(1000,1720444883154198590),(1002,1153061709319905442),(1003,3991977687542609264107449937746617761033191465),(1004,1130522268155822230),(1006,1148517422460141730),(1008,136349240836228),(1010,140754603163759),(1012,8762315419703491873508791253598240),(1017,981901280825409620),(1025,981902380337037398),(1032,4169459613797343346729),(1038,76473819441645366543745186),(1044,106397573658627413568126984),(1046,1261055727171174407),(1048,210015244632123),(1050,118211594076231),(1057,1540287703718486098),(1058,12618036870511105556559),(1059,139105000063037),(1060,2892057),(1061,3579091739244308365320),(1062,1720444885033271358),(1063,1540282755446382614),(1064,114860497212369227316109380),(1065,1720444882952806462),(1066,3468379737510031573000),(1067,1387155418501259314),(1068,3383639),(1069,2810185),(1070,31133308234813112372609032),(1071,3416445),(1072,4612194978516762591264),(1073,13208364209916567248966),(1074,1071984270166614182),(1075,14093884496544566927422),(1076,140754603065555),(1077,140754468946161),(1078,2810137),(1079,1265563178176757782),(1080,846844077627690166491336065044),(1081,1265544484197122068),(1082,138003206545556),(1083,9445872513348710080660),(1084,140204713017569),(1085,1531274456680013844),(1086,3383679),(1087,3137917),(1088,314474553079800153584981114928),(1089,140204713124076),(1090,1067469668241768532),(1091,4685981958660562739248),(1092,209460992016416),(1093,12950091770787864870978),(1094,1062963875027648657),(1095,75566386968450975256559766),(1096,38387896273767753061204000),(1097,1724931989905735712),(1098,1544781406935744532),(1099,3121461),(1100,1616848897383784530),(1101,3416405),(1102,29319919527918515347783700),(1103,29319919527919614859722784),(1104,2576168111189560932868859259240518),(1105,3514721),(1106,120409141018772),(1107,1445708813008764960),(1108,2287666510258040504352),(1109,228700566224904),(1110,136905037242437),(1111,11806717939177316810784),(1112,103370500236973927715029079),(1113,1148557009912430780),(1114,3137857),(1115,140204712927420),(1116,14056914437307206746182),(1117,945882303675396962261567692846),(1118,3137905),(1119,8486011239495138730032),(1120,140754468872380),(1121,262470492037476332793191841836),(1122,3416373),(1123,1153060609002676412),(1124,131406002446487),(1125,1535760461839237140),(1126,25692699239112873404039188),(1127,29319845709414273399390228),(1128,210560637861920),(1129,3514709),(1130,972895730301034646),(1131,3383655),(1132,1441214007192395808),(1133,29319919505397767626555414),(1134,139102919475354),(1135,7464233777429549249599166499799088),(1136,120407261888654),(1137,16779010195),(1138,38388006967746290587664416),(1139,87970930647182),(1140,1715904446934171668),(1141,37783433282875301464145940),(1142,127558517137613),(1143,8855482114753982767310),(1144,226503556562976),(1145,4686035995257343541280),(1146,2531625),(1147,2629929),(1148,238054401114120),(1149,1017933926403367090),(1150,1387154318989631508),(1151,104463940632721),(1152,21103766337815877488550785764095967295),(1153,13577871053491303743529),(1154,180871810433032),(1155,3449175),(1156,1724930340168548422),(1157,1441184868859117585),(1158,3449161),(1159,31435650401713008196976648),(1160,31435650392705809076453384),(1161,31435650401713008331194376),(1162,1013422079700615318),(1163,140754603188462),(1164,1139547610493493461),(1165,16779010263),(1166,9298240004618700030148),(1167,1139514621721690274),(1168,3449129),(1169,1139548160853377249),(1170,140752589553697),(1171,1148548759615226006),(1172,37783433305411993916112928),(1173,37783433305410893599178784),(1174,76171182117836391251017861),(1175,12618144956902162448454),(1176,1337626268631859208),(1177,2793801),(1178,5132063720829034958982597682839654),(1179,16980336855),(1180,1139538264241840292),(1181,38387896215219308503482400),(1182,137454121795771),(1183,124259512541371),(1184,3121495),(1185,3514711),(1186,1139534965237235890),(1187,3023129),(1188,76473118397787979639717957),(1189,127558515990565),(1190,92370050818182),(1191,1711437685778513980),(1192,1387199398496583700),(1193,1585329197751713824),(1194,117661570228358),(1195,2287666510258040471572),(1196,1585329197751697440),(1197,176473763921928),(1198,9445818464106941382829),(1199,1153061709319823535),(1200,1153058409375523029),(1201,1148555905367113890),(1202,4612235516959716245536),(1203,4612235516959112167456),(1204,1711436586065731629),(1205,11843025890646184722440),(1206,1855545175393943584),(1207,792359005287501339999246712864),(1208,118761551200325),(1209,3514697),(1210,2695465),(1211,4169401048307872350216),(1212,72845455256526777146785932),(1213,14497259653),(1214,124825649627337670324174870),(1215,270242368068960276),(1216,14905478176593420918833),(1217,68725651447861),(1218,1783483730447679532),(1219,137451705696443),(1220,75868175800576053846638739),(1221,136900472373288),(1222,139654687866932),(1223,62126433665041),(1224,1017933926738911410),(1225,12101573076290661130248),(1226,8892267488468502978696),(1227,14093884496544566927454),(1228,14020088513049064480837),(1229,277331515939624790701357154348),(1230,1315111018065862660),(1231,12101573072442370629640),(1232,1477242806694625321),(1233,314474553079809160784370073648),(1234,3579091732649117876256),(1235,7933045805483725848723),(1236,14429888659),(1237,6641584539998488272936),(1238,1477237857080344617),(1239,14610298737421724516418),(1240,103915996954786),(1241,1080956276055875593),(1242,13023910283276955811888),(1243,34155733486833225215246344),(1244,1589827848435712068),(1245,127558852591782),(1246,1157562001888608368),(1247,140754468642997),(1248,17114554578),(1249,136904701427878),(1250,1265544484197007380),(1251,137454121795751),(1252,102770058244436240212721684),(1253,31435465893740974772355080),(1254,1387155418031472676),(1255,2695449),(1256,11275468809),(1257,8707709976289488437393),(1258,4169401048307872301076),(1259,794795892084254042984733212692),(1260,1481731012152557588),(1261,139104999669933),(1262,3579082725447983857672),(1263,1720444882952634419),(1264,1139538264241578148),(1265,4685981958110806417416),(1266,102767254974397362526109716),(1267,12544222866021097775172),(1268,163279624388616),(1269,12618144956902162473030),(1270,153934379614228),(1271,1265559329550417942),(1272,153941762547744),(1273,14021056788617746849869),(1274,140754603188397),(1275,37783433377477281918033952),(1276,17114808558),(1277,1116992224464355462),(1278,3449113),(1279,2629913),(1280,120411020517574),(1281,76775977105068578475229359),(1282,153935184920581),(1283,118761685950614),(1284,1261037034869424133),(1285,87970863480893),(1286,129757539246117),(1287,1121524412400402484),(1288,1144046262788087982),(1289,846771848775729300),(1290,314470321470415540720478142508),(1291,279807698323500495343442247728),(1292,130857454854319),(1293,1044962122310926407),(1294,15200626083974682902576),(1295,13208422760010325221446),(1296,1076454879814484118),(1297,123709488275606),(1298,9334836222201068519572),(1299,1148557009979580604),(1300,841827035181132546334219354116),(1301,8855473099851636269140),(1302,1080981565830127687),(1303,1044962122310688903),(1304,1477288986652835848),(1305,1477242804748230673),(1306,1017921279804940452),(1307,12101532530699741241361),(1308,13208364209916567281702),(1309,855780147206471825),(1310,4685968442362444513312),(1311,8301971678658546483336),(1312,38387564200834382403084296),(1313,140204713115879),(1314,111225861386506744800010288),(1315,1017928977191755954),(1316,72846082459336082153635976),(1317,846767450393575557),(1318,1080961229026295973),(1319,314470019275912684102266372134),(1320,1720444885033402430),(1321,1153061708514033826),(1322,138004548583588),(1323,1153060608667058340),(1324,1153061704017739938),(1325,945862059296734858826667008094),(1326,123314344747336099095494722),(1327,4685909893919564873760),(1328,12987079838376621940768),(1329,855771900198133895),(1330,13208440776058102145091),(1331,95119098388615),(1332,981897982156251301),(1333,1657386792460812368),(1334,153934379614230),(1335,12987070831176964505632),(1336,208924121587772),(1337,10920940922624901677063),(1338,208915598762076),(1339,136353871487108),(1340,14094753694022032130095),(1341,532378596029967665388033671176),(1342,103366241058964),(1343,9445872512790967345239),(1344,14020966716625668907040),(1345,208915598639163),(1346,886471457437845056170932953120),(1347,140204713033953),(1348,169876023050248),(1349,210015244607582),(1350,70126220739649448118059158),(1351,118211795779732),(1352,175934544527392),(1353,1477237857751449641),(1354,140754468945981),(1355,115465402853049207104331808),(1356,1441221708136013856),(1357,140754468323490),(1358,940944446718709459338985570348),(1359,118211795386437),(1360,31433842382078812067364872),(1361,31433842382078812738453512),(1362,115465402853036562720612384),(1363,118211795779765),(1364,118210252128422),(1365,118761685434439),(1366,1720444884026376251),(1367,8892262985418631422092),(1368,1085494518219399313),(1369,140203907621009),(1370,1139515171947372722),(1371,194065949966344),(1372,1819512527466668073),(1373,1085495069049110703),(1374,118211795796118),(1375,108202698242201285109817351),(1376,279256164393467924),(1377,97868280283286),(1378,1950105370647330821),(1379,1139540459775164578),(1380,3837283092687319384072),(1381,13245230641827243393032),(1382,1860056473280430142),(1383,1153061709319970978),(1384,118761684787223),(1385,4169401057654996279316),(1386,7674638256168252850309),(1387,1085481319381696648),(1388,77380144848956864553394321),(1389,1477288986652753928),(1390,38388006895683750760775712),(1391,139104932995260),(1392,1148554810352263265),(1393,122408425186410819356295234),(1394,119688342092277903713206338),(1395,136903627808916),(1396,31433842382079912250097672),(1397,1148555357826113726),(1398,12987070831177568526368),(1399,1265564827913945120),(1400,3579091732647238598664),(1401,8560329699925943435414),(1402,7859209291242790887558),(1403,1860091657988292718),(1404,1080995317645164735),(1405,8523368657781697724548),(1406,1720444885033402462),(1407,923341288442593425),(1408,1153061709319905485),(1409,7674638264415596716172),(1410,8892267488468502978700),(1411,56829527454144084337407500223655895122),(1412,6493974569610130817159),(1413,1148554810352271576),(1414,1144046262788169902),(1415,959370086871089316),(1416,118761685925959),(1417,1477290084553752584),(1418,572019281995890755),(1419,175925887344657),(1420,9187550532977523703934),(1421,9408961004756541432034),(1422,1711436586065690677),(1423,193520556818449),(1424,117661771554950),(1425,38387564200843728251920392),(1426,14130701413602044952663),(1427,37782510954696409440813088),(1428,9408965504504052416674),(1429,118761685434515),(1430,1153061709319979170),(1431,14093884491596093440062),(1432,279807698175895011507852148768),(1433,6198786132583686111272),(1434,1085495068713197741),(1435,139104932995240),(1436,9187550532977523703905),(1437,139104999555234),(1438,136905037242564),(1439,92369111253032),(1440,1153060606586691772),(1441,815243901531111464),(1442,136904701427847),(1443,1540287703718486038),(1444,136905171460193),(1445,14093884491595489370191),(1446,118761551708229),(1447,4685981958110806671377),(1448,314470925970277389025893597192),(1449,137454457340082),(1450,118761551708293),(1451,136904700715105),(1452,5132046362162212315991470546165780),(1453,314468809833471633322033012780),(1454,123709555343505),(1455,188023401275411),(1456,932349588215693462),(1457,15101263953),(1458,140204713115744),(1459,1153061708514320574),(1460,941366134325903510),(1461,1067452079008948356),(1462,9408879933364501004454),(1463,1950091627557437460),(1464,238048294338592),(1465,1139509673046237269),(1466,140204713124002),(1467,9445849982156299468960),(1468,1040455773099253903),(1469,1139548161390158012),(1470,1153045213558136992),(1471,1121520016703504534),(1472,1121522765482598606),(1473,1148554809748234456),(1474,140754200355032),(1475,118761685926023),(1476,136903627808903),(1477,128453054316015210472013865),(1478,118211594469511),(1479,1121528813937500375),(1480,1139543212446990500),(1481,8560307180278941778052),(1482,126457663250599),(1483,8744680027829260558468),(1484,17181712600),(1485,186922681524277),(1486,1062977070576410805),(1487,153933775552529),(1488,9445881521099331387598),(1489,87970997067791),(1490,968389382498336903),(1491,138003206561927),(1492,17181958394),(1493,127006747730084),(1494,65289927305007004568928388),(1495,140754200232105),(1496,140752589619408),(1497,15101264080),(1498,1657386792662138897),(1499,1135039063399170237),(1500,120411020517511),(1501,2695489),(1502,13577312605488242360361),(1503,3468379745756368781332),(1504,38387453493361538668937248),(1505,8892253978219376681096),(1506,139104395993269),(1507,13208364209916567371863),(1508,8486475169637500305542),(1509,1139548157497483426),(1510,120411020517526),(1511,8560307171481238175876),(1512,8560239617486827618436),(1513,140199679279254),(1514,140201893871766),(1515,139104395993276),(1516,17114833137),(1517,98967322140813),(1518,1139510223473770644),(1519,886442144159771054572913311814),(1520,1441220606745362485),(1521,1144046262788145329),(1522,1148557008368713906),(1523,1540282755446358035),(1524,9408924972660920205478),(1525,1153058409375604949),(1526,887308094182588581),(1527,71335183664430754255143077),(1528,15385147574503235821645),(1529,59485062437019034444379781391863300100),(1530,15503769769),(1531,38388006954232195318456352),(1532,732948758678933967724783665156),(1533,959366236768223379),(1534,9445881522748464136354),(1535,9445872513896787853474),(1536,1017926228882333860),(1537,9445881522749269926050),(1538,140754200436952),(1539,34155991763780351859884040),(1540,129757942677573),(1541,72846599139315178533879943),(1542,14430126278),(1543,1261030437799755793),(1544,9482775003198496850098),(1545,954875284410507429),(1546,1139538264241643693),(1547,309519165997544756919495245870),(1548,1044959372592316565),(1549,9408911452513974599830),(1550,140204713124078),(1551,14093884498193632993367),(1552,193520556802065),(1553,131406002446470),(1554,8560329705974331129990),(1555,56494725401866776300593043830074408966),(1556,1153054010859167904),(1557,70126220951341720818466950),(1558,13577312602188096593959),(1559,123709488275652),(1560,61147003104704681136571173945312116802),(1561,314473646385412920766806753312),(1562,1711436586065559597),(1563,118761685573767),(1564,118761685328007),(1565,1720444884026613847),(1566,1013394588621217934),(1567,2576128491667288936085707345477676),(1568,1387155418501308469),(1569,1013429776952729733),(1570,17114833121),(1571,76473118397805572631363747),(1572,124808865546388),(1573,1585320401457225760),(1574,1139547611097530584),(1575,7859069662060277170216),(1576,1711437685778513973),(1577,1080990362929848399),(1578,12876304794493026664514),(1579,13208337187768711299079),(1580,15973802153),(1581,5152328797761643523430703074508974),(1582,136355548766289),(1583,6247192628587798602510839897538566),(1584,13577312605488242499632),(1585,4686022496006085263447),(1586,1008926177124515936),(1587,774708207088222350),(1588,13208364209916566986790),(1589,14497276051),(1590,140754468831411),(1591,130303739035796),(1592,6247145584145743035067464222392326),(1593,1062977068563013765),(1594,1148555359906267298),(1595,4685981958660562739208),(1596,959382182505652357),(1597,8707881132868618190980),(1598,1071983720075411495),(1599,117661570228361),(1600,1062976520820433060),(1601,127008023134343),(1602,32039855025575894637199399),(1603,14093884498193834369086),(1604,1261054628464869384),(1605,188567720722440),(1606,631425591549703169366551986321),(1607,1148554258112995503),(1608,1337602078235050020),(1609,10920940892388331929617),(1610,1477288986652835881),(1611,116561924366485),(1612,8707908162161353261224),(1613,9187491977934352736390),(1614,9335074909682649972884),(1615,1842030525804879918),(1616,15237582618667923464254),(1617,2150190453584401461496005454520324),(1618,2576128492272046993798198600974340),(1619,14497276102),(1620,175928370511920),(1621,1711436585126027349),(1622,1387207095547764772),(1623,1333122667527872548),(1624,4685981958111478079520),(1625,1860043276791988246),(1626,21104030009139818081447655068085469228),(1627,1477237857751433257),(1628,16644177953),(1629,38388006954236044213231703),(1630,1878047778421571637),(1631,314473646385412919117069566022),(1632,1661885442473639977),(1634,77380661434362019234717858),(1635,11843278092225183096840),(1636,31434285135464528206888968),(1637,4169401060401896128520),(1638,38388006967746290587762736),(1639,14647106653327127003140),(1640,1842020080779714564),(1641,117661570228375),(1642,14093884498193834369118),(1643,105015508508834),(1644,14647106646730057334788),(1645,72846340961457692071968918),(1646,12986944723789992796192),(1647,9150593984538508673172),(1648,15680799877894595477552),(1649,15101255893),(1650,1819524075560099884),(1651,7600914334117495226512),(1652,7748766872050630666602952947974206),(1653,13208620918393929523270),(1654,11363464594523140005933),(1655,13208422760010325221414),(1656,124826276857169123925016614),(1657,140204712927422),(1658,1012738319093439253098075930628),(1659,9408875429213171417238),(1660,1139548160853287093),(1661,1567320846489067599),(1662,10920940892388331913233),(1663,115461750888651257893732446),(1664,1324114368560160774),(1665,10920981455571303841800),(1666,138548599619708),(1667,13577312604388730732561),(1668,208915598762037),(1670,1153057859149938773),(1671,17614360255192095367082413534394785831),(1672,124807321796758),(1673,8781695141208057848015),(1674,1044962122311188615),(1675,131956831232041),(1676,227056332455986),(1677,1387137825308483604),(1678,123315119627687931564097602),(1679,89464532510089730620424200),(1680,7305658333200229924999),(1681,1639378441399410732),(1682,1842028325774876678),(1683,139104931733589),(1684,1216014784571498502),(1685,1261030437799772167),(1686,127005539819670),(1687,12101532540045590077457),(1688,1153060609002422434),(1689,132506990731460),(1690,76473118397796776538341508),(1691,13577312604388730732585),(1692,1639371844329504829),(1693,981897982156111924),(1694,1135026966690889852),(1695,202863922249760),(1697,981897982156013608),(1698,1153060609606688973),(1699,7231862348606625349765),(1700,1711436585126035509),(1701,18790645777),(1702,114859316620739711664037924),(1703,1819512527668027438),(1704,1008905279020638229),(1705,1139543212446744740),(1706,77380661375804226210627734),(1707,1080962874132307989),(1708,140204511649967),(1709,13208364209916567142451),(1710,1085469776657326242),(1711,9334836216703376064657),(1712,12819202210),(1713,626467785914823264191076696196),(1714,2576128491667288976624701799546886),(1715,1153060608398868653),(1716,140754602672307),(1717,139105000063149),(1718,77380661434357071431966889),(1719,76170628652454438862200956),(1720,111225344837137533896097839),(1721,628946084066479763370548658326),(1722,619027450555899340452879679642),(1723,123155436830816),(1724,1842018981268070406),(1725,14093884496544566591535),(1726,7748766872050630666602952948113470),(1727,15680241429891131383856),(1728,11363685274753373192237),(1729,1153054010859184288),(1730,1139543211977072800),(1731,783720904035401878),(1732,13577375657532561621039),(1733,138001461330070),(1734,1315084628981489668),(1735,12101532537847171039300),(1736,1482915),(1737,16644235396),(1738,75264155684703894810968198),(1739,14942254549157745410052),(1740,76473708720644675188473917),(1741,8855513642148115513498),(1742,7748497017140850126479068299509812),(1744,1384500),(1745,8892375605650314879142),(1746,1117016417277452433),(1748,108203546882508916916019270),(1749,436900846270488596),(1750,1044959372592316548),(1751,2150175607069896720337864199553028),(1752,3023169),(1753,8781695141208057888974),(1754,37782510914158511813476372),(1755,202864056467488),(1757,842272648067317908),(1758,815249400700108948),(1759,1148555357826039983),(1761,76171182117836391183908996),(1763,1914087021606387720),(1765,9408979019704336638114),(1766,9408956501706602660044),(1767,262470492369526738817313333252),(1768,77078245453459831821435030),(1769,500916581740729790579666428359038732877872),(1770,2535563671855448907461402672087084),(1771,136904700387367),(1772,38387564205356127261220946),(1773,8892344070006422151300),(1775,9445818456959042035872),(1776,120407261872268),(1777,9335178537557949006012),(1778,93098061247583763556368388),(1779,32039855016569794759639046),(1782,9187523510829667180641),(1784,140754468946125),(1785,851279296895164548),(1786,837764099563708551),(1787,631419546256495266526410383522),(1788,2865990162318806648267409666785342040199921814),(1789,136354877808745),(1790,8892407130847169839230),(1792,77380587593332633263112354),(1793,626470506219363905931308408994),(1794,9445818463007429484711),(1795,945879281988037223644999745556),(1799,633898146602654644319360024744),(1800,8707908162161353302184),(1801,5050916748534422440199289138298977),(1802,508960090515382292),(1804,508960088904769556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610774,get4 s2610774 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610774 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3cc5ac8e15106d 0x20542298157177e 0x12125accd27107e 0x349c5ac87a9050e) (w 0x330e4f687a896b3 0xfec42180f31269 0x1e2c1df83d707ea 0xf5c1fa855e926b)) (q (w 0x361a2afcd2716b2 0x22ba51dcd611476 0x3cc34388af8322 0x8d45df863b0ca6) (w 0x96c14387a91986 0x2ef41ce8c3e9a17 0xb0c16285c903ca 0x1c5434382df05c2))) (q (q (w 0x131c31c863b1546 0x1ea4661823500e6 0x342c14387df1056 0x157c41b8485107e) (w 0x25c0a5455f9a4e 0x167c08f8bcb1676 0x11ec1d583b10e3e 0x157c0a881530eae)) (q (w 0x1e2c1eb83f50836 0x157e5ac8d27090a 0x2d66693883717b2 0xe846d583f71c31) (w 0x157c6938b6516b2 0x32143c682269797 0xbdc0f286050e2a 0x11345648aa30c72)))) (q (q (q (w 0x43c70c865308a2 0x55c6d58ad300e6 0x16ac1d08235098e 0x2f2c5ac87df1056) (w 0x1ea42af8b651a4e 0xacc12e42279a4e 0x121c4f08c191bee 0x12fc26088210306)) (q (w 0xf5c5ac82270386 0x1214693878b1056 0x47c0a441c38abe 0x9764628e06844f) (w 0x972242c17b04dd 0x976328864f10fa 0x6c22afc9d705b9 0xe5452e49d79572))) (q (q (w 0x44c237846d19a2 0x1b3c42c863d0dca 0xe6441b8073126a 0x36c06e81570f82) (w 0x1ea43ef882b0386 0x19c40a883f08a6 0xa7c59481da8733 0x25da49ac2cb090e)) (q (w 0x2f4c0c88073061a 0x96c49a88211b26 0x1e2c2ce83d707ea 0x6343bc88370576) (w 0x34415d8a7d0312 0x1ea41cc8b730386 0xb546df439980ce 0x132c2998b1a8ef3))))) (q (q (q (q (w 0x19c40a4935890e 0x57423f43998732 0x2b4e1d5847e92ef 0x26c3c58d9318cd) (w 0x46c08e87e103b6 0x6240c6815d026e 0x70c06882bb14fa 0x2dcc03383990f16)) (q (w 0xe66677886680cf 0xe02033c28700cd 0x70a143c2310452 0x19c3e041c381ba) (w 0x6ea033cd270386 0x2fbc06b41bb85b2 0x35b416541c3890e 0x1d0a3b8c5e70ee2))) (q (q (w 0x17423a1c77102e6 0x160c28982850582 0xc1c07984b90976 0x216443e892f07f6) (w 0x404359477188a6 0x1e4c29384b69653 0x17025acc16f02e6 0x14144474b738af6)) (q (w 0x2a5c48045bf8b7e 0x312c54588530b96 0xba42b786f10e82 0x2f2e7018e009203) (w 0x21bc0874bef8fda 0x21ba642c0f310df 0x19ba437c3c701ea 0x339416e466f879a)))) (q (q (q (w 0x1fd448c88129987 0x24643cf4d0b906e 0x93a693c7a90f36 0x17943bb895f056a) (w 0x312c1ca8b5a9a83 0x114c61d8dab0ba2 0x18f4378863310fa 0x35b60ab8073022a)) (q (w 0x26f441d84471535 0x18d44628d1b1ada 0x209c3c38073022a 0x55c26585ab0fb6) (w 0x194a6b6cb490a26 0x8d40ab8e191bae 0x35b61288d6d1b3f 0x125c56dc30715b5))) (q (q (w 0x6440ba869f1386 0x4543298aa30c72 0x131c03984cb090e 0x17cc622862a9b4f) (w 0x132c24387ed188e 0x37c13e8a028c57 0x288206fc4cb1536 0x6440ba84b713c2)) (q (w 0x44435d81b901e6 0x132c24386350ca2 0x22b213ec4c700e6 0xfdc51d83370a16) (w 0x25cc08880f304ba 0x1cc0dc86570c76 0x35846bb8df884bb 0x5d44f0834f115b)))))) (q (q (q (q (q (w 0x121c15082d904ba 0x1d3c3bb81510996 0x22b212ec81902a6 0x12544f0834f0b76) (w 0x231412e827102ea 0x121c3bb80df04fa 0x18ac0a884c70996 0xfd403382351b4e)) (q (w 0x342c31589191a82 0x19c1fa8d6d04a2 0xf2c49e425d8996 0x22b61d5847a84fb) (w 0x9b212ec25d051d 0x15c4162860f1a9e 0x172c2e880f700d6 0x186c43e810f022a))) (q (q (w 0x21bc37886e50c7a 0xfd43d6811908de 0x21be0ab87a30f2e 0x14240ed827d1a85) (w 0x24d42f285bd1ace 0xe84437859d088e 0x2ce412885130f4e 0x1d7c3cd84cb1a4e)) (q (w 0x121c033825d0f52 0x1edc6cf87be84bb 0x1e54265891904a2 0x19c12e87c10f66) (w 0x9f64da846e84bb 0x43a2dec0e50e51 0xe8457847299092 0xcc1f9484980e6)))) (q (q (q (w 0x26d6181834f10df 0x11ba197c073065d 0xba449741c7838e 0x6a40ed42e985ce) (w 0xb744c082de9407 0x3ac09e498199ca 0x2640a64a218102 0x142417e8498988f)) (q (w 0x19c14587f69a4f 0x29fe1458a7e9a83 0x1cfc41b88a312a5 0x55c6b085cf0a0a) (w 0xb04145878b107e 0x16440d180f31b16 0x21f437a4d6d8b3a 0x55c087863310b2))) (q (q (w 0x16746b6828b107e 0x2dcc2e285c114fe 0x27046e646f58346 0x143c28285ff0bc6) (w 0x349c64785fe8a1f 0x5d428781db09fa 0x161413085c304de 0xa146c582530b06)) (q (w 0x15dc4a84c8f8f16 0x241c0458b0703fa 0x173c1c5873b0e3e 0x16442cf8723096e) (w 0x13446ae85c30af6 0x20fc2ff84530a0a 0xb041698d610592 0x1bd40d180f3191e))))) (q (q (q (q (w 0xf1448049518f16 0x114c1fd8543160f 0x2164521883f0bfe 0x254408786330c7a) (w 0x127437a828b02ae 0x20fa4a8c25d1a82 0xa145e982c10abe 0x9b41298577190a)) (q (w 0x68c53f828b02ae 0x84610881da9487 0x290c2dd84871901 0x2544150827102ea) (w 0x56c0b345bb84ba 0x98463681f903b6 0x2941608757050a 0x1bd415082e105ba))) (q (q (w 0x11bc03080f30726 0x1e2c0ab8115021e 0x59e0d18a7f0516 0x150c2688b070ee1) (w 0x68c24e883f0bfe 0x1bd43a18c5c8deb 0x143c6b546f588de 0x35642c2826103b6)) (q (w 0x20fc2ce82d317a6 0x43c07986f508a6 0x59c145878b02ae 0x186c31d88a30d02) (w 0x16ec3368675118a 0x20520b3c25d0346 0x59e12e81670516 0x9740b3828b0f81)))) (q (q (q (w 0x1c8c6968a1082cf 0x17045b9857f096e 0x121c6b9450f8346 0x263c3ab815f188a) (w 0x2f2a287c50f0542 0x16ee145878b07ea 0xa2c41b8c450a1d 0x1bd60d18c2a8a1f)) (q (w 0x143c3a1c101090e 0x143e26683f50b76 0x140758c9d0de9 0xa2c6cc45bb8346) (w 0x1f845338a3a92a3 0x57c3c586ed0b76 0x1bb63a189508b77 0x1d5c3fb83f50b75))) (q (q (w 0xa2c2fa8837131e 0xfd4376874300ce 0x1bb66e386388b77 0x1d0e6a5806f074a) (w 0x59c28784cd0b75 0x8c4672416784ba 0x121c0c2834e84bb 0x12ec43288b08a1f)) (q (w 0x214c2e582c10a26 0x216422987710ade 0x4ac1f845bb90fa 0x87c48a814506ce) (w 0x16144328c6d0e46 0xad46b08d2d0b06 0x1c8e0d1815d057a 0xb823b8c25704d9))))))) (q (q (q (q (q (q (w 0x331212ec2dd04ba 0x353a429c59d0bd2 0x7164c0825d038a 0x98414248b18c1e) (w 0x13342dd49518596 0x95413649818346 0x299e07286ee9487 0x20fa30bc0e50c2d)) (q (w 0xb82429c78b10a6 0x29fe154827103be 0x2522583c4171709 0x25542638337000a) (w 0x342c25b83070716 0x121c26582511386 0x2c1e2f98b069293 0x1c8a5b9c01112a9))) (q (q (w 0x1e2c266850f1b26 0x1bd402d8d728a1f 0x1bd6266848717ea 0x2dca287c50f0b81) (w 0xbf425c84b70716 0x16842cf83f103a6 0x74e26684870afa 0x336c2b481011641)) (q (w 0x34c415e823f0a56 0x68c2688e010f12 0x359c0e9850e8ad3 0x59c06884cd090e) (w 0xbb20e9c81507ea 0xbf41a98011002a 0x18c458450f8606 0x1c8e06980d9021a)))) (q (q (q (w 0x19c3fb81d3051d 0x26040ab896c83a7 0x15a23c4c453106e 0x74c1fa87890f16) (w 0x7146cb811283a7 0x36433f86330e46 0x74c147456981a6 0x11cc4b8833a83a7)) (q (w 0x42445844738726 0x1e2606980d901ee 0x171c1fa815d0de9 0x19418788548deb) (w 0x171c37a85fe861f 0x205237ac28f03a6 0x1bd60e986f50bea 0x12dc15a85570b85))) (q (q (w 0x337c2be85811b46 0x11841fa81a30f16 0x11842ff80d109a2 0xa3c03387f70b8e) (w 0x74e0b381d30dea 0xc3a37ac0f71a55 0xf2c218430f81ee 0x74a4b6c59f1163)) (q (w 0x54406f49818516 0x9a40dc40df8eee 0x18ec302868704d3 0xff2590c1130c72) (w 0xfb41de85811436 0x1d3c6af81a90b16 0x2c840a8815301be 0x1ddc1fa8073098e))))) (q (q (q (q (w 0x3445838813046a 0x37e42c84cb0b8e 0x1e7c35d81911291 0x1a0c48689211293) (w 0x19c1fa810b0f12 0x203c3e781d302ce 0x252250dc79f046a 0x19fc32786990e46)) (q (w 0x1e7c11a8a1b01be 0x2c1c3e7880f1026 0x74c0b3806707ea 0x26040e982511302) (w 0x252611a8b2081bf 0x18f434389010e46 0x2a2c0ab8a6d0c76 0xf141ff82e710fa))) (q (q (w 0x1c8e42c845307f6 0xb9437886890f11 0x114c1d0890f08de 0x1e2626381090216) (w 0x296c0b781a91675 0x114c43e84cb0b76 0x44c4d9846e9203 0x114c372863302ae)) (q (w 0x16341f6490f9202 0x7346968585151a 0x1e1c3aa815b1abe 0x42423783a30742) (w 0x2404372890f01e6 0x74c0b3845301a2 0x74c12880df1302 0xbd437940df9302)))) (q (q (q (w 0x19c1fa862a8de7 0x1e2426387228c57 0x127431581570ad2 0x1fd43cd87f10f8e) (w 0xfd45f7456980ce 0x16fa315c0670ede 0x6a413d8283056a 0x17c443e85bb14b6)) (q (w 0x16fe22981d3099e 0x380429582a112dd 0x1b9423783931a62 0x114c0ab85bf0cfe) (w 0x15a42f884cf0c56 0x74c03380df0ede 0x1e4206fc98102ce 0x36722b4c2510be2))) (q (q (w 0x21f442c83fb0ade 0x114c1d0846f0dca 0x18ae2638cb68b7f 0xa2c00187950046) (w 0x1ba448685bf01ee 0x114c3d783a108de 0x1ecc58387b702ae 0x1d8c2b445bf80ce)) (q (w 0x74c0b385bf0f7e 0xb0c55c40df81be 0xa3a0e9c2e105ba 0x214c40a45698346) (w 0x167460145bf81be 0x1e2647180148e47 0x364a3c8c0df107d 0x15a45e9485392f6)))))) (q (q (q (q (q (w 0x10741f6858510a6 0x1e44068846107ea 0x25222b4c1670b7e 0x1fda2dfc073098e) (w 0x9a22b4c0670ad2 0x11ba134c6890cb2 0x1a8c37889a107ee 0x55c11a85bf04d2)) (q (w 0x16fe26380730742 0x2c1c40c828b0f5a 0x1e44128883a8f23 0x37c0b385690516) (w 0x214e57781128f23 0x1d7a471c7770e45 0x5cc3c38d950b7e 0xfd4391800f02de))) (q (q (w 0x238e58385e511c6 0x238c2678b590e45 0x59c06f87910bca 0x1dbc60141678ad2) (w 0x59c3fd85e50b3a 0x59e2b480df00ce 0x17944af854f0f89 0x37c0b385690f8a)) (q (w 0xc401680b481bf 0x115c1e283fa82cf 0x153e0ad8d5e87f7 0x6e26380230035) (w 0x26922b4c28b04a1 0x1d12391c3a1046a 0x362a3c8c2350472 0x24405a48e3859e)))) (q (q (q (w 0x6e447a82709203 0x243e1e583ec91eb 0xfaa4a4c4d51615 0x21cc087495f8796) (w 0x231442c887090e7 0x21c608786350c66 0x1d5a0e1c4c90385 0xf2c2c3496f80de)) (q (w 0x26962bb892e9303 0x452376c6ed0229 0x241419c49b3938a 0x27160798d8a920b) (w 0x2304128857b1739 0x286e26a84fd10d6 0x21da52dc57d07d5 0x122c52d4877882e))) (q (q (w 0xbc252dc5c50b82 0x296c48c435386a6 0x13043d04a8d882e 0xb7a577cd170f4e) (w 0x76a583c2c5044a 0x3441384b218482 0x2dce0f6824c96b3 0x1a96631856f0d49)) (q (w 0x33425cecc550891 0x1a45044bcb80d2 0x21f442c81c697df 0x300e5e883ea838f) (w 0x30ae2e5820d0a49 0x126424d848709b9 0x6e417a84f102ea 0x8dc0388a370aaa))))) (q (q (q (q (w 0x3176301868c946f 0xc341de8b4d066d 0x13c1424b4d9086 0x318e00882f0809f) (w 0xbea640c5151875 0x321619c8331003e 0x1842647c3c51739 0x1f5264ec0d901a6)) (q (w 0x3ec59447d58bce 0x331667682e09653 0xbc22a0c5410ac5 0xc344d64cdf8202) (w 0x33b60af847e935b 0xa12685c3cb1381 0x8c19b4d2b8202 0x3dc18a83fe9a83))) (q (q (w 0xf1e1e38be69abb 0x2f9e1868b5f17e5 0x2fce07b831512f9 0x145446b887d1af9) (w 0x33f611b8cfc9abf 0x2f405c804b1299 0x359e0d58d2a8097 0x9da6b5c2fd07e1)) (q (w 0xc0c24c44918922 0x235c5f34d6d831a 0x1ac3728be790b2 0xc34489846f00ca) (w 0x35f62df8e189ae7 0x183611d860d0ccd 0x2ae467282551151 0x22bc35d46678456)))) (q (q (q (w 0x18e431d86050d0e 0xe2c29e48a9846a 0x362c20782190966 0x22be2ef85e10afa) (w 0x17ac41789f7104d 0x27de27384e10bca 0x1fc26cac80f02ae 0x1eec06880dd15ce)) (q (w 0x36526cbc8010512 0x36562658b851706 0x121c3b28d9f104d 0x1e8c6ca8415101e) (w 0x2e0a6cac8330516 0xa243dd4d99882a 0x20046cb8d951b3f 0x1aaa6cac81b1056))) (q (q (w 0x365e008800b002a 0x1b24417878116e9 0x18f413481149b4f 0x8d4535871b1b73) (w 0x135441380730742 0x1fc44b084bf02ae 0x1eec0ab89f71b4e 0x20ac14582890f46)) (q (w 0x2ffa4fbc8011066 0x29ae3e4859d0f02 0x203c5ffc4151055 0x1f241688a6a9b4f) (w 0xa2441542d18bd2 0x20ac25f8d988f93 0x2c7439388d70946 0xb4441787c90f76)))))))) (q (q (q (q (q (q (q (w 0x13846d3840d060e 0x203c27284e309ce 0x29ae42f8b1c85a3 0x36661e48411080d) (w 0x20044fb810505a1 0x3132168cd951066 0x5746c249f789aa 0x2ffe5ff847c989b)) (q (w 0x2ffe5ff85f31055 0x153420688f90e35 0x11e40398235070a 0x163c14584bf0f46) (w 0x138c27084150be6 0x209c4158bff02a2 0x1c8247cc801189a 0x2c746cf47218a52))) (q (q (w 0x8d42a6871110be 0x138c27384e10f46 0x2ffe260882f0516 0x2ffc40d8319194d) (w 0x2ec25ffc82b082a 0x209c5d8c3a90bee 0x2ffe415841517fe 0x2ffa626c4cb0969)) (q (w 0x1aaa47cc80111f2 0xf245c483eb0606 0x21fc58e4bff882a 0xa143dd82c10b9a) (w 0x30dc5c385850512 0x139c27086ab020e 0x11e243fcc6b09c6 0x126424b83650b12)))) (q (q (q (w 0x1eec06e827102ea 0xaac399861b0512 0xc0414487bb163a 0x2dfc5e685811b2e) (w 0x2ffc3f8887f020a 0x139c270841518d6 0x2004168882b105e 0xc9420742d191f2)) (q (w 0x2ffe6a28d9690ff 0x30de2048bcd0afa 0x2ffe2be83cf17fd 0x101c18380731209) (w 0x12fc61b80f317fe 0x163c3d1839302a2 0x17cc145847908fa 0x23e4168882b082a))) (q (q (w 0x143c1f542d19002 0x104c082840a91f3 0x944413440b8792 0x1b2408a88a9105e) (w 0x414207858502ae 0x1cc20587f101ba 0xa2c41587bb0f46 0x23f41ee4bff9056)) (q (w 0xa2c4ea87a291fb 0x1b244178569104e 0x4143b687f101ba 0x2ffc0ab83070f76) (w 0x130c50b45699056 0x37408749d5846a 0x203c3e48568942f 0x2c72168c80105a2))))) (q (q (q (q (w 0x17dc41c456989e2 0x2da423d47c9902e 0x2ffe2638c6096d3 0x15421afc35f09f1) (w 0xf408a45519b62 0x329e0af8b76986f 0x35160b881730b0d 0x1ed26cac05d0509)) (q (w 0x2eb26cbc7b300ce 0x10441078d9918d6 0xe2c2b34bad8792 0x12540f98c988acf) (w 0x12f40b78a029b33 0x19c3f94a03890e 0x4419247f39006 0x1cc55b4d9f870a))) (q (q (w 0x45400f83e2956f 0x226c378863d01b6 0x100c1934da78dce 0x14cc18c84b4864f) (w 0x41c07f82ec8807 0x8ac1568cc89b7f 0x364c1424cc982ae 0xa9461f4dc184b6)) (q (w 0x2a0c4c24dc5855a 0x16742ff4dc79502 0x31326e4c5c50b86 0x10d41a14c4d890e) (w 0xf400f87669b9b 0x43c08a83e307ba 0xf4413189a69bbb 0xbbc1788406934f)))) (q (q (q (w 0x37ae2fb8b849bd3 0x13ea51bc3a5146d 0x1a9227dc3810e0e 0x2b3433f4def88a6) (w 0x37e62658496959b 0x2bf26ffc0331831 0xe8c4894ded9bda 0x380e15582da9c03)) (q (w 0x25f2703c2351999 0x54c48547e58fca 0xf1422b88429c13 0x15c42b4849a9c17) (w 0xaac138826d02ea 0xd141b18c5a8ad3 0x3836570884098b7 0x38560b781730971))) (q (q (w 0x1ab25e7c4d5179d 0x13f406b4e17846a 0x38761d88bb29c37 0x5cc0b7800f1849) (w 0x363e1ae8d8e984b 0x116a70fc3610cb5 0x142424c488b9116 0x289e2ce8a269c43)) (q (w 0x5cc0b684fd0931 0xe341c78c1a9c47 0xe6c4614c1b829a 0x15f4296887e9c4b) (w 0xc92713c5df0bc2 0x5b432a4e29870a 0x36dc630465582e6 0x125432a85109b6f)))))) (q (q (q (q (q (w 0x26845dd82de9c57 0x1f82716c157046a 0x38be00780130012 0xa2c718ce171b6d) (w 0x2400984c11c67 0x1e4a71ac157001e 0x38ca71bc4530dae 0x55c00780090026)) (q (w 0x1e2c3c98c1d0a26 0x2400986db0982 0x145471a4c1d801e 0x243c586db183a) (w 0x1ab260ec00f0026 0x12f426983071c5a 0x3c0048013096e 0x38c2719c17302de))) (q (q (w 0x2400984bf09a6 0x3512269c157001e 0x10062ce871d0802 0x144c2698e151422) (w 0x38dc3698c1d1c66 0x3c00480130a86 0x1e4a60ec78b03aa 0x17446128e150802)) (q (w 0x1006719851309a6 0x2cbc3c98a91049d 0x1a2443e84010db6 0x307423786f10dca) (w 0xe8400780090026 0x32a2200c78b02ae 0x24009828d1c2e 0x1a245f08763001e)))) (q (q (q (w 0x10043c7878b0de2 0x35f4145875e851b 0x2cbe3c5830d1523 0x1b4c3b689f115cd) (w 0x2f8434189fd165e 0x256421d86af0f16 0x10043c78157051a 0x27c600780130012)) (q (w 0x27c4597c2890ec5 0x304450849f18f16 0x309470a89610792 0x1dec719851309a6) (w 0x256421d86af13e2 0x1e2c200878f051a 0x240b880130a86 0x55c0ea8173001e))) (q (q (w 0x5bc0b88aa8851b 0x134e14684018582 0x134c4f8c4cb1849 0x2cba269ce2f0ef6) (w 0x134c717830d1522 0x134c20086d289a7 0xa3400780130012 0x5b40e78e2a851b)) (q (w 0xd342d444d382e6 0xf240ec8b811a8a 0xbdc27988508ef7 0x3745ee876290a3) (w 0x5c60b6817101a2 0x2a460ab82351545 0x270c25b8b831421 0x150c20a8b2f8996))))) (q (q (q (q (w 0x1ddc0ea817302de 0x31ea0eac9f1051a 0x58409e8761010e 0xaac06e898f002e) (w 0x150c37782bf01e2 0x7640b9816d039e 0x1dbc3c7828d0eee 0x5ce009800f0012)) (q (w 0xc141b483630179 0x5ce6c88172839f 0x5cc0ecc4171731 0x27c614687770bda) (w 0x5c0af858908f9 0x1dec3c98773169e 0x8d40b9841713e2 0x150c26984d90d5a))) (q (q (w 0x75436d828d0eee 0x5ce00780090026 0x21dc269c12f08f9 0x105c2f9891914b6) (w 0xa343bb81730ef7 0x153445e88669233 0x1e4c27885150802 0x2dec45b85c50b22)) (q (w 0x8d425f81d50db6 0x10542c784d90d5a 0x24643b780670da6 0x3c00480130be6) (w 0x10060b9828d0eee 0x1c5a45bc16108f9 0x18d40bb8195118a 0x352c0368653008e)))) (q (q (q (w 0x22dc00b81530e86 0x1ab411a84010542 0x1e043b486ef09b2 0x12fc0b881d50db6) (w 0x19c36984150b1e 0x4c00489190ede 0xa343bb85f3001e 0x2f4a0b8c28902e6)) (q (w 0x54c1704173820a 0x54c60741d58472 0x240b887e0851b 0x25520b8c00f0026) (w 0x41451d440196fa 0x1f8420a84068ed3 0x34b415a478185de 0x16ca48ccc6d0b8a))) (q (q (w 0x17944b049f1886e 0x2dee14487e094b7 0x5c417882ef1819 0x214621f885096fb) (w 0x2f7606a80db0c1d 0x12e425a82190a7d 0x307620983ee981f 0x126263dc0731911)) (q (w 0x10fc4454c898a22 0x63c6444e178846 0x12640f88a129913 0x5c0b08a1398de) (w 0xbcc07880dd0e86 0x130418683d705da 0xd1c5be88030dde 0x32240b8834b06a2))))))) (q (q (q (q (q (q (w 0xbcc2a18c650516 0x200c033828905da 0xd441a3834b16fa 0xb4c4934e2b82e2) (w 0x32240e6853d035a 0xbcc2a1891d09b2 0x1274079828905da 0x19c2608dd90d66)) (q (w 0xd2c5be8803077e 0x38ac0b88351068e 0x1b6c265891c8a7b 0xbb417985430a7a) (w 0xd2c5be880300ce 0x14f60b88351068e 0x9b2359c1eb1469 0x284a3ebc3df0fae))) (q (q (w 0xb840a887d701a2 0x226c37d82ab046a 0x1b1c36586890c36 0xc3432e81dd0d9e) (w 0x136436d86ad1912 0x150c48e84bf0996 0xbb417186ab05e6 0x1ac414486ef077e)) (q (w 0xd2c5be880300ce 0x14f40b88351068e 0xbb420b83ea8a7b 0x14f4357817105e2) (w 0x1f5e1868d7c8a7b 0x2474493c4cb0db6 0xbb417985430b56 0x2df4401853d18ca)))) (q (q (q (w 0xa24377828b0d5a 0x5c41a8834b068e 0x1ac44938d34946b 0x1ab429e8c65146a) (w 0xbcc14486ef0516 0xd2c5be880305da 0xd2e0b88351068e 0x1f8229ec515178d)) (q (w 0x15bc1fe434b8696 0x161c21780149007 0x452493c4870632 0x2eda3dec1130f7a) (w 0x35b453e84970992 0x28d62438303031a 0xfc42be83cb1bc5 0x37c3fb827504e6))) (q (q (w 0xf3414d4c8980ce 0x143c6444dd997f6 0x167c0ed8a030a6e 0x170a644c78b0b42) (w 0x1f840d584b9091a 0x6342438c890c2a 0x3702644c2730312 0x6ac6e0c78b1ac2)) (q (w 0x38ae0c687e11bc7 0x5fa4c0c5a31301 0x183c320864b1a02 0x10c01080f50c06) (w 0x1a840dc81150226 0x190611a84c700e6 0x2e62325c0d30c0d 0x5644854d018bda))))) (q (q (q (q (w 0x231442f8d4c9217 0x1ac0328be69a9b 0x38be24783f297cf 0x214a4f4c9e90371) (w 0xc64390485380e6 0x7ac0fa81648e43 0x263441f4165839a 0xaac11a88f4931b)) (q (w 0x12fc26a88411076 0x23d2718cbeb0b8a 0x210411a84c70556 0x38c42fb85f31076) (w 0xcc0c781f503e2 0x1eb4132817501a2 0x11cc0a8847a9c63 0x18144b9868511b2))) (q (q (w 0x131c15581b90cae 0x17cc41d8841046a 0x11ce03984170bee 0x38c42398e2f17d5) (w 0x105c3d6817500e6 0x38be0688a9088e7 0x5d4548c5bf1521 0x11cc40c84c700e6)) (q (w 0x38bc5734e318f5a 0x1cc2638e311016 0x11cc40c87ad02ea 0xdc4374e2f907e) (w 0x8cc0c8896a90df 0x4fc3ad82851c12 0x4ec09e815b0282 0x1eb42c283e70556)))) (q (q (q (w 0x55c15589b2827f 0x4fc1f680d10283 0x94426a88411806 0x7cc0398e2f1076) (w 0x5d4437818f03e2 0x11cc40c87ad04ca 0x26f454d413f907e 0xc3470c81411082)) (q (w 0x7340fa8b3d104a 0x34401983e9031e 0x206413281750f26 0x1cc209880b08e6) (w 0x13540b2486f8f5a 0x21040a085bf1076 0x7d403981750b8a 0x2cf42c5816583e2))) (q (q (w 0x25ae0fa84131016 0x1a8c3ad86891c11 0x300e26289ad02b6 0x2ce46fec11f1bf9) (w 0xaac2fe8c03104a 0x2a42601c8190b56 0x206460189bd098e 0x37f441d49bd80e6)) (q (w 0x210459c81410b7e 0x4ec4de85c502ca 0x123c24482fd027a 0x7c40f9896b05ea) (w 0x2064132818f03ea 0x21bc209880b08e6 0x5963d6807302ea 0x1d6a0f9ccc71c11)))))) (q (q (q (q (q (w 0x209426281f315ae 0x124c27f800b1c26 0x1cc1f88c490796 0x16fc41d84d50606) (w 0x1cc40c81410556 0x20ec68b8a9083e7 0x210406f825100e6 0x594015802f03e6)) (q (w 0x202c239881904ca 0x1eb40ba886f0826 0x2f41c480b282cb 0xe2627f849283e7) (w 0x59409f447389aa 0x187c485413f907e 0x8d470141658746 0x11441ca88da8913))) (q (q (w 0xdc0198c1c891f 0xa2c41f45bf8792 0x4fe3fd898d027e 0x44a30fc38b0819) (w 0x72a021c0650086 0xa5409e486f8406 0xd5c17d4295826a 0xc401a813c91b7)) (q (w 0x170c2bd8499060a 0x19861cb86609217 0x9c24b5c4871bf1 0x2c620efc1e103be) (w 0x2b8c33141e1890e 0x114c56e498d960e 0x2a460ab827c937b 0x2b5e1d883ab1a75)))) (q (q (q (w 0x1e660ac80710f31 0x1f0c2f28763159d 0xc1c46a8284959f 0x235625284a30322) (w 0xf6a56ecb370f7d 0x2ab42b788c305ee 0x1b9444d887d10ce 0x11c411882290dce)) (q (w 0x115452f84c11662 0x2c661d085151782 0x1ee2564c0f31591 0x3f46f44c039386) (w 0x2ef260ecafb0206 0x13143df87370742 0x2d5c5984cc78f72 0xe841458795098e))) (q (q (w 0x1efc11a81570f7e 0x1ef26fcc28b0f2a 0x45435083d90086 0x1ebc0398157196e) (w 0x1e5411a83a1098e 0x243438d86590c7a 0x131c5de83d98e26 0x2d5c14587950742)) (q (w 0x34c23dec7bf1bf2 0x17c45a487630a56 0x2cc2295c7c30f7a 0x8d428a8cc707b2) (w 0x1ee426285430742 0xa2c56e81570f2a 0x2b3c3e2852b0f86 0xea41d78d3a8a57))))) (q (q (q (q (w 0x2d5e11c8b4e95bb 0x1f0c2f981d91b2d 0x11e20ecc52b0f6e 0x196438d8bbd0726) (w 0x295a663c2350d42 0x4540ba863919c2 0x34fc2a64a579546 0x7960bf899d03ca)) (q (w 0x18b40f280f913d1 0x3545ee86070c8a 0x79611a83f514ae 0x18ba303c15108f9) (w 0x27f408a811301aa 0x171415082e10d06 0x12fc1fa81e50916 0x31b445441e5846a))) (q (q (w 0x36c52b848b1b7e 0x181c0f2801901c2 0x1ebc11a8cc7032e 0x135439b87bf097e) (w 0x1e54039849d0f8a 0x163c26c8bad0f66 0x1edc2f981d9082a 0x1d8c3e18acf0a56)) (q (w 0x1ed420a8b8481c3 0x17cc07087b901be 0x3863e1852b0f6e 0x1cf438a8b630aa5) (w 0x130c2a18737082a 0x7663ca82350f72 0x16141c68b950509 0x414204840d029a)))) (q (q (q (w 0x321a0f2c15d0582 0x105407081e503b2 0xe3426f41d98f72 0x1b9443e8d9c8917) (w 0x164c21d846909bf 0x137a295c3a101c2 0x256226fc0e10b26 0x8dc649432f865e)) (q (w 0x14ae29587b28c0f 0x1552316c11f0295 0x1002116c4c7045a 0x121c62684b700ba) (w 0x13fc699405d8996 0x1ca423844018a1e 0x28045dc83248e53 0x1ac0328670933b))) (q (q (w 0x295e5db849a93d3 0x101a567cd9b0bc5 0x2d8e1c3838510d2 0xd7a5d6c28b0f29) (w 0x30d42d782fb09e6 0x180c2b687050d1a 0x1940358be70c1e 0x1b9c42f89110662)) (q (w 0x21645af86e9121a 0xd7e0ab84710dca 0xeda5dcc8451185 0x150c1a4834d08c2) (w 0x2e061a68b809927 0x1f146af837d16b5 0xbd41988d010d32 0x105c5c0895f0f6a))))))))) (q (q (q (q (q (q (q (q (w 0xe4c3dd87af0f82 0x13cc27a849d0842 0x1ecc64987b70982 0x1ed420587c096b7) (w 0x1ecc5ad83070e4a 0x2e0c3e24b5b893a 0x152c3ca851509b2 0xcc44b987191a6e)) (q (w 0xe4c5c087b50e4a 0x105c4af82f5093a 0x324c3db495f8982 0x1ecc5ad87c112be) (w 0x235c43e8ce892bf 0x3843e04b5b8a2a 0x155c2e0495f92be 0xc1c2514b818b86))) (q (q (w 0x324e1de8573080e 0x2a1e5438dcb19e5 0x5fc17c802107bd 0x279e17b89e6998f) (w 0x173a390c4c90e41 0xfc18b45cf9856 0x1da201fc3310676 0xe54234431782b6)) (q (w 0x1d9c1ed433188aa 0x333c4d7446981b6 0x1d9e229851f1086 0xbba3b4c0eb14cd) (w 0x102c5c4876d018a 0x2d565aa8ae714cf 0x2e263e083c90ec6 0xcda0aac155173d)))) (q (q (q (w 0x2e246dc33911b6 0x104c3e04b9f8122 0x168c5d04b899712 0x333e1818a8e9857) (w 0x2cb22f3c5e71601 0x56c0594b018b3a 0xf242098b54965b 0x2e960818ba496ab)) (q (w 0xc12670c21d0a7d 0x19aa674c03106d2 0x16cc22c8ce506c2 0x30ec57e85cd0b62) (w 0x19b430d887d0e66 0x3643254c3b8b26 0x71e22981c68c97 0x7b614981ed0421))) (q (q (w 0x2ef40db851318f9 0x27440884211846a 0xc1c6758aa88527 0x414204840d0b0a) (w 0x2bae575895498fb 0x1116225833f0889 0x184a1e9c3d311f5 0x874142444b8506)) (q (w 0x33ae0d48a1911f7 0x342438c230971 0x9cc6d64c2387a2 0x15f40038487053e) (w 0x12da14fc3d1079a 0x121c14f827f1846 0xe2c07f8954853f 0x3425c84b7050a))))) (q (q (q (q (w 0x96c14f85870532 0x9d460c4c23890e 0xa6c611844b01ce 0x9da14fc487053e) (w 0x62424a81f901c6 0x96c24381a903b6 0x3382225c29f0026 0x9d42ec84950a02)) (q (w 0x33ac142858703b6 0x4c12d80c50192 0x12dc25c838b053e 0x9da064c4870896) (w 0x112e0c4849503f2 0x112c0ed80fb19d5 0x121c009829f0192 0xf5452340c984b6))) (q (q (w 0x14041a6827703b6 0x63424a89551832 0x20745c0429f800a 0xc74675853f123e) (w 0x6ac25c84b700b6 0x20762438c1504b6 0x207435780670da5 0x386c3c346af8192)) (q (w 0x2fda40ec16d02e2 0x1fdc40a845302ae 0x1e3a523c83f100e 0x255425c4b81903a) (w 0x247c0d48a190a6e 0x140c68c1904ee 0x1abe12d84870d5e 0x291e5238b81107a)))) (q (q (q (w 0x9dc28882b303b5 0x125460c83010896 0xbbc0c6829f092e 0x12d450c816f0356) (w 0x32412d8487096e 0x33448f8d7482df 0x2f942ce85350596 0x96c2438c150d5e)) (q (w 0x304c24a429f82de 0xf541a48511123a 0x96c24389630b0e 0x5bc293829f0192) (w 0x62460c844a8d5f 0x11e25c0c25b090e 0x124c5f2c5570ab2 0x161c1ea8349060a))) (q (q (w 0xa1420d8a470532 0x12e402d8a110512 0x32412d84870356 0x3245bd816f0a26) (w 0x304e5c086af03b6 0x291c20d8be50a21 0x125c24a82890602 0x121c3578c13031a)) (q (w 0x2e0414f816f0a26 0x33ac66984b8853f 0x121c14f81a90a6e 0x5be6c8816f04b6) (w 0xf2c28783890021 0x16c14282990b0e 0x76c12d84b312aa 0x30942438abb166a)))))) (q (q (q (q (q (w 0x27ea14fc52902de 0xd3c17643898356 0xa241c444b3892e 0xa7c25c81ab0966) (w 0x5bc61284870192 0xbbc0c684b2853f 0x121c25b84b50356 0xe260b78c250192)) (q (w 0x634357c34b0da1 0xf9c24b49fb8966 0xb2c2c381890896 0x33ac1428a110bb2) (w 0x27ec0d584b900b6 0x3094064825b090e 0xe2414f838902de 0xa7e0c68b7a82df))) (q (q (w 0x364424380c90966 0x112e18f8d148713 0x2c15985290a21 0x2fc1808277092a) (w 0x12ce24382ed006a 0x2644259829f092d 0x38540d48b8103b6 0x32412d84b9096a)) (q (w 0x121c0b7844b0712 0x368c2dc8510853f 0xf3c0ed85870352 0xc0413b800b1322) (w 0x63424b84951832 0x32412d8b8105de 0xc64243844b0712 0x2e4a064c16f053e)))) (q (q (q (w 0x324004816d0caa 0x121c0b7844b0712 0x5be0b887868193 0x143428482cb0b51) (w 0x12620b8c3490532 0x9d44d3429f99ae 0x1324265883684eb 0xf3c4a243898192)) (q (w 0x2c1808e208967 0xa8409945b9831a 0x1a2416f82db02a2 0x8d403983370d46) (w 0x4ce17a8ce90f52 0x28fa3c3c8f7195d 0x4cc14f48f78762 0x5414285090582))) (q (q (w 0x12cc2dc8b7d01fe 0x132c25f825b090e 0xc1c264816f099a 0xc6418f80c9095e) (w 0x6246de41338712 0x4842d482cb053f 0x38c30982850b0e 0x96c24380ff07a2)) (q (w 0x48606484c902de 0x9dc15b8d611551 0x484177818d01d2 0x12bc264816f04b6) (w 0x4cc1a4831f0192 0x12ce5db84988243 0x5bc309c2b71ac1 0x256e4ad88d8928b))))) (q (q (q (q (w 0xd413b89451551 0x96c243818d0932 0x251606484af0992 0xf4449382750931) (w 0x121c4a28b7d060a 0x4841c4831f04b6 0x9dc07184ec84eb 0x48413a848d176e)) (q (w 0x324264816f04b6 0x1fda090c133063e 0x2d2099c0c90996 0x1804674802d02be) (w 0x8842f0849900fa 0xaec4d885a9176e 0x6340748277052e 0xd341a2816f05de))) (q (q (w 0x16c4aa8385071a 0x9cc15d84b284eb 0x161c07d82748713 0x16c4aa834d0196) (w 0x132c12d84870502 0x132425784ab099a 0x9da065c1210192 0xd1418280e30712)) (q (w 0x9d6003800d12aa 0x20543ab815d0165 0x38b43a181ef03f6 0x132c25f87a91b82) (w 0x3242578307099a 0xe3608f8c3c83f7 0x32c14282c103f5 0xbbc02b805101a2)))) (q (q (q (w 0x12bc090827501d2 0x13240b7848704b6 0x2f4c2d441fb8192 0x161c14c880700ce) (w 0x1264182834907aa 0x32c14280e903f6 0x12bc090813304ea 0x96c06484c90996)) (q (w 0x184c13b4121890e 0xa14264816f0242 0x96c06484af0196 0x96c065828519ae) (w 0x324264816f095e 0x32426584c9106e 0x16c07d82ee8197 0x6340c48d61050a))) (q (q (w 0xc0c1c4412184b6 0x25541a280fb05de 0x121c167828500b6 0x5bc25780cb04b6) (w 0x5bc4d880c90992 0x2c3a099c0c90992 0x5bc257825b0242 0x4cc06580c90992)) (q (w 0x7ee45481148267 0xbf40b881210931 0x3fc5fd8285124e 0x2bd42c38ccf05de) (w 0x32c099831f0792 0x5bc12d8487095e 0x103a065c0c90992 0xf24065812181fe))))))) (q (q (q (q (q (q (w 0x5c65be86d08267 0x5c213ac0ef199d 0xf245c682750266 0x4ce06580c90992) (w 0x5c60c482b904ed 0x76c50181a911f5 0x324264816f04b6 0x376414f82758196)) (q (w 0x3ec24380e704b6 0x16a41a6853e81cf 0xa7e12d829e8533 0x76c69385370e3d) (w 0x16840b88c891406 0x5bc12d84870b3e 0x4cc40380cb0992 0x370215cc0c90996))) (q (q (w 0x14d42d48349146a 0x5bc50181db095a 0x32426584c90196 0xa5c715827685df) (w 0x132c15c829f05de 0x96c2c380e70192 0x25dc20e429f890e 0x17e45db836507e6)) (q (w 0x16e46938c628573 0x5bc13984990572 0x337a15cc3cb0a1e 0x14dc15c8277031a) (w 0x280c13a81db0a6a 0x5bc265825b090e 0x4cc06580c90992 0x72a15cc29f01ce)))) (q (q (q (w 0x20120e5c2290462 0x3002177c79d1a06 0xb2c6b343898312 0x6ac25e848d8a7e) (w 0x324264816f04b6 0xae40eb83450196 0x12ae24382fd0712 0x12ac178818d1b75)) (q (w 0x5bc12d829f0572 0xe2407380c90992 0x123214fc48705fa 0xbc60b7825b03ae) (w 0x12f4178810104e9 0xa7c07783470356 0x32c06484c902de 0xbf41c4834501ce))) (q (q (w 0x2604670429f890e 0x247c58742f18022 0x5bc065825b1912 0x132c2648133100e) (w 0x11fc40a41338192 0x1a2416f8ca902a2 0x20f42c985cd0e82 0x20fc11a81330bf2)) (q (w 0x14cc1c387a9106e 0x96c160821d05e2 0x144c14f84c9099a 0x32c24381ab097a) (w 0x96c6b380c90996 0x142c15982b88267 0x6346b68a3504ee 0xa7c09986af01de))))) (q (q (q (q (w 0x324264825b090e 0x3a435740e781ce 0xac415b827481df 0x1e7214fc2770267) (w 0x38c07742b1820a 0x6242be888e81c7 0x4cc08d8277019e 0x324264816f04b6)) (q (w 0x6246f186ae81df 0x32426584c9031a 0x96c077829f0267 0x1d5c653881481df) (w 0x256c0a98157053f 0x26c429a85f9020a 0x9dc14182a1097a 0x32c0b7825b090e))) (q (q (w 0x1cc07384c9106e 0x32426584cd0f52 0x364a15cc0ef01e6 0x132c07782b9031a) (w 0x33a424c40ef8192 0x14c2a680b509e2 0x38c2898161009a 0xe840ba84bd102a)) (q (w 0x32bc3ab81910726 0x1c5451b86a10422 0x44431c86050d3e 0x20dc11a848701e6) (w 0x14e06887a900e6 0xb042a68c2705b5 0x12f4142803b0a26 0x8440c8839701c6)))) (q (q (q (w 0x181438a86870d42 0x18d431c863b1136 0x20dc11a87df04b6 0x1aca15cc0d100e6) (w 0x2141a280b9060a 0x2f4c6e0853f161a 0x38c0d58091097a 0x5443ab8d2d01d2)) (q (w 0x14c15c81151a96 0x20f403980ef01a2 0x96c24387f70f52 0x133426584c9097e) (w 0x14e07380cb0192 0x14fc28583451215 0xaec0a88bd31b82 0x3be12d8285043a))) (q (q (w 0x12f20fdc07303f5 0x38c09981ab01de 0x3440fd89a901d2 0x1ea4065825b090e) (w 0x201c2648837099a 0x132c3fb805300ce 0x4ca065c0c901ce 0x168413b858707a2)) (q (w 0x32c0b882750566 0x19c403825b090e 0x132c02980e70fee 0x19c40381050192) (w 0x39c06484cb0fee 0x19c3ce405380a6 0xeac05b40c98f36 0xb4c6b440cb8132)))))) (q (q (q (q (q (w 0x6ac4e1828e81cf 0xa12077cbf500a6 0x204a099c5870bb2 0x1aba13ac79f177a) (w 0x143c24940ef81de 0x6044a881da8567 0xae62668bab088e 0x14c20d850f051e)) (q (w 0xbc60d5831f00b6 0xe263df84c70f29 0x2c6c1ea80e70265 0xbc420b85ed0996) (w 0xc7c0b781ab090e 0x39e35780ef00b6 0xbc64b58b6b1679 0x107420c828b0a1e))) (q (q (w 0x3bc18f805301ce 0x19c40340e78d5e 0xbc414740ef8fee 0x35f43fa42f180a6) (w 0x12363cd87b30fda 0x131c21d83a10f31 0x1efc3ca87b70e8e 0x37446644ab8f86)) (q (w 0x123624683bf0956 0x1ed440486c90ff9 0x5d405b848d0fd6 0x304424a8e1104a6) (w 0x132c58d8b830bca 0xf54243828f170a 0xd9c1b182f500a6 0x39c00882f106d2)))) (q (q (q (w 0x15c028831f060e 0x16141f542538d5e 0xa3c2868b3c85e3 0x143c17882850596) (w 0x6ac0b7805304a6 0x1abc02d80e70022 0x123628782b884a7 0x98424a81811bed)) (q (w 0x121c15c813306ce 0x12341ea8c59099a 0x5bc18f805b04a6 0x94e35780110356) (w 0xae60d5831d16d9 0x143c1598b9712d5 0x2cf2246c4cb090e 0x10aa1b4c36b06d2))) (q (q (w 0x230a1b5c3c1086e 0xb742da820306b6 0x10ae5408a8305c2 0x33b20f0c4cb03c1) (w 0x10d438544ab876a 0x12b6625846d08de 0x12843dc84870421 0x1cc19c8bbd060e)) (q (w 0xf8a257c2350d42 0x8a46b8446988d2 0x78c2d844b39b8e 0x2bf225ec2ad05b6) (w 0xf7a106c84d041a 0x388c0b744ed9196 0xc9e02d83268a67 0x311a29bc0ed0ed1))))) (q (q (q (q (w 0x17cc43b45b982be 0x184e2f98a8c8bb3 0x101a27dc4e109f5 0x13144d646b38632) (w 0x14f6260853c8da3 0x357a385c15b1475 0x121c59747698982 0x21de1b38c5a8f33)) (q (w 0x2d42247c309091d 0x8cc036488f8982 0x5ae1ac816a80db 0x592454c07317cd) (w 0xb9462f416582b2 0x10ae53a842a9197 0x4f2466c0dd0f85 0x23ee5ed829503e2))) (q (q (w 0x242e3b08c6f0529 0xd0a48fc2ad162d 0x3d466882591a32 0x139c0e48b1d01ee) (w 0x726668834309c2 0x2554008805711c1 0x139e00586ae84b3 0x173a493c11f0236)) (q (w 0x3474386834308ae 0x165421185b28b9f 0x164c25e8a9c8e1b 0x217c3a086890876) (w 0xe6c66e44bd8e72 0x22c283836c928b 0x3407f887e8a0f 0x254615d813c90ff)))) (q (q (q (w 0x2e3a4c0c4171a01 0x109c44549a789aa 0xe4410e853a935b 0x876081831b029a) (w 0x11f229dc11b1879 0x1fbc41085f3082e 0x184a501c7ff00ce 0x208450185d9025e)) (q (w 0x280e3ff80670fde 0x105451ac5f31731 0x2f22501ca03146f 0x28ee2be8345174e) (w 0x170a501ca031041 0x2adc3a44a3f856a 0x75c1264a4782ae 0x225432e41d783a2))) (q (q (w 0xa2c3d54895877e 0x2a366eb83f894eb 0x54c23f83b10eb1 0x379c19b4a9d82a2) (w 0x2bd636281b6956f 0x382587c5810929 0x21b463d4b178512 0x379a436c3bf0cba)) (q (w 0x210c549842706e6 0x226c42c869f07be 0xefc31a86330c72 0x1b42213c30d098a) (w 0x379a4ecc3bf13b2 0x210c2118b2f88b2 0x1a6444d885910f6 0xe9a59ac3bf0d36)))))))) (q (q (q (q (q (q (w 0x339467d85d30a2a 0x1bec39f8d1b10f6 0x1b2c4a1861b1136 0xefc1fc86cf0d8e) (w 0x2cba1d3c30d098a 0x2a4c1d385d388ae 0x3d418684c5166a 0x276417b886d01ee)) (q (w 0x15fc67b43a781ba 0x352c1d388411752 0x183c35b86dd0b16 0x109c4ec82f919a2) (w 0x21b407980f501ee 0x11843f1882f1046 0x10544048a75035e 0xe9e20b87f901ba))) (q (q (w 0x2ea42d18a9d1a79 0x226c4f244278bda 0x454551863502ea 0x131c11a84270d6f) (w 0x1cc3b289351072 0x109e24384cb14ea 0xe345f188f71a79 0x6ac02b805b096e)) (q (w 0x132c6078c9b18fe 0x3741d38427090e 0x105440483bf162e 0x12aa213c4170ff2) (w 0x109e21389e58bee 0x257425b82830e15 0x25761d585f70a52 0x257448e81670609)))) (q (q (q (w 0x109c1a283ab0132 0x105c3c781530eb2 0x2c5c1d384870996 0x57447d442782a2) (w 0x2cf40fa818f0066 0x226c1ef82f512d6 0xe9c21381150c6a 0xefc53a8073035e)) (q (w 0x37413284151012 0xe9e20b87f9162e 0x29043ac815f14c5 0xbf424b4427861a) (w 0x73464c818f0a22 0x109c41184cb0f32 0x98c13c827b0d62 0x150c03981af0b06))) (q (q (w 0x34141448a75046a 0x6ac3cc495d874e 0x2872520c4cb19d6 0xb0423d87690726) (w 0x29044118515084e 0x257433b815d0d62 0x8d4263854300e6 0x109e6828a75074e)) (q (w 0x25ec21389811081 0x317446d4427874e 0x109c671880892bb 0xc6c6b78900884f) (w 0x310c5d94a1d9872 0xc5c0428a1d0d62 0x4145e6840d18d6 0x1e3c0a881530eb2))))) (q (q (q (q (w 0x1614554478f874e 0xb7c160810516fe 0x4540c8863b0d0e 0xa24466878f0ca6) (w 0x1fe453a823500e6 0xa24466478f884e 0x132c4218822943b 0x160c43d86b711be)) (q (w 0x8d426387e303f6 0x216431a889b077e 0x45431c87150c66 0x1e3c4048a7500e6) (w 0x118421387f9143a 0x1ade2f68ba883f7 0x276407a80f71ac9 0x131c63b886d0d4a))) (q (q (w 0x23dc48a4a6380e6 0x16e410a8b7918fe 0x9ec13c87991386 0x210453188230996) (w 0x160c12d87c30d6e 0x150c53a882f0afe 0x1fe450e878f1012 0x7ec0a98759084e)) (q (w 0x25546074279874e 0x1e6413f85b911ef 0x132c2438ceb1482 0x208c5318b169483) (w 0x29d441788411482 0x28743c788090a86 0x54c3ac84270ff2 0x7ee13c83a703f6)))) (q (q (q (w 0x7ec2f68b8519ed 0xe9c53a81af04f2 0x21ec46f884e83f7 0x18e444d88590e2a) (w 0x233463d86350c66 0x7ec07982890f86 0x109c3fc878f1012 0x29d43f184c7046a)) (q (w 0x1f2460241fb88c2 0x11841d381fb1072 0x9e62618a4483f7 0x18cc31e86f1038d) (w 0x109e1ca846e874f 0xcac1ef475988a6 0x1b9444d885913d6 0xcae1df87590dce))) (q (q (w 0x1b0a3acc1fb1079 0x4523c7ccd1158a 0x1d6440b83a70656 0x205c2298e0c8657) (w 0x2b3a3e1c83d0eb2 0x20f23e4c5a3023e 0x168c2ef484f962e 0x2efc3e1882293d7)) (q (w 0x205c466815710da 0x1eac42782650eb2 0x29060bd86108f87 0x210419584331bcd) (w 0x226c58583df10f6 0x45407a80f70c6a 0x23343e1815700e6 0xf5c1fa882f0832)))))) (q (q (q (q (q (w 0x20f43ac8817077e 0x13543d5884f04ca 0x1f5c411432b907a 0x1eac41e84cb0f87) (w 0x1d6440b832b1072 0x208a43dc83d162e 0xc1c18681911376 0x20e411a8e190ca6)) (q (w 0x205c0ab887b0656 0x20f450e87ab0eb2 0x3dc0318ae88657 0xa2c41e4759832e) (w 0xf3c606432b8656 0xf041e18de690f7 0x1ad250ec3e307ba 0x1982522c437087e))) (q (q (w 0x1cc4254a638782 0x18c02486f49097 0x12606d8d7919a2 0x1241ee878f1b69) (w 0x2ae465482070416 0x55c1a1866b1186 0x1262268451077e 0x16bc2f585911751)) (q (w 0xd6c3df87c10f8a 0x2bb4537877d08a6 0x226c46986e70e62 0xcac1df89e702ae) (w 0x18e3d987b51b2e 0x81c0398cc70361 0x19143318ab91952 0x196454086f517ba)))) (q (q (q (w 0x1ebc3dd86890c7a 0x2a0c1df83dd02ae 0x1ed46cb87b30656 0x2b8452387be8363) (w 0xd0c67a8cd10f72 0x114422687c10f8a 0x1b3c3788aed08a6 0x55c3d787bb0362)) (q (w 0xf7406d80d500c6 0x1ed41df8d970656 0x36bc57641b18f66 0x1cc431e88a30dea) (w 0x35406d81b10e66 0x55c3d787bb07ba 0x1ed46cb832b077e 0x43a0d8c0630f66))) (q (q (w 0x11341fb83431af2 0x2bb4541804908a2 0x1b9c3988a810dea 0x226c46986890c7a) (w 0xcac03181b10d86 0x1ebc3dd87b31b2e 0x452024c7b502ae 0x832031c10f1796)) (q (w 0x38442b141b188a6 0xf5c21d80488c8b 0x1df60ab8a6e8093 0x129628c81950949) (w 0x146621d8b890f65 0x300a3c7c2d30bc1 0xe344af805b00b2 0xf5c20b847b15ae))))) (q (w 0x243c56b495f8122 0x105c4af847b0a6e 0x257e17f83f28a6f 0x1a0c49089fd0c81) (w 0x1e5411a82df11ca 0x29be07087af0516 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,25389877416324768745963524),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,4169401036213244305413),(19,1121523314164293729),(31,812187197062890234389511913540),(33,153934245396487),(36,64684172740252481725300777),(37,62870636630570120693031052),(39,8486358055704008507529),(41,1892533),(46,77380440005868694546333856),(49,123622995624126564679286804),(51,16979255381),(54,468396903650983953),(61,11275468937),(62,131953274978448),(80,8080394564897625735302),(95,108312969494662),(96,155035032051733),(97,1531274456545288211),(100,1139528367697362984),(101,8301967175058919096456),(102,117661972979867),(107,132506990731428),(111,139103724535895),(112,136901278269492),(113,131953543258246),(115,631421964108098484032452575364),(119,139104865665236),(140,9371909852130196578344),(144,118211594469523),(153,77077839562028819506577558),(159,139649050722388),(160,4612122896730717061128),(170,153938137628689),(177,51177427936563469212387987540404125700),(178,436899745416683537),(179,7674732831760427630725),(180,4612122914324513988628),(181,307041169708493863709477290050),(183,1966243),(184,1139510223473844372),(185,140202162405542),(190,1315075283132653572),(191,1315079681447600132),(199,810742502202318980),(204,32038674249289998237229062),(205,1324114368627269638),(214,1035923583082487942),(216,14093884498192760496175),(221,11363748326797423681556),(222,972895731106242695),(225,8892393620046341374120),(226,122113314269304002955354144),(227,124834577955048838641868832),(228,562209611018714181106150147724362377256964),(229,4649088471611044479025),(231,64080337249461892902092932),(233,122113314269300151577550880),(234,175929444237329),(235,131953946140840),(236,5050889511737347474504205778952244),(237,102266259734690),(239,1387137825576951828),(240,136905171460222),(242,1035951623850614847),(246,105016045478050),(249,7637744768020833730696),(253,138555177050236),(262,1720444885033271343),(263,123709488275589),(264,61150491971345420812094143837891797000),(265,594274089346039146732810502280),(266,127558852419759),(269,314474553079800153585719427120),(270,5152326320067548934869958744195207),(275,120409275236502),(278,13577312604387119833129),(293,1121523314164293758),(295,140204713124028),(296,1139547611097104552),(297,631421964108098477984668860548),(300,7896134317234468421782),(302,122113314269304002955411488),(307,77380439978837199902269574),(308,1072087508048020365558646218760),(314,911196412728114770315634802768),(316,111225861386506744732450857),(318,279807698175895012607363776544),(323,1842034377115516977),(326,153934379515921),(329,1261100264304328724),(330,9297969755651279323276),(332,76776087835077566113726638),(333,124258908332187),(334,14020088513050473570349),(335,9445849976108850348048),(344,92369110876200),(345,8707908162163903733966),(346,139100905914530),(348,1148544913740783751),(355,119687567288493311217205314),(357,140200551743650),(358,140200283209878),(360,876630),(369,80273342496835),(372,1540300898059345987),(374,887298196832829572),(375,732933046702085125956226564104),(376,118761551593651),(377,124804368744580),(381,1459212463857246212),(386,116561924366468),(391,51682885238791),(395,118209044037777),(400,126458200178887),(401,175932665479228),(402,126457663250566),(403,126458401448087),(405,138546787311701),(407,4169401060402500206612),(408,1585336894333091919),(417,15053020595190753755202),(419,923326993851793540),(421,80273342496881),(423,1044959372659425413),(424,986377388634980484),(425,65894242622850078675615876),(431,170158465513742812990282433599215405383720),(436,136904701485197),(437,15385147559110341468186),(445,115465033918169381509677135),(446,1860056472676393039),(447,13577312602189103489072),(448,1842030525603495980),(449,128452427041132916653998094),(452,1080962877890568244),(454,1013430322749120654),(460,7748766872050630666602952947908646),(467,10367642179909597126688),(483,188022797295635),(489,1017933924859789459),(490,981902380739747986),(492,111530048443982943120760884),(509,1540300897656692758),(512,8892371094902989766861),(513,9408884439714182652111),(517,136903627808966),(530,116561924366501),(531,1585320401457242144),(533,63144820480369490933441471402446651424),(534,38386863039906499495591956),(536,16779010258),(546,1567320846489067604),(547,140203303690415),(549,1044962122311327879),(558,311992929976338370547801489474),(559,311992929939422362203222278210),(564,841831266642862133021472489478),(569,1121528813534683332),(578,11363433067675876753413),(580,11806479219254102499369),(581,15436669071),(582,5050891985501732191076794517225604),(583,436896997912608790),(584,8744644003431160627348),(594,108203030288100962167283753),(597,140753663434897),(598,58488567378209363114481932416573603872),(599,7464738912276737913785954532229161),(600,972895731307806868),(601,4416064839657761695187001122425816376834392096),(606,7769064136935196492451317774123070),(617,1153045214162034837),(623,874060930009149370561939095604),(627,8855419053362740609158),(628,1720480069539602523),(629,1387177408666705956),(630,25692699239116721896062996),(631,38388006967746292936572976),(636,1639371844329504812),(637,4575283464424686731308),(643,1085481873164501165),(647,119861063303365),(648,1135039063399170220),(652,7932910668354020941876),(658,13503521126143398363182),(661,616558219273958838063055224884),(663,140754603090095),(665,16980148387),(667,616562149500596411094698696756),(669,1013392389396635790),(670,13208440776058034995287),(671,1144046262788145326),(672,5192925804921273141655914981753006),(675,8195039380925048233427537897537589),(679,1139506374109200529),(680,11843318662559812943920),(686,136349844816004),(687,38386863039906499495460884),(691,77380144848943670346965168),(692,114859317102682050759401492),(700,1860053722890649650),(715,1711436584052031547),(722,17114710203),(724,1144052860663316666),(732,1013423728363749521),(733,124830151204883445431672919),(734,14497259667),(735,1121514519010779269),(743,67798375979969928268801065987965812802),(745,314468810017979611403778146310),(748,1139547610023633044),(755,140204713058509),(769,1751936540138848260),(770,3481897),(771,10920981455571303841809),(772,113260906021007),(773,594278926303732231058777817224),(774,277330607474187983474303238160),(775,1823994134176776196),(776,1842008532686258180),(777,1139547610023633084),(778,137454121820307),(779,117110606135443),(780,4612100396326377136148),(781,3547445),(782,1769972931565568044),(783,1076479072627450006),(785,3318031),(787,3481873),(788,3547409),(789,1477242805553758249),(790,120409275236494),(791,3173137230899041058820),(792,10293760624173689438274),(795,7674638263316085088398),(797,3514649),(798,3547417),(799,3318043),(800,6004286523258812190196095779151904),(801,3252517),(802,633898146676459638312450556072),(803,3350821),(804,1387199400644091954),(805,1769950940997263366),(806,3350823),(809,4169180355983011217428),(810,15570935971),(812,3547433),(813,262472305979671137239970709570),(814,1540287703248683030),(815,15385147558008749203476),(816,307043285808320561773151920194),(817,1819512527466643500),(818,140754468946101),(819,8194407948684001405658753210286112),(821,14942340130748496445506),(823,959364587232329875),(824,1787965337157812228),(825,77682819007700592556933288),(827,1745043),(828,3187007),(829,31434358922440823179313160),(830,9335137996365679403184),(836,3547457),(837,3252549),(839,3285317),(840,3318085),(841,3318087),(843,3318109),(846,12138466567739165966416),(847,3481929),(848,1333122667527872550),(850,572019281996005463),(851,124826092304153396034289690),(852,2941225),(853,80273342496875),(854,756685010740740136),(855,131951194325124),(856,1134987379439861884),(857,1040450275608510671),(858,2271892347914856037619194541916176),(859,140204511797473),(861,1333127615330197542),(862,2150190453584585897409895756611588),(864,38386973855493775927328800),(866,2810153),(868,68725986992181),(870,1544804499364626526),(872,1477237308465381417),(873,963850593599782998),(875,17114833145),(877,1035908187637710950),(880,1008886589873487968),(886,3837283093786830995464),(887,810728206269186100),(889,887271256247050257),(890,1261055727171272711),(892,3449191),(893,3481959),(896,33853944816841031409844268),(901,94568872853649),(902,1711436584253612092),(906,3481969),(907,51177427936563469212387987541813526534),(910,1148557009912398040),(911,136354073264332),(912,132506655056079),(913,4169401061503286976544),(914,1035926876180766772),(916,3579082725447983874068),(917,6936846556150277352341345514569732),(922,3137845),(923,8855473082259450224692),(929,508963937195294737),(932,193521630584924),(940,31435871731099101322018823),(942,123709488275604),(944,138554573168781),(946,1148554810352263394),(947,3813600310836321025920709897248486133677998084),(948,15237582624166085582910),(949,911158024905830677678376951847),(950,136903627808918),(952,1387141674135879699),(954,136903627808789),(956,140204511453359),(957,139104932864213),(958,1585335794821406800),(959,138003005079700),(960,68010010399119578173063300),(961,3394583752916426981384),(962,15053034108739421585474),(963,1445712658212134948),(964,137452779569299),(966,37480722203628425615786028),(967,17181958382),(968,92368641335345),(972,75264487748621270187884710),(978,14093884496543895789647),(984,15384967400829514850324),(990,9187559539623599022132),(993,623991297609760990096718733353),(996,9408920467960975835296),(998,13577880060690827116592),(1000,1720444883154198590),(1002,140204713058466),(1003,4169428084752130678825),(1004,1130522268155822230),(1006,1148517422460141730),(1008,136349240836228),(1010,8377269068686498840691419730460694),(1012,8762315419703491873508791253598240),(1017,9335034403677772824780),(1025,1540298698364862486),(1032,4169459613797343346729),(1038,16980435107),(1044,106397573658627413568126984),(1046,1261055727171174407),(1048,210015244632123),(1050,118211594076231),(1057,1540287703718486098),(1058,12618036870511105556559),(1059,139105000063037),(1060,4169401061502011834388),(1061,3579091739244912443412),(1062,1720444885033271358),(1063,16912449588),(1064,14021056788619625930829),(1065,3579091732647842676758),(1066,3468379737510031573000),(1067,1387155418501259314),(1068,3383639),(1069,2810185),(1070,31133308234813112372609032),(1071,3416445),(1072,4612194978516762591264),(1073,13208364209916567248966),(1074,1071984270166614182),(1075,14093884496544566927422),(1076,140754603065555),(1077,140754468946161),(1078,3800421139084550152214),(1079,4649056922773817270316),(1080,28412966764657727915606036),(1081,2213848007115335188500),(1082,138003206545556),(1083,628946386297930151885222052014),(1084,140204713017569),(1085,14698602694),(1086,3383679),(1087,1035946125889749139),(1088,314474553079800153584981114928),(1089,140204713124076),(1090,1067469668241768532),(1091,4685981958660562739248),(1092,209460992016416),(1093,262472306053458114634320543810),(1094,1062963875027648657),(1095,38387564200843730399445000),(1096,38387896273767753061204000),(1097,1724931989905735712),(1098,3800421139085556629524),(1099,3121461),(1100,1616848897383784530),(1101,3416405),(1102,29319919527918515347783700),(1103,29319919527919614859722784),(1104,2576168111189560932868859259240518),(1105,3514721),(1106,120409141018772),(1107,1445708813008764960),(1108,124825428261902437403082761),(1109,228700566224904),(1110,1013428677307007121),(1111,9445881515600095199382),(1112,16779010261),(1113,1148557009912430780),(1114,3137857),(1115,140752589619345),(1116,14056914437307206746182),(1117,945882303675396962261567692846),(1118,3137905),(1119,8486011239495138730032),(1120,140754468872380),(1121,262470492037476332793191841836),(1122,3416373),(1123,1153060609002676412),(1124,131406002446487),(1125,762596756419350460650466983942),(1126,1135006070466060309),(1127,29319845709414273399390228),(1128,210560637861920),(1129,3514709),(1130,7261637493191042538686624377397346),(1131,3383655),(1132,1441214007192395808),(1133,99143871166979901547937796),(1134,139102919475354),(1135,7464233777429549249599166499799088),(1136,120407261888654),(1137,138000454697110),(1138,38388006967746290587664416),(1139,87970930647182),(1140,1715904446934171668),(1141,37783433282875301464145940),(1142,127558517137613),(1143,8855482114753982767310),(1144,226503556562976),(1145,4686035995257343541280),(1146,257509664014224383754369138696),(1147,628946084066479763373568934022),(1148,981903480318476494),(1149,9297969753452591710356),(1150,102770058275970783923052564),(1151,104463940632721),(1152,7674566190327542120583),(1153,13577871053491303743529),(1154,3837283093786831011848),(1155,3449175),(1156,1724930340168548422),(1157,9298240007364391731348),(1158,3449161),(1159,120411020501140),(1160,31435650392705809076453384),(1161,31435650401713008331194376),(1162,1013422079700615318),(1163,140754603188462),(1164,9445872506202890715286),(1165,16779010263),(1166,9298240004618700030148),(1167,175930249420817),(1168,3449129),(1169,1139548160853377249),(1170,140752589553697),(1171,1080977173958058118),(1172,37783433305411993916112928),(1173,37783433305410893599178784),(1174,76171182117836391251017861),(1175,12618144956902162448454),(1176,1337626268631859208),(1177,2793801),(1178,140204444541135),(1179,16980336855),(1180,1139538264241840292),(1181,38387896215219308503482400),(1182,137454121795771),(1183,124259512541371),(1184,3121495),(1185,3514711),(1186,1585320400853245984),(1187,3023129),(1188,140204444623064),(1189,127558515990565),(1190,92370050818182),(1191,1711437685778513980),(1192,1139510222265680012),(1193,1585329197751713824),(1194,117661570228358),(1195,2287666510258040471572),(1196,1585329197751697440),(1197,4169234399178136928264),(1198,6652887866915944311476880993730564),(1199,972894631258914949),(1200,1153058409375523029),(1201,1148555905367113890),(1202,4612235516959716245536),(1203,4612235516959112167456),(1204,1711436586065731629),(1205,136904701411492),(1206,16980336853),(1207,16644177929),(1208,118761551200325),(1209,3514697),(1210,2695465),(1211,17181712592),(1212,72845455256526777146785932),(1213,14497259653),(1214,124825649627337670324174870),(1215,270242368068960276),(1216,140204444491989),(1217,68725651447861),(1218,1783483730447679532),(1219,137451705696443),(1220,75868175800576053846638739),(1221,136900472373288),(1222,435582533303409925842092692377595275452448),(1223,62126433665041),(1224,1017933926738911410),(1225,12101573076290661130248),(1226,8892267488468502978696),(1227,14093884496544566927454),(1228,14020088513049064480837),(1229,277331515939624790701357154348),(1230,1035948325315731662),(1231,12101573072442370629640),(1232,1477242806694625321),(1233,314474553079809160784370073648),(1234,12618144956902162350131),(1235,136905372737751),(1236,14429888659),(1237,6641584539998488272936),(1238,56494339993990114379708428226505752596),(1239,14610298737421724516418),(1240,103915996954786),(1241,2213847999418753777672),(1242,1044959372861153413),(1243,34155733486833225215246344),(1244,1589827848435712068),(1245,127558852591782),(1246,38388006895682650913603616),(1247,140754468642997),(1248,17114554578),(1249,136904701427878),(1250,138001461329943),(1251,137454121795751),(1252,102770058244436240212721684),(1253,31435465893740974772355080),(1254,1387155418031472676),(1255,2695449),(1256,11275468809),(1257,8707709976289488437393),(1258,34156213174254881468891177),(1259,1000345016164209719624771862536),(1260,3800421139085556785172),(1261,139104999669933),(1262,3579082725447983857672),(1263,1720444882952634419),(1264,1139538264241578148),(1265,4685981958110806417416),(1266,136905372737681),(1267,1531277205324841037),(1268,218257487446025),(1269,140754602909886),(1270,153934379614228),(1271,1265559329550417942),(1272,14020088513048997437500),(1273,14021056788617746849869),(1274,140754603188397),(1275,139104932995288),(1276,17114808558),(1277,594281344893407867997734977670),(1278,3449113),(1279,2629913),(1280,120411020517574),(1281,139103657795686),(1282,153935184920581),(1283,118761685950614),(1284,1261037034869424133),(1285,87970863480893),(1286,129757539246117),(1287,1121524412400402484),(1288,1144046262788087982),(1289,1017921279536398484),(1290,314470321470415540720478142508),(1291,1261054628464951318),(1292,130857454854319),(1293,1153060609539842216),(1294,102762605791365006471888902),(1295,13208422760010325221446),(1296,959370085461532805),(1297,123709488275606),(1298,9334836222201068519572),(1299,140204713058492),(1300,841827035181132546334219354116),(1301,8855473099851636269140),(1302,1080981565830127687),(1303,1044962122310688903),(1304,1477288986652835848),(1305,1477242804748230673),(1306,139104932864216),(1307,139104932864215),(1308,13208364209916567281702),(1309,1130529964804464845),(1310,4685968442362444513312),(1311,1139548160517324962),(1312,123615100264526885496700934),(1313,1387141674538803220),(1314,20771459326487225480858085001590751248),(1315,508960090381164566),(1316,72846082459336082153635976),(1317,846767450393575557),(1318,1080961229026295973),(1319,314470019275912684102266372134),(1320,1720444885033402430),(1321,1153061708514033826),(1322,138004548583588),(1323,76171182117824295482138788),(1324,1153061704017739938),(1325,9408979025202364735701),(1326,123314344747336099095494722),(1327,4685909893919564873760),(1328,12987079838376621940768),(1329,2515298597341762042042911885500482),(1330,13208440776058102145091),(1331,9187446939736102576260),(1332,981897982156251301),(1333,1878069772278399029),(1334,153934379614230),(1335,616548545911983984525661601824),(1336,208924121587772),(1337,10920940922624901677063),(1338,138555176222760),(1339,136353871487108),(1340,14094753694022032130095),(1341,532378596029967665388033671176),(1342,103366241058964),(1343,11807303344999421444116),(1344,14020966716625668907040),(1345,208915598639163),(1346,886471457437845056170932953120),(1347,140204712927394),(1348,169876023050248),(1349,210015244607582),(1350,103372345095982698602315815),(1351,118211795779732),(1352,34156213156237184156172336),(1353,1477237857751449641),(1354,140754468945981),(1355,115465402853049207104331808),(1356,1441221708136013856),(1357,140754468323490),(1359,118211795386437),(1360,31433842382078812067364872),(1361,31433842382078812738453512),(1362,115465402853036562720612384),(1363,118211795779765),(1364,118210252128422),(1365,118761685434439),(1366,1720444884026376251),(1367,8892262985418631422092),(1368,1085494518219399313),(1369,140203907621009),(1370,1139515171947372722),(1371,54500498020118270004719266001252843526),(1372,1819512527466668073),(1373,1085495069049110703),(1374,118211795796118),(1375,108202698242201285109817351),(1376,279256164393467924),(1377,97868280283286),(1379,1139540459775164578),(1380,5571385128606559895560),(1381,13245230641827243393032),(1382,1445725307562344510),(1384,118761684787223),(1385,1153045213557817489),(1386,7674638256168252850309),(1387,8302016732799110881332),(1388,77380144848956864553394321),(1389,1477290092405784584),(1390,8892344073304956895284),(1391,139104932995260),(1393,122408425186410819356295234),(1394,119688342092277903713206338),(1395,136903627808916),(1397,9408965495159814340742),(1398,12987070831177568526368),(1399,131956831748201),(1400,3579091732647238598664),(1401,8560329699925943435414),(1402,12654934835317029781512),(1403,1860091657988292718),(1404,1080995317645164735),(1405,8523368657781697724548),(1406,1720444885033402462),(1407,923341288442593425),(1408,140754603188386),(1409,7674638264415596716172),(1410,8892267488468502978700),(1411,1441221702901375008),(1412,6493974569610130817159),(1413,1148554810352271576),(1414,1144046262788169902),(1415,129757943062692),(1416,118761685925959),(1417,1477290084553752584),(1418,572019281995890755),(1419,16711122996),(1420,21103786607845173868544266300253782048),(1421,9408961004756541432034),(1422,1711436586065690677),(1423,193520556818449),(1424,8892168410377017901201),(1425,38387564200843728251920392),(1426,14130701413602044952663),(1427,37782510954696409440813088),(1428,139648111247486),(1429,118761685434515),(1430,792713258540826760),(1432,279807698175895011507852148768),(1433,6198786132583686111272),(1435,139104932995240),(1436,9187550532977523703905),(1437,139104999555234),(1438,136905037242564),(1439,92369111253032),(1440,1153060606586691772),(1441,815243901531111464),(1442,136904701427847),(1443,1540287703718486038),(1444,136905171460193),(1445,14093884491595489370191),(1446,6937396238404495535046661872738312),(1447,4685981958110806671377),(1449,137454457340082),(1450,136903627808930),(1451,572019281995948049),(1452,1387190602873348132),(1453,124826276857169123924820030),(1454,123709555343505),(1455,188023401275411),(1456,932349588215693462),(1457,9445881502405955821775),(1458,140204713115744),(1459,1153061708514320574),(1460,8302007724501015724182),(1463,1950091627557437460),(1464,238048294338592),(1465,1080967826297438376),(1466,140204713124002),(1467,9445849982156299468960),(1471,1121520016703504534),(1473,1148554809748234456),(1474,140754200355032),(1475,118761685926023),(1476,118211795648564),(1477,128453054316015210472013865),(1479,1121528813937500375),(1480,1139543212446990500),(1482,126457663250599),(1485,186922681524277),(1486,307041169708493863709275947074),(1487,7674638256168252833927),(1488,9445881521099331387598),(1489,87970997067791),(1490,118211594543239),(1494,136901277679656),(1495,140754200232105),(1496,1121528813467664591),(1497,15101264080),(1498,1657386792662138897),(1499,1135039063399170237),(1500,3813571725788089097428966604677465285943738412),(1501,2695489),(1502,13577312605488242360361),(1504,38387453493361538668937248),(1505,8892253978219376681096),(1506,139104395993269),(1507,13208364209916567371863),(1510,120411020517526),(1511,75264524619575474135564420),(1512,8560239617486827618436),(1513,140199679279254),(1514,140201893871766),(1515,139104395993276),(1516,17114833137),(1517,98967322140813),(1518,1824004582758588422),(1519,886442144159771054572913311814),(1520,1441220606745362485),(1521,1144046262788145329),(1524,9408924972660920205478),(1525,1153058409375604949),(1526,887308094182588581),(1527,1261037035473600517),(1528,15385147574503235821645),(1529,15237506058024617959431),(1531,38388006954232195318456352),(1532,732948758678933967724783665156),(1534,9445881522748464136354),(1535,13577312605487772336169),(1539,34155991763780351859884040),(1540,129757942677573),(1541,72846599139315178533879943),(1542,14430126278),(1543,76775645027646455489872070),(1547,309519165997544756919495245870),(1548,1044959372592316565),(1549,9408807865323961450646),(1550,1040450275608117380),(1551,14093884498193632993367),(1552,193520556802065),(1554,127558852722851),(1556,1153054010859167904),(1557,9445881515601102069966),(1558,13577312602188096593959),(1559,123709488275652),(1560,61147003104704681136571173945312116802),(1561,314473646385412920766806753312),(1562,1711436586065559597),(1563,1261025489393451015),(1565,6267579042081335271672296522612780),(1567,2576128491667288936085707345477676),(1568,1387155418501308469),(1569,1013429776952729733),(1570,17114833121),(1571,932349587208978577),(1572,124808865546388),(1573,1585320401457225760),(1574,136905171460294),(1575,7859069662060277170216),(1576,1711437685778513973),(1577,1080990362929848399),(1578,12876304794493026664514),(1579,13208337187768711299079),(1584,13577312605488242499632),(1586,1008926177124515936),(1587,774708207088222350),(1588,13208364209916566986790),(1590,140754468831411),(1592,6247145584145743035067464222392326),(1593,1062977068563013765),(1594,1148555359906267298),(1595,4685981958660562739208),(1596,959382182505652357),(1597,1261054628465025046),(1598,108206830817327534534623335),(1600,14093884491596093415511),(1601,127008023134343),(1602,99143871166979902219583558),(1603,14093884498193834369086),(1605,188567720722440),(1606,631425591549703169366551986321),(1607,2515281262251871051044695214489666),(1608,1337602078235050020),(1609,108206830817283553666850899),(1610,1477288986652835881),(1611,116561924366485),(1612,8707908162161353261224),(1613,9187491977934352736390),(1614,1842008535035191302),(1615,1842030525804879918),(1616,15237582618667923464254),(1617,2150190453584401461496005454520324),(1618,2576128492272046993798198600974340),(1620,175928370511920),(1621,1711436585126027349),(1622,1387207095547764772),(1623,1333122667527872548),(1624,4685981958111478079520),(1625,1860043276791988246),(1626,21104030009139818081447655068085469228),(1627,1477237857751433257),(1628,16644177953),(1629,38388006954236044213231703),(1630,1878047778421571637),(1631,314473646385412919117069566022),(1632,1661885442473639977),(1633,122113314269300151577575456),(1634,96725429033764857116467232),(1636,37782769222598398914625544),(1637,4169401060401896128520),(1638,38388006967746290587762736),(1639,118211795386501),(1640,1842020080779714564),(1642,14093884498193834369118),(1644,14647106646730057334788),(1645,72846340961457692071968918),(1648,1144046262788145343),(1649,15101255893),(1650,1819524075560099884),(1651,7600914334117495226512),(1652,14228693133),(1653,1044962119089774742),(1654,140752589553809),(1655,13208422760010325221414),(1656,124826276857169123925016614),(1658,1012738319093439253098075930628),(1659,9408875429213171417238),(1660,1139548160853287093),(1662,10920981455571303825425),(1663,115461750888651257893732446),(1664,140204444491992),(1667,13577312604388730732561),(1668,208915598762037),(1669,17114554581),(1670,1153057859149938773),(1671,17614360255192095367082413534394785831),(1672,124807321796758),(1673,8781695141208057848015),(1675,131956831232041),(1677,1387137825308483604),(1679,89464532510089730620424200),(1680,7305658333200229924999),(1681,1639378441399410732),(1682,1842028325774876678),(1684,1216014784571498502),(1685,104465551376519),(1687,12101532540045590077457),(1688,1153060609002422434),(1689,132506990731460),(1690,76473118397796776538341508),(1691,13577312604388730732585),(1692,1639371844329504829),(1693,981897982156111924),(1695,202863922249760),(1696,12101532525199028715525),(1697,981897982156013608),(1698,16778936483),(1699,7231862348606625349765),(1700,1711436585126035509),(1701,18790645777),(1702,15385147558008749203492),(1703,1819512527668027438),(1704,1008905279020638229),(1705,1139543212446744740),(1706,77380661375804226210627734),(1707,1080962874132307989),(1708,140204511649967),(1709,13208364209916567142451),(1710,1540287703718486023),(1712,12819202210),(1713,626467785914823264191076696196),(1715,127006345150599),(1717,117112082899092),(1721,17282053276058650089243089998113472544),(1723,123155436830816),(1724,1842018981268070406),(1725,14093884496544566591535),(1726,4169401057655667466281),(1727,15680241429891131383856),(1728,11363685274753373192237),(1729,1153054010859184288),(1730,1139543211977072800),(1731,783720904035401878),(1732,13577375657532561621039),(1733,138001461330070),(1734,1315084628981489668),(1735,1477237858623922246),(1737,16644235396),(1738,896320791397974151),(1740,8707908162161353228429),(1743,1035947775090065607),(1744,1384500),(1745,8892375605650314879142),(1746,1117016417277452433),(1747,1589821251701178373),(1748,108203546882508916916019270),(1749,436900846270488596),(1752,3023169),(1753,8781695141208057888974),(1755,34156213156237182008426528),(1756,130870057134768111030108168),(1759,968382232652865668),(1761,76171182117836391183908996),(1762,2576175536713622981926657091674158),(1764,9335169525961855860924),(1766,1010196854899879905402200621122),(1767,262470492369526738817313333252),(1768,77078245453459831821435030),(1769,500916581740729790579666428359038732877872),(1770,2535563671855448907461402672087084),(1771,136904700387367),(1773,8892344070006422151300),(1774,6896712543703496560642099014533140),(1775,9445818456959042035872),(1776,120407261872268),(1778,93098061247583763556368388),(1779,32039855016569794759639046),(1780,7969961802832651796612),(1781,1121528813870391512),(1782,7748497032860723172618638864425054),(1783,572019281996030039),(1784,140754468946125),(1785,851279296895164548),(1786,837764099563708551),(1789,136354877808745),(1791,1044959372592193669),(1792,31435650401707508222795784),(1794,9445818463007429484711),(1795,38388006967746290587762729),(1796,175925887311889),(1797,1540300898462031959),(1799,633898146602654644319360024744),(1800,8707908162161353302184),(1803,2535563672762512274618840083185730),(1804,508960088904769556),(1806,123709555318929),(1807,269902968640626434002379194434),(1810,2150175605558518093897895155974188),(1811,633902378027481723010790113414),(1812,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610774 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29bc0a985370e8d 0x105c23e85ed0f8a 0x4540128002953b 0x1cc65786f50226) (w 0x243449089fd0da2 0xb7c5c286830f72 0xa2c1c48795046a 0x54453787c50bda)) (q (w 0x1ebc1eb8417153a 0x214468743898a86 0x193c35c8457036e 0x1a9415282ad0e4e) (w 0x1ee43928ccd16b6 0x8d444387af0f76 0x6da537c4c701c2 0x1cec32c8907151a))) (q (q (w 0x12ba546c84d0e82 0x1c542e685b10a8a 0x21f442f890d1242 0x19fc34086830d0a) (w 0x164c263823505b6 0x2b6c4b544af81c2 0x32bc0c881751386 0x1cc4868921036e)) (q (w 0xe7417b89ca953b 0x1cec6bd8dc51baa 0x12bc15282ad153a 0x164c4438a6f151a) (w 0xefc07087af0f76 0x1cc26382350f66 0x168c56b847e895f 0x5440a987470d6e)))) (q (q (q (w 0x17b411a868305be 0x1adc16989c49397 0x6dc3dc81910cba 0x272c4838921153a) (w 0x131c03984af0f8a 0x8d41c487b3077e 0x5840254389975a 0xe4c24a8e111b32)) (q (w 0x2ed42a984f10e8e 0x1e5426382350a9a 0x64457a83f88097 0x313425b85c9060e) (w 0x1c4c025851303c2 0xe2424384cb153a 0x1e5403984c7046a 0x105c3d983bf0516))) (q (q (w 0xb042f685e083c3 0x25a461f44af8712 0x12c388885f17e2 0xb1416187370d4a) (w 0x150c3d787bb0b26 0x105c3d9828b0712 0x27160f087b901c2 0x2434657894b0da1)) (q (w 0x252e38d87130cb2 0x12c3e28513095d 0x7843dc894b138a 0xa2c3ca8235098e) (w 0x275427a8c3e895f 0xb1416187370d4a 0x3842a187af0f76 0x15ec35b494b8f72))))) (q (q (q (q (w 0x252c27989d4938b 0x120c4e287c50e6e 0x1e5407083890a86 0x7843dc87250516) (w 0x2fc46e285b083c3 0x305c2a6871110be 0xb0c44386a508ae 0x1ada4a5c593058a)) (q (w 0x163425749cb8afe 0x57c29b41e183c2 0x2d3c4a587470f66 0x130c11a87af0f76) (w 0xe24070828b0f2a 0x12be3dc85430e6e 0x7842578d010f89 0x25541a2891483c3))) (q (q (w 0x313425b81ab0506 0x2a74389804b0a26 0x132c2438235098e 0x78416083f50f2a) (w 0x2c820f0c3890516 0x17dc4bb4389848e 0x366464b813c895f 0x1742ac8d330386)) (q (w 0x121c0ae8977075e 0x17dc1fa84cf17d6 0x17614581e10f7e 0x3cc0ae808d11c1) (w 0x8cc31489050152 0x2a4c3a386a302a6 0x1cc1c983b515ba 0x2363dc84c50e4a)))) (q (q (q (w 0x12ba29bc52d0f1d 0x1e540f087bf011a 0x1ed202ec05d0516 0x2eba046c05d134e) (w 0x78602e87b5082a 0x2e1468081d90f89 0x1743da841503c2 0x1ed20f0c08d0f7e)) (q (w 0x17b43e2805d03b2 0x76604687bf03c2 0x34ec0c5830112d5 0x28645e683191b0e) (w 0x4140ae8c1d189a 0x121c389804b0a26 0x131c0ec84cb153a 0x10543b18795046a))) (q (q (w 0x1743da808d0f7e 0x1464070404b8516 0x227202ec04b0f6e 0x18fc1e0836b0182) (w 0xa941568ce5142a 0x24a449d8bf70dce 0x2442046c59308da 0xe840ab8a4715a2)) (q (w 0x1e5402e87bf00e6 0x12fc02587b70516 0x23ec24b40c189aa 0x2c2c3e241d98b02) (w 0x2a043df898d03c3 0x268457689451506 0x1a2434f86e70e62 0x1b0c35f889b11a6)))))) (q (q (q (q (q (w 0x1034183815700ba 0x2e243d980c1020a 0x12c3db87af0f76 0xdae145879501c2) (w 0x244401384c50f71 0x1d1c6b083a3050a 0x76424b815b0316 0xf6c06882f517a2)) (q (w 0x1604183836b07ba 0x10242068585077a 0x1cc5c487b3020a 0xa2c3ca80c102ae) (w 0x1edc2d5876300ba 0x1efa060c0e10096 0x1b043e28b0b136e 0x1edc06087b502ae))) (q (q (w 0x1efa0ecc0730096 0x212c70c845303c2 0x7641de83ef01a2 0x1243d981570f6a) (w 0x12c3db80e10182 0x19042ab87be83b3 0x18f432c8b49167a 0xc3419484710de2)) (q (w 0x1ebc2c781d90e4a 0x3043da82f502ae 0x1c920ecc04b0f6e 0xc53641e18996) (w 0x55c3d786f5022a 0xdae039804b0f6e 0x78448883a1141d 0x1ed40ab81d9097e)))) (q (q (q (w 0x1cc02587b70182 0x2d3426787b883b3 0xce470c84630f7e 0x216407080490f66) (w 0x45431c869f0c66 0x55c06087b500e6 0x78625f804b0f6e 0xca426782110f7d)) (q (w 0x12fc0f083070e4a 0x1c5430283eb0b02 0xfcc06881150c72 0x1243d982f503b2) (w 0x3043da807301c2 0x2f4402587b702ae 0xbd41f583f301d6 0x30402487b3035e))) (q (q (w 0x2eb402587b701c2 0x1a8c2d68b7083b3 0x8d42638cb71a6e 0x384145879507b2) (w 0x1edc1d081d902ae 0x18ac5d641e18096 0x7844ac86e9121a 0x1edc1d081d902ae)) (q (w 0x6c20f0c7bf0096 0x71a0d8cb07116a 0x71e33f86871146 0x230c3b381791991) (w 0x55c26289130736 0x24bc1e284531aba 0x6c43d787bb02f3 0x2134161885902ae))))) (q (q (q (q (w 0x144c5a487b90f4a 0x164c3da845315fa 0x135458587c510fa 0x304145879503c2) (w 0x1c9402587b701c2 0x21f457e85131692 0x135458587c508a6 0x12c3db80e103c2)) (q (w 0x2d22108c0c10f6a 0x4436887b90a52 0xfb417e86ef0796 0xc1f980190b7a) (w 0x1bd4089811501a2 0x1ebc10886330d32 0x1ecc0f081d902ae 0x38414587950092))) (q (q (w 0x3043da804b0f6e 0x66145879500e6 0x176c280857b0c89 0x126296852f14b2) (w 0x144c5de8a9d0e25 0x131c11a83a11692 0x1edc3b287bc8183 0x137c4a941d98096)) (q (w 0x12c3db845302ae 0x840cd89d683c3 0x55c03181b11532 0x27a45d680010c9a) (w 0xd0c33589af0e56 0x228c1e3846f072a 0x1a2431e8659120e 0x1cec39f8435087a)))) (q (q (q (w 0x144c60f88910e82 0x7843df84cf1672 0x7643e2859308a6 0x3843d787bb0f6a) (w 0x127402587b702ae 0x133c43e8dec8003 0x14ac57687bf0dca 0x1ecc02587b702ae)) (q (w 0x30d4672402181c2 0x164c39c84bd10be 0x5943a340638e0a 0x33940ee82ad062e) (w 0x1d8c57180630b9a 0x1ecc02e87af0f76 0x3842c980190826 0x18e3ca804b0f6e))) (q (q (w 0x1ba443d890d1625 0xe6c17b89451a76 0x1ecc02587b706aa 0x1cc03180190826) (w 0x104c01081570f2a 0x1edc5a485130032 0xa2c39085430096 0x12c3db87c50f7a)) (q (w 0x244a000c1d90002 0x2010c3950612 0xcb44674001890e 0x66e1888d790f06) (w 0x76622683c5113d 0x27a418784631209 0xa0f0ccd10c22 0x24143ac80038036))))))) (q (q (q (q (q (q (w 0x55c03982351c32 0x1ebc5d684c10742 0x8461eb804b0f6e 0x18cc239857b0fc9) (w 0x1314536850f1a76 0xb4c3ca804913d6 0x1edc0ab87630516 0x1efc2f584d50096)) (q (w 0x2b2c5e340498422 0x17745e985130322 0x15ec2c1848302ea 0x11cc03984c50936) (w 0x143c69d879509fe 0xb4c5b389eb0516 0x13542f5804901e6 0x1b42024c2110f7e))) (q (q (w 0x1a641b581150046 0x12c3db81570c66 0xb0c0bc421180e6 0xe5410888591942) (w 0x13140d889131976 0x1ebc3dd879500e6 0x1edc229815701c2 0x1243e2828b0096)) (q (w 0xfd4392841907ae 0x43dc804b0032 0x29642808ad88093 0x13543b185eb0a5e) (w 0xa941568a1482f3 0x113c03185c911e6 0x1d1c0bc87c5011a 0xe6c1d083a30f7e)))) (q (q (q (w 0x1cc26289110726 0x1ebc3dd828b0f2a 0x1ee402587b702ae 0x104c3d9805d0002) (w 0x38400c80490f6a 0x32ac54084f880c7 0x1c1c1a186890e62 0x11a40cd86c311a6)) (q (w 0xc440ab839b0652 0x13e4655408d8616 0x30320bcc7070686 0x35e40bc89e7077a) (w 0x226c42f8a1d1502 0x1df437886e70d12 0xc441838157011a 0x17420987b30616))) (q (q (w 0x38402587b70032 0x12ca046c7bb0f5e 0x287406d80d50ce2 0x1a2444d885f0e2a) (w 0x256437886e70dd6 0xc2c04683a10982 0x1743d980630622 0x1ee402487b50826)) (q (w 0x1ebc3dd81570002 0x64070804b0f6e 0x6604289788003 0x1260ed89631279) (w 0x1802025c105115d 0x814254405d8b3a 0x13d411640638402 0x38617d8332811b))))) (q (q (q (q (w 0x30aa0bcc06b0675 0x43e0419b869a 0x6c61ae89988003 0x2c12102c51504f9) (w 0x25c0ad814b025a 0xecc281836c825b 0x8b602980008423 0x1fe219dcda9132d)) (q (w 0x1aba1b5c8090656 0x5a21ecc0eb01ca 0x156c708416981ba 0x11a606186bc87b7) (w 0x3fe08380ff0d5d 0x12be0d380930441 0x13b2259c43d1969 0xbf428844bd877e))) (q (q (w 0x132c243896b092a 0xdc6ed44cf831e 0x146602d814c89bf 0x9aa295c55105c1) (w 0x1cec30d8907134a 0xf8a297cc1f0e82 0x56c47d45519266 0x230c1ca8daa8ab3)) (q (w 0x156e0ab8b07131a 0x156c2edc2a31881 0x1bc468d894514c2 0x18ec31e88c50d0e) (w 0x55c06e81150c6a 0x2c1c1c0455b80e6 0x1a1c2e78d1b1062 0xe9c1cd88c510fa)))) (q (q (q (w 0x36ac31a86330c76 0x114c0398157022a 0x2c1c6a781d2874f 0x228c62585ce83a7) (w 0x19fc34381c710fa 0x34c307861103a6 0x114c18783a701b2 0x156c3fc84131012)) (q (w 0x173e0ab882f0fc6 0x12741458b850f56 0x2ce428980530002 0x1d9442085430996) (w 0x112c40445dd890e 0x16f406880bf074e 0x1fe415983cb07da 0x144c24e85cf0ab6))) (q (q (w 0x20bc3f185290a86 0x124c24a87651082 0x121c59c85dd0aae 0x1eac02980010996) (w 0x262430a43a78516 0xc1453483e907ca 0xdc05f836301f6 0xf6c29484950ad6)) (q (w 0x121c59c80530516 0xf4c00a45cf8996 0x2c4c8841887a7 0x76c1e982ed0606) (w 0x11842e7850109fe 0x121c59c85291576 0x366409d43d38996 0x10bc4b284f10386)))))) (q (q (q (q (q (w 0xf942878b530b22 0xa1420c82c107d2 0x6ac2258b4500b6 0xaac294846107a6) (w 0x132c2438b390516 0x162c029800102ae 0x21f460f87ea8277 0x2c742c387270796)) (q (w 0x76c2c989910b4e 0x13c4280813f0016 0x2cf44b58bcf08e6 0x2aec3b285130276) (w 0x121c59c828b0a52 0x14c00086c90996 0x28bc02b8b2c8277 0x366405f83630772))) (q (q (w 0x140424984950ad6 0x98413d81db1386 0x11842c5813b04c6 0xa2c1ed85291576) (w 0x14c26584871672 0x1dbc2098c248277 0x426586c90276 0x266a09dc3a700a6)) (q (w 0x29c42d8846f06e2 0x10d421e885f1146 0x26f439c873f05ce 0x164c60f84530a5e) (w 0xfb406889b28387 0x1e7415983cb00e6 0x55c24a81750fd6 0x36fc59580be86e3)))) (q (q (q (w 0x4fc0e183710896 0xdc0ee86c902ae 0x125464c816d02ea 0xa2c5c285570926) (w 0x14a41d382ab0276 0x14c00085430eca 0x132c2438b390a26 0xe8411a852a8277)) (q (w 0x4fe181879b0fea 0x26d20b6c0c10f39 0x1fd20e1c4cb090e 0x70c1b8c79b0182) (w 0x4364813b0516 0x1b241b843a780a6 0x31c21b8c0530002 0x94a1e9c26d01a6))) (q (q (w 0x18543578b451a16 0x175414583a706e2 0x24d426584871672 0x118409d8b850bfa) (w 0x18540e186ae86e3 0x3043d543a7890e 0xa2c1b8883907b7 0x123400a43718276)) (q (w 0x185414c85a3126a 0x133c0e881cd090e 0x162c4f5442f80a6 0x2844073848d85a6) (w 0x10bc3578b45063a 0xa2c20c84cf039a 0x121c59c846100a6 0x39e1b8813b0996))))) (q (q (q (q (w 0x103a267c5111931 0xd1429f8133004e 0x98c1e88ceb1b86 0x104c22580ff0d5e) (w 0x132c2438b3901ce 0x177a013c3710276 0x39e4b182cb0b16 0x1fd2099c4cb088e)) (q (w 0x1fea288c8390d92 0x55c36489670b26 0x2dc288879107b6 0x4cc29f8be3043e) (w 0xdc40b78b390826 0x11841a288ef06d2 0x13c409d84870996 0x6140158b3d0a1a))) (q (q (w 0x4013830112d6 0x6a4073436980a6 0xda44aa84b9181e 0xd141808b3d0a1a) (w 0x4ec0b784cb090e 0x39e013800506e2 0xe3c005848d0a7d 0xda626584871672)) (q (w 0x2da1b8c387076d 0x121c59c837106d2 0x4fa1b4c4610996 0x55c1ed82ab0d92) (w 0x24b459c85130a22 0x2fc145849509e2 0x132c24380e7123a 0x9c00280070276)))) (q (q (q (w 0x122013c0530002 0x2a5429540e7888e 0x4ec0a88d868277 0x4ee1b487910742) (w 0x142c5ed802b149a 0x144c59e896b09e2 0x14c6b1881d1672 0x121c26580270516)) (q (w 0x13c4126813a827f 0xb4018849513c2 0x15f41e8813f017e 0x187c2078d630b16) (w 0x303c0d48283068a 0x207459c85130972 0x112c029828b004e 0x2a018c4cb090e))) (q (q (w 0x32642848d63126e 0xc418c8a11039a 0x9c26584871672 0x322018c0530516) (w 0x7c445940c18182 0x1c7409989e10a16 0xa2c06080310277 0x9c40e84cb090e)) (q (w 0x132c243813a8063 0x156c3d340c1903a 0x14c00087db0516 0x4fe141861e8277) (w 0x1fd4060813b1075 0x14c06f82d10062 0xa2c0b64031804e 0x18544da86ae8183)))))))) (q (q (q (q (q (q (q (w 0x14fc0e68c990b6e 0x258422583c90d66 0x132c029828b0826 0x304402413b890e) (w 0x306029802701be 0xc40608a5b0275 0x9c26584871672 0x17c41458a1a8063)) (q (w 0x9e01380310183 0x2fc13183d116a5 0xc626584870896 0x63c1a2800511ed) (w 0x2cf44b5891d03ea 0x1cb209dc4cb090e 0x8d458e84c7153a 0x204c40b859302db))) (q (q (w 0x7c620a88190f3e 0x5b465785711921 0x426382ab046a 0x9c444b85b082db) (w 0x355c155824d8b26 0xda600087f51076 0x93615580dd0499 0x7ec1b4816d03f5)) (q (w 0x5d40fa818f0b7e 0x14c59e84f112d6 0x1e6c12687ac82db 0x2e142fe81fb02da) (w 0x5d4278800103e2 0x2cf40fa818f0b7e 0x1d3a0b6c96b00a6 0x37426380b70e86)))) (q (q (q (w 0x1e7c40987ed11de 0x85450c821f146e 0x167c1e7893d03b6 0x5bc24385090016) (w 0xac2df8bdb0002 0x14c59e81f5031e 0xc6418384cb12d6 0x1614202828483e3)) (q (w 0x111c02482cb0496 0x121c0f8816d0b8e 0x25ac0fa816f0996 0xa0c2064049967a) (w 0x121c26584b90266 0x374263806c8267 0x1e7c40987ed0e9e 0xe3c05b813f082a))) (q (q (w 0x29340998c0f161a 0x12425c84b50352 0x7d40c785bf0056 0x2cf44b5817517b6) (w 0x5bc0298001090e 0xc04005402b8996 0xac0b78bcd15f6 0x132c25a8319020a)) (q (w 0x24c435d4049890e 0x204c11a8073098e 0xc1c02484150f3e 0x121c25b84b50322) (w 0x12601582f50996 0xaac1e0866104e9 0x226c3d883df07c6 0x131c06e87cf0d36))))) (q (q (q (q (w 0x298a099c8130f3e 0x1ec41ef83e30556 0x64435d86511136 0x18ac19b83070972) (w 0x131c54e87130266 0x1fb411a80dd00e6 0x104c3e7879f1026 0x4ce2658487082a)) (q (w 0x7343ec85d51421 0x121c24a8c990062 0xc65c280530996 0x284209fcbcd18c9) (w 0x2e0c2678c0f039a 0xc41b3813f0be6 0x144c0998b850c3e 0xac17a81050092))) (q (q (w 0x132c24383f505a2 0xae01380530002 0xe9c2c380cd029d 0x2d1413d827f071e) (w 0x28443cc853f0532 0x133c018c1cd03a2 0x14c26584870be6 0x37c2fe4049970a)) (q (w 0xd9c02440cd8ffa 0x1240188c988093 0x2e1424380cd0be6 0x2c72018c0530996) (w 0x9b427880498ae2 0x5d430d8731092a 0xf7c27686c311a6 0x33615580dd077e)))) (q (q (q (w 0x1a0c1708151044d 0x1fb428784c7153a 0x1ff411a82ab019a 0x175c40b879f1026) (w 0xc438e89350bda 0x14c00084cb090e 0x23244e14031970a 0x4ea018c0310506)) (q (w 0x70c1a483d501ce 0x5bc2658487123a 0x2cf40fa818f000e 0x1ff2073c96b00a6) (w 0x370a099c0df0be6 0x161c1d383d5000e 0xd3426781d10b52 0x6ac13d8955068a))) (q (q (w 0xc425b84b51636 0x2e1409980e705ea 0xc602984cb090e 0x7441ea85a9138d) (w 0xd3418284cf000e 0x105c64d813b068a 0x12dc0d584b500a6 0x16a2073c4870996)) (q (w 0xf942678b5303a2 0x99c09d8345069a 0x9ec20c84cb090e 0x14c01880e70bfa) (w 0x132c25b81ab096a 0x7ec40b40e7890e 0x5b61c58c9a827f 0xa641ea827b16a5)))))) (q (q (q (q (q (w 0x133c6e181d1000e 0x303c0d48345069a 0x14c26584870972 0xd9c2674007882e) (w 0x1c50881cd1932 0x14c26584870276 0x133c1b3813a800f 0x121c50881cd1932)) (q (w 0xf942c341c38996 0x74406682990fda 0xd1448e84cf05ea 0x12e460781a904f6) (w 0x121c07380070386 0x409f80310996 0x10bc357400780a6 0x3343f682fd125a))) (q (q (w 0x4265848705ea 0x1532073c13f00a6 0x13c42638a9d0e26 0x144c5a280e7167a) (w 0x39e409879f046a 0x7d40c7800512a9 0x24d40298b3d12d6 0x1064246850e8353)) (q (w 0x24d401880e70352 0x132c24380071636 0x370c1a4825281cf 0x24d40b6800d000a) (w 0x105c26584871636 0x6a60058dc282db 0x28cc06e81610e95 0x195c31d8973022a)))) (q (q (q (w 0x403984c7036a 0xaac25e41b582a2 0x70e00087f51aae 0x40da80cd0f35) (w 0xd8c0ba847f0386 0x1434249849505ea 0x105c0b785df12c6 0x9fc4f581a90bda)) (q (w 0x17b40b684b90322 0x24d422380e7082e 0xc42658487000e 0x14c013813f0056) (w 0xbbc6eb8336800f 0x1cc65e86510d36 0x39e402879d098e 0x143422389630d6d))) (q (q (w 0xbd459e891d0276 0xaac20b87eb01ce 0x132c24380070ffa 0xc40b780530002) (w 0x1e013813f0056 0x2d0464b815d0279 0xbd467480e70542 0x282c13840e78fd6)) (q (w 0x2a8c3288151118a 0x5d45ed80330372 0x131c073896b1a6a 0x105c3f580dd00e6) (w 0x20143ce87fd046a 0xc400380df0266 0x426584870056 0xee2003c02700a6))))) (q (q (q (q (w 0x125470785290ab2 0xae2438e110ac6 0xa6c0d580cf05d9 0x2aec0ed8cdb04c2) (w 0x14042c5802a8063 0xf941818d770062 0x121c3bb82fd07d2 0x105c02984cb166e)) (q (w 0x1d3c0ad82948057 0x2c7439986891c12 0x13c42808bdb0066 0xac59e896b179e) (w 0x1e7c40c82ab0b26 0x1d940298001082e 0xae59b813f090e 0x1ccc30d8d5104e1))) (q (q (w 0x1fb41558593163a 0x2c72018c0011032 0x57414a40cf912e 0x5d45ed80330062) (w 0x25ac5e784f10a02 0x121c3b28053167a 0xc60158b37027e 0x39e24a84df1c1d)) (q (w 0x2cdc0ae80530529 0x140427f8c9719d2 0x132c02985f701ce 0x3343fe40e7890e) (w 0x39c24387ed0996 0x4fc01882f50056 0x4ce0298001166e 0x125460c85010529)))) (q (q (q (w 0x7ac4a681ce8277 0x54409d8bed006e 0x18d470481150e9e 0x33a43d880730d02) (w 0xaac099844b1aa2 0xbd4073879f0fda 0x4265802b0062 0x2cdc09f848700a6)) (q (w 0xdc6df8afa8057 0x132c2808493092a 0x26446324031890e 0x32640ed84ff04c2) (w 0x2aec02987210062 0x37ac3bb84870996 0x1c2c3a740318056 0xa0c3448e0901cf))) (q (q (w 0x155c58e84b70e66 0x1ddc2438c9909e2 0x14c00082ab0f3e 0xfb461d8b588267) (w 0x4425b83cb0a26 0x1b840d58b45063a 0x3343f682fd0b7a 0x125417a8175006e)) (q (w 0x4cc0ee85010926 0x164c40787cf170a 0x1d9440c80310ffa 0x2cdc09f82ab090e) (w 0x37ac02980010996 0xa2c01380070056 0x288430b834a800f 0x34c66c81e0804f))))))) (q (q (q (q (q (q (w 0x2b8c0e2402b81b2 0x34bc13486a28063 0xe02029c07102b2 0x12413640cd855a) (w 0x4ce1d88d428093 0x26ba09dc3f712b5 0x34c08589e9091e 0x3cc588890482db)) (q (w 0x4f20d4c0730812 0x20a457141ab9362 0xc6425d41b5895a 0x22d442641c38a52) (w 0x74622981cf97c2 0x7861e4841307d5 0xd2a0f5c95f0015 0x7c657385bd01d6))) (q (q (w 0x124210ac00b06a5 0x139a125c58507ce 0xeea126c0150022 0x1449381350102) (w 0x856008821484c3 0x36da133c6891951 0x2c02100c2010412 0x2872104c5f30ee6)) (q (w 0x148c5e042759136 0xa66151895684f7 0x44a14dc6c90fd5 0x36042d842ef93d2) (w 0x164c4b34353855e 0xda617a856886cf 0x33da1b8c5f30b1d 0xe3e00380f31396)))) (q (q (q (w 0x11f423f858d1919 0x225414982f502c2 0x1b3c31e85ed00ce 0xc341df838f07fa) (w 0x2149c0070f42 0xa4c06e838f8512 0xe3405681348527 0x9846a18b3f023e)) (q (w 0xe9e456847b1c3a 0x16043398dff0279 0x17f4082840903e2 0x162c14485890f3a) (w 0x1c3d087ad1bde 0x150c040815b000a 0x25ec3cd41f18f3e 0x162c14480010d92))) (q (q (w 0x1e7c0f885e50f56 0x2abc123829483e3 0x1e6c0758de103d6 0x162c14480010d92) (w 0x1eac3cf808102b6 0x7ae0f887a70be2 0x2f404b8b730279 0x56c01a802d02ce)) (q (w 0x7bc639402d8102 0xafc014813c82cf 0x2040eb81670426 0x2f401483a682cf) (w 0x56c040802d02ce 0xcc52b8138805b 0xec41308927006a 0xa242c4802d0756))))) (q (q (q (q (w 0x7ac2f985f70b16 0xb6040815b000a 0x12642bd85810861 0xd401980c9176e) (w 0x249c130813901d6 0xed41d583b11886 0xd6040815b000a 0x2faa0b3c3b50e89)) (q (w 0x2d5408c41d789aa 0x1d7c0b489290f36 0x66a0b4c7ad0b26 0x143c0f041eb800e) (w 0x1c6f787a083df 0x101c1c5891683e3 0xee60758cce8427 0xeee668802b021d))) (q (q (w 0x4421e0c57d07dd 0x38a21eac06b01b2 0x21431b80b300a2 0x1c3421543db8916) (w 0xfde0758c4e87cf 0x21fec0070f51 0x10ae155840581da 0x1e6a0f0c2fd03c1)) (q (w 0x262c3d581e10d92 0xa2614489aa83c3 0x112e3cd842f8876 0x1e6c246c42f0f55) (w 0x12d61de8d6a8923 0xbf42b444bb8cba 0x231434f8337097e 0x26cc31a8639004a)))) (q (q (q (w 0x33444f480d91412 0x1e8c3cb8343135e 0x211225ec2ab06aa 0x55c25d84bd096a) (w 0x1c3d08b5f061a 0x12ee21a81d8896b 0x26bc66889e91411 0x114421344cb8686)) (q (w 0x26bc26582ee884f 0x1cc431e88a3084e 0x1e5c5af84b50e66 0xc3425d83550f46) (w 0xbbe00387a102ae 0x12d6087816d0225 0x109c25a80f50979 0x216431e885f0dca))) (q (q (w 0x12ec17786cf0d8e 0xd543d18797061a 0xbbe0ab80070f42 0x240225ac79713d1) (w 0x2943a2808702b6 0x12d4163846f0726 0x3d41aa87a30f2e 0x21140e440a580c2)) (q (w 0x9c421a8577003a 0x231442f865f04da 0xaac33f868110b2 0x77c12a89848393) (w 0x12d4378861b04da 0x2f841708203014a 0x55c00387a10392 0x1e5c3d183550556)))))) (q (q (q (q (q (w 0x80c5dc40a581ea 0x2f84170857704aa 0x1a1c1368a7f086a 0x18ec462865f10b2) (w 0x55c15586350c66 0x43c052811483bf 0x3ac07286ad03be 0x1e5c0ab82ef01a2)) (q (w 0xd5400387a10f46 0x80e17e83f2814b 0x1eac4c580a50f39 0x2d0a052c49103c2) (w 0xc6c5a141e18206 0x7845e68d43081a 0x2943d586c90002 0xbbe082876c83c3))) (q (q (w 0x1e6a18dc0eb14cd 0x1e6a0f0c1e105de 0x53225ac42f1a16 0xb4c093c14f024e) (w 0x3ac07286ad013a 0x10bc3cd84b51a86 0x77c21e865e896b 0x1e5c20284bd8c6a)) (q (w 0x1e7400387a10f46 0x344217879b0856 0x78c0678a7e8997 0xc4c00e852e819f) (w 0x339446184b30c1e 0x10f40e482e1019e 0x26f416182c5086a 0x1eb42c9840503a2)))) (q (q (q (w 0x3cc07b80f5096a 0x10ac265810f022a 0x1e5c3ce842f0f36 0x34400387a10f46) (w 0x104c22540cf82ae 0x1eac05280cf03c2 0x7261a6899c819f 0x1d240e8c3a11371)) (q (w 0x78600387a715de 0xd360678ae70921 0x227a12fc25f0001 0x5b442a442b964e) (w 0x77c08a416d90e2 0x2434070442f82ae 0xd0c1ca84270dd2 0x36430186110d1a))) (q (q (w 0x5b407a830f085e 0x55c25d842b087a 0x24a2070c2ab061a 0xeea213c595086a) (w 0xac0ef842f00d6 0x26bc00387a115de 0x10f43cb84350686 0x17ac29b402b8f46)) (q (w 0x342c6a1836f0056 0x23c2015c43b0f36 0x15dc1a941df9942 0x2164462885f1086) (w 0x2cfa1a9c67f0d02 0x2641d6870b15aa 0x88c117874502b6 0x33940ee835305c2))))) (q (q (q (q (w 0x1e8c3cb836f0cd6 0x164c21e84350ebe 0x1e840ef8cb10f4e 0x3cc47f4353800e) (w 0x47c070816d13a2 0x77c16083531a86 0x1e5c01587ad0232 0x10ec21e84350f46)) (q (w 0x1e7400387a1061a 0x1eac1a680a51316 0x386155898a8057 0xae0ab87ab0056) (w 0x4660a581ed0165 0x5b6144890f0f35 0x342c4c582ab02d1 0x11846a1816d0832))) (q (q (w 0x5b62f58b6682d3 0x2bbc18683a106bd 0x1eb4169816d0f4e 0x1e843cb82ab137a) (w 0x2940b4848d000e 0x1eac067802b02ae 0xae4c5834d0f3a 0x2965e68e1d1a85)) (q (w 0x53470e8091124d 0x6aa067c5b90292 0x7b40a240ed81da 0x31c09c812b8256) (w 0x2d401486ad018a 0xa60af875f0172 0x1ab40f680c50291 0x57c3af8901017a)))) (q (q (q (w 0x24403c40c58262 0xa4026812a818f 0x4c40af875f0172 0x2cca014c0c5018e) (w 0x57c057838d11ce 0x1361d583b11a86 0x37cc3c48bb714a9 0x25c5a186ad056a)) (q (w 0xeac02681190122 0x4c401483b50762 0x27aa014c15f0ebe 0x31a41e940af85a6) (w 0xadc00040b98332 0x31e0c38000818b 0x3c208cc2770001 0x3a400040f184ca))) (q (q (w 0x4ae12d800081d3 0x2098c1830001 0x63400041698312 0x61e132828e8307) (w 0xafa0c4c265031d 0x9cc000418d84ca 0x6ae15d8000831f 0x20efc2651355)) (q (w 0x26a400041ed9362 0x9ce53e800084b7 0x94213bc6650001 0x2f14000425184ca) (w 0xa3e4df80008513 0x215bcc790001 0x9946a842bb99f2 0xd4e3ee8000857f))))))))) (q (q (q (q (q (q (q (q (w 0x37a1afc2651aad 0x99414a40df84ca 0xeee13288fa852b 0x2225c2651199) (w 0x5c4000448d93f6 0x38e071800082e3 0x2132c2651215 0x2a9c000449192a2)) (q (w 0x92e12580008967 0x2722000c0ed0001 0x1fba00fc01f003a 0x9c2076c7f7000e) (w 0x3ec36944b582ee 0x36424244cb8202 0x133e3448030890b 0x1762f1805d0bc1))) (q (q (w 0x137e07680670ffd 0xd1a273c51318e9 0x52438f80910236 0x364c3e48c47029a) (w 0x3321a3c16f05a6 0x2e8c16f40cd854a 0x217c02440a98152 0x5746144049918a)) (q (w 0x148e08d86ae89db 0x1e9421e84351335 0x14a62c985b30b62 0x23f2195c0670655) (w 0x347a297c8c51136 0x25d446d453782ee 0x1a44307831114e6 0x1e1a2abc073098a)))) (q (q (q (w 0x34c2ab81d30cce 0x1cc26289b301b2 0x21f442f85288aaf 0x13e2294c67f0d02) (w 0xaac2d98b1d06c2 0x243445181b489f3 0x1c1c27c872d0e62 0x2c1c0e98a990702)) (q (w 0x1cc2ab81770a52 0x1314155859302ae 0x14a654b88c2836b 0xa8415585c51011) (w 0x8e40ac8db68aaf 0x156628a8bbc82b3 0x19ba2adc303056d 0x12940b1425f84be))) (q (q (w 0x9b40bb817b0aea 0x114c578416384e2 0xf341e58214894b 0x16e02d8d94842b) (w 0x16d42d98545143d 0x235c43183f88797 0x114428b831310b2 0x1d141c98b5c8ac7)) (q (w 0x15ae0b088ac8ad3 0xfb22c3c5ef16cd 0x16361f98363042a 0x4622c7c0c70231) (w 0x1d7c5aa45a982d2 0x104c4fb45b78f52 0x7be10981ee8b7f 0x356a109c3a11781))))) (q (q (q (q (w 0x1be4170826d0a92 0x1cec344861b0092 0xc4c4cb87410e72 0x173e28a859308b2) (w 0x128c16283150171 0x1be416e82e10a92 0x1ce439d86890092 0x9542ba85150e82)) (q (w 0x1bdc29e40b984da 0x1c3d080490a93 0x175e3d485b70f3a 0x13cc05c8c810cb5) (w 0x9b42ba85d709ea 0x11841eb87970f46 0x1e842db879d0b9e 0xa7205cc7a9000e))) (q (q (w 0x164c30d8c3b0e66 0x175c6408c16853b 0x15d412a8739058a 0x2e4136865f11e6) (w 0x1e8428a829d0b9e 0x1ea42db879d000e 0x2c3a05cc7a30f2e 0x16ac1f682650776)) (q (w 0xeee3d484170a86 0x13412c827f1a41 0x1d1470e88ad019e 0x3ac05c810102a6) (w 0xe3c1dd80d107ee 0x57423d85430b6e 0x1ea2026c7a9082e 0x15a42a540b9871e)))) (q (q (q (w 0x1cbc344871503aa 0xb1460b85b10e66 0x20c42e68c8108b2 0x16dc3ce8797132e) (w 0x1e8428a8593082e 0x13425f87a9000e 0x3442c6847a84b3 0x1d14136815f115a)) (q (w 0x1c5429e8bb50aea 0x96439d873d0df2 0x13425f80b9053a 0x1e843cb87a30a2a) (w 0x105c2db879d000e 0x273c6a5404d8f52 0xfb417a80d10666 0x274410a830d07d6))) (q (q (w 0x57c1c983af0e8a 0x1e845d8847d08f2 0x105c2db879d000e 0x1343d387a90bee) (w 0x1eb2026c7a901c2 0x1363d4804d1302 0x105c0268a3503f5 0x7c43d6404d8f52)) (q (w 0x1ea43af802b16ea 0x1343cf85b70f3a 0x2e450d87a68173 0x1ea4026879f0056) (w 0x17c46f787a68173 0xac5ba87ad0172 0x1e843af804d0f3e 0x16dc3ce87a9000e)))))) (q (q (q (q (q (w 0x40c7148a00809b 0x3874052847b1a86 0x1d1420a8161115a 0x1a945da879d0f52) (w 0x14542a1849d15de 0x10ec3cf873d0e2a 0x335439c885f129e 0x1ea4070804d0f36)) (q (w 0xe841188a90814b 0x11c20a81990f3e 0x235c678833b11aa 0x15b441887a90f46) (w 0x41416282c1132e 0x2e63ce85150ba2 0x8c413581e70a99 0x348c2a640e18552))) (q (q (w 0x9bc01282d707c2 0x3740708de504da 0xe044c287070c86 0x19b435c870f01c2) (w 0x15bc162838f0172 0x265c2e888310ae2 0xcac3d485150f46 0x30b205cc04d0f36)) (q (w 0x10540cc879f0742 0x33bc25188d5008e 0x14543d1856d0b36 0x162c0de41f18f3a) (w 0x17142be8d8b035a 0x13c416d82a10b86 0x7fc1628d890452 0x379401283de837b)))) (q (q (q (w 0x261432180dd139a 0x235412cc5730aea 0x1e6c195879d0f46 0x30ca135c38f009a) (w 0x10543cf83a102ae 0x9aa13fc79d0f52 0x7c40de827f0bb6 0x1ea428a849d071e)) (q (w 0x1d0430d86890f3a 0x1cec37c87391136 0x1eac05c873d0e2a 0x294026879b0656) (w 0x1e6c19582b0837b 0x11c0cc41f1809a 0x84a135ca4f0946 0x9641c7421382ae))) (q (q (w 0x226c3a0861b0f52 0x1cec37c826b0e72 0x1e6c3d185150172 0x176c1c74259809a) (w 0x9ae3d4804d0f36 0x17142f98ca90f3d 0x8a427882db0542 0xb0413582591b12)) (q (w 0x1a243d481f1037a 0x1cf438a87410c36 0x6f605287ab0172 0x7a41c780dd04e1) (w 0x6f4118854d03ce 0x1d0430d87a90a2a 0x1e6c05c873d0e2a 0x150c57780a5009a))))) (q (q (q (q (w 0xd343cf40a5893a 0xefc42140b9934e 0x1ea459b80b90f3a 0x1e9c026879b120e) (w 0x59c2b041bd814a 0x2c746ea84f1123e 0x1e7c2fb838f03be 0x135401585130a3e)) (q (w 0x1ea42c98afd0586 0x324195820d109a 0x1e6c3cb87a30f3a 0x2e43d44167809a) (w 0x1a0c396873b02ce 0x59e05287a7037a 0x15c415088570355 0x1ea20dec5cb19fe))) (q (q (w 0x2943d38167166e 0x1ea45ba802a814b 0x2943d6875f02cf 0x2e8451d8d4283bf) (w 0x10540cd847916c6 0x12743d4819b934e 0x7c42f687a883e3 0x2943d681df0f3e)) (q (w 0x83606e8d4a83e3 0xaac06e83691979 0xa4c3d4425990be 0x77c3cf81f10f3a) (w 0x1343cd80a50f5a 0x77e2d1891a814b 0x7c604080e90279 0x29605283fd0f41)))) (q (q (q (w 0x4961e7812511b9 0x2722135c3970a95 0x124c24a82f502ea 0x55c295427f81ba) (w 0xac6118838f0552 0x230c16dc1571289 0x152c38c88a30562 0xe8426087970f46)) (q (w 0xe3a158c04d0f36 0xc4416b8bdd0a5e 0x78458c8b310dce 0x13ec52e82f70e92) (w 0x1e5c3d186630702 0xe8428a84c10a86 0xac2d5804d0f36 0x34fc63041e182ae))) (q (q (w 0x55c0f0823103d2 0x1e8428a84c10562 0x78622784550f52 0x31f2158c4151339) (w 0x235c5ad82d78582 0x38743a2434d8a2a 0x350c1a6870f176a 0x13041b783790562)) (q (w 0xd3620a87a10a2a 0x108423d88ad0265 0x1e7c1fa845b02be 0x1d140f1861d0dbe) (w 0x1e8c5da85530a96 0xc8a099c79f082a 0x17cc2e0847d0542 0x321c2e687ab0b22))))))) (q (q (q (q (q (q (w 0x21f438d86890a2a 0x1c3c46b82d70e1e 0x4ca16bc4150a2a 0xd3416b8bb50ad2) (w 0x7843cf87a9082a 0x1e8428a84c1014a 0xac46a1413387fa 0x1d145ae83b10756)) (q (w 0x1c543d48415176a 0x14542608aad0e7a 0x30c20f0c2c30f42 0x1cfc38a88a305b6) (w 0xac2d588310e7a 0xe8422784550f52 0x1e6c3cb81e10f3e 0x1e8428a84c1009a))) (q (q (w 0x8a40ab8db683c3 0x1e8428a84c1058a 0x2ed42b485528563 0x1ea420a82d70452) (w 0x1e7c3d085150982 0xff40f081330562 0x2cdc05c40a5814a 0x11e451d8d9e8173)) (q (w 0x1ea2099c57d080e 0x29605287a70172 0x1d7c05281670f59 0xff42f6819a8173) (w 0x2e43cf80a50f5a 0xa4c3ce40a58f52 0x1ea4015879f0f36 0x2e602680a50192)))) (q (q (q (w 0x59e3a28791169d 0x47c04280290271 0xc1459f8d430e16 0xb445683a71c3a) (w 0x574026875f08fa 0x1c3d081670b16 0x1e7405c87ad0a86 0x294064802b0f3e)) (q (w 0x4d2016c7a9009a 0x47c04281390052 0x2cfc1828d430e16 0x11fc01a83b10756) (w 0x1e843af8167005a 0x2e43d6815d000e 0x1ea4064802b0f3e 0xa602680a50f3a))) (q (q (w 0x83431a88c504b1 0x17dc255838f0e8a 0xcac01487a709aa 0x1ea4015879f0f36) (w 0x2943ce804d0192 0xae4a38bb48053 0x482016c1830231 0xd5c6ee403587a2)) (q (w 0xaac1f3404d87c6 0x145464940a586e6 0x17d40d585c48173 0x4865a388068193) (w 0x74a0b3c3871a25 0x1f820cdcbef0c1e 0x786014807700ea 0x41e08381a71585))))) (q (q (q (q (w 0x145446b887d0731 0x9666d080288453 0x315a149c59513e1 0x95c0bd81630d7a) (w 0x9b4138857504aa 0x21a42044163898a 0xac62f684150502 0xac4140861f15f1)) (q (w 0x202a158c007082a 0x193a16bc7fb00ce 0x11431742298452 0x36403489b285b7) (w 0x9460d782508647 0x2dd2098c1310051 0x133c38d434d8ee6 0xda611a8bbd04fa))) (q (q (w 0x8d426183a11661 0x201428a81570052 0xe1e00387ff0182 0x8d426183a104f9) (w 0x1ffc014851502ae 0x24343154399800e 0x2ef41b4871306ba 0x20041c3839908c6)) (q (w 0x55c01484c30f96 0x1ffc06088050a2a 0xd344054369800e 0x18e21a6c38f06d2) (w 0x194c08a84a11afe 0x8d426180731c32 0x8243fe436982ae 0x18f44f64387869a)))) (q (q (q (w 0x1c3ff82790e36 0x231468d81628733 0x236433f868111ae 0x1c3ff87cb1002) (w 0x13c41cc43a781ba 0xe1c40583a70aae 0x304402823501ba 0xd343fe85f30052)) (q (w 0x9e46d888d8870f 0x824309880b0542 0x201411a80070ffe 0xd343fe80290182) (w 0x1712060c3870fd6 0x105c06084f109a6 0x17cc1c387eb0bb2 0x3061c7834d0ffa))) (q (q (w 0x1c2c3168c430995 0x25c0e6877308fe 0x1d343b98a9b059e 0x17cc060815102a6) (w 0x306145834d0ffa 0x2c8a104c3a51a0d 0x2064406874f046e 0x3440b142379026)) (q (w 0xe1e26c8028869b 0xb84161822b0701 0x8ae5838c9f05ba 0x5340a480910ab9) (w 0x36840958cf68733 0xeee1c78814874f 0x163a1d3c157074e 0x1aba1efc35303da)))))) (q (q (q (q (q (w 0x2a00bc0171566 0x17bc2c384ed13d6 0xd8c15b841a87c3 0xf9e005847d08fe) (w 0x15f41f3853907bd 0x3a400485df0bc2 0xb6074802c87bf 0x310c45683270721)) (q (w 0x7b404f822100fa 0xb600485d5005a 0xd4c0f680c704e5 0x3a4004802d0ef2) (w 0x5441f087c907be 0xbfc624848c805b 0x3a40048bb30836 0xd8c03d803880fb))) (q (q (w 0x3a426e807d0762 0x22409e818f0112 0xe3c141802d0016 0x1f240748da10256) (w 0x40407d801707c2 0x55c1d383bb020a 0x5e169815102a6 0x5a016c3190499)) (q (w 0xcfc22d4017845a 0x1f628280c88073 0x5a42bd84dd13c1 0x73403e8b3b045a) (w 0x170a03ec38f1b42 0x69c1268d8b0a12 0x10144528a2516c2 0x358408081ab01de)))) (q (q (q (w 0x4dc0178522818f 0x6ac071849104e6 0x31c0838d8681c7 0x31e09580e30202) (w 0x1fcc00a80110f01 0x167c281828f0016 0x3242fa8d850afa 0x54403e80c70576)) (q (w 0x1f61c7878b071e 0x3a418b80850269 0x41408f83510142 0x3140f840a184b6) (w 0x4e2063c3990e16 0x7b404280190286 0x3261da82cf1ac2 0x3240f88d93018d))) (q (q (w 0xed409681ec818f 0x31e3ab80c9018e 0x51a064c0910289 0x31a071c14b0502) (w 0x1e2c0a9838f02a2 0x17e449240c7871e 0x31c1c7801700fa 0x47c04880e2825b)) (q (w 0xec4130824d0d5e 0x101433b8ad3025a 0xe3c06385f902a2 0x282096c01700fa) (w 0x47c5bb80e30122 0xec423f40a1871e 0x2b4c0b780a1049a 0x31c00b85f902a2))))) (q (q (q (q (w 0x1d5c096838f00fa 0x55c40a8153071e 0x120c5064017871e 0x2862fa88c680fb) (w 0x1f82063c69b0da1 0x75a071c6af09aa 0x1e2c357812d8bee 0x1954182414385da)) (q (w 0x50c3c586af09aa 0x1c34213414385da 0x1644535869a828b 0xf943698d450da2) (w 0x1e4c2f58b0b12c2 0xb8c355834b036a 0x1b6c0a186e105ea 0x13c45c886b1000e))) (q (q (w 0xbcc35784d5092a 0xa417683d7017e 0x1954182838f0516 0x1f8417686af09aa) (w 0x4c3588533017f 0x51e2f681ea8287 0x360a0a5c1050995 0xd14200418f8bde)) (q (w 0x7ae0af8ad283af 0x21fa0f8cbf10655 0x17bc529427387a2 0xa3e27087008503) (w 0x9a15dc4e11335 0x1144010402782b6 0x176003805c8043 0x2912024c2ab0091)))) (q (q (q (w 0x164c53c42e38876 0x806103820085db 0x7a04ec09d0439 0x8cc029401f81b6) (w 0x81e26d802880a7 0xa210ec2430051 0x135c0144243848a 0xc162668028848b)) (q (w 0xa2193c4d10051 0x924014428b8516 0x8fe11f80288493 0xa211ec23d0051) (w 0x1d4014407780ee 0x6760ce802880eb 0xa20cfc19f0051 0x68c01441a5834a))) (q (q (w 0x6060c080288347 0xa20c2c1850051 0x70401441bf837e 0xa60d080288383) (w 0x6220d0c1af0359 0x6bc03d4189835e 0x6b60d784dc80f7 0x61a03cc1af00f1)) (q (w 0xaac25e4187835e 0xcfe0988496835f 0xe3a1a5c28b0fc1 0x125c0fa834b0312) (w 0x2fc17987e10926 0x7d40c440e381c6 0x12e20fac493092e 0x13540fa434b8346)))))))) (q (q (q (q (q (w 0x54c48f8cc286a3 0x1f841a8828a86c7 0xbce17980bf0d5e 0x1dfa1a8c3cd07e1) (w 0x436068810d1462 0x20412481611491 0x1abc07582608733 0x32c05e80910762)) (q (w 0x306c67340b38166 0x32e0828bd305a6 0x20c10e80770179 0x98620f840c8107) (w 0x17616a853500b9 0x11c4237845514b9 0x90c11f81da85ab 0x37241d08902874f))) (q (q (w 0xcea1ddc815106e 0xfc219dc73f0dfa 0xbfe1e482ff01d6 0xbf424d43cd8fee) (w 0x32b402d43d189fe 0x94c41f8ce1053a 0x36cc4aa8513001a 0x4c441e82ab0696)) (q (w 0x131c2848175030a 0x121c41b8493092e 0x12fc1a4834503ae 0xbf461788071056) (w 0x1d5a1efc4170fbe 0x18ec6a583e1810e 0x34415582710cea 0x31241f2c923107a)))) (q (q (q (w 0x5d409882b30af6 0xebc1e884ff06da 0x20846fd84c5106e 0xd241a284bf07be) (w 0x264a1efc41705fa 0x25f21f3c75712de 0x2440d043eb81e6 0x19640ba8cfc87e3)) (q (w 0xf9c0d686a30936 0x22320d6c7570a86 0x25721fbc3b105fa 0x1a840dc8197004a) (w 0xc34483892116be 0x1dfa012c6d100e6 0x20fc4fc834701d6 0x20842a682790a26))) (q (q (w 0x921fec161106e 0x1c4c1fe4025921a 0x13fc41b8235004a 0xf7c1eb83f709e2) (w 0x30bc40388210fbe 0x8221fbc41705fa 0x208418681ad09e2 0x23a0d6c757100e)) (q (w 0x188c1a880e30076 0xaac33184050112 0x82c050883d123e 0x382416f82a10522) (w 0xddc11981531056 0xdb403f80a70156 0x6b441b83af09fe 0x9434186250e26))))) (q (q (q (q (w 0xfdc3ab81530466 0x1f7c1ef83d700e6 0xbf461788071042 0xf940984089882e) (w 0x126c2bd8c4902ea 0x13fc122836d0566 0xbf41a48345075e 0xf82047c089082e)) (q (w 0x2eec0ea40a18e86 0x21c0d6c75707ce 0x4c618681310556 0x126462480d10141) (w 0x208418683df0262 0x23c41b8089100e 0x105c41e82fd185e 0x1a2431480a88143))) (q (q (w 0x8e448286a301e6 0x1d5c4b783e702a6 0x4c61c984751b4a 0x3d44f489e307c1) (w 0x20ac22c8457135e 0x82e35283550fbe 0x25f434c808707cd 0x21e441f85150416)) (q (w 0x20dc098836d0142 0x201c410830d011e 0x105c1ef82fd185e 0x145c13540a18692) (w 0x165458e82588417 0xa46079870a84d7 0x2164486865d07ce 0xf1413587270e5a)))) (q (w 0x30bc403830d0f16 0x350446d426b882e 0x26bc34589e9022a 0x243438a8b5f0416) (w 0x1cb4397863d10b2 0xd4618687330e4e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7859096690806611869748),(1,18777313042187366711442504163709329414),(3,2040039),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,426017),(12,8892267487368991350926),(13,4169401036213244305413),(15,12545173125540526235653),(16,3837359664329499344904),(18,1042376948950021310359271768105),(19,959370084454809713),(20,11208286248),(21,1265573625080905745),(22,8855477606755704864967),(24,53171695977222787670108087562583580704),(26,14430027923),(28,12913153249393488019533),(31,812187197062890234389511913540),(33,153934245396487),(36,1878069771338424340),(37,1153061708447277246),(38,6896712543703496560643748416192532),(39,8486358055704008507529),(41,31435650284604572666339345),(45,109414159106183),(46,1148549861878792367),(49,13208337187766832341039),(51,16979255381),(54,468396903650983953),(58,79723788034088),(59,79723788017704),(60,75325540171817),(61,9664798761),(62,129749016420389),(65,7674624745369370665000),(68,8486515703133859586089),(70,13577366650331427348521),(71,8892366595151921586381),(78,628946083992620719588618010759),(80,8707899154414826070221),(82,7708107968795214563182757821194272),(84,6491044560912472950654306005164040),(87,17181958363),(89,4868335442275873191920208689856648),(92,886430358055263437780377460819),(95,108311694327940),(96,139104932773974),(97,1531274456545288211),(98,12684992564),(99,1873554075673985065),(100,7010483408622471749767),(101,1148536114426151056),(102,1842040974185308206),(103,72543851184592903635910801),(107,132506990731428),(111,139103723774005),(112,911216960371609822567739047981),(113,9798992004),(115,8264916053228295815184),(116,10000310324),(118,14227914836),(119,139104865665236),(120,954845044417790005),(127,131955824976004),(131,118209446797447),(134,99141178433248495124357141),(140,846774597487591476),(144,12618689956779578343446),(146,139102919516347),(147,104463672189070),(149,1466420),(150,136905372737749),(152,614086269606659751404095995974),(153,77380513756812893360947415),(157,279803164076765046957207191560),(159,138555176222816),(160,4612122896730717061128),(161,89619191332988),(162,14020088499305101885472),(163,1148554810285105371),(165,10134519894),(170,153938137628689),(172,4169459613798484131857),(177,487335527000796358573901588477979444715540),(178,436899745416683537),(179,1044962122311278799),(180,11611185204),(181,307041169708493863709477290050),(182,1148554810352066750),(183,1966243),(184,1139508573870653492),(185,140202162405542),(188,1477237857751433221),(190,1315075283132653572),(191,1315079681447600132),(192,11611185192),(193,11074052148),(194,11074052136),(195,16643432489),(196,774709854475821097),(198,1135011022429847605),(199,1148550411231813792),(204,32038674249289998237229062),(205,53174799220554466331786296191128584198),(206,11745419304),(207,127005338427432),(208,1035923583015108649),(209,15503515688),(210,127004801294376),(212,65289927304954772262821920),(213,16980090932),(214,9150233641035665817660),(215,5699666615676275420161756730138644),(216,1711436586065436741),(218,21104030011616605075762074270835318825),(221,11363748326797423681556),(222,945879286637256277104846946389),(223,11879620648),(224,11074084904),(225,8892375605649576943782),(226,122113314269304002955354144),(227,11843381705806361255968),(228,126458535805143),(229,4649088471611044479025),(231,4686035998008270110773),(232,13023910279977951084612),(233,122113314269300151107788832),(234,175929444237329),(235,1085494518420775117),(236,3579082731498989207584),(237,102266259734690),(239,17114554583),(240,1116972981668618280),(242,1035951623850614847),(245,140752589545617),(246,103915527094324),(247,5192928284428608723548177992163538),(248,1878068120661958733),(249,7637744768020833730696),(250,8560307171478016008233),(253,138555177050236),(256,4169432588349073580064),(257,118761551667348),(258,2576145825548512415943817095938080),(259,136905372803112),(260,1657386792527921169),(261,13577312604388730921039),(262,153937332576273),(263,123709488275589),(264,9335137981520325779596),(265,4685981961959768834110),(266,117112150016204),(269,314474553079800153585719427120),(270,97318390079528),(275,120409275236502),(276,89767428088344877858275366),(277,123624471543818437576171552),(278,1892404),(283,5152326320067880687971881569296392),(286,97318524297256),(287,132503030849576),(289,132503030833192),(290,16175145000),(292,132503030603816),(293,8744716073670656098356),(294,131956026753228),(295,140204713124028),(296,1139547611096064041),(297,631421964108098477984668860548),(300,426024),(301,14429610036),(302,122113314269304002955411488),(303,959349193935314996),(304,9150593985088197279894),(306,9298240007363049455669),(307,238050777481264),(308,1072087508048020365558646218760),(309,2509129235323853643953911973783526412087156776),(313,126458267287699),(314,126034427818946618084982790),(315,140754468945972),(316,111225861386506744732450857),(317,314466089897960461844319952928),(318,279807698175895012607363776544),(319,102770058924569955509379125),(320,1148550411231527074),(323,1842034377115516977),(324,139104395993140),(325,2039848),(326,153934379515921),(327,4132561606655657492524),(328,94568872812567),(329,1711436583985127484),(330,9297933720256385220661),(332,2287662006658413101076),(333,7896161295394677637173),(334,51344007512731205387563696612996251701),(335,9445849976108850348048),(344,9408961005855583166655),(345,8707908162163903733966),(346,139100905914530),(347,959382182505259060),(348,1148544913740783751),(349,33853944744784538091667500),(351,1008859098793811989),(355,119687567288493311217205314),(357,140200551743650),(358,140200283209878),(360,876630),(362,8276094666464844360088008698380320),(363,1144053407936053374),(365,3173159772537013551108),(369,2535578531065224425210870703341584),(372,1540300898059345987),(374,14094753694022233456687),(375,16711868629),(376,118761551593651),(377,80273342496821),(381,1459212463857246212),(383,118211795853445),(386,15638257704),(391,51682885238791),(395,118209044037777),(397,1121514519010754709),(400,126458200178887),(401,2213848002167801380869),(402,126457663250566),(403,132506789404712),(405,8322211925),(407,4169401060402500206612),(408,1585336894333091919),(413,129359748680723983330164806),(415,1044959371517657128),(417,15053020595190753755202),(419,77078171666483534969839748),(421,1044962122311188520),(422,487335527730980436373971169861802125525033),(423,1044959372659425413),(424,4248445785896660108685052469548372248698044448),(425,1148513574035144756),(431,1080925488924762133),(433,122113314269310600025178129),(435,4686036004052832485408),(436,508963389251592212),(437,138552828133500),(440,1139547610493493464),(445,115465033918169381509677135),(446,1860056472676393039),(447,13577312602189103489072),(448,1842030525603495980),(449,128452427041132916653998094),(451,16712015912),(452,1085469776657268881),(454,1013430322749120654),(455,2039860),(460,8892344033167883149352),(467,1085469776657268776),(476,14430150789),(477,911200342622796555249481744425),(480,1130522268021588116),(483,188022797295635),(485,63145591211940777074078479154420432956),(486,1117010918846275668),(488,1085495067840979108),(489,762591013689665897835383816198),(490,153935184838661),(492,131955690741894),(493,8486398587000874860689),(495,1013429227465842793),(499,12102181084233475096646),(501,124827162287373863101325382),(504,8486285992060509085737),(509,1540300897656692758),(513,9408884439714182652111),(514,14295408692),(517,136903627808966),(530,116561924366501),(531,4612122919274396745760),(533,309514329740872988338835390496),(534,38386863039906499495591956),(535,20771337624602265345176693796805705736),(536,16779010258),(546,1567320846489067604),(547,140203303690415),(549,1134975281522974741),(558,311992929976338370547801489474),(559,311992929939422362203222278210),(564,3791270980589457049853664489058073164717940740),(569,1121528813534683332),(578,1387137825644027909),(580,11806479219254102499369),(581,15436669071),(583,436896997912608790),(594,38386973832971926143926280),(597,140753663434897),(598,58488567378209363114481932416573603872),(599,8781505959783715446919),(600,972895731307806868),(601,118211795779636),(602,11363464594522804396052),(605,4612122917624860950560),(615,71947041417684724374874362289043447840),(623,1139537163924963430),(627,1148555355477000303),(628,1720480069539602523),(629,1387177408666705956),(630,140753663434957),(631,38388006967746292936572976),(636,114861382656092463297896492),(643,1085481873164501165),(647,119861063303365),(648,9298239993615932465205),(652,896320790189949063),(658,13503521126143398363182),(660,34897276695313963834733950632306899248481648869408),(663,15384998935372755279892),(667,89464532510094128935411720),(669,1013392389396635790),(670,13208440776058034995287),(671,1144046262788145326),(672,5192925804921273141655914981753006),(675,8195039380925048233427537897537589),(676,15348263088608342982743),(679,1139506374109200529),(680,1481734860644581396),(684,111225861386504545709457449),(685,117112082309172),(687,38386863039906499495460884),(689,124825760307802113252712527),(691,77380144848943670346965168),(693,123709555335313),(700,1860053722890649650),(707,1148550411231813822),(715,1711436584052031547),(722,17114710203),(724,846774598091571252),(732,1013423728363749521),(733,124830151204883445431672919),(734,14497259667),(735,1139547611097391317),(745,314468810017979611403778146310),(749,169330495414325),(755,140204713058509),(770,3481897),(771,10920981455571303841809),(772,113260906021007),(773,594278926303732231058777817224),(774,277330607474187983474303238160),(775,1823994134176776196),(776,1842008532686258180),(780,4612100396326377136148),(781,3547445),(782,1769972931565568044),(787,3481873),(789,1477242805553758249),(790,120409275236494),(791,3173137230899041058820),(792,10293760624173689438274),(797,3514649),(798,3547417),(801,3252517),(803,3350821),(804,1387199400644091954),(805,1769950940997263366),(809,4169180355983011217428),(812,3547433),(813,262472305979671137239970709570),(814,1540287703248683030),(815,15385147558008749203476),(817,1819512527466643500),(821,14942340130748496445506),(824,1787965337157812228),(827,1745043),(828,3187007),(829,31434358922440823179313160),(830,9335137996365679403184),(836,3547457),(837,3252549),(839,3285317),(841,3318087),(843,3318109),(846,12138466567739165966416),(847,3481929),(848,1333122667527872550),(850,572019281996005463),(851,124826092304153396034289690),(852,2941225),(855,131951194325124),(858,2271892347914856037619194541916176),(861,1333127615330197542),(866,2810153),(868,68725986992181),(870,1544804499364626526),(872,1477237308465381417),(875,17114833145),(886,3837283093786830995464),(889,887271256247050257),(890,1261055727171272711),(892,3449191),(893,3481959),(901,94568872853649),(902,1711436584253612092),(906,3481969),(907,51177427936563469212387987541813526534),(910,1148557009912398040),(911,136354073264332),(912,132506655056079),(913,4169401061503286976544),(916,3579082725447983874068),(917,6936846556150277352341345514569732),(922,3137845),(929,508963937195294737),(932,193521630584924),(942,123709488275604),(944,138554573168781),(948,15237582624166085582910),(949,911158024905830677678376951847),(950,136903627808918),(952,1387141674135879699),(954,136903627808789),(956,140204511453359),(957,139104932864213),(958,1585335794821406800),(961,3394583752916426981384),(962,15053034108739421585474),(966,37480722203628425615786028),(978,14093884496543895789647),(984,15384967400829514850324),(993,623991297609760990096718733353),(996,9408920467960975835296),(998,13577880060690827116592),(1000,1720444883154198590),(1002,140204713058466),(1003,4169428084752130678825),(1008,136349240836228),(1010,8377269068686498840691419730460694),(1012,8762315419703491873508791253598240),(1025,1540298698364862486),(1032,4169459613797343346729),(1046,1261055727171174407),(1048,210015244632123),(1050,118211594076231),(1057,1540287703718486098),(1059,139105000063037),(1060,4169401061502011834388),(1061,3579091739244912443412),(1062,1720444885033271358),(1063,16912449588),(1064,14021056788619625930829),(1065,3579091732647842676758),(1066,3468379737510031573000),(1068,3383639),(1069,2810185),(1070,31133308234813112372609032),(1071,3416445),(1072,4612194978516762591264),(1073,13208364209916567248966),(1074,1071984270166614182),(1075,14093884496544566927422),(1077,140754468946161),(1078,3800421139084550152214),(1079,4649056922773817270316),(1080,28412966764657727915606036),(1081,2213848007115335188500),(1082,138003206545556),(1083,628946386297930151885222052014),(1086,3383679),(1088,314474553079800153584981114928),(1089,140204713124076),(1090,1067469668241768532),(1091,4685981958660562739248),(1092,209460992016416),(1093,262472306053458114634320543810),(1095,38387564200843730399445000),(1097,1724931989905735712),(1100,1616848897383784530),(1101,3416405),(1104,2576168111189560932868859259240518),(1105,3514721),(1106,120409141018772),(1107,1445708813008764960),(1108,124825428261902437403082761),(1109,228700566224904),(1112,16779010261),(1115,140752589619345),(1116,14056914437307206746182),(1117,945882303675396962261567692846),(1118,3137905),(1119,8486011239495138730032),(1120,140754468872380),(1121,262470492037476332793191841836),(1122,3416373),(1125,762596756419350460650466983942),(1127,29319845709414273399390228),(1128,210560637861920),(1131,3383655),(1132,1441214007192395808),(1133,99143871166979901547937796),(1134,139102919475354),(1135,7464233777429549249599166499799088),(1137,138000454697110),(1138,38388006967746290587664416),(1140,1715904446934171668),(1141,37783433282875301464145940),(1142,127558517137613),(1145,4686035995257343541280),(1146,257509664014224383754369138696),(1148,981903480318476494),(1152,7674566190327542120583),(1154,3837283093786831011848),(1155,3449175),(1156,1724930340168548422),(1158,3449161),(1159,120411020501140),(1160,31435650392705809076453384),(1161,31435650401713008331194376),(1164,9445872506202890715286),(1167,175930249420817),(1168,3449129),(1172,37783433305411993916112928),(1173,37783433305410893599178784),(1179,16980336855),(1180,1139538264241840292),(1183,124259512541371),(1184,3121495),(1185,3514711),(1187,3023129),(1188,140204444623064),(1191,1711437685778513980),(1194,117661570228358),(1195,2287666510258040471572),(1196,1585329197751697440),(1197,4169234399178136928264),(1200,1153058409375523029),(1202,4612235516959716245536),(1204,1711436586065731629),(1206,16980336853),(1207,16644177929),(1208,118761551200325),(1209,3514697),(1211,17181712592),(1213,14497259653),(1214,124825649627337670324174870),(1215,270242368068960276),(1216,140204444491989),(1217,68725651447861),(1218,1783483730447679532),(1219,137451705696443),(1223,62126433665041),(1226,8892267488468502978696),(1227,14093884496544566927454),(1231,12101573072442370629640),(1232,1477242806694625321),(1233,314474553079809160784370073648),(1235,136905372737751),(1238,56494339993990114379708428226505752596),(1239,14610298737421724516418),(1241,2213847999418753777672),(1245,127558852591782),(1246,38388006895682650913603616),(1248,17114554578),(1250,140204444508385),(1255,2695449),(1257,8707709976289488437393),(1260,3800421139085556785172),(1261,139104999669933),(1262,3579082725447983857672),(1263,1720444882952634419),(1265,4685981958110806417416),(1266,136905372737681),(1268,218257487446025),(1269,140754602909886),(1270,153934379614228),(1271,1265559329550417942),(1273,14021056788617746849869),(1274,140754603188397),(1276,17114808558),(1278,3449113),(1279,2629913),(1281,139103657795686),(1282,153935184920581),(1283,118761685950614),(1284,1261037034869424133),(1289,1017921279536398484),(1290,314470321470415540720478142508),(1291,1261054628464951318),(1294,102762605791365006471888902),(1297,123709488275606),(1299,140204713058492),(1300,841827035181132546334219354116),(1301,8855473099851636269140),(1302,1080981565830127687),(1307,139104932864215),(1308,13208364209916567281702),(1310,4685968442362444513312),(1311,1139548160517324962),(1312,123615100264526885496700934),(1313,1387141674538803220),(1317,846767450393575557),(1320,1720444885033402430),(1322,138004548583588),(1326,123314344747336099095494722),(1327,4685909893919564873760),(1330,13208440776058102145091),(1334,153934379614230),(1338,138555176222760),(1339,136353871487108),(1341,532378596029967665388033671176),(1343,11807303344999421444116),(1344,14020966716625668907040),(1345,208915598639163),(1346,886471457437845056170932953120),(1347,140204712927394),(1348,169876023050248),(1349,210015244607582),(1351,118211795779732),(1353,1477237857751449641),(1355,115465402853049207104331808),(1356,1441221708136013856),(1357,140754468323490),(1359,118211795386437),(1360,31433842382078812067364872),(1362,115465402853036562720612384),(1364,118210252128422),(1365,118761685434439),(1367,8892262985418631422092),(1368,1085494518219399313),(1369,140203907621009),(1370,1139515171947372722),(1371,54500498020118270004719266001252843526),(1372,1819512527466668073),(1374,118211795796118),(1375,108202698242201285109817351),(1376,279256164393467924),(1379,1139540459775164578),(1380,5571385128606559895560),(1382,1445725307562344510),(1386,7674638256168252850309),(1391,139104932995260),(1393,122408425186410819356295234),(1394,119688342092277903713206338),(1395,136903627808916),(1397,9408965495159814340742),(1400,3579091732647238598664),(1401,8560329699925943435414),(1403,1860091657988292718),(1406,1720444885033402462),(1407,923341288442593425),(1409,7674638264415596716172),(1410,8892267488468502978700),(1412,6493974569610130817159),(1418,572019281995890755),(1419,16711122996),(1422,1711436586065690677),(1423,193520556818449),(1426,14130701413602044952663),(1428,139648111247486),(1429,118761685434515),(1432,279807698175895011507852148768),(1437,139104999555234),(1445,14093884491595489370191),(1447,4685981958110806671377),(1450,136903627808930),(1451,572019281995948049),(1453,124826276857169123924820030),(1455,188023401275411),(1456,932349588215693462),(1458,140204713115744),(1460,8302007724501015724182),(1463,1950091627557437460),(1466,140204713124002),(1471,1121520016703504534),(1475,118761685926023),(1477,128453054316015210472013865),(1479,1121528813937500375),(1480,1139543212446990500),(1482,126457663250599),(1485,186922681524277),(1486,307041169708493863709275947074),(1487,7674638256168252833927),(1490,118211594543239),(1498,1657386792662138897),(1502,13577312605488242360361),(1504,38387453493361538668937248),(1505,8892253978219376681096),(1507,13208364209916567371863),(1510,120411020517526),(1514,140201893871766),(1515,139104395993276),(1516,17114833137),(1519,886442144159771054572913311814),(1520,1441220606745362485),(1524,9408924972660920205478),(1527,1261037035473600517),(1529,15237506058024617959431),(1531,38388006954232195318456352),(1532,732948758678933967724783665156),(1534,9445881522748464136354),(1535,13577312605487772336169),(1539,34155991763780351859884040),(1540,129757942677573),(1541,72846599139315178533879943),(1542,14430126278),(1543,76775645027646455489872070),(1547,309519165997544756919495245870),(1548,1044959372592316565),(1549,9408807865323961450646),(1550,1040450275608117380),(1552,193520556802065),(1558,13577312602188096593959),(1559,123709488275652),(1561,314473646385412920766806753312),(1562,1711436586065559597),(1563,1261025489393451015),(1567,2576128491667288936085707345477676),(1570,17114833121),(1572,124808865546388),(1576,1711437685778513973),(1577,1080990362929848399),(1578,12876304794493026664514),(1587,774708207088222350),(1590,140754468831411),(1595,4685981958660562739208),(1597,1261054628465025046),(1598,108206830817327534534623335),(1600,14093884491596093415511),(1601,127008023134343),(1602,99143871166979902219583558),(1605,188567720722440),(1607,2515281262251871051044695214489666),(1610,1477288986652835881),(1614,1842008535035191302),(1615,1842030525804879918),(1617,2150190453584401461496005454520324),(1618,2576128492272046993798198600974340),(1620,175928370511920),(1625,1860043276791988246),(1627,1477237857751433257),(1628,16644177953),(1629,38388006954236044213231703),(1630,1878047778421571637),(1631,314473646385412919117069566022),(1632,1661885442473639977),(1634,96725429033764857116467232),(1637,4169401060401896128520),(1638,38388006967746290587762736),(1639,118211795386501),(1640,1842020080779714564),(1642,14093884498193834369118),(1645,72846340961457692071968918),(1648,1144046262788145343),(1649,15101255893),(1650,1819524075560099884),(1654,140752589553809),(1656,124826276857169123925016614),(1658,1012738319093439253098075930628),(1668,208915598762037),(1669,17114554581),(1670,1153057859149938773),(1672,124807321796758),(1675,131956831232041),(1677,1387137825308483604),(1680,7305658333200229924999),(1682,1842028325774876678),(1684,1216014784571498502),(1685,104465551376519),(1688,1153060609002422434),(1691,13577312604388730732585),(1692,1639371844329504829),(1699,7231862348606625349765),(1700,1711436585126035509),(1701,18790645777),(1702,15385147558008749203492),(1703,1819512527668027438),(1705,1139543212446744740),(1706,77380661375804226210627734),(1708,140204511649967),(1712,12819202210),(1715,127006345150599),(1721,17282053276058650089243089998113472544),(1726,4169401057655667466281),(1730,1139543211977072800),(1731,783720904035401878),(1733,138001461330070),(1734,1315084628981489668),(1735,1477237858623922246),(1737,16644235396),(1743,1035947775090065607),(1745,8892375605650314879142),(1746,1117016417277452433),(1747,1589821251701178373),(1749,436900846270488596),(1752,3023169),(1753,8781695141208057888974),(1755,34156213156237182008426528),(1756,130870057134768111030108168),(1759,968382232652865668),(1762,2576175536713622981926657091674158),(1764,9335169525961855860924),(1766,1010196854899879905402200621122),(1767,262470492369526738817313333252),(1768,77078245453459831821435030),(1769,500916581740729790579666428359038732877872),(1770,2535563671855448907461402672087084),(1774,6896712543703496560642099014533140),(1775,9445818456959042035872),(1776,120407261872268),(1779,32039855016569794759639046),(1780,7969961802832651796612),(1783,572019281996030039),(1784,140754468946125),(1786,837764099563708551),(1789,136354877808745),(1792,31435650401707508222795784),(1794,9445818463007429484711),(1795,38388006967746290587762729),(1796,175925887311889),(1797,1540300898462031959),(1803,2535563672762512274618840083185730),(1804,508960088904769556),(1807,269902968640626434002379194434),(1810,2150175605558518093897895155974188),(1811,633902378027481723010790113414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610774 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26bc34a83971909 0x1ac03289e90c22 0xa84202813c86ef 0x196c09ec5b51a92) (w 0x5841bb8339072e 0x20ac1eb846107ce 0x58409e43af8fbe 0x82410587570cb6)) (q (w 0x1f7c41583d708c2 0x24345af83ae827b 0x4f4387871310b2 0xf5c1358351027b) (w 0x201c18687df1056 0x82620b883d185e 0x44209ec30d0279 0x1a2c46d80230522))) (q (q (w 0xddc1058337135e 0x2164486871516be 0x1c9c396872f0c7a 0x20ac1eb813d0e66) (w 0x8e18687df0f16 0x4f63c582910cb9 0x4105c23d1605 0x4f4363885f163a)) (q (w 0x1d5c0118595078a 0x20f4104815102a6 0x13c428487610a1a 0xd241aa81310142) (w 0x2084186878b07be 0x23c41b8089100e 0x617e8c2f082e 0x1d5c41f823906cd)))) (q (q (q (w 0x15c00680b704a6 0xd141a5895500a2 0xc1441b84870692 0x1d840c2883d037e) (w 0xcfc24b84f10a12 0xd1418282b311da 0xd240eb8c2f090e 0x8e17e84170002)) (q (w 0x401181870459 0x2d465c4023882e 0xd2c4aa805100ae 0xacc47685090ec2) (w 0xd240eb8345060a 0x8c0c38151090e 0x420b82fd185e 0x2b1a000c001045a))) (q (q (w 0x8e28489390302 0x15e069825704dd 0x22624f84a117bd 0x12c407e83031bd1) (w 0xf243bb8b870636 0xcd2047c8150eda 0x1c6038890d12e2 0xd3a050c3c903dd)) (q (w 0x2de1828487030a 0x2e646b80b90af1 0x2d6a07ec3070815 0x193c0db41319556) (w 0x7be46885cc837f 0x6fe2618cf1037d 0x8d42618229036d 0x4746fa80e28413))))) (q (q (q (q (w 0x8a60a4814d0236 0x210c42882931ba5 0x1b0c367871b0e66 0xcac262880f0f9e) (w 0xd5c35a426b877e 0x154c1ce878c84df 0xa4628a84c504f2 0xd0a17ec2a71485)) (q (w 0x305c27984eb1482 0xcd61b0828e8637 0xcfe0d183051375 0x2141a4c0751611) (w 0x19dc38580e3043a 0x1484528434f82b6 0x2a241384351858a 0xc544f7882c86ef))) (q (q (w 0x5ec47a431581ee 0xe142b3406980d2 0x240078142875f 0xc9455e82608287) (w 0xf7e2878a8e84c3 0xf86193819f1b45 0x2c008801501c5 0x2e4433e84248017)) (q (w 0xa5c2bd83a70926 0x16ac0a188c110d6 0x622008c24509fa 0xc0452a4015806e) (w 0xfc201bc50d0316 0x104423e4143812e 0xf14242872a8317 0x35a14bc8430aee)))) (q (q (q (w 0x7f206bc1810a02 0xf960c08085043a 0xfc628581810929 0x9821fbc2d31ba1) (w 0x10342c2838b00b6 0xe2e169840913f2 0xd0a025c2d30095 0x1dc05a4287850e)) (q (w 0x190c38140b58102 0x89c005417d82fa 0x342441742279836 0x5be0b78a8687fb) (w 0x9de2f4859d04ed 0x2ec04380950499 0xeac1264095973e 0x13e204ac0950762))) (q (q (w 0x27ac005417d82fa 0x2a200c5ef0b0e 0x3c071440b8132 0x362a004c0130012) (w 0x144c2f1400f8052 0xa6300804a8027 0x104617e828f0091 0xeda1f2c50b07c9)) (q (w 0x2f40f981fd06ca 0x4c2a54365810a 0x21410e80bc8027 0x15ec6ac43b782b6) (w 0x40c69043e187c2 0x40e18f81a500ea 0x13c428584e70a95 0x50c30441a58b3a)))))) (q (q (q (q (q (w 0xfdc60d814d1b16 0x6821fbc2d3020a 0x16c2f182850432 0x116e10b81a0884b) (w 0x4621c5c1050715 0x16a223ac0e91496 0x15f42124479818a 0x274a212c409081a)) (q (w 0x120e0d581690a16 0x21644218563191d 0x116e02a845a890b 0x1236244801705bd) (w 0x1002248c89b1735 0xe5413a449789da 0xa9e153859684eb 0x125e2f782d3092d))) (q (q (w 0x1de415a8ba5004d 0x1aba24dc59d0792 0x321224fc07500ee 0x20d46c744a18616) (w 0xf5c0758b9d01fe 0x12c61fa82d10792 0x1dc09a811b05e5 0x9245e1808700ea)) (q (w 0x38c043834885e7 0xf0225ec3b90016 0x16420744c18606 0x56c25e4059972a) (w 0x93428482b2897b 0x169406b81da8997 0xf6c60643e187c2 0x134618b815b099b)))) (q (q (q (w 0x190c4f48d8d00ad 0x2ea00fc01f15ca 0x15e0ad8bc30816 0x2f0c02b83ad0015) (w 0x6ec2e840bb8492 0xe842ac41bb8b96 0x2428583168817 0x135e004891889a7)) (q (w 0x136600482bd062d 0xeb404c801918cd 0x136e004815b020a 0x119426ec22b14b9) (w 0x8ac1a1446588aa 0x119e227839b08ce 0x2f5214cc2550531 0xe2c08284090346))) (q (q (w 0x11842ce828b083e 0xa2c41f438b87ae 0x29d441e438b8716 0x84a1c5c43b0716) (w 0x1f4a109c4550a36 0x134c3ab44e7962a 0x27f44108d4b09ae 0x7146db86830a2a)) (q (w 0x84c14c866b050e 0x17fc3ef83f505a2 0x55c06e84610b8e 0x228c19d4213820a) (w 0xe0422a830b05aa 0x8c61d08231050e 0x8c43f484cf04f9 0xb1416183a10a2a))))) (q (q (q (q (w 0x2aa42c284088463 0xb0411888210346 0x107c0ab81050426 0xf5c230828b0fbe) (w 0xfd416884390866 0xcb403142138716 0x230c31e86f9022a 0x17441ca87410e76)) (q (w 0xaa450a8bc1147a 0x18e0ab82990abe 0x84e109828b106d 0x20404282cb0451) (w 0x186c53f42318012 0x56c05d427d8d12 0x4543ab80610597 0x9146a9430b9a96))) (q (q (w 0x1ec413882f502ea 0xb52196c8c501ba 0x29fc4618381072a 0x18f446286870de2) (w 0x24dc18586350c76 0x3743ef882b0586 0xb74196868085ab 0x1bc411d8266865b)) (q (w 0x19a4578846f00de 0x230c30e8ae3072a 0xa6419682a91a9e 0x1f7c415854305aa) (w 0x7c19c406f81ba 0xc1c462889b0d3e 0xc2c20686350c72 0x20ac21c8463020a)))) (q (q (q (w 0x192200fc0dd0fbe 0x231443e81fd13be 0x18d431982430116 0x374082830b19b6) (w 0xc9c0d181c30e3e 0x70c38f85030012 0x18c41083270346 0x7fc15a80dd003e)) (q (w 0x20fc03782c5065a 0xa2c41587df0faa 0x2421984390426 0xf5c230841f126e) (w 0x147c5e0401f8516 0x2a12031c455072a 0x1bc437f8741154a 0x3e44fe8c368387))) (q (q (w 0xb7456082570d06 0x55c00f40f992ae 0x10e4219806e803f 0x243ea883f02ae) (w 0x2b1c2bd83f080df 0x2415a84fd0b86 0x12fc03781ff03fb 0x8c38f406f803e)) (q (w 0x100c2ce89371ab2 0x932109c009090e 0x111c01181db127e 0x24243840307e2) (w 0x12fc109883e8477 0x1bc41b801f1bf6 0x4146c58df08487 0x171c2ff89370e3e))))))) (q (q (q (q (q (q (w 0x12dc18c8ce108c2 0x17fc54d819f0972 0x12fc23082430b8e 0x20dc00f8dfb090e) (w 0x93200fc00900de 0x76c2ff8403024a 0x121c1f88a9b0046 0x2459d40238012)) (q (w 0x18c31880f880df 0x1b5c41d40f985a2 0x7e145801e824b 0xc644b78ac9081d) (w 0x90e49b871f1562 0x339408281dd19b5 0x95e004882b05ba 0xaa464f8ce504f5))) (q (q (w 0xc9c12bc1a304ae 0x1a2448684a11042 0x11bc34786f10dd2 0xe5436c86dd0d2e) (w 0x20ac5ce844908aa 0xa8c30642678fbe 0xb7416f8b1f0552 0x1d0439f86891146)) (q (w 0x12f213dc44f0fa2 0xa6633b824909b6 0x1d5c4b783a314f5 0x108422782990547) (w 0x1fdc5ec883f02ae 0x2e941dc80e28553 0xf2449b86770e3e 0xaa413383550fee)))) (q (q (q (w 0x2f6441f81570b56 0x327c6624267803e 0x147c1628ce51176 0x1bc430d868900c6) (w 0x115423786e510fa 0x95c41042a9872a 0x19e437886890552 0x1b5436e869708de)) (q (w 0x2e742248455072a 0x159212bc7df1056 0x1c7c2078531070a 0x13f411f8937020a) (w 0xaa625f83c903fa 0x7c3fb826706aa 0xacc1a282a885ab 0x9ec1608aa90b06))) (q (q (w 0x7f427e81ff033a 0x2f6441f85431056 0x9ee21084bf02ae 0x95a0ebc1d70e3d) (w 0x99c25f82d504f6 0x55c2d58bd9107e 0x12f212bc01f0fee 0x5646db87570446)) (q (w 0xb0409383de84cf 0x984245800d04ce 0x9341e68a77157a 0x118441085171a16) (w 0xdbc3fb883702ae 0x9342848a3e801b 0x11840068d0b00ba 0x241b787f70b3a))))) (q (q (q (q (w 0x12fc1098dfa801b 0x20ac2d58b9d001a 0x7c12b88370fbe 0x333c6df8abc801b) (w 0x363c2588307151e 0x211a109c009067a 0x1a2438c82dd034a 0x16ac10986a312e6)) (q (w 0x242ce88370fbe 0xb0438c8012834b 0x16ac10981a512e6 0xd842ce88370fbe) (w 0x20fc41b83a1001a 0x7c3fb815704ae 0x12fc11d8dfa801b 0x95c41b883f001a))) (q (q (w 0x24c03a860a801b 0x28fc1ec812f047a 0xd1428483df1b92 0x243fb859d08c2) (w 0x4c24d824c8027 0x1fdc0ab82a3106e 0x132a009c83f0012 0x12fc6fd84870806)) (q (w 0x3421084230026 0x20dc00f87f7107e 0x13443ab400d84ae 0x55c6db81590446) (w 0x4e00488210a2a 0x70c34b86890389 0x363a049cb9d0892 0x30343898307121a)))) (q (q (q (w 0x145404983610a96 0xf243ef882b1042 0x24e1d081570fee 0xa8a016c02d1819) (w 0x2e7407184550206 0x20ac2d58355079a 0x19dc01687f70fbe 0xf242d58093126e)) (q (w 0x20dc00f87f702ae 0xf62016c00d04ae 0xfc17a8a8f0206 0x1a2448681c50d26) (w 0x30cc37886e91042 0x113c2cc846f0546 0xfd41d0802d0682 0x7c3fb81571056))) (q (q (w 0x360068257106e 0x38c1ef812311b9 0x12e418c831f07b2 0x2dc2438023033e) (w 0x20dc00684bf1bf6 0x11843fb83c904ae 0x2dd43fd400d803e 0xa2c006401f8012)) (q (w 0xe840e8846e801b 0xb606b8cda8047 0x117c01d836f04c1 0x282458f80d30c5e) (w 0x18f4375830b02aa 0xbd419986a30d3e 0x1d5c4b783a3151e 0x122c0a6812702b6)))))) (q (q (q (q (q (w 0xb4c0828c0d060e 0x20ac23083f51a16 0x55c41f83c90fbe 0x10ec3fb8435087a) (w 0xf8201fc00d107a 0x2441f803f0a4e 0x25940ee82ba807f 0xaac1608d6100c6)) (q (w 0x35e00481570b26 0x19c41d7803b0649 0x36406989af09e2 0xaac07c806312ca) (w 0x14a2031c1570b26 0x1a2443e86eb123e 0xccc35186990d3e 0xb0c1628a8f05ea))) (q (q (w 0x1d5c4b783a300c6 0x49c08e815b074e 0x122c06b814f029a 0x55c082840f060e) (w 0x1f7c41583f51042 0x242c985430792 0x68c082802c80c7 0xb60048063064e)) (q (w 0x118401f85c70bf6 0x10ec3fb8435087a 0x1c7a01fc00d107a 0x22c418c80e305fe) (w 0xf246c58c0d1906 0x18e0d181050cee 0x121c0c083050929 0xb046b0896509e2)))) (q (q (q (w 0xa1a031c00900c6 0x13bc61982c308aa 0x18c4108dfb0026 0x55c025883f0b26) (w 0xaac3ef882b0742 0x180441b87f70792 0x10ec21e8435007e 0xa2c0068461107a)) (q (w 0x30b4069831a801b 0x4542aa837f008a 0x27f438a899f0d42 0x1a14462890d1242) (w 0x236439186810d06 0x131c11a83a112b6 0x4e0ab80730556 0x38a01fc72103ad))) (q (q (w 0x34c317803b199e 0x2fbc536811501a2 0x1cc3ef83f513fa 0x15f402c8d8a80c7) (w 0x4140b685df1c4e 0x1662f5800705a6 0x1f1c00985110ff6 0xbbc2d5843b0fe2)) (q (w 0x1f1c00981b5086a 0x61c17780ed0fe2 0x35e006843b086a 0x11bc07cc2690de1) (w 0x8d41d080731092 0x55c5ec8837098e 0x11bc03186e88247 0x20ac5ce83950cee))))) (q (q (q (q (w 0x35c1eb81570fbe 0xfc41b4159801a 0x24dc0ab8723007f 0x21241088836833f) (w 0x21c57f80d107d2 0x131c01f41a582b6 0x13c43798756807f 0xf6451f854f151e)) (q (w 0x1f542ce883700ba 0x241e48c8308c2 0x32dc6dc86a280bb 0x8d41d08a8f05ea) (w 0x1cc0ab883707b2 0x307415081a483a3 0x2ac400583b9033e 0xfc0e881570546))) (q (q (w 0x241e48c83126e 0xd541ae8242833f 0x113c2318455173a 0x17441f81d1033e) (w 0x208449b8c83007e 0x55c3ef882b001a 0x35c41e83c907ae 0x1a2431e819a807f)) (q (w 0x2a3c3518c9480bb 0x8d41b480d104d2 0x1f54091883708c6 0x1cc06b883d02ae) (w 0x48e004800d098a 0x131411a83a10409 0xe440288078833f 0x27c1d6853100ae)))) (q (q (q (w 0x153c1ef8ccf0482 0x13a2028c009126e 0x18cc048812710fa 0x39408a8a7701c6) (w 0x56203cc0d101d6 0x34403c8dab0736 0xa8c0cf883700a2 0x1314039883d02ae)) (q (w 0x35c01f8123107e 0x1443ab4079801a 0x18f408a80d100a6 0x20dc1ae8cb70d46) (w 0x118c22a8093173a 0x48c41f8079089e 0x20ac0068073098a 0x55c06b883d0fbe))) (q (q (w 0xfe01f849d07ae 0x121c26484fd04fd 0x236415083ba80a3 0x1a1c0288837098e) (w 0x18ec462889b0e2a 0x11844f686350c72 0x1fdc41080dd02ae 0x3406b883d007e)) (q (w 0x285423281bc80a3 0x13f42ed8d1b107e 0x231443e868717b2 0x18d4319863b106e) (w 0x1f7c41589ed06d2 0x37421c843302ae 0x1fdc06b883d001a 0x297201fc051007e)))))))) (q (q (q (q (q (q (q (w 0xde410080471a4a 0x55c70c86531b56 0x3b406e83a1046a 0x206c0068d1705de) (w 0xfc003881f0fa6 0x2e4400a8492808f 0x135427e886b0af6 0x17c469881cd002b)) (q (w 0x35c0068823008e 0x11e004803f000e 0x1aec06980430335 0x1a2431e865902ae) (w 0x1fc400f840b0e36 0x1fd426182350f8e 0x2b9c3fc80d115ce 0xfc06b800d01a2))) (q (q (w 0xda43fa401f808e 0xfc006801f05de 0x3741b4401f808e 0x10c09288388087) (w 0x186c43e81ba80a3 0x1a1c0e184dc80a7 0x1e60ab863b0c7a 0x55c00389ed1a2e)) (q (w 0x14402187db104e 0x35c006801f01ba 0x1fe200fc047007e 0x238a028c00916aa) (w 0x13544358e05020a 0x17c469885bf110a 0xfc00f854300a2 0x52028c00901ae)))) (q (q (q (w 0x1e408a40158be2 0x1f8c0ab84c500e6 0x1e6128844b105e 0x94403c80591081) (w 0xfc023801f00a2 0x2032006c00d01ae 0x2e3c3f6401f9406 0x17c4128820712c2)) (q (w 0x2ef46d8822a807f 0x1fec1d281531456 0x17cc45b8a870e96 0x1fd43f684c3082a) (w 0x1c00f82ef0fe2 0xe1c1b840478012 0x11c17787ed082a 0x16ac22286dd007e))) (q (q (w 0x252440c403f801a 0xbbc4d387ec808f 0x1c0f28e0680a3 0x177a03cc4150556) (w 0x17b40a381330562 0x1c03c87fb0127 0x1fb414584150fea 0x4fc02882ef01da)) (q (w 0xa2a01fc00d007e 0x17c469881cd002a 0x31b455440518012 0x10b43a782c109a6) (w 0x265a03cc813131e 0x13c42c88279117a 0x1e415085c50b82 0x204c11a81bf0322))))) (q (q (q (q (w 0x414073407980e6 0x237c38d863d1a96 0xafc3e785ab00f2 0x73440984c3046a) (w 0x1c00f80091536 0x15f44ed407980a2 0x41418b8409057a 0xc1c3a1409f8012)) (q (w 0x41404f840d0e9e 0x1c00f88130986 0xae015820c813f 0xafc03c858b013d) (w 0x1b5c40c405180a2 0x146145805100f3 0xd9204fc2bd07c9 0x46c24f80e30066))) (q (q (w 0x56c2a781390692 0x21410e82bd039a 0x14401f40338012 0xa52028ca37001a) (w 0x21dc180824701e2 0xecc0438b0506da 0x136c0ad800b09fe 0x3964ff8e0881af)) (q (w 0x2f3406b40e7841a 0x135400381051656 0xaac1eb80e70e9e 0xa3206bc13f0b8e) (w 0x35c02340e581ca 0x91c2808540808f 0x2426d8317039a 0x1d3c26a80070b16)))) (q (q (q (w 0x4fc15585c701ca 0x2062023c047057e 0xc5a023c04700b2 0x240ad83cf099a) (w 0x3b617c817c81af 0x217c3d8868714fe 0x26cc31a863b118a 0x11c1454123841a)) (q (w 0xe5c60b40479026 0x4ce28a821b1346 0xe5c1bc8cc106fd 0x4ce26181331116) (w 0xfd470382c3058a 0x1c40687cf101e 0x20620acc235027e 0x1c0ad815907ee))) (q (q (w 0xaac072874f0a86 0x11c145813f057e 0x14409f843f086e 0xb7201fc00d007e) (w 0x16244764047959a 0x2f3420685811b3e 0x11f4003810516fe 0x2a028c41508f6)) (q (w 0x1420acc3ab0762 0x1c049405182ba 0xfe028803e8127 0x2f5c2fa812f0315) (w 0x338c3fb40518eba 0x4be01f800d102a 0x14410780ff1445 0x361400540ff8fee)))))) (q (q (q (q (q (w 0x167c2fa815d09da 0x27b20bec5f510d6 0x61a0c5c2df13fe 0x414054419f807e) (w 0x18e431d86270d0e 0xf6c01a849e8153 0x2418b821d076e 0x29dc29d80e2806b)) (q (w 0x26404e80b5816a 0x20c0ed409d82c2 0x4e408d811d01e2 0x21c10582b50a9e) (w 0x24dc6d2809d0016 0x38a04ec00902c2 0x5840f980950102 0x21c0054095893e))) (q (q (w 0x5846d28095017a 0x2743ab4095893e 0x20846fd85150056 0x20dc2e383d70057) (w 0x20540cf812f02fa 0x2d204ec03f001a 0xedc0ed40b582ba 0x4e408d811d093e)) (q (w 0x26415a800b010e 0x40c6d280b5012e 0x25e004893702ba 0x8e410683a50151) (w 0x25c3ab896f02a6 0x27404bc83702ba 0x3440a817d033e 0x38a04ec03f025e)))) (q (q (q (w 0x9cc1db808300ea 0xed400484db062e 0x54c091407582ba 0xaac06e875712de) (w 0x3440a80750153 0x20f42c9819f0a86 0x1d601f812f013a 0xccc2e8837305c5)) (q (w 0xaac65e869b0e72 0x7e42b285131812 0x46c55481390582 0x184071830704c6) (w 0x20c0428af30382 0x41418b81a3076e 0xed405187df1056 0x1d408183270492))) (q (q (w 0x3440a815d0152 0x27441e85930a86 0x240cf803f025e 0x35c1828c1880eb) (w 0x2140c0857b026a 0xf3c218811f043a 0x263c3ab8da5062e 0x3440a815d08fe)) (q (w 0xaac09780dd07ae 0x17e441b819f107a 0x171c01f809d00ea 0x13b400540758012) (w 0x2760ae818f0bde 0x263c3ab8da50069 0xaac41b815d01ba 0x77c04e816f107a))))) (q (q (q (q (w 0x98c0418252806b 0x68c0b983170696 0x2424383050806 0xd44c787571b4a) (w 0x20dc0ae82ab01ba 0x77c04e816f107a 0x1d441f812f033e 0x36006803f102a)) (q (w 0x12d2008c5f50021 0x2dc0714035855e 0xe5444987a4807f 0x1d5c4b78e0080eb) (w 0x28e17c8178813b 0x5dc46282fd1185 0x37463d8aa10c6a 0x1dc430840a980e6))) (q (q (w 0x37540c9817b0b5a 0xbf435d81b90a9a 0x23143028715006a 0x1cc06e86350c72) (w 0x10fc21b8343098e 0x2f61cf88c2816b 0x1d5c4b783a313b9 0x24019831681af)) (q (w 0x3c4628883c81e3 0x20dc3a486e710be 0xd3a078c00d102a 0xb4c0ad8227079a) (w 0x20fc081c00907ae 0x35c39480f301e2 0x205441b83a102ae 0xfc6fd40f1801a)))) (q (q (q (w 0x44c0228c070cee 0x1d5a01dc03b00ca 0x414317810302aa 0x20fc40a87df07ea) (w 0x34c01d860f038a 0x18f40ab80f101b2 0x20dc3a486f10d12 0x3441587df102a)) (q (w 0x30c2bb88ca8077 0x285c1ee8115007a 0xec3fb80dd119e 0x1b9c31e861b1136) (w 0x341d087490de2 0xee40a883702ae 0x1b9c6d3889b1451 0x11b40528470807b))) (q (q (w 0x18f442f86870de2 0x2aba01fc6350c76 0x1dc0058a770462 0x342c0ad805705e6) (w 0x11c43ab83930492 0xa62022c00d1842 0x11547124057926e 0xb14161827d089e)) (q (w 0x23cc39989291256 0x20f4155894f0b26 0x20ac00680d700ae 0xcca03bc1570fbe) (w 0x18f4486815505b6 0x30841d186f10dd2 0xfd402b875712de 0xb202bca9f0fbe))))))) (q (q (q (q (q (q (w 0x24a4495844f0736 0x20f42fd82ab0b26 0x34406c80d300ae 0x55c00685c700ee) (w 0xedc18b402d902a 0x1b9c03084710726 0xaac06b865f022a 0x343ef8157007e)) (q (w 0x2a0443740578012 0x217c5f082e1054e 0x11437886e70d12 0xaac0ab882b001a) (w 0x2441f87d5107a 0x1f5441e805701a2 0x2440a802d107e 0x1e0c17a8210805b))) (q (q (w 0x2ec38f8061010e 0x4145e6815b09b6 0x37436480d7107a 0x3401687f7083e) (w 0xb601d881502ae 0x1cc3a484c701f1 0x20dc11a8157065e 0xee0068815005a)) (q (w 0x1161ca8467107d 0x1bc441e847117b2 0x18ec31e803f0d0e 0x34039884b022a) (w 0x20540ab87df1056 0x119a02bc03b005a 0x1ba423684710662 0x20fc33b80630d06)))) (q (q (q (w 0x1f7c415800d17b2 0x1a24233406382ae 0x24ac4948733072a 0x1de1558593129e) (w 0xb341c48aaf07bd 0x1dc41f8d0b0462 0x594079875702b6 0x20f401f82ab14da)) (q (w 0x1f7c415800d00c6 0x15c068800902ae 0x15e01d802d102a 0x18e26d8bcd0015) (w 0xa842388a270089 0x18f429786870de2 0x27b442586350c76 0x55c06e87df1056))) (q (q (w 0x1fdc00686c9107a 0xb440a803b00ae 0xbe42a880a2805b 0x161422d82848077) (w 0x76a022c48b181a 0x2415a40578012 0x29600481ec8147 0x2b1a05dc00917f9)) (q (w 0x246b040c38012 0x3c6004835281af 0x336a081c0091b0d 0x2454d411b8012) (w 0x4be004870a8247 0xa0209ac009062d 0x2411441398012 0x586004834e82ab))))) (q (q (q (q (w 0x6da004c009074d 0x3fc016416f9946 0xb404b802a81ff 0x3fc41b85c707ae) (w 0xae0168c45107e 0xb204bc9830fed 0x3fe41e809719c6 0x42015c00d0056)) (q (w 0xb400680ff00a2 0x532008c1870056 0xc45a5402b808a 0x21f416883dd1bba) (w 0x1b94344863d1136 0x11c417b86f10dce 0xb61d084e7119e 0xb2018c28b0021))) (q (q (w 0xf2016c0dd02ae 0x1bc431e811500ca 0xf60ab872908e2 0x11600383690fdd) (w 0xc4431e862f14d9 0x1cc4ac8c070de2 0x1140ab80d901a6 0x1c3e387ef1a2e)) (q (w 0x104c01680458fea 0x119a016c00707ea 0x4541ca805193fe 0x55c01e80ff9096) (w 0x1cc41387db07ea 0xf0c1888ca4807b 0x1bc41ee8a9308d6 0x18e431e889b0d3e)))) (q (q (q (w 0x1e0c08a82f70c6a 0x2afa0bcc03b00e6 0x235c1ee8a1d0ae6 0x18d431983951136) (w 0x1e0c08a81790652 0xd7c01e417980e6 0x104c1fa8045005a 0x346c2ed8468805b)) (q (w 0x186c44d8c7b0d42 0x1c6c388863d0cb2 0x1f3c01d8235177a 0x104c3f680dd101e) (w 0x1c20a880d0a2a 0x235c43183dc8077 0xca431a86331136 0x228201ec783022a))) (q (q (w 0xf74194856f0ae6 0x2bda0c0c51507c6 0x222c01586b90b32 0x1ae20c7c3f5135a) (w 0x63c0c086c300a6 0xe5c01e8151020a 0x1f3c68b803b073a 0x1fb403980dd101e)) (q (w 0x203440985150826 0xb60038415005a 0x65c25486a90d75 0xe5c1f18a1d0652) (w 0x20ec02187fa8077 0xc401688251032 0x10542098007001a 0x8d407c402d8022)))))) (q (q (q (q (q (w 0xf60ab874906d2 0x10e03987ef0fea 0x14e40f81571995 0x18d429782a1049d) (w 0x55c06e8073022a 0x10e0038d170086 0xf43f740f98826 0xda4029403d80e6)) (q (w 0x1444039803d01ba 0x1c68b841301f2 0x1b5c4c18816807b 0xb4018803d0fda) (w 0x440068413082a 0x1a7c07e89a0805b 0x1dd4088403d8c72 0x1cc01e8a0701e6))) (q (q (w 0x1cc0ab89dc807b 0xf402280dd0742 0x1794050403d87ea 0x55c07f81a8808b) (w 0xf2441387db00e6 0x112029c7751076 0x1c68b80530392 0x207c0ab8178808b)) (q (w 0x37441387db000e 0x14c021883a80a7 0x1c68b80450fea 0xfc08a4043807a) (w 0x55c41c87db00e6 0xcdc4e78a6c808b 0x101c3b6830701e6 0x11406883ef05ea)))) (q (q (q (w 0x1cc0038d1702ae 0x10c01e85110792 0xb4008800d0062 0x10e4c187ee807b) (w 0x58a022c9830ff5 0x1ccc0bb8a650c36 0x197c2d988eb0dee 0xbbc00840538b26)) (q (w 0xb640cb87168143 0x4543508d1b058a 0x18f432c861b0262 0x8d403986c30d72) (w 0x2ef405c870e81f3 0xec2bb856f0ae6 0x8d408280f907ba 0x203c40c88130a2a))) (q (q (w 0x20343f682bf0f9e 0x4201dc0071a2e 0x14bc45540b9946e 0x28405c803a81f3) (w 0x34016803d0062 0x57401540b98022 0x381c015c2c1020a 0x11400380430556)) (q (w 0x1144c187f4808b 0x3401d80b9027e 0x44018803d005a 0xb404740318142) (w 0x260c3f6403b807a 0x3436b813f0076 0x24c018803d0022 0xb6008802d0062))))) (q (q (q (q (w 0xc642086c90ff5 0xee28a88d718f9 0x4fa01ec4d915bd 0x1dc41140459306) (w 0x452047c7d3104a 0x1cc0ab884b00a2 0x172445c4051872a 0x253c17382eb1252)) (q (w 0x131403b859311e6 0x1444ee40778556 0x1f4c3f780dd00a3 0x142049c07302ae) (w 0x1d2a028c07302ae 0x1f1a01ec0dd007a 0x45402886350922 0x1cc0ab8165007a))) (q (q (w 0x3e201ecadf0542 0xa8401e87fb01ba 0xa2c039815715be 0xf61fa82ef05a2) (w 0x1f8c3fc80dd00a1 0xc40ab809300ee 0x1c1fa82d1007a 0x112018c2ef0516)) (q (w 0xbbc01887ed04a2 0x44006828b134e 0x1b24411400d805a 0x16400640318fde) (w 0x2552006c011005a 0x338429f821f0a32 0x460b38db3181e 0xb614181430299)))) (q (q (q (w 0xd841ac869d1b1d 0x2a428e80b4807b 0x10dc21f84c718f6 0xc4c22c8cbe808b) (w 0x16608e805680a3 0x108c22c8c550881 0x37bc18686a5007a 0x201c195882b0fbe)) (q (w 0x37c4108dfb0a2a 0x20fc0068807107a 0x108c686865a80ef 0xc343528815007a) (w 0x20846fd85151bde 0x34403882b0fbe 0x15ec18280108127 0x369410a84310143))) (q (q (w 0x754315875703d6 0x5744bb8689121a 0xd6458e87330e5a 0x196c1aa836106ba) (w 0x1f7c2118453102a 0x17e42c988371056 0x201c41f82ab0b56 0x712054c7f7001a)) (q (w 0x196c1d08157114e 0x2b405940b58cd6 0x369424f862d0162 0x213431587570582) (w 0x1a2443e890d03aa 0x1cb40ae867712ee 0x2c7440a87330e4e 0xd841ae843d06b2))))))))) (q (q (q (q (q (q (q (q (w 0x2b61558593106e 0x11f418e80010e3d 0x2dc18289bb0fc2 0x5742d585f90346) (w 0xbc14a40b18cee 0x99418184991426 0x2c2017c3d90d5e 0x108421a8815030e)) (q (w 0x1fdc05480ad016a 0x17e4049882b0fbe 0x20dc41f80770b56 0x1b244c7829e8127) (w 0x17e404983d701ba 0x1dc00682ab0b56 0x131c5494093906e 0xfe4020857707a6))) (q (q (w 0xc241cb838307fe 0x25a400688070fbe 0x1cf442f8907121a 0xa7457e87390e76) (w 0x164c049851b08b2 0x20ac3ef80770556 0x34403883f106e 0xc0c0c28d468083)) (q (w 0x127c0808d9307b2 0x27c09740778cee 0x2d3c3ab807780ee 0x3bc28a8831050e) (w 0x208441b86a508b2 0x34403883d01be 0x24e3ef882b107e 0x1cec486807707cd)))) (q (q (q (w 0x3bc6fd830d0126 0x20f406f8821106e 0x193a049c00d100e 0x77429b812f07d6) (w 0x1d5c389829104f2 0x1cc11a89e3004a 0xc3428a832b0fbe 0x20843528dfb08b2)) (q (w 0x34403883d01be 0x24e41f88370126 0x8d45de80250e25 0x24c1ce8077013f) (w 0x37ec28a832b0fbe 0x20845ab875701de 0x20dc41f883d01be 0x1a9203bc00d100e))) (q (q (w 0x37c410807708ae 0x201c41f8837107a 0x305c4404077801a 0x12fc08682fd050e) (w 0x564458857b0022 0x19ac12e847f0726 0x16ac2fc882b0fbe 0xbb4396890d0c36)) (q (w 0x1c9c1be809710fa 0x228c3a4881502be 0x1a240ea87570e62 0xaac41b894f0e66) (w 0x4641f800d100e 0x11fc0ac80a11161 0x57c04b85ab0bf2 0x1cc44518749102a))))) (q (q (q (q (w 0x1ccc34481d50eae 0x20fc00682ab129e 0x131c69b4093906e 0x44279839d0126) (w 0x253c3978715106e 0x522008c2ab107e 0x213408b80f30582 0x115c1e286a707f6)) (q (w 0x1d2440a815f0022 0x1c9c43e88590b26 0x7543ab87311146 0x253c39988370d12) (w 0x34403883f0556 0x61c07081988023 0x20c45f98a390aea 0x37ec41085150a7a))) (q (q (w 0x186c41b882b0022 0xbb4397871511ae 0x1ccc344872710fa 0x1dc1558041129e) (w 0x460068807107e 0xdb2020c0010405 0xf6203bc08b0a1a 0x177c2bf88751ace)) (q (w 0x3274438408b85a6 0x24e187848f0686 0x1074364808b0fed 0x20f423086010022) (w 0x2084006880701be 0x2e74289803c8117 0xf6226845113f2 0x8c372835d0909)))) (q (q (q (w 0x20ac3ef803d08de 0x12746fd83d702ae 0x34403830d0742 0x4f2011c83d0b3a) (w 0x216445485730066 0x1d2448886e512de 0x11843ef883d0046 0xe8424e8dfb02ae)) (q (w 0x201c41b830d1afa 0x6bc0874023801a 0x24141a18065193a 0xc340ab84bb091e) (w 0x27a464e842e8067 0x12ec22882c70686 0x2dba01ec30d02ae 0x35cc378810b0aea))) (q (q (w 0x3d401e846f1226 0xaac430803301ee 0xe841868d7d0046 0x34403882b0fbe) (w 0x127441b8dfb02ae 0x1fdc364832a8047 0x34403808b0046 0x445b280238022)) (q (w 0x25fc12a81ca8067 0x1c7a032c8731582 0x121c020802f0572 0x8e404a87568117) (w 0x22a04ac8370446 0x34433b815d1a16 0x49a050c065012f 0xbc04581010122)))))) (q (q (q (q (q (w 0x5441698033090e 0x342c33b8023102a 0x2840a987570022 0x442e388371056) (w 0x20f41558023102a 0xcfa045c8210066 0x5340488955030e 0x263c3ab815f0b72)) (q (w 0x20f4155800d106e 0x205400882d30066 0x205400880970046 0x22c07980330046) (w 0x363c22e408b9042 0x48440185b30e1a 0x1a0c42c885f121a 0x20ac3ef867f0d02))) (q (q (w 0xb8204bc807061a 0xdbc04b88d9012a 0x19406880410e3e 0x37ec15588151056) (w 0x1960068837093a 0x3ac1818c49005d 0x54c3ab8347000a 0x19dc0ae8d0b00ca)) (q (w 0x205424e883d0b8e 0x24433b802e800b 0x3cc6e8814d0af6 0x57c00882d3000a) (w 0x37ec403830d035a 0x20f4155808b093a 0x205441b800d0066 0x251c5de40058046)))) (q (q (q (w 0x255419f84c718f6 0xb4c4fc8d670a26 0xb4c0a4402f801a 0xb4c3e4403381e6) (w 0x47c2c28033005e 0x36941d585a31382 0x263c23d87570726 0xaac06e88370836)) (q (w 0x1fdc195815d0022 0x20540068807000a 0x12bc02c40058046 0x2b546c987e10292) (w 0x461d680990032 0x2e42011c3a912ed 0x88460581c11a22 0x38c167819d0136))) (q (q (w 0x9144bd81fd1b26 0x261a017c0ef0b7a 0x2405185a10592 0x2641e802f047e) (w 0x327403581af1411 0x10f41a1809319a2 0x114c4de8075061e 0xbe15581570b26)) (q (w 0xc0c05f8d93001d 0x1c7c29689f90782 0x19dc1698d0b0406 0x1f7c0d7830a801f) (w 0x3400288071056 0x784165403382ae 0xcc068800e80b3 0x12ec017883f1a16))))) (q (q (q (q (w 0x1f7c00486c90fee 0x55c20e80051056 0x201c410830d102a 0x7742564009801a) (w 0x16ec07986e50236 0x109c21e81a30126 0x26f40e782c50586 0x55c41587df08a6)) (q (w 0x20f41558005064e 0x3e006880701be 0x219402d857b15d5 0x68c1698be9096e) (w 0xc9c007883f0a4e 0x2054004800d000a 0xd0c64e884a8013 0x1b3a007c39b02d6))) (q (q (w 0x3d40078e0b00ba 0x114c18788551226 0x1314010830d0656 0xfa007c15700e6) (w 0x55c536890508c6 0x61c004403380e6 0x1764b6871e8013 0x8c02e80011bbd)) (q (w 0x20f407785f502ba 0x6004800d000a 0xb843c281e30701 0x16c41a88a990047) (w 0x217c43e8687129e 0x164c31a86330c76 0x169c0fb818c80bb 0x1964588de1114a)))) (q (q (q (w 0x2592035c2cf16c1 0x77467288f30f0a 0x19438f806b0206 0x1fdc307834306aa) (w 0x34c07980f719a2 0x44c50480d101ba 0x16ac41587df022a 0x164c004815d0556)) (q (w 0x201c22c84570002 0xbb40114075801a 0x1a1c4a785b11532 0x18cc31d885f10fa) (w 0x164c22c80750c6a 0x34403882b0fbe 0x40a011c0010556 0x1d61db89951b26))) (q (q (w 0x1844b78399076a 0x1424b883f0046 0x162011c00902ba 0x3743fb867700ca) (w 0xe0202cc00501a2 0xbf43c281e705da 0x197c024887d0d0e 0x18d4319863b118a)) (q (w 0x196155811106ee 0x20c0b0841b08f5 0x1940798083825e 0x20ac3ef845900b2) (w 0x42d5800d100e 0x1d5c00483b502ba 0x196002802302a6 0x194030839900e9))))))) (q (q (q (q (q (q (w 0x1d5c1da8ab3107e 0x140ae802302a6 0x387c2d840238012 0x8a032c593129e) (w 0x29fc19a4023830e 0x231432f80490d0e 0xaac08a86350c76 0x2ac1ba8d2880eb)) (q (w 0x21f43138afd014e 0xd8c117867f0d0a 0x11c16182c50cc6 0x1643ab408b8b26) (w 0x77414a807f0116 0x192c30786210cc6 0x1d406880d901a6 0xc3c02382c50586))) (q (q (w 0x142a1882b0fbe 0x240ae82ab0b56 0x201c00080230b26 0x7841cc4001801a) (w 0x20a011c0fb1b26 0x79c076405982ba 0x217c02487b104e2 0x16203fc2ab118a)) (q (w 0x54c3ab83b50046 0x2400680050002 0x424b883e8003 0x1492000c009000a) (w 0x110c57e86d10682 0x21f448682fb1a9a 0x1a04341817709ee 0x74c67283670cfe)))) (q (q (q (w 0x1c2434a86dd1572 0x34c3258c9d0c1e 0xb0c03a80dd01b2 0xaac1878047058a) (w 0x61c00040478b26 0xedc011812e8003 0x25bc1da807300c2 0x600280090002)) (q (w 0x19aa002c9090b95 0x1cf42a388510526 0xaac342872f0d7e 0x8e0bd83228013) (w 0xd3202cc459182d 0x1a0c1d28071011a 0x1a04462867f11ae 0x192030c6850e2a))) (q (q (w 0x22038c8871902 0x221c22b8c171716 0x1a9470382c50586 0x1d626182350556) (w 0x183a041c0c11011 0x21640e283c7140a 0x1bc437286890c7a 0x55c229830f08de)) (q (w 0xa2c000408b8742 0x22c36b8824811b 0x1f5c003881b0fa6 0x234000800d0106) (w 0x404180070f86 0x236a045c08d001a 0x1a644d783d50d16 0x25f422b839d0c66))))) (q (q (q (q (w 0x14543528887111e 0x256039830d0986 0x13c405d870f0f99 0x179444189f50fca) (w 0xc3404a88190b3a 0x2034261880f0f9e 0x20c11a832b000e 0x25e000813f001a)) (q (w 0xb043b4870f0521 0xaf40138091029a 0x115c0ad812f03ba 0x171c3528887046e) (w 0x203426187cf046a 0x4fc003807900e6 0x20c045809701e6 0x9e0468001001a))) (q (q (w 0x137c3f687d70119 0xcac01387f9000e 0x9e00680010106 0x207c41387db001d) (w 0x204c0468125000e 0x404180271072 0x1dec0fd4027801a 0xb5a03cc001004e)) (q (w 0x4bc3a5408b8dae 0x1fc404a8b5701e6 0x73404582350f8e 0x1c230801f0246) (w 0x1fd401381fb0be6 0x4041832b00f2 0x51200fc08d001a 0xda400982690e66)))) (q (q (q (w 0x1cc1558157046a 0x130c40087cb003e 0x3400080070ffe 0x35f409d87228027) (w 0x7c03982ab02ae 0x34da009c08d0026 0x1c422e839d09e6 0x1c4c39d870d06fe)) (q (w 0xaac11a80250e5a 0x130c40787cf07ae 0xa5a013c007101a 0x145c279861b10b2) (w 0x27c69b86a30d32 0x94389830d1526 0x2f1a038c4c3046a 0x1bec0dc86d100fa))) (q (q (w 0x1b3c36586590d3e 0x2c7442184f10a8a 0x1cc2618595078a 0x15bc44c4079846a) (w 0x1e432d85b30796 0x1cb40388397073a 0x9c1558235004a 0x203c3e783d7061a)) (q (w 0x1ff4003880d0986 0x400f800d0026 0xe6c4884013811a 0x3dc01e8027887a) (w 0x1f6c0ab803301ea 0x1c40f8073104e 0x215421e8dce807b 0x109c011842b0042)))))) (q (q (q (q (q (w 0x1cc01e82ab02ae 0x1f6c00f8a2d1a2e 0x4003881f104e 0x4c409800d100a) (w 0xbc41424013811a 0x33c08f86090a1e 0x52c5b48149029a 0xaac70382c102ba)) (q (w 0x1dac35d403d92f6 0x1a1403089210e2a 0x1d341d281d50d06 0xf440585ed116e) (w 0x343e588010ffe 0x1c68b8013082e 0x7c11a82ab0002 0x32541f9403d811a))) (q (q (w 0x263c34180d1121a 0x7d2030c3a503aa 0x143c2c084810b12 0x2441c688f902b2) (w 0x40403087510ad6 0x16f44bd80e302ba 0x1c68b8013082e 0x23400f82ab0002)) (q (w 0xe4c58a809e80e3 0x240203cc51508f6 0x21c1788b9f009e 0xb040ac800b0a1e) (w 0x1a0c0488489071a 0x942b58b2901c6 0x8d43f3875b12f6 0xaac030815d00f2)))) (q (q (q (w 0x105c2de898107ae 0xf403880071a2e 0x40468013003e 0x18642f8064807b) (w 0x8cc70480250d05 0x240406b804e80e3 0x21c1788077173e 0xe3400581590a1e)) (q (w 0x1c43aa856b0122 0x1f6c1eb815d0202 0x38a027c81f0556 0x105c2de804f12f6) (w 0x7c0468d17000e 0x201400080070026 0x1ff2009c00d007a 0xc4406403d8536))) (q (q (w 0xd40ca87168063 0xc5432c861b0d76 0x1d41df80dd04d6 0x8d43e7880f0fda) (w 0xf4018808d0fae 0x16ac0008007001a 0xd600f82ab0026 0x7c2d585111025)) (q (w 0x355201ac0350026 0x1bec29e404f85a6 0xa7413680090aea 0x14428a80dd0556) (w 0x1522004c3bf0b26 0x14617282eb197a 0x138427280490a91 0x37415580510012))))) (q (q (q (q (w 0x10fc21b81328013 0x37402982c50586 0x20043ff87eb199a 0x1184009800d0f96) (w 0x8d401a801f0556 0x4003808d1a2e 0x1a46e7804480a3 0x374443843f086e)) (q (w 0x1f4c40d87ef0086 0x115c39680648087 0x1f1c3528887004a 0x14402180090fe2) (w 0xd415584610026 0x23468b801f046a 0x33b2004c001000e 0x51c3a6804382b2))) (q (q (w 0x1fac40580e70bda 0xaac0098001001a 0x2401a808d003e 0x51c0218750808b) (w 0x1fbc41280e70bda 0x1d2a028c2ab000e 0x1c42f681470086 0x1c68b87c70ff6)) (q (w 0xe5c28b88108087 0x276445f80f51bce 0x37411a830d10da 0xefc06e8437062a) (w 0x11402880431306 0xd415580130012 0x1c0468d17003e 0x16413c40098002)))) (q (q (q (w 0x21f438a8cd51902 0xcca021c7270e5e 0x3dc4d78de713d2 0x2d7c32e837b05c6) (w 0x1a6c3638739041a 0x1f6c516807f0c6a 0x10fc2c983bf104e 0x201406e8619086e)) (q (w 0x1fd4003881f0556 0x400f800d0026 0x1b3442140458012 0x3d46f3845918a6) (w 0x3741df886d13b2 0x186421b8045062a 0x209c003881f0b26 0x1fd415580dd077e))) (q (q (w 0x2400688050026 0x13a00fc001003e 0x23443680f302ba 0xd400f883b0bda) (w 0x1c40f80130fea 0x3400488050002 0x242a181b48013 0x1c3ff88010f96)) (q (w 0x340008083011a 0x104411282e08027 0xfc4628687087a 0x4540bb86350c76) (w 0x1cc0ab82ab0282 0x143c6248472803f 0x2bc169816d0016 0x7c06880358bd6)))))))) (q (q (q (q (w 0x1fac40585430f96 0x20c04680090026 0x1ff2009c00d0002 0x43f58013025a) (w 0x1d32009c00d0012 0x17dc15580e70956 0x340468083007a 0x24000801307ae)) (q (w 0x18140b7826c8027 0x18d431c8177118a 0x8cc106806d0046 0x1cc26280dd02a6) (w 0x1fec20c871c803f 0x12ec017403d8ff2 0x11ca007c00f061a 0x22017c00b0a1e))) (q (q (w 0xfe000808d04a2 0xd0c30781c703a5 0x8c0498cd101ea 0x23c155843d086a) (w 0x114c187803f1046 0x1f4c2e3808d02ae 0x4c00080071036 0x114096880c808b)) (q (w 0x1160008009000e 0x17c42e282bd0029 0x5600484fd0002 0xb94174885b0da1) (w 0x13945928a8a809f 0x114c027800f09c6 0x19aa007c4c502ae 0x1a1c36881d306ae)))) (q (q (w 0x44c31c863b0d3e 0xc342628073120a 0x1a02027c45908ae 0x3d407b819b00c2) (w 0x115c22c804f00ba 0x1cc02382ab001e 0x9bc5494047801e 0x194396890d0da2)) (q (w 0xc34262845708b2 0x14dc161828e809f 0x2c740d882ed109a 0x1a2432c885f0e7e) (w 0xffc36786c71286 0xaac18684c510ba 0x518b26 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031669),(1,18777313042187366711442504163709329414),(2,38387896273766103323918406),(3,2040039),(4,1966133),(5,14631420108),(6,1761333),(7,4685936918815998124073),(8,5030634340743273893329068308447377),(9,704565),(10,16978976809),(11,426017),(12,8892267487368991350926),(13,4169401036213244305413),(15,262474421304599458074799185937),(16,3837359664329499344904),(17,270245117452091397),(18,1042376948950021310359271768105),(19,37782769222615993046794248),(20,9408974521053518495959),(21,1035951623782260777),(22,8486358049655553663017),(23,9187564040476998410446),(24,9298194964223439454261),(25,2535558721304586484407609086779414),(26,1148554810352115860),(27,138002468020357),(28,12913153249393488019533),(29,1022603762376939002492990849127),(30,616564265526762257290722508884),(31,2072629),(32,123709353992340),(33,518611431217524309896052434413621493481513),(34,117106512019509),(35,172884213855163228780273977545208740782112),(36,1878069771338424340),(37,140754603081943),(38,6896712543703496560643748416192532),(39,11602063195353064818038578487848510898366446903312),(40,21104030011615698049310916931800449032),(43,12483674284),(45,109414159106183),(49,8892303539258707329169),(50,63140905975320217622819765365561114684),(51,16979255381),(53,113811198836886),(55,16980590766),(61,9664798761),(68,886442144159771058421271158823),(70,434216),(78,74958713946827931051933728),(82,12685000756),(87,17181958363),(94,18777495616067495222860172621615841324),(97,139104060031148),(98,12684992564),(99,1873554075673985065),(100,7010483408622471749767),(101,1148536114426151056),(102,1842040974185308206),(107,1564844),(113,9798992004),(114,32988100460561),(116,10000310324),(120,140199410892852),(129,95669055651990),(131,118209446797447),(140,846774597487591476),(147,104463672189070),(149,1466420),(150,136905372737749),(151,11543953553),(154,14429814929),(156,140203907621036),(159,138555176222816),(160,4612122896730717061128),(162,14020088499305101885472),(170,855778497939030148),(180,11611185204),(182,1148554810352066750),(184,1139508573870653492),(185,140202162405542),(190,16980517089),(191,1315079681447600132),(193,11074052148),(196,774709854475821097),(197,279249567927762964),(208,1035923583015108649),(213,16980090932),(216,1711436586065436741),(236,3579082731498989207584),(247,4686022494354065981472),(248,1878068120661958733),(257,118761551667348),(260,38387564200829983886983176),(266,117112150016204),(278,1892404),(293,8744716073670656098356),(300,426024),(301,14429610036),(303,959349193935314996),(314,1032474032877309665139050577926),(315,140204712927284),(324,139104395993140),(327,4132561606655657492524),(328,500916748117353100192416018915258127450153),(347,959382182505259060),(349,33853944744784538091667500),(360,876630),(374,14094753694022233456687),(391,51682885238791),(394,3800421137434477232135),(400,126458200178887),(405,8322211925),(417,15053020595190753755202),(436,508963389251592212),(437,138552828133500),(455,2039860),(488,1085495067840979108),(507,9408920467960707153961),(510,208924121587765),(512,1148550411231789246),(514,14295408692),(530,631418941240133599604061159465),(559,311992929939422362203222278210),(569,1121528813534683332),(570,846774597219033140),(572,97868145918004),(577,1139507474359001140),(582,11806479219254102458409),(587,17114734817),(594,38386973832971926143926280),(597,140753663434897),(601,118211795779636),(605,4612122917624860950560),(608,1130522268021194885),(623,1139537163924963430),(643,1085481873164501165),(647,119861063303365),(667,89464532510094128935411720),(685,117112082309172),(745,314468810017979611403778146310),(755,140204713058509),(770,3481897),(771,10920981455571303841809),(776,1842008532686258180),(781,3547445),(797,3514649),(798,3547417),(801,3252517),(803,3350821),(812,3547433),(827,1745043),(829,31434358922440823179313160),(836,3547457),(848,1333122667527872550),(850,572019281996005463),(866,2810153),(868,68725986992181),(872,1477237308465381417),(886,3837283093786830995464),(890,1261055727171272711),(907,51177427936563469212387987541813526534),(911,136354073264332),(922,3137845),(956,140204511453359),(958,1585335794821406800),(1008,136349240836228),(1057,1540287703718486098),(1062,1720444885033271358),(1063,16912449588),(1065,3579091732647842676758),(1066,3468379737510031573000),(1068,3383639),(1071,3416445),(1075,14093884496544566927422),(1078,3800421139084550152214),(1082,138003206545556),(1086,3383679),(1091,4685981958660562739248),(1092,209460992016416),(1101,3416405),(1105,3514721),(1106,120409141018772),(1131,3383655),(1132,1441214007192395808),(1133,99143871166979901547937796),(1138,38388006967746290587664416),(1140,1715904446934171668),(1145,4686035995257343541280),(1154,3837283093786831011848),(1158,3449161),(1159,120411020501140),(1160,31435650392705809076453384),(1168,3449129),(1184,3121495),(1185,3514711),(1188,140204444623064),(1197,4169234399178136928264),(1218,1783483730447679532),(1250,140204444508385),(1257,8707709976289488437393),(1260,3800421139085556785172),(1262,3579082725447983857672),(1266,136905372737681),(1270,153934379614228),(1273,14021056788617746849869),(1276,17114808558),(1278,3449113),(1289,1017921279536398484),(1290,314470321470415540720478142508),(1327,4685909893919564873760),(1334,153934379614230),(1339,136353871487108),(1345,208915598639163),(1355,115465402853049207104331808),(1364,118210252128422),(1370,1139515171947372722),(1371,54500498020118270004719266001252843526),(1406,1720444885033402462),(1407,923341288442593425),(1410,8892267488468502978700),(1419,16711122996),(1432,279807698175895011507852148768),(1455,188023401275411),(1456,932349588215693462),(1498,1657386792662138897),(1531,38388006954232195318456352),(1532,732948758678933967724783665156),(1535,13577312605487772336169),(1542,14430126278),(1547,309519165997544756919495245870),(1562,1711436586065559597),(1567,2576128491667288936085707345477676),(1572,124808865546388),(1595,4685981958660562739208),(1605,188567720722440),(1620,175928370511920),(1625,1860043276791988246),(1629,38388006954236044213231703),(1640,1842020080779714564),(1658,1012738319093439253098075930628),(1685,104465551376519),(1692,1639371844329504829),(1737,16644235396),(1762,2576175536713622981926657091674158),(1766,1010196854899879905402200621122),(1776,120407261872268),(1795,38388006967746290587762729),(1797,1540300898462031959),(1803,2535563672762512274618840083185730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2610774 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x210c032857711d1 0x1c5a029c2ab1c16 0x12439f853705da 0x250c34486590c36) (w 0x12615586cf0d8e 0x147c136873515f9 0x12442180530aee 0x131403980f70212)) (q (w 0x13c02882ab001e 0x11e155804702a6 0x150c000803f027e 0x3c03983d70012) (w 0x13e009808d008a 0x4004812d0f9d 0x13c096880e80a3 0x234004800f00a2))) (q (q (w 0x11602280130002 0x3400784df0061 0x2340098001000e 0xdaa007c461008a) (w 0x1fc43e3803f008e 0x4003800d0fde 0x3c02280090a86 0xfe04680730026)) (q (w 0x1c01889e50ea1 0x19c02280090002 0xcac06e82ab01ca 0xc60468013007e) (w 0xcac2e980491085 0x1d4a022c4c5077e 0x112023c80f13ca 0xc5407a804705ca)))) (q (q (q (w 0x394018886d13b2 0xcac1df80dd0556 0x240008073007e 0x3e007808d0026) (w 0x116428f83130009 0x5040688c48800b 0x179c1e8882302ea 0x2bc005802f0a1e)) (q (w 0x20942f582d302da 0x1c00484d5001e 0x1fbc04680730002 0x2152018c001000e) (w 0xce0ab80730066 0xcc66880270685 0x210415584bb0046 0x3c4198021002a))) (q (q (w 0x234262815700e6 0x560098031061a 0x1bb40c483930a0d 0xd41e880d101d6) (w 0x2bc0b6850f0016 0x23403984d505a6 0xd600080090bd6 0x9c42f83fd0685)) (q (w 0x334434a88db0d36 0x12ec01980230042 0x55c03985ab0556 0xc340ab80348047) (w 0x4c0468031098a 0x135401e4015802a 0x40068023002a 0x1314230800f0012))))) (q (q (q (q (w 0x4c018830d011a 0x129c0798088802b 0x18f446b8a6d0946 0x1b4416986a30d32) (w 0x5417282eb0fce 0x55c01884c5061a 0x56007808d0026 0x8e3fd812d1031)) (q (w 0x5b4017857b0bbd 0x8c2f582d3015e 0x400a8009001e 0x3c24b8022805f) (w 0xbc3f680010012 0x125c4064015802a 0x240008007104a 0x4c19586c9001e))) (q (q (w 0x12ac3ad4007802a 0x20cc40c801f0bee 0xaac00780090002 0x2764172832b0d92) (w 0x3e046801301ba 0x252423989c50831 0x2bc169816d0016 0x24000800d0bd6)) (q (w 0x276417a800f07ae 0x4c00a80dd000e 0x35c5544001811a 0x2621e8dcc800f) (w 0x2641d680190205 0x229457f800a801b 0x35c06480e28017 0x47c6f080850102)))) (q (q (q (w 0x3124509400f8cee 0x3e007850f025e 0x4e00081ab0b85 0x303402d825b01c5) (w 0x4ac06b83c90606 0x5c400ac4b30002 0x7e43a80128033 0x62011c001109d)) (q (w 0x40958023080a 0x8e00082588033 0x13f40008405003d 0xc3c0018852803f) (w 0x1cc3ef8453094a 0x41d0823502ae 0x4c12583f28007 0x420281ab07da))) (q (q (w 0x20dc001883f0b3a 0xf5c230841d003e 0x8c41e8019100e 0xc14488148007) (w 0x2362009c001107a 0x1c4c2a6829103d2 0x9428a84570d06 0x8b400b88210d4a)) (q (w 0x1cc63b82350fbe 0x201c1eb8001098e 0x8c00988370032 0x4c13b883e8027) (w 0x441e8003102a 0xe3a001c001162e 0x412f40138002 0x7e1ad82ba8033)))))) (q (q (q (q (q (w 0x409581a71a55 0x2c03d805e804b 0x1ac0d3809b0642 0x101409b811d00ae) (w 0x2e000810102ba 0x101409584790029 0x4200ac8070002 0x3c06b800d0482)) (q (w 0x56c20284790032 0x215404e851301e6 0x131409584531976 0x20841868003002e) (w 0x8c0398015045a 0x13043f0400d8002 0x3c438f80250ef2 0x11e4101890f0cee))) (q (q (w 0x4169812b080a 0x118420e800d107e 0x2412006c01507ea 0xda41d0801b19a2) (w 0xd0c0068837046a 0xc25d8021004e 0x131403987df1056 0x208400a830d0046)) (q (w 0xe0008017045a 0x4ac00584750fc1 0x2e000815d0cee 0x2d840aa82150ab5) (w 0x4202804102ba 0x18cc1de8cb2801b 0x364c0898303056e 0x2c052800d01e6)))) (q (q (q (w 0x4ac202847901ae 0x8c039822d1042 0x205400b801507ea 0x22001c0010006) (w 0x244400d890519a2 0xc341b483a10042 0x55c261823500e6 0x41c780028013)) (q (w 0x11c4227801e8007 0x2e2d78a9708da 0x362d78d390b65 0x18d2007c50113a5) (w 0x4608a89dd04ea 0x31200ac00104b5 0x408c40198002 0x7e000812a8037))) (q (q (w 0x5a2012c00102fd 0x40c1402f8002 0xce00081aa8063 0x3c201ac00117f1) (w 0x40b8403d8002 0x106000822c807f 0x5a022c00101d1 0x424140178002)) (q (w 0x60008478808f 0xd2024c17d1079 0xd63238611032e 0x1c1c1a184370019) (w 0x36c06a8034801b 0x33446458b5e806b 0x2504705404f8c22 0xbdc0278343001a))))) (q (q (q (q (w 0x1418a89d905f2 0x13e03983bf0b26 0x1460f881b1018d 0xefc01a86c519e9) (w 0x3201ac0d501b6 0x7c461f405380a2 0x1ce415682a5032a 0x164c4338e070412)) (q (w 0x16c40288dc480b3 0xb141618c170086 0x1a94443845700b2 0x1cc11a84c30b26) (w 0x1460af802c8087 0x4c02cc0030fed 0x41c55a805680b7 0x15e00f801501c6))) (q (q (w 0xecc0438b050185 0x13f4031815b008e 0x88c1198757020a 0xfc00340478046) (w 0x19ec0c5819101a2 0x13140398017003e 0x1e01180411042 0xfc00d803100ad)) (q (w 0x195c31d89ed01a2 0xb0455481910d42 0x13140198047000e 0x8c00f8003083e) (w 0x20f40208821002e 0x12441b4033906e 0xec38740338066 0x107c0038bff0582)))) (q (q (q (w 0x20f411a8003102a 0x208428a80230986 0x1a001c0330082 0x10441e80030056) (w 0xe0118033046a 0x5cc4fc821900dd 0xc41f859d003e 0x3440004003907a)) (q (w 0x4d4017800e800f 0x8c11182330eae 0x1df44f98a14801f 0x1a1c44d885f1146) (w 0x3c16f81ef0d02 0x23cc15082ad054a 0x164c3ef801714be 0x208402d80030876))) (q (q (w 0xb2017c8150082 0x8cc3ab803382b6 0xbc1608aa90046 0xee020801f106e) (w 0x217c43e88a30015 0x164c328864f0cae 0x6dc00e80248017 0x2614321800b0366)) (q (w 0x222461a400b8046 0xec005801d855a 0xb141618aa90322 0x205421d802f0582) (w 0xfd41688017003e 0xc2c987df00b6 0x64007400b906e 0x8cc3ab8837026a))))))) (q (q (q (q (q (w 0x1b8c01c400f8046 0x2a0c2d780cd051e 0x213470b88f3186a 0x148428f887d10be) (w 0xb7c0f7867f0d02 0xfd41688017001e 0xc2c987df00b6 0x2c23080411042)) (q (w 0x8c02080508033 0x2c0158018804b 0x8c26280230082 0x2f2005c0411042) (w 0x2cc400e8455089e 0x1f7c40a843b17ee 0x1c6c5da40198b26 0x943ab86070cb2))) (q (q (w 0xb0c55481910032 0x130c47282c1058a 0x7c00582350a2a 0xfd416880170046) (w 0x104410800300b6 0xb4c01681728017 0x7c119875702b6 0x2c41f80230082)) (q (w 0x7fc066800c8033 0x117c01e8429028a 0x27cc02680d10002 0x228c3be846d06e6) (w 0x1a1c44d885f13fa 0x6465486810d06 0xfd41688017003e 0x10ec005883f0fbe)))) (q (q (q (w 0x3602d8003102a 0xf402a81270001 0x8c020801f0342 0xc4094801a8003) (w 0x85c0718127029e 0x32c00a8001020e 0xcc00f8173020a 0x7c00682c102e6)) (q (w 0x2c41f80230082 0x1e00f8006801b 0x8c00b800f0315 0x3441b8139000e) (w 0xa1200ac00b107e 0x1a8401b819114ee 0xb0430284010bbe 0x27b400a84c50c72))) (q (q (w 0x17bc09c8007001e 0x8c00f8837001a 0x20fc0208821002e 0x16ac01440078016) (w 0xc2a1800b107e 0x181c3ab400d800e 0xb4c0b98191004a 0x7c24686831242)) (q (w 0x1c2618003046a 0x3401180411042 0x6a001c00b107e 0x1092007c031008a) (w 0x41402583f708ee 0x150c00680030582 0x7c005883f000e 0x201c00980230082))))) (q (q (q (w 0x3a003c0130007 0x382c55b400b803e 0x18f442c890d0dea 0x14c39987270e5a) (w 0xc3402780d5006a 0xefc002802300e6 0x1f7c00b832b0b26 0x1c41580411042)) (q (w 0x10441084c500b2 0xc5400840058046 0x7640138343006a 0x1cc18684c50042) (w 0x8c00b88150876 0x1f7c02c83bf0656 0x1c41580411042 0x1441f8837092e))) (q (q (w 0x10c19540058026 0x164410882b0fbe 0x8c00280410006 0x1f7c004832a800f) (w 0x1441580411042 0xe00180590046 0xa140a682170001 0x2a000c2d3003e)) (q (w 0x364c039895b0542 0x20540ae800101e6 0x8c003883f0006 0x98005002e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h15 h27 h28 h32 h36 h44 h58 h59 h64 h78 h79 h91 h92 h100 h110 h111 h114 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2610774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4127,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1130 21),Z2198,(R Z3316 u96 96)⟩,⟨(R u78 Z284 78),(R u92 (R u91 Z1373 91) 92),(R Z2487 u110 110),Z3615⟩,⟨(R u91 (R u79 Z555 79) 91),(R u114 Z1757 114),(R u114 Z2792 114),Z3810⟩,⟨(R u114 Z922 114),(R u37 Z1974 37),(R u121 Z2942 121),Z4007⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4151 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1180,Z2276,Z3384⟩,⟨(R Z349 u69 69),Z1500,Z2613,Z3658⟩,⟨(R u78 Z650 78),(R Z1812 u100 100),Z2824,Z3861⟩,⟨(R u91 Z970 91),(R u36 Z2028 36),(R u121 Z3138 121),Z4027⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4167,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1218,Z2350,Z3488⟩,⟨(R u1 Z411 1),Z1553,(R u36 Z2653 36),Z3713⟩,⟨(R u79 Z753 79),(R u37 Z1879 37),Z2858,Z3886⟩,⟨(R u92 Z1029 92),(R u57 Z2070 57),(R (R Z3207 u110 110) u122 122),(R Z4047 u60 60)⟩⟩,⟨⟨Z141,(R u121 (R u91 Z1274 91) 121),Z2435,Z3522⟩,⟨(R Z484 u14 14),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3756⟩,⟨(R u78 Z818 78),(R u37 Z1913 37),Z2906,Z3983⟩,⟨(R u21 Z1078 21),(R Z2142 u58 58),(R (R Z3262 u111 111) u123 123),(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4131,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1142 21),(R (R Z2219 u111 111) u123 123),Z3321⟩,⟨(R u78 Z291 78),(R u92 (R u91 Z1424 91) 92),(R u114 Z2577 114),Z3619⟩,⟨(R u12 Z566 12),(R u36 Z1770 36),(R u114 Z2796 114),Z3820⟩,⟨(R u114 Z927 114),(R u101 Z1988 101),(R u92 Z3096 92),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4155,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1191 32),(R u37 Z2290 37),Z3399⟩,⟨Z378,(R u32 Z1511 32),(R Z2619 u59 59),Z3665⟩,⟨(R u78 Z700 78),(R u36 Z1819 36),Z2838,Z3874⟩,⟨(R u91 Z980 91),Z2045,Z3155,(R Z4031 u60 60)⟩⟩,⟨⟨Z113,Z1227,(R Z2354 u14 14),Z3501⟩,⟨(R u65 Z441 65),(R u91 (R u79 Z1591 79) 91),(R u114 Z2674 114),Z3719⟩,⟨(R (R u79 Z773 79) u111 111),(R u101 Z1891 101),Z2872,Z3905⟩,⟨(R u21 Z1057 21),(R u121 Z2093 121),Z3231,Z4082⟩⟩,⟨⟨(R u12 Z155 12),Z1305,(R (R Z2456 u44 44) u64 64),Z3546⟩,⟨(R u78 Z502 78),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z3760⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1938 101),Z2910,Z3991⟩,⟨(R u21 Z1085 21),Z2158,Z3293,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1157 85),Z2250,Z3327⟩,⟨(R u79 Z331 79),(R u21 Z1449 21),(R u114 Z2586 114),Z3637⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u36 Z1775 36),Z2803,Z3827⟩,⟨Z936,(R Z2009 u111 111),Z3105,Z4015⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4159,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1197 32),(R (R Z2325 u110 110) u111 111),Z3430⟩,⟨Z389,(R u78 Z1532 78),Z2636,Z3680⟩,⟨(R u78 Z714 78),(R (R u36 Z1839 36) u44 44),Z2842,Z3878⟩,⟨(R Z1010 u28 28),Z2052,(R (R Z3180 u58 58) u64 64),Z4037⟩⟩,⟨⟨(R u65 Z118 65),(R Z1234 u96 96),Z2387,Z3509⟩,⟨Z459,(R u91 Z1597 91),Z2680,Z3733⟩,⟨Z777,(R u101 Z1898 101),(R Z2883 u64 64),Z3911⟩,⟨(R u85 Z1062 85),(R u121 Z2106 121),(R (R Z3236 u59 59) u64 64),Z4086⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1314 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3566⟩,⟨(R Z509 u76 76),(R u101 (R u65 Z1703 65) 101),Z2753,Z3764⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1959 37),(R u57 Z2925 57),Z3997⟩,⟨(R u85 Z1107 85),(R (R Z2168 u110 110) u122 122),Z3301,Z4118⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,(R u85 Z1168 85),(R (R Z2271 u76 76) u100 100),Z3337⟩,⟨(R u79 Z335 79),(R u85 Z1488 85),(R (R u114 Z2592 114) u122 122),Z3652⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1808,Z2813,Z3831⟩,⟨(R Z957 u27 27),Z2019,(R u57 Z3117 57),Z4021⟩⟩,⟨⟨⟨Z87,Z4163,Z87,Z87⟩,(R u32 Z1202 32),Z2340,Z3436⟩,⟨Z403,Z1544,(R Z2644 u123 123),Z3707⟩,⟨(R (R u78 Z721 78) u110 110),(R (R u36 Z1843 36) u44 44),Z2852,Z3882⟩,⟨(R Z1015 u28 28),(R Z2059 u100 100),Z3193,Z4043⟩⟩,⟨⟨(R u65 Z128 65),(R Z1256 u27 27),Z2399,Z3515⟩,⟨(R u12 Z473 12),(R u32 Z1609 32),(R u114 Z2688 114),Z3746⟩,⟨(R u32 Z797 32),(R u37 Z1907 37),Z2888,Z3916⟩,⟨(R u85 Z1069 85),Z2135,Z3252,Z4093⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u92 (R u91 Z1368 91) 92),(R (R Z2482 u110 110) u111 111),Z3606⟩,⟨(R (R Z538 u15 15) u27 27),(R u36 Z1727 36),(R Z2776 u50 50),Z3787⟩,⟨Z895,(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4003⟩,⟨(R u85 Z1111 85),(R (R Z2191 u44 44) u59 59),(R Z3312 u96 96),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1131 21),Z2205,Z3317⟩,⟨Z285,(R u92 (R u91 Z1375 91) 92),Z2488,Z3616⟩,⟨(R u79 Z556 79),(R u114 Z1758 114),Z2793,Z3813⟩,⟨(R u114 Z924 114),Z1983,(R u121 Z2943 121),Z4008⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,(R u37 Z2278 37),Z3388⟩,⟨Z353,(R u32 Z1501 32),(R Z2615 u59 59),Z3660⟩,⟨(R u78 Z651 78),(R Z1813 u100 100),Z2826,Z3866⟩,⟨(R u91 Z971 91),(R u36 Z2029 36),(R u121 Z3143 121),Z4028⟩⟩,⟨⟨(R u1 Z102 1),Z1220,(R Z2351 u14 14),Z3491⟩,⟨(R u1 Z421 1),(R u32 Z1557 32),Z2654,Z3715⟩,⟨(R u79 Z764 79),(R u37 (R Z1888 u5 5) 37),Z2859,Z3899⟩,⟨Z1038,(R u57 Z2074 57),(R (R Z3209 u110 110) u122 122),Z4048⟩⟩,⟨⟨(R u12 Z149 12),(R u121 (R u91 Z1277 91) 121),Z2437,Z3524⟩,⟨(R u78 Z491 78),Z1659,(R u37 (R u21 Z2716 21) 37),Z3757⟩,⟨Z830,(R u101 Z1932 101),Z2907,Z3984⟩,⟨(R u21 Z1080 21),(R (R Z2143 u44 44) u58 58),(R (R Z3263 u111 111) u123 123),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1143 21),(R Z2220 u123 123),Z3322⟩,⟨(R u78 Z293 78),(R u92 (R u91 Z1429 91) 92),(R u114 Z2579 114),Z3620⟩,⟨(R u12 Z567 12),(R u36 Z1771 36),(R u114 Z2797 114),Z3823⟩,⟨(R u114 Z928 114),(R u101 Z1996 101),(R u92 Z3097 92),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4156 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1193 32),Z2299,Z3417⟩,⟨Z379,(R u32 Z1513 32),Z2626,Z3666⟩,⟨(R u78 Z703 78),(R u36 Z1822 36),Z2839,Z3875⟩,⟨(R u91 Z982 91),Z2046,Z3158,Z4032⟩⟩,⟨⟨(R u65 Z115 65),(R Z1229 u96 96),(R Z2355 u14 14),Z3505⟩,⟨(R u65 Z447 65),(R u91 Z1592 91),(R u114 Z2675 114),Z3721⟩,⟨(R (R u79 Z774 79) u111 111),(R u101 Z1894 101),(R Z2880 u64 64),Z3907⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2096 121),(R (R Z3232 u59 59) u64 64),Z4083⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z1310 u28 28) u58 58),(R Z2457 u44 44),Z3560⟩,⟨(R u78 Z503 78),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3761⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),Z2911,Z3992⟩,⟨(R u85 Z1103 85),(R (R Z2164 u110 110) u122 122),Z3295,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4137,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1158 85),Z2252,Z3328⟩,⟨Z332,(R u85 Z1475 85),(R (R u114 Z2588 114) u122 122),Z3639⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1782,Z2806,Z3828⟩,⟨Z942,Z2011,(R u57 Z3106 57),Z4016⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4160,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1199 32),Z2330,Z3432⟩,⟨Z400,Z1533,Z2639,Z3684⟩,⟨(R u78 Z718 78),(R (R u36 Z1840 36) u44 44),Z2849,Z3879⟩,⟨(R Z1011 u28 28),Z2053,(R (R Z3181 u58 58) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z125 65),Z1235,Z2388,Z3510⟩,⟨(R u12 Z462 12),(R u91 (R u79 Z1598 79) 91),Z2682,Z3735⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 (R Z1904 u69 69) 101),(R Z2884 u64 64),Z3912⟩,⟨(R u85 Z1064 85),(R u121 Z2109 121),(R Z3237 u59 59),Z4089⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u92 Z1325 92),Z2478,Z3568⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),Z2767,Z3774⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1960 37),(R u57 Z2926 57),Z3998⟩,⟨(R u85 Z1108 85),(R (R Z2169 u110 110) u122 122),Z3302,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4148,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1169 85),(R (R Z2273 u76 76) u100 100),Z3339⟩,⟨(R u79 Z343 79),(R u85 Z1490 85),(R (R u114 Z2593 114) u122 122),Z3653⟩,⟨(R u79 (R u78 Z645 78) 79),Z1809,Z2814,Z3832⟩,⟨(R Z962 u27 27),(R u36 Z2022 36),(R u57 Z3118 57),Z4023⟩⟩,⟨⟨⟨Z88,Z4164,Z88,Z88⟩,Z1205,Z2341,Z3437⟩,⟨Z404,(R u78 Z1545 78),(R Z2645 u123 123),Z3708⟩,⟨(R (R u78 Z722 78) u110 110),(R (R u36 Z1844 36) u44 44),Z2854,Z3883⟩,⟨(R u92 Z1017 92),(R Z2060 u100 100),Z3199,Z4044⟩⟩,⟨⟨(R u65 Z129 65),(R u121 (R u91 Z1265 91) 121),(R Z2404 u15 15),Z3517⟩,⟨(R u12 Z474 12),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2691,Z3747⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1908 37),Z2889,Z3917⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2138 u44 44) u58 58),(R (R Z3258 u111 111) u123 123),Z4095⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u92 (R u91 Z1369 91) 92),(R (R Z2483 u110 110) u111 111),Z3610⟩,⟨(R u91 (R u79 Z550 79) 91),(R Z1737 u50 50),(R Z2778 u50 50),Z3789⟩,⟨Z897,(R u37 Z1970 37),(R u121 Z2939 121),Z4004⟩,⟨(R u85 Z1112 85),(R (R Z2193 u44 44) u59 59),(R Z3313 u96 96),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4129,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),Z2211,Z3318⟩,⟨(R u78 Z287 78),(R (R u91 Z1393 91) u123 123),(R Z2511 u50 50),Z3617⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z1760 u100 100),Z2794,Z3816⟩,⟨(R u114 Z925 114),(R u101 Z1985 101),(R u121 Z2944 121),Z4009⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4153,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1187 32),(R u37 Z2281 37),Z3394⟩,⟨Z372,(R u32 Z1504 32),(R Z2616 u59 59),Z3661⟩,⟨(R u78 Z654 78),(R Z1814 u100 100),Z2829,Z3868⟩,⟨Z972,(R u36 Z2030 36),(R u121 Z3144 121),Z4029⟩⟩,⟨⟨(R u1 Z103 1),Z1221,(R Z2352 u14 14),Z3495⟩,⟨(R u65 Z434 65),(R u32 Z1562 32),(R u36 Z2657 36),Z3716⟩,⟨(R u79 Z771 79),(R u101 Z1889 101),Z2862,Z3900⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),(R (R Z3210 u110 110) u122 122),Z4049⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1288,Z2439,Z3525⟩,⟨(R u78 Z492 78),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z3758⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),Z2908,Z3989⟩,⟨(R u21 Z1081 21),Z2145,Z3291,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),(R (R Z2221 u111 111) u123 123),Z3323⟩,⟨Z300,(R u92 Z1435 92),(R u114 Z2580 114),Z3632⟩,⟨(R u12 Z576 12),(R u36 Z1773 36),(R u114 Z2798 114),Z3825⟩,⟨(R u114 Z929 114),(R u101 Z1997 101),(R u92 Z3098 92),Z4013⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4157 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1195,(R u101 Z2320 101),Z3424⟩,⟨Z383,(R u32 Z1515 32),Z2627,Z3668⟩,⟨(R u78 Z705 78),(R u36 Z1825 36),Z2840,Z3876⟩,⟨Z985,Z2047,Z3178,Z4033⟩⟩,⟨⟨(R u65 Z116 65),(R Z1230 u96 96),Z2383,Z3506⟩,⟨(R u65 Z450 65),(R u79 Z1595 79),(R u114 Z2677 114),Z3722⟩,⟨(R (R u79 Z775 79) u111 111),(R u101 Z1895 101),(R Z2881 u64 64),Z3908⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),(R (R Z3233 u59 59) u64 64),Z4084⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1311 u28 28) u58 58),(R (R Z2458 u44 44) u64 64),Z3563⟩,⟨(R u78 Z504 78),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3762⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1957 u110 110),(R u57 Z2923 57),Z3995⟩,⟨(R u85 Z1104 85),(R (R Z2166 u110 110) u122 122),Z3296,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4138 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1159 85),Z2255,Z3331⟩,⟨Z333,(R u85 Z1481 85),(R (R u114 Z2589 114) u122 122),Z3641⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z1785,Z2811,Z3829⟩,⟨Z943,(R u36 Z2016 36),(R u57 Z3111 57),Z4017⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4161,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1200 32),Z2332,Z3433⟩,⟨Z401,(R u78 Z1536 78),(R Z2641 u123 123),Z3689⟩,⟨(R (R u78 Z719 78) u110 110),(R u36 Z1841 36),Z2850,Z3880⟩,⟨(R Z1013 u28 28),Z2057,(R (R Z3184 u58 58) u64 64),Z4040⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1242 57),Z2390,Z3512⟩,⟨(R u12 Z463 12),(R u79 Z1599 79),(R u114 Z2684 114),Z3742⟩,⟨(R u12 Z795 12),Z1905,(R Z2885 u64 64),Z3914⟩,⟨(R u85 Z1065 85),Z2112,Z3239,Z4090⟩⟩,⟨⟨Z173,(R u92 Z1328 92),Z2479,Z3569⟩,⟨(R u12 Z516 12),Z1712,Z2768,Z3784⟩,⟨Z883,(R u37 Z1961 37),(R u57 Z2927 57),Z3999⟩,⟨(R u85 Z1109 85),Z2170,Z3304,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4149,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1170 85),(R (R Z2274 u76 76) u100 100),Z3340⟩,⟨(R u79 Z344 79),(R u85 Z1493 85),Z2594,Z3654⟩,⟨(R u79 (R u78 Z647 78) 79),Z1810,Z2815,Z3833⟩,⟨(R u91 Z967 91),(R u36 Z2023 36),(R u121 Z3132 121),Z4024⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4165 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1214,Z2343,Z3439⟩,⟨Z405,(R u78 Z1546 78),(R Z2646 u123 123),Z3710⟩,⟨(R (R u78 Z723 78) u110 110),(R u37 Z1873 37),Z2855,Z3884⟩,⟨Z1021,Z2064,(R (R Z3205 u110 110) u122 122),Z4045⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1268 121),(R Z2406 u15 15),Z3519⟩,⟨(R u12 Z475 12),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2698 u100 100),Z3749⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1910 37),Z2893,Z3981⟩,⟨Z1076,(R (R Z2140 u44 44) u58 58),(R Z3259 u123 123),Z4096⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u92 (R u91 Z1370 91) 92),(R (R Z2484 u110 110) u111 111),Z3613⟩,⟨(R u79 Z551 79),(R u114 Z1755 114),(R u114 Z2790 114),Z3791⟩,⟨(R Z906 u50 50),(R u37 Z1971 37),(R u121 Z2940 121),Z4005⟩,⟨Z1128,(R (R Z2194 u44 44) u59 59),(R Z3314 u96 96),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1140 21),(R (R Z2217 u111 111) u123 123),Z3319⟩,⟨(R u78 Z288 78),(R u92 (R u91 Z1422 91) 92),(R u121 (R u114 Z2516 114) 121),Z3618⟩,⟨(R u91 Z558 91),Z1765,Z2795,Z3817⟩,⟨Z926,(R u101 Z1987 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4010⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4154,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1189,(R u37 Z2287 37),Z3395⟩,⟨Z374,Z1507,(R Z2618 u59 59),Z3663⟩,⟨(R u78 Z698 78),(R Z1815 u100 100),Z2837,Z3873⟩,⟨(R u91 Z979 91),Z2035,(R u121 Z3150 121),Z4030⟩⟩,⟨⟨(R u1 Z104 1),Z1224,(R Z2353 u14 14),Z3496⟩,⟨(R u65 Z437 65),(R (R Z1579 u15 15) u27 27),(R u36 Z2666 36),Z3718⟩,⟨(R (R u79 Z772 79) u111 111),(R u101 Z1890 101),Z2863,Z3901⟩,⟨(R u21 Z1045 21),(R u57 Z2080 57),Z3211,Z4081⟩⟩,⟨⟨(R u36 Z151 36),Z1296,Z2444,Z3545⟩,⟨Z495,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z3759⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1937 101),Z2909,Z3990⟩,⟨(R u21 Z1083 21),Z2152,Z3292,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),(R (R Z2222 u111 111) u123 123),Z3325⟩,⟨(R (R Z326 u5 5) u15 15),(R (R u92 (R Z1446 u76 76) 92) u96 96),(R u114 Z2583 114),Z3635⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u36 Z1774 36),Z2799,Z3826⟩,⟨Z930,(R u101 Z2000 101),(R (R Z3099 u122 122) u123 123),Z4014⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4158,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1196 32),(R u101 Z2322 101),Z3427⟩,⟨Z386,Z1518,Z2630,Z3670⟩,⟨(R u78 Z709 78),(R u36 Z1831 36),Z2841,Z3877⟩,⟨Z989,Z2051,(R (R Z3179 u58 58) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z117 65),(R Z1233 u96 96),Z2385,Z3508⟩,⟨Z455,(R u91 (R u79 Z1596 79) 91),Z2678,Z3724⟩,⟨(R (R u79 Z776 79) u111 111),(R u101 Z1896 101),Z2882,Z3909⟩,⟨(R u85 Z1061 85),(R u121 Z2102 121),(R (R Z3234 u59 59) u64 64),Z4085⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1312 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3564⟩,⟨Z505,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3763⟩,⟨(R u85 (R u65 Z868 65) 85),Z1958,(R u57 Z2924 57),Z3996⟩,⟨(R u85 Z1106 85),(R Z2167 u122 122),Z3298,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4139,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1167 85),Z2261,Z3333⟩,⟨(R u79 Z334 79),(R u85 Z1482 85),(R (R u114 Z2591 114) u122 122),Z3649⟩,⟨Z618,Z1791,Z2812,Z3830⟩,⟨Z946,(R u36 Z2017 36),(R u57 Z3112 57),Z4020⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4162 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1201,Z2335,Z3434⟩,⟨Z402,(R u78 Z1543 78),(R Z2642 u123 123),Z3696⟩,⟨(R (R u78 Z720 78) u110 110),(R (R u36 Z1842 36) u44 44),Z2851,Z3881⟩,⟨(R Z1014 u28 28),(R Z2058 u100 100),Z3186,Z4041⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1245 57),Z2394,Z3514⟩,⟨Z469,(R u32 Z1608 32),(R u114 Z2686 114),Z3745⟩,⟨(R u32 (R u12 Z796 12) 32),(R u37 Z1906 37),Z2887,(R Z3915 u60 60)⟩,⟨(R u85 Z1066 85),Z2117,Z3246,Z4092⟩⟩,⟨⟨Z179,(R Z1339 u122 122),Z2480,Z3570⟩,⟨(R u12 Z521 12),(R u36 Z1723 36),Z2773,Z3786⟩,⟨Z894,(R u37 Z1962 37),(R u57 Z2928 57),Z4000⟩,⟨(R u85 Z1110 85),Z2188,Z3307,(R Z4121 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4150,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1171 85),(R (R Z2275 u76 76) u100 100),Z3341⟩,⟨(R u79 Z346 79),Z1496,Z2607,Z3656⟩,⟨(R u79 (R u78 Z648 78) 79),Z1811,Z2823,Z3854⟩,⟨Z969,Z2025,(R u121 Z3137 121),Z4025⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4166 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1215,Z2346,Z3447⟩,⟨(R u1 Z408 1),(R Z1548 u96 96),Z2647,Z3712⟩,⟨(R u79 Z751 79),(R u37 Z1875 37),Z2856,Z3885⟩,⟨(R u92 Z1026 92),(R u57 Z2067 57),(R Z3206 u122 122),Z4046⟩⟩,⟨⟨Z139,(R u121 Z1271 121),(R Z2408 u15 15),Z3521⟩,⟨Z479,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2700,Z3752⟩,⟨(R u79 Z812 79),(R u37 Z1911 37),Z2900,Z3982⟩,⟨(R u21 Z1077 21),(R (R Z2141 u44 44) u58 58),(R (R Z3260 u111 111) u123 123),(R Z4097 u60 60)⟩⟩,⟨⟨Z247,(R u92 (R u91 Z1372 91) 92),(R (R Z2485 u110 110) u111 111),Z3614⟩,⟨(R u91 Z554 91),Z1756,(R u114 Z2791 114),Z3792⟩,⟨(R Z908 u50 50),(R u37 Z1972 37),(R u121 Z2941 121),Z4006⟩,⟨Z1129,(R (R Z2195 u44 44) u59 59),(R Z3315 u96 96),Z4126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
