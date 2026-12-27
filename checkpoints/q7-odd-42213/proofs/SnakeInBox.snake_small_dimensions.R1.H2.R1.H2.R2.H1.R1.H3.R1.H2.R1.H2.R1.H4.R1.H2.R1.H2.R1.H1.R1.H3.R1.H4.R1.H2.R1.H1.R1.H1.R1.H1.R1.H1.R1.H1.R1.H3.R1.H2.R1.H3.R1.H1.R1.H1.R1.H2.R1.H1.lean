import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2652660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 786467) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 7449731087) (lf 139105000063196)) (node (node (lf 84122371432581) (lf 2031811) (lf 84122371432581) (lf 84122371432581)) (lf 7449468967) (lf 136903762043033) (lf 3195179)) (node (lf 12147957909) (lf 1396149973036613654) (lf 1044961022799544484) (lf 3539287)) (node (lf 14765211788) (lf 97926681115943859833552900) (lf 131407344681134) (lf 3539327))) (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (lf 1333091880732508168) (lf 6510223439) (lf 3260675)) (node (node (lf 87420906365063) (lf 16644751446) (lf 87420906365063) (lf 87420906365063)) (lf 26941189333009) (lf 1810525) (lf 3522869)) (node (lf 100615582834835) (lf 94905178124558541550665754) (lf 9076870068535266394278) (lf 3309923)) (node (lf 158336117121040) (lf 127008023044231) (lf 1666398938913718322) (lf 16644177936))) (node (node (node (lf 1543577607) (lf 125356405981236) (lf 1543577607) (lf 1543577607)) (lf 876603) (lf 5704933395) (lf 3227925)) (node (node (lf 7674638247921714299016) (lf 138553901154406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 53332690001999) (lf 3547567)) (node (lf 7895918115861830975622) (lf 12819325111) (lf 876643) (lf 3309933)) (node (lf 55528894341157) (lf 1679555) (lf 16577781943) (lf 15771828248))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009381) (lf 52232641372183) (lf 3326241)) (node (lf 14161240211) (lf 1387141674136125460) (lf 1585320401457250336) (lf 3260747)) (node (lf 972861642219094152) (lf 565315) (lf 139104127590573) (lf 3449251)) (node (lf 8412526040113556504708) (lf 14027432133) (lf 16980599003) (lf 1925278)))) (node (node (node (node (lf 1106053) (lf 15435874339) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 16040730831) (lf 210014909087838)) (node (node (lf 684626317392527492) (lf 786516) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879702695) (lf 1794139) (lf 3326251)) (node (lf 1237015) (lf 100617327796375) (lf 61029808365607) (lf 3244381)) (node (lf 105014032031895) (lf 1630279) (lf 7315529777) (lf 10939924496))) (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 128104447402149) (lf 6510223437) (lf 3416479)) (node (node (lf 113810124955783) (lf 876640) (lf 113810124955783) (lf 113810124955783)) (lf 3288670225) (lf 53332555767885) (lf 3473719)) (node (lf 118208171548823) (lf 12550824091) (lf 9076870067985174806694) (lf 3424613)) (node (lf 417827) (lf 4765294601) (lf 2023603) (lf 10939990040))) (node (node (node (lf 4764917767) (lf 16644472884) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 14430134419) (lf 3375385)) (node (node (lf 1204243) (lf 16913358972) (lf 1204243) (lf 1204243)) (lf 12282405043) (lf 6376054863) (lf 3211591)) (node (lf 13745439023113) (lf 12819226783) (lf 1925347) (lf 3408241)) (node (lf 99517413531813) (lf 1794255) (lf 141303956185305) (lf 1335454))) (node (node (node (lf 2751537159) (lf 14362894422) (lf 2751537159) (lf 2751537159)) (lf 11879686285) (lf 1540282755446259734) (lf 3309861)) (node (lf 46730922074131) (lf 12148162724) (lf 106993846205060452603936802) (lf 3457359)) (node (lf 155037179535378) (lf 1614019) (lf 1067481769849749676) (lf 3391869)) (node (lf 30239321546759) (lf 15906480325) (lf 2072701) (lf 11275624488)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 13893165199) (lf 1720442135247568958)) (node (node (lf 9731940485) (lf 1925204) (lf 9731940485) (lf 9731940485)) (lf 12819226791) (lf 6376087579) (lf 3309873)) (node (lf 47830433718279) (lf 1107989974220161174) (lf 1612349146650951718) (lf 3375457)) (node (lf 855771350710796430) (lf 5839052807) (lf 202317522141232) (lf 13087408144))) (node (node (node (lf 13221568645) (lf 16644374568) (lf 13221568645) (lf 13221568645)) (lf 128104984289417) (lf 663569) (lf 3547567)) (node (node (lf 26939175854089) (lf 126459138850916) (lf 26939175854089) (lf 26939175854089)) (lf 11879686313) (lf 12839366271999406669900) (lf 3522875)) (node (lf 100615985488019) (lf 68723570810925) (lf 136904835899561) (lf 3359079)) (node (lf 1466531) (lf 180324605132808) (lf 1859795) (lf 10201096216))) (node (node (node (lf 11208302727) (lf 12214501430) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 51132995510293) (lf 3490073)) (node (lf 82814444134824463330082835) (lf 12282388627) (lf 122610177982670) (lf 3408201)) (node (lf 1261021641035644936) (lf 17248542897) (lf 7315693645) (lf 3506545)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 136905708339416) (lf 1294403))) (node (node (node (lf 2751537157) (lf 15302418532) (lf 2751537157) (lf 2751537157)) (lf 15906218125) (lf 118211661586583) (lf 3326247)) (node (lf 46732801155093) (lf 12148048020) (lf 1603340847750594628) (lf 3473749)) (node (lf 14698143899) (lf 1613893) (lf 7449927759) (lf 3506557)) (node (lf 56628540137479) (lf 15906480269) (lf 1711436586065690716) (lf 12215148598)))) (node (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 10920688686960707141640) (lf 8781650092566125265038) (lf 3187075)) (node (node (lf 11610988677) (lf 125358687682646) (lf 11610988677) (lf 11610988677)) (lf 16040583343) (lf 14967070931) (lf 3391797)) (node (lf 10256632912558071889926) (lf 1531963) (lf 131407143526567) (lf 3490145)) (node (lf 999903581552427150) (lf 98531217821735768159698950) (lf 1007667) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 1044928033423917192) (lf 14027423888) (lf 3457297)) (node (node (lf 97316511015053) (lf 138553766936676) (lf 97316511015053) (lf 97316511015053)) (lf 797232803100295312) (lf 138553297944780) (lf 3326269)) (node (lf 118208171532423) (lf 1564735) (lf 136355080077480) (lf 3506535)) (node (lf 55528357437477) (lf 876623) (lf 16712130791) (lf 10201333784))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 12544200348022960848916) (lf 3326235)) (node (lf 14161191059) (lf 33538661834773) (lf 53332689952801) (lf 3539273)) (node (lf 119307280507017) (lf 17181425840) (lf 68726792429645) (lf 3424627)) (node (lf 125905692565637) (lf 7315529805) (lf 8389615707) (lf 1294432))) (node (node (node (lf 2751668233) (lf 1925187) (lf 2751668233) (lf 2751668233)) (lf 4228259887) (lf 9076798002144061571222) (lf 3457321)) (node (lf 10268876947) (lf 34638307581975) (lf 130307766132901) (lf 3408215)) (node (lf 10403094669) (lf 5704818693) (lf 7449927759) (lf 3408255)) (node (lf 100617059377319) (lf 6375989319) (lf 141304224653533) (lf 688163))))) (node (node (node (node (node (lf 548869) (lf 1335392) (lf 548869) (lf 548869)) (lf 127004935774343) (lf 100949364644900102929432590) (lf 140754468831452)) (node (node (lf 92918464454789) (lf 16912449603) (lf 92918464454789) (lf 92918464454789)) (lf 4228243471) (lf 16644776150) (lf 3244331)) (node (lf 99516071190661) (lf 11437260579116744491030) (lf 1062975421309026468) (lf 3391835)) (node (lf 120956615032972) (lf 125907840311429) (lf 7449976913) (lf 83572547584016))) (node (node (node (lf 4630585349) (lf 11274977320) (lf 4630585349) (lf 4630585349)) (lf 1333091880732491784) (lf 53331750412305) (lf 3293443)) (node (node (lf 96217938927759) (lf 138552827412566) (lf 96217938927759) (lf 96217938927759)) (lf 3288719401) (lf 53332555817045) (lf 3359031)) (node (lf 118207768879251) (lf 12819325107) (lf 8781695141208057757862) (lf 3342691)) (node (lf 1335331) (lf 963883583311200390) (lf 2056439) (lf 138548129792016))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 10994736881380318609442) (lf 6107619411) (lf 3277077)) (node (node (lf 936845489248256140) (lf 2031723) (lf 936845489248256140) (lf 936845489248256140)) (lf 3959873587) (lf 6510338135) (lf 3178821)) (node (lf 7896026202252887867526) (lf 12819325087) (lf 1007723) (lf 3342701)) (node (lf 55528894275589) (lf 1794253) (lf 16577650871) (lf 16644243480))) (node (node (node (lf 1122313) (lf 688195) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 1540282755446358086) (lf 3178789)) (node (lf 7748434236364146507923) (lf 1387137825643986964) (lf 1585320401323032608) (lf 3293515)) (node (lf 118757524684936) (lf 581699) (lf 130307497500845) (lf 3187075)) (node (lf 1368103) (lf 14832771277) (lf 16980598971) (lf 2031774)))) (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 14027448463) (lf 210014909087806)) (node (node (lf 756683911430455428) (lf 15301640276) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819243183) (lf 6376104027) (lf 3457327)) (node (lf 30238247673875) (lf 105015642742935) (lf 1612349146651181126) (lf 3277149)) (node (lf 105014032031887) (lf 5839118407) (lf 202317522370640) (lf 92368640737296))) (node (node (node (lf 9463472261) (lf 126455112319016) (lf 9463472261) (lf 9463472261)) (lf 97318121824393) (lf 5436448785) (lf 3449251)) (node (node (lf 113811198828687) (lf 1925216) (lf 113811198828687) (lf 113811198828687)) (lf 11215841098488869093392) (lf 68725987057749) (lf 3506487)) (node (lf 100615582834823) (lf 16845856923) (lf 136904835916005) (lf 3457381)) (node (lf 811043) (lf 5436383241) (lf 2056419) (lf 92369177608216))) (node (node (node (lf 4765048839) (lf 138550545711156) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 981902380672499858) (lf 3408153)) (node (node (lf 1543675923) (lf 16913465468) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 12913153249393756520526) (lf 3227975)) (node (lf 18143619768329) (lf 105015911309471) (lf 2056427) (lf 3441009)) (node (lf 95119098552453) (lf 1925327) (lf 1153058410315186392) (lf 11275583528))) (node (node (node (lf 1140924421) (lf 786499) (lf 1140924421) (lf 1140924421)) (lf 15906250925) (lf 119311441748167) (lf 3211559)) (node (lf 46732801122323) (lf 12148162708) (lf 15504023779) (lf 3375445)) (node (lf 155037179789339) (lf 1630403) (lf 1135037413930401964) (lf 3416479)) (node (lf 56628540153895) (lf 13758931085) (lf 68727732019293) (lf 12080021539)))) (node (node (node (node (lf 1335431) (lf 2031651) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 16040845519) (lf 17249050873)) (node (node (lf 95117487743109) (lf 2031700) (lf 95117487743109) (lf 95117487743109)) (lf 11745419407) (lf 104576584825608357357961242) (lf 3326257)) (node (lf 47832447000599) (lf 1107986125593821334) (lf 13208364209366475784230) (lf 3408225)) (node (lf 999886538786652302) (lf 6912794631) (lf 202317387923504) (lf 9664364560))) (node (node (node (lf 10000375941) (lf 138549740404776) (lf 10000375941) (lf 10000375941)) (lf 792726454291169416) (lf 6510223377) (lf 3383707)) (node (node (lf 26940249612297) (lf 15301697636) (lf 26940249612297) (lf 26940249612297)) (lf 97318390276241) (lf 12839492372788973043788) (lf 3178813)) (node (lf 118208171532435) (lf 1423171021246464044) (lf 136355080093924) (lf 3408231)) (node (lf 1859747) (lf 180325276237832) (lf 1859763) (lf 13087473688))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 1532067) (lf 1531274456545771588) (lf 3522841)) (node (lf 10134659219) (lf 12550824083) (lf 122610177917086) (lf 3424585)) (node (lf 1261025489527685128) (lf 1556656) (lf 7315693613) (lf 3539313)) (node (lf 125905424130181) (lf 1679437) (lf 140754200363224) (lf 1597598))) (node (node (node (lf 22541666230281) (lf 15435874371) (lf 22541666230281) (lf 22541666230281)) (lf 1062946280693858444) (lf 122609976533143) (lf 3375401)) (node (lf 46732801122309) (lf 1499191) (lf 1603340847750594596) (lf 3490133)) (node (lf 14698111123) (lf 5704884293) (lf 7449927727) (lf 3539325)) (node (lf 88858040197222780681601030) (lf 1695823) (lf 1711436586065690684) (lf 1597475)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 1333091880732508196) (lf 1712209) (lf 3195139)) (node (node (lf 13758734477) (lf 126458199326806) (lf 13758734477) (lf 13758734477)) (lf 16040452239) (lf 14967070875) (lf 3424565)) (node (lf 10256777027746147745798) (lf 4228358203) (lf 127008828350631) (lf 3514795)) (node (lf 8191210140077751713934) (lf 127008023109831) (lf 811091) (lf 126453501706256))) (node (node (node (lf 13221666949) (lf 12080283700) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957384) (lf 1728595) (lf 3490065)) (node (node (lf 97316511015049) (lf 15435915366) (lf 97316511015049) (lf 97316511015049)) (lf 1466419) (lf 1826911) (lf 3277119)) (node (lf 118209782210711) (lf 4228341815) (lf 1925227) (lf 3539303)) (node (lf 29139809902597) (lf 876635) (lf 16712130775) (lf 125354526933016))) (node (node (node (lf 11208417415) (lf 12214689846) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 1531274456545656852) (lf 3178785)) (node (lf 10403111059) (lf 29140480991253) (lf 53332555735073) (lf 3162443)) (node (lf 119307280490633) (lf 17181425840) (lf 68726792429613) (lf 3473779)) (node (lf 125906229436549) (lf 6241755205) (lf 8389615675) (lf 15302115428))) (node (node (node (lf 84122371432583) (lf 1597547) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 9076770979996205891734) (lf 3506473)) (node (lf 99516071190675) (lf 1396149973036711974) (lf 130307497435301) (lf 3424599)) (node (lf 10335977612) (lf 6778560517) (lf 7449927727) (lf 3441023)) (node (lf 96218610196615) (lf 7449731143) (lf 1153060609606910172) (lf 1335380))))) (node (node (node (node (node (lf 155655) (lf 15301640227) (lf 155655) (lf 155655)) (lf 100617059360903) (lf 14027448519) (lf 8255168575)) (node (node (lf 92919001325701) (lf 16913031292) (lf 92919001325701) (lf 92919001325701)) (lf 7449600047) (lf 14564376728) (lf 3260715)) (node (lf 12147925125) (lf 105015642841255) (lf 1062977070777794724) (lf 3440987)) (node (lf 14765162636) (lf 112163408068740) (lf 7449976881) (lf 10604380176))) (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 6510223437) (lf 3326211)) (node (node (lf 113810124972175) (lf 15301640288) (lf 113810124972175) (lf 113810124972175)) (lf 3288719377) (lf 68725987057755) (lf 3408183)) (node (lf 87421443301511) (lf 12819325083) (lf 9076843046387410583718) (lf 3375461)) (node (lf 303139) (lf 1035941177349128326) (lf 2023651) (lf 10604445720))) (node (node (node (lf 4764803079) (lf 12080472116) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 5839151123) (lf 3211543)) (node (node (lf 936845489248256136) (lf 2031851) (lf 936845489248256136) (lf 936845489248256136)) (lf 3691405331) (lf 6510338127) (lf 3227973)) (node (lf 1253401) (lf 12819292335) (lf 1941739) (lf 3285391)) (node (lf 88255274378863047984037892) (lf 1925325) (lf 141303956300009) (lf 138548666662936))) (node (node (node (lf 22541666164743) (lf 1597524) (lf 22541666164743) (lf 22541666164743)) (lf 7315365933) (lf 1540282755446358038) (lf 3195173)) (node (lf 1220629) (lf 11363464594523139899412) (lf 1859683) (lf 3342667)) (node (lf 118757524668552) (lf 680003) (lf 139104127393965) (lf 3219847)) (node (lf 30239724216359) (lf 15906513101) (lf 16846119099) (lf 16912728188)))) (node (node (node (node (lf 1335429) (lf 1925155) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 14966972615) (lf 210014908956734)) (node (node (lf 756688309476966532) (lf 15435874388) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879702671) (lf 6241869907) (lf 3178801)) (node (lf 47830433718291) (lf 855784546461073558) (lf 1612349146651181094) (lf 3211615)) (node (lf 122606218076303) (lf 6912860231) (lf 202317522370608) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 11275165736) (lf 10000343173) (lf 10000343173)) (lf 128104447402121) (lf 794705) (lf 3482023)) (node (node (lf 927837190414786694) (lf 2031712) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702697) (lf 68725987057741) (lf 3522871)) (node (lf 118207768879239) (lf 1126004372998078618) (lf 128108608659625) (lf 3506533)) (node (lf 1351843) (lf 180325276237892) (lf 2056403) (lf 98966247473176))) (node (node (node (lf 9597689991) (lf 12214362166) (lf 9597689991) (lf 9597689991)) (lf 1433763) (lf 51132995624981) (lf 3424537)) (node (lf 1812111379) (lf 12148170899) (lf 122610245099679) (lf 3342663)) (node (lf 18143619751945) (lf 105015642808479) (lf 1941613) (lf 3457393)) (node (lf 125905692598437) (lf 1794243) (lf 140754200477928) (lf 12080889908))) (node (node (node (lf 22541666164741) (lf 1597536) (lf 22541666164741) (lf 22541666164741)) (lf 11611185293) (lf 122610110881991) (lf 3227943)) (node (lf 29138736029701) (lf 99517749035156) (lf 1876069) (lf 3391829)) (node (lf 10671579283) (lf 1728707) (lf 1957999) (lf 3441021)) (node (lf 56627600613383) (lf 15906611405) (lf 68727732019261) (lf 12080930868)))) (node (node (node (node (lf 1597575) (lf 2031779) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 14966972559) (lf 17249042680)) (node (node (lf 11611021453) (lf 16912449620) (lf 11611021453) (lf 11611021453)) (lf 16040452263) (lf 14967087323) (lf 3277107)) (node (lf 47832446984211) (lf 1107989974220062870) (lf 128108608413863) (lf 3440993)) (node (lf 999903581552459926) (lf 56630687948871) (lf 1007715) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957412) (lf 14027440332) (lf 3211535)) (node (node (lf 82209907429028706310520840) (lf 15772450916) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11879686289) (lf 16980353243) (lf 3244349)) (node (lf 118209782145171) (lf 1423205656064114732) (lf 128108541542568) (lf 3424615)) (node (lf 1351717) (lf 180325276221448) (lf 1728691) (lf 10201235480))) (node (node (node (lf 10134610055) (lf 12214599734) (lf 10134610055) (lf 10134610055)) (lf 1925307) (lf 1531274456545771540) (lf 3277083)) (node (lf 10403094675) (lf 6863008549520194945170) (lf 53332690051153) (lf 3457353)) (node (lf 1261025489527668744) (lf 17181425840) (lf 8389501005) (lf 3359091)) (node (lf 99517413499013) (lf 5436448837) (lf 2056315) (lf 1294420))) (node (node (node (lf 1677860873) (lf 15436636262) (lf 1677860873) (lf 1677860873)) (lf 1433647) (lf 9076798002144061571270) (lf 3408169)) (node (lf 10182836929063844724740) (lf 34638307680279) (lf 1603336999258325028) (lf 3539285)) (node (lf 102815008776339) (lf 6778626117) (lf 909391) (lf 3359103)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 1711436586065559612) (lf 1335363)))) (node (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 6510223439) (lf 3227907)) (node (node (lf 918828891648401540) (lf 14362173526) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 14698569883) (lf 3473717)) (node (lf 10256777044238822162438) (lf 4094124083) (lf 131407143297191) (lf 3539297)) (node (lf 53328528744465) (lf 118211393151111) (lf 811059) (lf 9664552976))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 1044931881915941000) (lf 5839167571) (lf 3358995)) (node (node (lf 792713258540826760) (lf 15772467302) (lf 792713258540826760) (lf 792713258540826760)) (lf 3691421747) (lf 53332690034775) (lf 3326271)) (node (lf 118209782145159) (lf 4228309039) (lf 893035) (lf 3178861)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 16712130743) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 15772074038) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 1761367) (lf 3211553)) (node (lf 12013723795) (lf 33538661720085) (lf 1585320401457348688) (lf 3195211)) (node (lf 84122707067016) (lf 2097328) (lf 110016824868412175078228012) (lf 3506547)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 1007707) (lf 15436333158))) (node (node (node (lf 92918464454791) (lf 1925315) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 9076798002144061472918) (lf 3522857)) (node (lf 12147925139) (lf 1396149973036711958) (lf 1062977070778040516) (lf 3473751)) (node (lf 120956615032972) (lf 55531042086981) (lf 131407143362735) (lf 3473791)) (node (lf 127005338443943) (lf 5302181903) (lf 140754468946156) (lf 14362001443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15302156388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 14966989007) (lf 7449862207)) (node (node (lf 92919001391241) (lf 14362001492) (lf 92919001391241) (lf 92919001391241)) (lf 91277957943850287122137102) (lf 16644776088) (lf 3309867)) (node (lf 810731505810817156) (lf 105015642841239) (lf 1892455) (lf 3178845)) (node (lf 87421577519247) (lf 125357547602052) (lf 7449747505) (lf 9663963152))) (node (node (node (lf 4630683653) (lf 11275075624) (lf 4630683653) (lf 4630683653)) (lf 92919941079177) (lf 663629) (lf 3350935)) (node (node (lf 96217938911367) (lf 15435874400) (lf 96217938911367) (lf 96217938911367)) (lf 3288703017) (lf 68725718605909) (lf 3424567)) (node (lf 100615985504407) (lf 16845889723) (lf 9076870068535266164902) (lf 3391845)) (node (lf 319523) (lf 5436399685) (lf 2023635) (lf 10200834072))) (node (node (node (lf 2617434119) (lf 15772057652) (lf 2617434119) (lf 2617434119)) (lf 1417379) (lf 14698602707) (lf 3277079)) (node (node (lf 936845489248239752) (lf 16912449643) (lf 936845489248239752) (lf 936845489248239752)) (lf 92484965266054652776169490) (lf 6376087639) (lf 3162439)) (node (lf 18143619768341) (lf 12819292319) (lf 1958123) (lf 3375473)) (node (lf 88255274414894044026257412) (lf 1695939) (lf 141303956299993) (lf 1294371))) (node (node (node (lf 1677795335) (lf 14362001475) (lf 1677795335) (lf 1677795335)) (lf 11879686309) (lf 1540278906820018198) (lf 3227941)) (node (lf 29138736029715) (lf 1387141674136010772) (lf 6913040483) (lf 3359055)) (node (lf 155035032051730) (lf 811075) (lf 1135037413930598604) (lf 3375485)) (node (lf 56628003282983) (lf 14832738501) (lf 1135045110511911098) (lf 11274616867)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 16040714439) (lf 210014103650366)) (node (node (lf 1155085) (lf 876628) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 6376087635) (lf 3211569)) (node (lf 30238247673863) (lf 1107989974220161190) (lf 1612345298024710182) (lf 3318163)) (node (lf 122608365592731) (lf 6912925767) (lf 1657385143260282928) (lf 100065222246416))) (node (node (node (lf 11074084997) (lf 15771959336) (lf 11074084997) (lf 11074084997)) (lf 97318121808009) (lf 6510223377) (lf 3514795)) (node (node (lf 1187857) (lf 16912449632) (lf 1187857) (lf 1187857)) (lf 11879702673) (lf 68725718556749) (lf 3391803)) (node (lf 118209782161559) (lf 68723570860085) (lf 136904835915945) (lf 3539301)) (node (lf 1368227) (lf 1477224662940811272) (lf 2056371) (lf 100065759117336))) (node (node (node (lf 10134560903) (lf 13087719478) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 46734814781461) (lf 3473689)) (node (lf 1812127763) (lf 12550856883) (lf 122609976598687) (lf 3375433)) (node (lf 1261025489527685140) (lf 860289795624386718) (lf 8389501029) (lf 3482023)) (node (lf 99517145063557) (lf 1925339) (lf 140754200477912) (lf 12215107638))) (node (node (node (lf 1677795333) (lf 15301640259) (lf 1677795333) (lf 1677795333)) (lf 15906218149) (lf 119311441649815) (lf 3309863)) (node (lf 46730922074117) (lf 99517749035156) (lf 59930162274341) (lf 3424597)) (node (lf 12550660251) (lf 1859779) (lf 909415) (lf 3473789)) (node (lf 56628540203047) (lf 14832738445) (lf 68726792364093) (lf 12214255651)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 16040714383) (lf 3162371)) (node (node (lf 13758505101) (lf 14362083414) (lf 13758505101) (lf 13758505101)) (lf 12819226767) (lf 14832853147) (lf 3375413)) (node (lf 47832446984199) (lf 9076653868811560468630) (lf 131407143526599) (lf 3473761)) (node (lf 999903581552459918) (lf 56630687883271) (lf 1007699) (lf 9664462864))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 14027440272) (lf 3440913)) (node (node (lf 82209907429036952849055752) (lf 16644866148) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879653521) (lf 16980353229) (lf 3309885)) (node (lf 100615985488007) (lf 1423205656064065580) (lf 136355080093864) (lf 3457383)) (node (lf 29140078370853) (lf 876621) (lf 1126035161941164210) (lf 117657945423896))) (node (node (node (lf 11208351879) (lf 125356540198966) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 1531270608053633044) (lf 3293467)) (node (lf 12013707411) (lf 1482805) (lf 53332690051105) (lf 3490121)) (node (lf 119307280507029) (lf 2097342) (lf 8389500973) (lf 3391859)) (node (lf 125906229502117) (lf 6241787981) (lf 1024123) (lf 14362591318))) (node (node (node (lf 2751602697) (lf 876611) (lf 2751602697) (lf 2751602697)) (lf 3288719399) (lf 8191327264458147414166) (lf 3424553)) (node (lf 10182981059645083369476) (lf 30239992635415) (lf 1603340847750348836) (lf 3359063)) (node (lf 981886983952621714) (lf 6778691653) (lf 909359) (lf 3383707)) (node (lf 88859811120685952352403462) (lf 6376005711) (lf 1711436585126035516) (lf 1597603)))) (node (node (node (node (lf 1409359877) (lf 11274838056) (lf 1409359877) (lf 1409359877)) (lf 1333088032240467976) (lf 663631) (lf 3252619)) (node (node (lf 1216014783430647814) (lf 15772336214) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1450033) (lf 9224371956933029675162) (lf 3506485)) (node (lf 87421443301523) (lf 8254890043) (lf 9076870068535266394310) (lf 3228003)) (node (lf 158331889188880) (lf 127007486173319) (lf 679987) (lf 15771762704))) (node (node (node (lf 1105927) (lf 12080382004) (lf 1105927) (lf 1105927)) (lf 483375) (lf 6107603027) (lf 3178773)) (node (node (lf 936828446616682632) (lf 16644882534) (lf 936828446616682632) (lf 936828446616682632)) (lf 3959857203) (lf 6510338139) (lf 3350935)) (node (lf 6715326495144419672198) (lf 1432179320012849198) (lf 909419) (lf 3244397)) (node (lf 55528088969221) (lf 1695949) (lf 16577781975) (lf 10201423896))) (node (node (node (lf 13356032135) (lf 16644489270) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 52232641470535) (lf 3293473)) (node (lf 12013756563) (lf 1387141674136125476) (lf 1585320401457348640) (lf 3244363)) (node (lf 118757524684948) (lf 1597507) (lf 139104127590605) (lf 3252619)) (node (lf 8412490009117514285188) (lf 7315628109) (lf 1007675) (lf 1294443))) (node (node (node (lf 92919001325703) (lf 2031683) (lf 92919001325703) (lf 92919001325703)) (lf 3154436111) (lf 9076798001593970114710) (lf 3162411)) (node (lf 10268876933) (lf 1396146124410372118) (lf 1062977070778040484) (lf 3490135)) (node (lf 14765211796) (lf 55531042021381) (lf 131407344877742) (lf 3506559)) (node (lf 100616656707719) (lf 7449862223) (lf 140754468946140) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc52466c38f08c5 0x1c52186c30d0b52 0x233e32683158ec2 0x75417848d189be) (w 0xb2418848d3820a 0x4140e782f091ab 0x23662eb860c91af 0x114a46dc43d08c9)) (q (w 0x1bc446ec5f10b2e 0x1cac315862d0eda 0x153c1bb84f70e52 0x23862cb860c91bf) (w 0x1d24471c76b0e4d 0x239e07882e091cb 0x1ddc37b48e9857a 0x11a4476c6cf11d7))) (q (q (w 0x143c2ce82fe91df 0x18b431787370d56 0x7ac23486fd0dfe 0x1ddc35148f1871e) (w 0xbf447ac64911e7 0x23e615e814f11ef 0x1dac3b448fb81e2 0x17c447fc71311fb)) (q (w 0x1a481c4df1203 0xbea482c06500da 0x714121833d03ca 0x186430f86630d06) (w 0x241e00386170c3a 0x24262d485b30a41 0x182a485c113029d 0x23ac324490d8ade)))) (q (q (q (w 0x18342cc82fc921f 0x18ac317877b0d56 0x1192488c6fb0dfe 0xaf417e49138b3e) (w 0x245e21e8454922b 0x246607d81030035 0x1d9c48dc7770ee9 0x5b407e817a923b)) (q (w 0x47c092801a923f 0x11dc2d3847c9243 0x11f647e874888ef 0x183a491c58b0be2) (w 0x22ba492c6330eea 0xd2412b49278c26 0x139c28549298686 0x24b63bb86ea9257))) (q (q (w 0x1d9436e492f8dee 0x27c1de86351263 0x1c42001c0030002 0x18d63ba809f8eee) (w 0x24bc22b493389c2 0x18cc3aa85a0926b 0x18cc3ba860c926f 0x24ee3b0869a9273)) (q (w 0x1bf249ec71109c1 0x13d249fc7370e9e 0x1dac37649418b36 0x1bda4a2c7131287) (w 0x2494388409f813e 0x251e38d8718924b 0xb8a4a4c5c30621 0x18224a5c6290d32))))) (q (q (q (q (w 0x7c171494d8bae 0x25463b086ee929f 0x1bcc317869f05c5 0x25562cb860892a7) (w 0x1c4c271495788c6 0x182a4acc6ed0c52 0x22d412b495b8bae 0x25760d681c903a2)) (q (w 0xbaa08cc6450231 0xac412b495f8b52 0xa0c13f82fa92c3 0xa0e35182fa84ff) (w 0xb8a4b1c09b0301 0x1ddc3a34965857a 0x17f24b4c73112cf 0x1dac3a4496b8b5e))) (q (q (w 0x1a1c38786e292db 0x173a4b7c243077a 0x10ec23d49718b7a 0x25d616682ea92e7) (w 0xff61fe840112ad 0x17fa200c1c905e1 0x189c34449578942 0x178c12b46898486)) (q (w 0x18bc38c84e092ef 0x25e6080883a8e33 0x95a4bdc56f0c1d 0x1dac34c497d84ce) (w 0x2054440801a92ff 0x1bcc38d869e9103 0x254e4a984569303 0x1cac4c1c74f0de1)))) (q (q (q (w 0x261e27a8457130b 0x262610085c10a4d 0x1eea4c5c1f90619 0x15bc491498d8a9e) (w 0x116a4c7c5d70a9e 0x1c6c379495992b2 0x264e25587c49323 0x26560d681af0471)) (q (w 0xd241a1826b04ad 0x26663bb8730932f 0xc4a4cdc5dd0c19 0x127a4cec5a70b6a) (w 0x3e400d499f8bc2 0x268e2cf84569343 0x1dd2343c6870485 0x26962c8896792ce))) (q (q (w 0x259c30549a78c1e 0x26ae101823a9353 0x15bc31987310a15 0xab411d49ad89ce) (w 0x26c60808164935f 0x1f4e3e487d30035 0x26ce094812d0246 0x1ffc43489210fad)) (q (w 0x170c18949219366 0x6bc0d887f1136b 0x26e616482ea936f 0x1db24ddc93b0ed9) (w 0x26ec2fa49bd8ec2 0x26824e0c2e7137f 0x18c0b249a181fe 0x18cc3ba88d89387)))))) (q (q (q (q (q (w 0xa441448352938b 0x153c27f87ba938f 0x1dac33a49c98a9a 0x5924e6c6991397) (w 0xfa42b549cf81fe 0x274e24d84d093a3 0x27560cc8191081a 0xb824ebc4c308c5)) (q (w 0x1d8437d49d98b3e 0x2776231877b13b7 0x1c544efc7610da5 0x13844f1c3b313c3) (w 0x1a9e3b086a693cb 0x183417d89e78ef6 0x27ae03b878293d3 0x1a0c4f6c75f0c39))) (q (q (w 0x13f44c649ef800e 0x27c627e87ba931b 0x13f4280826f0ad5 0x9ac137823c93e7) (w 0x179c2db49f58ad6 0x27e63b0867693ef 0x27f610d89fb8e96 0x27b436f49ff8b26)) (q (w 0x179a4f6c3bd000e 0xb442db8311064e 0x240648084dc9403 0x23fc2fa4a03895a) (w 0xb7a502c4e311ff 0xb241764a07857a 0xddc2a689f09413 0x1d9c22985f106e2)))) (q (q (q (w 0x118c37b86330dd6 0x12ac21e84c30bae 0x1bb43b586d093e3 0x1ed44f887c49417) (w 0x146c28a86130712 0x283625a849e93e3 0x1b3c141c6330505 0x28360b88a0c941f)) (q (w 0xbea508c55f09fd 0xaf417d4a138b3a 0x285e0de84f4942b 0x189250cc8f30d9d) (w 0x9ac4e846258c4e 0x74427f823d0a02 0x16dc19383528c4f 0x274600d846b05a6))) (q (q (w 0x140411281d30ba2 0x27d42b183e904ae 0x286e02f81af06d6 0x74c2e889d104ad) (w 0x13fc112c225039a 0x17c0d7836b1436 0x89428049d18f82 0xdac1b883770f76)) (q (w 0x286e3e0805f035e 0x153c11389d10f75 0x114c2cb85f11392 0x1b4431486ed0ed2) (w 0x12ac1c48a1b075a 0x13c2113c7b50f8a 0x1c9c22989d18b36 0x89a50dc6290dda))))) (q (q (q (q (w 0x14542dc81fd085a 0x6a113c7b70a36 0x11bc2e84a1d81fa 0x251c26e4a1f8332) (w 0x1e92511c77f1443 0x16e41498291143e 0x28964f887b70a2a 0x27242a781d90f75)) (q (w 0x1eec0ec85009393 0x1b441d6837106ee 0x27242f887690c52 0xb44167801b04ae) (w 0x7663e0838906d6 0x76418883470f49 0x12ac2eb85d108de 0x2894106842d0f8a))) (q (q (w 0x145402f81af0b72 0x89c3da87b70a36 0x18220ecc9f10c26 0x1dec26e85f10b06) (w 0x18cc31587110ece 0x2632113c6f70df6 0x1c6c37f498d8a9a 0x25d24e4c6ab0dff)) (q (w 0x235c00d897581fa 0xce42ea860c93e3 0x289e0de821a944b 0x26e2514c2cf04ad) (w 0x175c2f84a2b820a 0xeb41b8898d145b 0x146c28a83890f8a 0x1b4c38986290ed2)))) (q (q (q (w 0x10b426e87150c56 0x76630981d90976 0x76425586130f89 0x17842db41d98f6a) (w 0x28be0de84f6931b 0x1732518c42d09c1 0x76428a8a338b72 0x28d62a7885683b3)) (q (w 0x138a51bc43d08c5 0x23fc26f4a39885a 0x27264e482fe9477 0x1c6c36b4a3d88d2) (w 0x194a520c67b147f 0x1e41d946538c62 0x291621685929487 0x1f52523c43309c1))) (q (q (w 0xddc22d4a49868e 0x29361bb84529497 0x116c527c9510ed9 0x15341b88a518be2) (w 0x1152529c4ff0a02 0x1bcc52ac5f50b2e 0x1a7c315862f0eda 0x292c42b4a578d36)) (q (w 0x187c30e800694b3 0x18ac377845494b7 0x17d4170876d0b3e 0x282c1d74a5d94ae) (w 0x272c3764a5f88b6 0xd52530c21f1397 0x1152531c2910512 0x1a6437682e30b3e))))))) (q (q (q (q (q (q (w 0x2346468815494cb 0x652533c2490bcd 0x1cc0a94a6982de 0x29b626187d694d7) (w 0x206c537c0790761 0x29ce1bb884094e3 0x17c253ac37710ad 0xe450e4a7787ba)) (q (w 0x81c5148310943b 0xddc4144a79835e 0x29f653a820114f7 0xe141e183c51401) (w 0x13f427f803d0036 0x18ac36983ac9403 0xba253fc4e30e2a 0xc5433b4a818592))) (q (q (w 0x19de19385b6862b 0x6bc12b8a79059e 0x18c433e4a83840e 0x1ab2542c2210cfb) (w 0x2a1e17d86ad8c62 0xbac46b82cd0035 0x2a2e0fe82569513 0x116c07884f11081)) (q (w 0x1db431586ef0e52 0x153c4204a8d8be2 0x153c5378828951f 0x1bb431486d11523) (w 0x2a3454780f108b6 0x3c43688a70951b 0x9bc3b48a530c52 0x15142a68a830be2)))) (q (q (q (w 0x2a342e8846f1402 0xe241b5843b0b36 0x145402f81af0b72 0x8042eb85e90a36) (w 0x11bc2358a0094e3 0x20a2500c36b0ba2 0x28045484a8d8a9e 0x1b443b685f10a9a)) (q (w 0x1bb437786290c56 0x16e41c48a7108a6 0x146c28a805f035e 0x29c610085d70bd2) (w 0x16141a983390c15 0x19ec1108a91853e 0x1b5c319862f0eea 0x1e421683b30d9e))) (q (q (w 0x10b41d94a938bae 0x1b4454bc079152b 0x2a4c2f887690c52 0x175c0f18a7d1527) (w 0x11ac5414a7d8956 0x17442a2826f08de 0xdc453e84fd0a02 0x16e41c482f314e2)) (q (w 0x29c6255851b0a2a 0x95c53ec16f0301 0xfb41f889c70f9e 0x9bc2a281af13e6) (w 0x259254cc4fd0a02 0x5bc12b496581e2 0x6bc0cc81950526 0x1f3454dc1af1252))))) (q (q (q (q (w 0x18ac34d8a9912ca 0x6d413785f10eda 0x13f428085450a9a 0x1a6e25585d70bd2) (w 0x8f41f480830709 0x1e3415881cd09fe 0x138c122819d041a 0x10b442381af1536)) (q (w 0x167c0a482fe9533 0x1b4c229845b075e 0x18a431586a30dda 0x1c4438987150c66) (w 0xdac21687cd1532 0x12ac02f81e30712 0x1a8254cc69b06e2 0x1bd44b286318c62))) (q (q (w 0x294c22d81b50d43 0x12ac2eb8a9901e2 0x31a54cc69b06e2 0xfac3c7881d056e) (w 0x674031807907c2 0xf44ac8a5f070a 0x20d40788a53085a 0x11bc34d83711532)) (q (w 0xe241b585d108da 0x17c234dc4ab0bae 0x1bbc51a862b0eda 0xd9c2d04a5994b2) (w 0x10b452f4a9986ca 0x2a6400380210052 0x90c341861f0c3a 0x43c085853d034a)))) (q (q (q (w 0xbfc2f88965067a 0x1d543b6869f05f6 0x18cc315862f0d46 0xaf437586ef0de6) (w 0x175c52e832f0662 0xd4a379c4ab01e2 0xce43cc8755856e 0x1a940aa82fb033a)) (q (w 0x13144f44a998c96 0x1b6c12183bd067a 0x52c2714a9b8cfe 0x1a943898a9905fe) (w 0x198c0e28a650c52 0x8341098a9b0c32 0x2014459842d138e 0x10fc1bc837706e6))) (q (q (w 0x1bcc22d845506c2 0xaf402f81af0712 0x2974197833103c6 0x1bce25580f10bae) (w 0x29624f7c9ef0485 0x12ac2eb80f10de6 0x18a436883ac8de7 0x29cc2f88769085a)) (q (w 0x29c434d86f3151e 0x146c28a85b90712 0x1a6e0ec84ab0bae 0xe12379c1d71501) (w 0x13fc280803107d2 0x83252cc1d10c4e 0x16dc2f3824f1402 0xe1422482cd0786)))))) (q (q (q (q (q (w 0x13f427f803d0036 0x299602f81af06d6 0x93c2f383c313e5 0x29c62f481af041a) (w 0x16dc53881351505 0x76c00d8449059a 0x6bc2dc850103ae 0x834122856a94e3)) (q (w 0xfa422d80e51412 0x1bbc538837109f6 0x29642f8876d0c56 0x6bc1b585450a9a) (w 0x17a428d851500be 0x13ee34d85d70956 0x7441c283c514c9 0x13ec27e84ff007a))) (q (q (w 0x14542dc836b0d36 0x138a27dc5e90a36 0x295c1704a5993c2 0x10b41d64a658b32) (w 0x1a0e341824294e3 0x2a3e2f88a4f08a9 0x1d9c22a85970be1 0x16542784a998dd6)) (q (w 0x17c454b8a8c9537 0x18a431586d10eda 0x1bbe25586ed0dde 0x2a4e2eb84ab1525) (w 0x2a4a36fc6df0779 0x1bbc22d8a7b03c6 0x1a6c4f885d70956 0x17c0d7838906d6)))) (q (q (q (w 0x1f6a377c4fb03b2 0xa4c1488a1f11be 0xbac0da82c9041a 0x174423689f105e2) (w 0x12ac02f81af06d6 0x13ec28a85b90d36 0x17d227dc6ef01ca 0x1bb43b484530b2e)) (q (w 0x1d3c3a6469b8c52 0x29fa3a6c7170ddf 0xeb253dc42d06ee 0xacc12b4a7f86ee) (w 0x1e8c0da81fd047a 0x1e403a84f51066 0x115c0aa859b00c6 0x2a4e4648377035e))) (q (q (w 0xfa41c2803113e9 0x192a54ec4ff0a02 0x1b4254fc6990ed6 0x268c1714aa191c6) (w 0x2a9647186749547 0xbc0464aa789ee 0x2aa607882e2811b 0x1b52555c6130b99)) (q (w 0x2abe3278aad8e9e 0x9ca06fc0df05a9 0x2abc0aa4ab1812a 0x2ad650584569567) (w 0x145455bc5b91555 0x18a4376845a9573 0x1e45598a949577 0x55446784e29567))))) (q (q (q (q (w 0x2afe2b084fe957b 0x192a560c1bb120d 0x12a42294ac39286 0x186430b8006958b) (w 0x186603c821e8c2f 0xa4c1488a1f0fc9 0xdac4f84ac7841a 0x6540b78a929593)) (q (w 0xce437687270c9e 0x1b5450786290c5a 0x78c45c8a7f0da2 0x212c15e80f1085a) (w 0x24a40ba81948c5b 0x74c0e6801b04ae 0xdac3f2862d153a 0x145402f81af0712))) (q (q (w 0x7f443088c90a36 0x24a40b681948c5b 0x2a740e981cd0036 0x2a4e19c83528e4f) (w 0x1c9c45c8a7f141e 0x6743f287a3056e 0x2b2442582bd0c5a 0x78c0d7838906d6)) (q (w 0x10b4464851b00be 0x1744237846d10c2 0x11b456385150b72 0x17c0d785b90ba2) (w 0x6f4560462d8a2a 0x283e1a383528e4f 0x19ec110829f0fca 0x1e454a86d70c5e)))) (q (q (q (w 0x2ae431682011066 0x7640f1838909f6 0x18b607282ea89f7 0xb245408a1d05d5) (w 0x2b064758696943b 0x193c33cc74f0cf1 0x2b2603c8154958f 0x242c565c90f08cd)) (q (w 0x275a485c43d0226 0x12142e84acd887a 0x1454568c5b9159f 0x272423344fb89f6) (w 0x2b563188aa895a7 0x2b5e0d281a91551 0x83250ec1af1439 0x54a544c1af1512))) (q (q (w 0x24140038ad9821e 0x193230ec61f0c3a 0xb3c196461f8ec2 0x24161b583a28c9b) (w 0x55456dca9f05c5 0xcec153872695bb 0x88410f810b021e 0x1a8c33d82ff05f6)) (q (w 0x1b3c36b86330c5e 0x1c9e15e8079152a 0x83256fc2bd05fd 0x167c17f4a1d943a) (w 0x2b8635186f708ce 0x2b82571c07902a5 0x6bc4f84ae18226 0xe243678a9693e3)))))))) (q (q (q (q (q (q (q (w 0x76427d81fd1046 0x221c2368a1e95cb 0xa4c28a85b90ba2 0x2b8427d87d50522) (w 0x81c4288ae50c66 0x13ec0ec81e30712 0xdac4f88a1c943f 0x27c650f805f035e)) (q (w 0x287628a845d15a1 0x61250fc0ed02a9 0xe1425080930076 0x15341f485f10ad6) (w 0x222c3c98a010a02 0x8840da81bd0552 0x21443b4867b043e 0x175c39386290c5e))) (q (q (w 0xdac54a86d10dae 0x223c43187f90712 0x24e03c88951122 0x24a317c1bd043d) (w 0x17c0f181af0b72 0x20ec0ec851b0a2a 0x28744438ab913e2 0x89454e409389f6)) (q (w 0x224402f81af06d6 0xaf454982fa844b 0xa7c0f1820110a2 0x18ac351874b0b26) (w 0x153c36786d30c66 0xbfa315c8951116 0x602319c6330d46 0x2f421a83e30316)))) (q (q (q (w 0xd4c4948095018e 0x1d43c987d5056e 0x89431583b300c6 0x24c41181fd085a) (w 0x20ec50e88870736 0x6bc2dc83891122 0x13ec0ec851b0a2a 0x312049c9f11572)) (q (w 0x25406141d980c6 0xb842cc85f4844b 0x13ee31486990ed2 0x18a6234809f09c1) (w 0x2a0a315caaf02a5 0x1c9e2d6854b14ce 0x38a4f8c4c31049 0x25c21a4a0182da))) (q (q (w 0x112a50ec0bd018a 0x112c2db4a6781c2 0x2a7624085d09507 0x1a643b586750c5d) (w 0x2abe3bb86728d33 0xdc0c246a38d46 0x22e44f989a1070a 0x1bdc3bb86cf14fe)) (q (w 0xf24566842d0972 0x12041d188a3077e 0xdac1c485d1112a 0x16e402f81af1192) (w 0x2ae4049851b0a2a 0x2ae609487e49343 0x2a0a568c54f0be1 0x64c4ea816d060a))))) (q (q (q (q (w 0x1c9e208872706d6 0x12043eb83a30792 0x17c1b585b90ba2 0x17a4049851b0a2a) (w 0x299c2db4a839342 0x64c19280df0bce 0xf24208836b13aa 0x120444f83258746)) (q (w 0x17a402f836b035e 0x1f5a533c5d105ae 0x130c5418a67153a 0x146c28a85b90976) (w 0xe8a570c9a10126 0x1f5c5338ae5881a 0x299e02f836b153a 0x12ac2eb82271599))) (q (q (w 0x103424083a2844f 0x89c5338a830ba2 0xdac1c485b915c2 0x24c28d851500be) (w 0x10343934a679342 0x1f5424083a30792 0x17c1b585b90ba2 0x17a4049851b0a2a)) (q (w 0x120419247279342 0x6bc2e888910faa 0xc9616b805f06d6 0x17c1b58a9d0745) (w 0x16e43938325081a 0x17a4049851b0a2a 0x27da192ca671342 0x130c51e472785aa)))) (q (q (q (w 0x4a44288887057a 0xe240f187d5024e 0xca42db49f78212 0xc8c33b432b8656) (w 0x112c393832b032e 0x130c1134323823e 0x1f5c0938322844f 0xe8c1e48411044e)) (q (w 0x6bc4fb85d10902 0x17c1b583890b72 0x17a4049851b0a2a 0xc8e19282d71342) (w 0x17c1b5847315c9 0x1f8409483a288e7 0xc9423983230796 0xc8e049805f06d6))) (q (q (w 0xc962ab83310be5 0x5721d1c09f09b9 0x11ce072810900c6 0x19de1de89310e19) (w 0x2a72386c2930159 0x1c9e04985150b72 0x20ea498c77115a1 0x26841c4883d044e)) (q (w 0x2a22191c7270646 0x17c0d78919138e 0x6bc48c89b906d6 0x17c1b580930646) (w 0x18244b3858c8127 0x1c9e2bb82a30647 0x13fa48cc1270fa9 0x27de28089a187d2)))))) (q (q (q (q (q (w 0x17dc51eca4f08a5 0x27ec1104a6786ee 0x2a262a682729507 0x13ca54ec7770e49) (w 0x2b961718ae18b3a 0x1212573ca4f0be9 0x1e41104ae98736 0x26a64d4858c95d7)) (q (w 0x142a576c4751079 0x2bc62338aef8b36 0x2bce2fe84f905d1 0x174c2e785a30b52) (w 0x16bc13382e895eb 0x115257bc26b0bfa 0x15bc3044ae795ce 0x26964d2860895f3))) (q (q (w 0x149257dc7610ef5 0x2bf62dc852b09d6 0x1ca257fca0b0769 0x2c062f989bd937a) (w 0x250422b4b0389ee 0x17c2583c377160b 0x1dec46c4b098b2a 0x115237dc6fb0ec2)) (q (w 0x1ce2585c8db125e 0xdc42814b0d8e36 0x144449f8466961f 0x2c3658686d69623) (w 0x92416581df05d1 0x2c563b587329627 0x2c5e02e805f0625 0x220258cc1b505e1)))) (q (q (q (w 0xbac54080d30072 0x103c2c04b1b8592 0x2c7e55083b0963b 0x25ba590c26d0309) (w 0x143a591c5790af6 0x23b41d84b258b36 0x2ca63b0874a964f 0x83a595c7350b1a)) (q (w 0x16d44ce83110522 0xcf4263896e965b 0xfdc1ec85570676 0x16442c6860b0c12) (w 0x1ddc3b087470ef6 0x7ac28887310e6a 0x1432597c56f0bae 0x58a595c54f1656))) (q (q (w 0x24bc2334b3180a2 0x2cce21e838f122e 0x2cae273856f1655 0x163259ac56f0a15) (w 0x16542854b378ade 0x1ca63b087289673 0x17f259dc98509e1 0x2bec39a4b3d8a9a)) (q (w 0x1dd6496877495f7 0x118a496c5d71349 0x1d3c39b49a58dfa 0x1bb658a86ec8e6f) (w 0x17ca398caaf0e61 0xe242944aaf8a9e 0xddc2a78b02962b 0x2cfe1d584f69607))))) (q (q (q (q (w 0x2d0623d85150625 0x1d3c3954b43825e 0x58c016815e8e57 0x16e429585d0968b) (w 0x2d2608082f0968f 0x164c369cb290da5 0x2ca603b8431076a 0xd5c1ae82b51251)) (q (w 0x2d362d782ea9697 0x12840728b4f8bfe 0x13da5a8c45308ae 0xbac0da85af167a) (w 0xe242924b3d85e2 0x81c1874b5383c6 0x2d5e1a0825696ab 0xbc25acc16f0659))) (q (q (w 0x2c625adc02d005e 0x15bc4464b1981ca 0x2d7e2b7850c96bb 0x119c27a8a9d0ded) (w 0x1bde273838f06ee 0x25f254ec0e505e1 0x14c292497d8516 0xbc4165897c96c3)) (q (w 0x6625b1c35d05d6 0x1b5c1d94b65814e 0x11f42c946d78e36 0x16cc1744b678be2) (w 0x2dae21883b496d3 0x1a5b6c5b305d9 0x175c5b346258c4a 0x2dc6135850296df)))) (q (q (q (w 0x1b5636a898308a5 0xd5a4c1c0770769 0x82c1894b738672 0x2dde09387e496eb) (w 0xc3a5bcc0a30331 0x1b4c1d94b7b852a 0x10c42b7859116fb 0x2e06273850c96ff)) (q (w 0xc325c1c5c111a9 0x16325c2c1e30672 0x6623b4c76912da 0x25b61a6830d0526) (w 0x143a5c3c0350309 0x18025c4c38f09ce 0x1e0a5c5c54d0baa 0xe3c5884b8d8552))) (q (q (w 0xaa43d14b118ade 0x2e46154879a971f 0x2f25c9c2a90f25 0x1e625cac05100ae) (w 0x24a41ad4b978552 0x2e6e02d830e9733 0x1cd25cecafb0c1d 0x10c43c147358ec2)) (q (w 0x2e8613585fc973f 0xeca585c43d1615 0x10c44964ba391da 0xd1c1864ba58552) (w 0x2ea62d58502974f 0x2d8c2d785450bf9 0x22e25b1c35705d6 0x9b40ef4bab86ee))))))) (q (q (q (q (q (q (w 0x15c3864bad806a 0x2eb60d68bac8e1b 0x179a16ac1b105a9 0x151c2bf45e78a96) (w 0xe961b583a48aff 0xe12225c36d0895 0xda41c3438586d2 0x8360d7820c870f)) (q (w 0x83a108c1af0421 0x151c2c0420f835e 0x159e2a285668b03 0x15aa2b4c5450ad1) (w 0x6b40ef456b8a8a 0x7760d681dc83bf 0x23520f0c1ad03c1 0xca406f4baf8b7a))) (q (q (w 0xca62de85cc81bf 0x2c724bec1ad12f9 0x4041754b1d8a8e 0x157629e855c9763) (w 0x7da0f9c1a703e5 0x69c0fa41f7834e 0xb1e0d482c683eb 0xe621c0c3610701)) (q (w 0x1504274439986c6 0x7160d281c489d3 0x29e20e3c1a5038d 0x15144fa4a798b82) (w 0x94e1298b1293eb 0xff2589c5a71659 0x16fc5a143fd8992 0x2ca61548b28965b)))) (q (q (q (w 0x241a591c53f1645 0x188c0034907834a 0x186e30d80068c47 0x342003c621000d) (w 0x19fc12140d18c7a 0x18f634082428c43 0xa1a121c6850485 0x1a5416342878d16)) (q (w 0x19fe3578320858f 0xef2190c6b10641 0x1b741de46818db6 0x1a2e37083bc8d0b) (w 0xef234ac6e30779 0x1b9c20143bd8dca 0x100e37484028d5f 0x124a358c7030925))) (q (q (w 0x1c7c27444938e0a 0x1b7639184e88db7 0x1682274c72109d1 0x1d642d046e18eae) (w 0x1b963ae85a08dc7 0x3422d0c75b0b41 0x1ddc35740d18eee 0x19fe3b5867e8d5f)) (q (w 0x1b82358c76b0d61 0x1d3c31c46e18ed6 0xa1e3a782868c73 0x1b8a201c74f0805) (w 0x1c6c31d46e38ec2 0x194638d86508c77 0x1b1a190c6c10641 0x1d8c31046c18ec6))))) (q (q (q (q (w 0x1a063b186808c43 0x186a332c7650cc9 0x1d9431e461b8eca 0x1a163b286848c7b) (w 0x199a320c75f0c81 0x1d7c33646678ebe 0x1b163af86c48cdb 0x1b6a363c75f0d95)) (q (w 0x1d1400346cb8ebe 0x90e3a28242800f 0x195a345c7450d15 0x1c3c32f46578e1e) (w 0x188e38786228cbf 0x1af234ac70f0d29 0x1afc32c46bd8d7e 0x19c635f86708cb3))) (q (q (w 0x198235cc6bf0d71 0x1afc34946618d7e 0x1afe43e801a8d27 0x6a1e3c3c70035) (w 0xda400d436d86da 0x1b6e3f9801a86d3 0x6a373c87b0035 0xdac00d435f86be)) (q (w 0xdbe1b7801a86d7 0x6a1e0c3c10035 0x208400d43cd879a 0x1c0e438801a8dd3) (w 0x6a382c8650035 0x21a400d470f910a 0x1c7e427801a8e37 0x6a390c8750035)))) (q (q (q (w 0x21b400d47238f66 0x1d3e41c801a8e8b 0xf4200dc7910035 0x1fdc1e840198032) (w 0x3e00783d08eaf 0x1d5a00ac01507a1 0x204435f43d19022 0x37e0d880de8d7f)) (q (w 0x1b9a36dc1a30db5 0x1fd41af46e7901e 0xdbe0d9836e86bf 0x13a236ec1ab0db9) (w 0x6ac36544e98356 0x1ba63f486e88d97 0x1c12381c8070e05 0x206438747058ff6))) (q (q (w 0x1c6e3ff871a8e1f 0x1c8238fc7f10e3d 0x1ea439147219016 0x1d1640187448e47) (w 0x6a3a7c7ed0e9d 0x29e4186401b8f12 0x189e29886268eaf 0x140a3acc1bd15c9)) (q (w 0xafc4f7475b8a9a 0x64440475d8582 0x1d7e462800f002a 0x1d86095812106d1) (w 0x18c43948ae105bd 0x153c2f987730eda 0x17042924763837a 0x1ab417e47658402)))))) (q (q (q (q (q (w 0x25ba3bbc7810ed7 0x13d429e825f07ba 0xe3c421478989e6 0x11141c88a5a8f23) (w 0x210a3d9c46508d2 0x244446d47f38ade 0x20464fd85928fef 0xaa403984330446)) (q (w 0x1a7439584f29043 0x6f43b182df0b2a 0xad45ab48398a9e 0x213e1ae8357055e) (w 0x1d8e3b185991071 0xbf241cc56d0c15 0x42423d48658576 0x21b601c82e890d3))) (q (q (w 0x95c129c2530596 0xd741ab8af70516 0x1bbc522487196c6 0xbc45d6818490eb) (w 0x23f458484f290f7 0x10fc4f6487d91c6 0x10b41da48858882 0x22545d58079148b)) (q (w 0x2b96561845a94f3 0x29641da4b0982aa 0xbc40da84f494b3 0x116c22980e50b36) (w 0x2d5e13785689687 0x2d0e4a188e31685 0xba45abc3ed16ad 0x168c2d485fd0bfe)))) (q (q (q (w 0x2ed625d847e9767 0x25fc4a189a305c1 0x17fc13589769347 0x299452e49778c06) (w 0x79c0f689ee94bb 0xe413781de94cb 0x17fc2d782e905d6 0x94c1754bb78c06)) (q (w 0xabc12b42538596 0x42c52d4bb9856a 0x2ef625b81809777 0x139c2b781eb0a19) (w 0x266e25f899a977f 0x2f0621084290779 0x33e17e80cf02d1 0x2f045e1c5dd0c11))) (q (q (w 0x18025e2c4d90b0e 0xbbc2b48bc78b5e 0x6145d68095012e 0x2f2e2a8858a9793) (w 0x131425f86070d2a 0x1a243438bc509ba 0x13143c44bc58676 0x167416182150c1a)) (q (w 0x266c17e83010b32 0x51c5e484a1178a 0xa9c151821301ca 0x2f262d6847a8f13) (w 0x2f3626c85870c1d 0x161c5e084bf1785 0x182c2ef86889787 0x161e4cd85871782))))) (q (q (q (q (w 0x2d625e7c1eb1701 0x2ee42f18bd18596 0xbe41104bd386b2 0x14e42904bd582a6) (w 0x78c10a84f309ca 0x16fc2b685850426 0x164430384e08b0b 0x2f66442845497af)) (q (w 0x2f6e0d381a50435 0x178426684471419 0x2f763298752941b 0xb34224813301c5) (w 0x1e825efc0fd02da 0x2f8640a88c51772 0x1e3c42e87f11771 0x2f965f0835297c7))) (q (q (w 0xce4109819d04a6 0x19f43298bd497cf 0x2fa61298bb897ab 0x2f5e38e875317ad) (w 0x10b45eb807917a9 0x2f5e5ea8bd697d7 0x191a5f3cbe717d5 0x2c6a08ec11d000e)) (q (w 0x170c1648311027a 0x2c6e19c8be710be 0x166422a814705f9 0x136c26c860d11c2) (w 0x51c43282ee89b3 0x15444f642ef81ca 0x1d042ae4865837e 0xf7422d47418d2a)))) (q (q (q (w 0x128c21f845487bb 0xcdc2ef832102d2 0x1c35b86870caa 0x54408582f70c46) (w 0x6fc0f481e505de 0x88c11081b50372 0x194c35685e905ae 0x42c2ba886482d3)) (q (w 0x5444cd85930b22 0x1bc4177891b0dde 0x5a40da81e90dd6 0x194c03c82230442) (w 0x21fc46188130d5a 0x7a4442845282d3 0x88c11081bf09de 0x1940a68bd885df))) (q (q (w 0x183426b82ef00da 0x15dc1de86890bbe 0x266c2a985510aea 0x1d4c3c085930b22) (w 0x204c21681690dea 0x5a645b887f1186 0x177c16180cf0cfd 0x196435c8689066e)) (q (w 0x15442ba8577077a 0x13642c985910aa6 0x23cc48d874b1336 0x19d433989f91286) (w 0x230c43f88b702d2 0x33e2f482d71026 0x3bc074810f0c49 0x53a0b4c15502a6))))))))) (q (q (q (q (q (q (q (q (w 0x1892177c10b01d2 0x5a417bc06d00ca 0x13141de416985de 0x2f0427184e10952) (w 0x137a190c16905df 0x128c25f899b0c6a 0x15442ba83bc866f 0x1c5c37785930b22)) (q (w 0x13660b483211782 0x1894161810b05f9 0x6e40f481e50d12 0x19561118221037e) (w 0x42c32cc2c505f9 0x19fc17b86548cff 0x23cc38a82ef0cf2 0x1364324864f0c3e))) (q (q (w 0x230c43f88b7066e 0xc42067c0cf1026 0x136609d82f7868e 0x1f8c32ac5c30592) (w 0x2c6c067886590be 0x114a067c8a11126 0x12fc26f4b1b8946 0x2c6427a4bd98946)) (q (w 0xd841b3886f08ae 0x2f641774be786ca 0x190e003864285df 0x19fc01280f7021e) (w 0x2f540aa81530446 0x2f5633e86530d5a 0x88a5f5c1eb0a1d 0x13343af4bed80f2)))) (q (q (q (w 0x139c59a4bef899e 0x88c277859297e3 0x2fce03c842d076a 0x2f3626d8bc51799) (w 0x15d42c58b8b0c11 0x12a425184d7077a 0xcec5e286890942 0x12a44b74b8b979a)) (q (w 0x183426e85750bbe 0xed25e2c99b0c1e 0xbfa5e6c07906ee 0x15342c54bf583d2) (w 0x2fe604a80bc97ef 0x138a5fdc65510ad 0x13cc4024bfd8852 0x2eea5ffc1a50356))) (q (q (w 0xcec3444bbb821e 0x116a2c3cbc30b0e 0x2e2c3c48bc509ae 0x1c5c3a582a70546) (w 0x1ab44a188e31236 0x1b443678aad13be 0x10b41bb8bcd0db2 0x21fc461881310ca)) (q (w 0x1e2615487a1116e 0x2efc3058585117d 0x23cc4cc891b05f6 0x177c161833b11c6) (w 0xc84344864b0c92 0xa9c1518bd905de 0x22dc43f88c31026 0x277c2c38bcc85df))))) (q (q (q (q (w 0xbbc38887151236 0x204c15382a310ca 0x1e2445b887f1186 0x33e06788a11126) (w 0x220c177c54f09e1 0x161614f835c8643 0xc8443747898c2a 0x138a190c36106ce)) (q (w 0x175c55748658956 0x2f0e35983329717 0x21f2600c31f0c42 0x1e22601c54f0956) (w 0x2fec3ed4789819e 0x17c42a18c00980b 0xce41ac4c018bee 0x30262a185f0980f))) (q (q (w 0x17d2605c4cf08ed 0x153c5164c0d8bb6 0x1dba607c8b7145b 0x232c2a78c0f10ea) (w 0x1e2606788b70f12 0x21d609981391101 0x1e24607c4ab1125 0x182a067c0cf1196)) (q (w 0x114a3c4c27904f6 0x183a608c36506c2 0xef2609c27904f6 0x9c27b4c1582d2) (w 0x30662a084f2982f 0x87a604c53d1811 0x286a60dc1a7034a 0x3da60ec55906fa)))) (q (q (q (w 0x12428740f78c86 0x9ec13b8b808c87 0x1b40778154983f 0x116c1be88849843) (w 0x142a611cc1108aa 0xe40ef4c2587fe 0x190e0238642984f 0x305a614c4e709e1)) (q (w 0x3a42594c17837e 0x1b7c3458a5b0e16 0x1a2e1cc83b28967 0x1c2e2a1853f0c11) (w 0x1832615c0791835 0x1b343454c2d8bbe 0x14f460c468b8c4a 0x156c12e85f29833))) (q (q (w 0x30c654d85f2985f 0x3da619c41d0765 0x19456c4c358196 0x6400a870295b3) (w 0x1b41114c37801e 0x19440a74c39837e 0x23562e188d49877 0x4241c484bb08ed)) (q (w 0x13be27785f0987b 0x13c261fc4c50c19 0x182a620c53d0a82 0x5438d4c438bbe) (w 0x311644f8019001e 0x309a623c34706a9 0x26e45408c4715ee 0x27864f083b4984f)))))) (q (q (q (q (q (w 0x278c2714c4789c2 0x312621f845293c7 0x194c36f867f0c39 0x1c741bd83750d5a) (w 0x187603c84e314b2 0x312e25b84b50ebd 0x11da626c5e30c01 0xed2627c87517de)) (q (w 0xe62628c64f155a 0x26645e786c715b2 0x1c4430386df0ca6 0x138c30e83750e3a) (w 0x131403c89e314b2 0x26f4278461d897e 0x315619e868698a7 0x30a62bc38908ed))) (q (q (w 0x23d433f4c598122 0xef452d816918b7 0x28ac0ef4c5d8dbe 0x175449c4c5f9502) (w 0x3186563821e9273 0x114a631c3710761 0x12840c049419282 0x319e356873a98cb)) (q (w 0x31a626284bf0d29 0x31ae26284bf0dbd 0x2eec52d8c5b02a5 0x2c6e21f8b1a98b7) (w 0x13d2141c2830ce5 0x6940d58c1b154a 0x31b648d860a954b 0x2eec0e38c6102a5)))) (q (q (q (w 0xfec4924c618cce 0x31ac20e89e509c2 0xde41b98c5b18ba 0xe244344337866e) (w 0x24965568a9690d3 0x311a563cac702a5 0x153c2c94c5b885a 0x31be202843498bb)) (q (w 0x2c12638c6550fa9 0x554325894311c6 0x2a044dc81b501ca 0x6c40d682e8960b) (w 0x31d6364839898e7 0x16d4084838908fd 0x1b4417581530762 0x2c245a180e50c96))) (q (q (w 0x233c2704c7786ee 0x1d4a63dc15518f3 0x14925eac59317aa 0x2e5463ec47f0b62) (w 0x25438281390742 0x1fec5ef892911a6 0xd4c3ea8c7f9122 0xb5c5ea829f1726)) (q (w 0x10b443187f900f2 0x18744804c818a9e 0xe8423b461d8bae 0x24a446987050272) (w 0x320e44887fb17be 0x172414f83530faa 0x31c44288c8117aa 0x1fe403c85bb05ae))))) (q (q (q (q (w 0x22542a7842d10c6 0x3206067888b0c26 0x2c14642c4ab10c1 0x2c16602837718ee) (w 0x1b6426286531829 0x220c2168a79188e 0x128c25584a9118e 0x1e41bb8c77154a)) (q (w 0xcdc17a8936980b 0x5a456c844f0dba 0x1c44329815302aa 0x12ac52c84e30e3a) (w 0x21bc45c842d0bae 0x2c1460288b3100a 0x141c640816980f2 0x305606786130b76))) (q (q (w 0x5543218c171869 0x194c471899902a6 0x162c3a987490e8e 0x10b42b7854f09ce) (w 0x1fe44318895111a 0x182261ac0791116 0x155c630891b18d6 0x248c1bc83730e22)) (q (w 0x175c2558a5909c6 0x21bc45c842d0ade 0x30140f588b3100a 0x1e416b8b0502d2) (w 0x184c60a8c3502d3 0x296606785bb05ae 0x1e42a7858517a9 0x2c1621688630ff2)))) (q (q (q (w 0x2fcc5c98b4b0fa9 0x1c5c33e89df0dde 0x1284271871d0e2a 0x21445828895176e) (w 0x1fec10982d718e2 0x2c1621688911116 0x39423f85b505d5 0x194c0a981550212)) (q (w 0x278c27183890e3a 0x5a45db84a1085a 0x296458280790426 0x3da0b4c0cf0b76) (w 0x54c0aa80cb0092 0xdec38e87f90ca6 0x13844f2836106ee 0x3de16b842d188e))) (q (q (w 0x215c199833b066d 0x39452d89b90d6a 0x54c0aa80cb0092 0xde438e85570ca6) (w 0x13844f289031476 0x10b42eb84ab188e 0x2014437888b1172 0x184c03c80f71166)) (q (w 0x316a07bc4bb05ae 0xaec371433786ee 0x113c31282eb0dba 0x554065804901ca) (w 0x1c7438a865302a6 0x311c27089e506f2 0x21bc45c842d0bae 0x17f219bc337100a))))))) (q (q (q (q (q (q (w 0xbac17885af16ae 0x194c0aa80e5089f 0x2edc25084df0e3a 0x1e45828507066e) (w 0x12ec07b85cd0a6a 0x33c2dd821302d2 0x5a64f084dc81ef 0xcde255854f1435)) (q (w 0x162c1bd85750d15 0xfc33f83b5177e 0x1ab44ef87350dde 0x1e043bd877d0e0a) (w 0xce449488d911a6 0x2f7c5f4885106a6 0x1f543c9854f0caa 0x1fe44488863112a))) (q (q (w 0x184c0ce82131116 0x136c0678c7300f2 0x15dc5e2468b89ae 0xce4494860f04b2) (w 0x2fa448d871706a6 0x1f943d186cf155a 0x23244638883102e 0x135c34584ab14f2)) (q (w 0x184c109819d09b6 0x136e06780f718e6 0x223463f85c91905 0x2fa449183530ade) (w 0x1e4c216854f0bae 0x222c44888950faa 0x1a2e63986130b76 0x2d0c368842d1799)))) (q (q (q (w 0x7ac53046e386ee 0x3940da88b108aa 0x16c417582e90a4a 0x11fc2e485b50876) (w 0x28405e805308ee 0x2543818b950272 0x2fa41a9892911a6 0x1f6c3cc8bfb17be)) (q (w 0x136c34586e3116a 0x67403c85bb18e6 0x1a2e06780f70426 0x153c4f0c5d71201) (w 0x28ee4458895085a 0xd4c38883391389 0x1e642168be909ba 0x28ec37188b51172))) (q (q (w 0x136c3458c730976 0x67406782130c26 0x238c27844db81ee 0x1f545a587928d17) (w 0x28ee3fd89c59122 0x21c43f284ab0dc5 0x1b8e10987e10fb6 0x135c0f281b91789)) (q (w 0x2bac1118c4117ce 0x238c5a1891b0e2e 0x1b3c556867d1286 0x2f3455286d90da2) (w 0x2966216807906ee 0x298645a8b4b0f31 0xa7c5f1833914b1 0x29841ae835704a6))))) (q (q (q (q (w 0x28ec63986e30caa 0x84c07b819d09b6 0x136e2ec85f081ef 0xf42371c17102f5) (w 0xdbc1b581b1131a 0x147c14a820c94b3 0x251422d4a618a4a 0x11c44db8b1294f3)) (q (w 0x251422a447185e6 0x21b417549b789be 0x2e0410a858c90db 0xdb2552c6ef09e6) (w 0x18d43044b058892 0x161c2c54b5789be 0x2f1604b81848b0f 0x2f25aac34d16a9))) (q (q (w 0x18d446c4bd58142 0x1e545f48a0e97cf 0x1ffc44f819d0fae 0x2fee255888697e7) (w 0x17c43b889471471 0x153c10985d717e6 0x2fce07b8bfb1132 0x228c3098c270fad)) (q (w 0x3dc067821317e6 0x10b45fd861c97e7 0x153c44e88670ffa 0x3dc5f988531132) (w 0x1d1c3be85868c3b 0x266439b82a3054e 0x7ac2b78bbf1656 0x10242c045878a9e)))) (q (q (q (w 0x305625588de980b 0x14a45b481b5110e 0x30c05e8053180a 0x247c38d80a1172a) (w 0xd2449488d3012a 0x1f5c3ca8be906a6 0x226c2dc861d033a 0x1ffc44f82130b0e)) (q (w 0x226444e88670ffa 0x3dc5f98853019e 0x187636683988b0f 0x2ecc2e781450909) (w 0x3dc2c388a30c26 0x156427840cf819e 0x3044431458786ea 0x2fa61c4847491a7))) (q (q (w 0xed41d680670731 0x1cb44c8845297e7 0x2eec0f882fe984f 0x30d634386830c46) (w 0x316e1b183610759 0x173a630c3270bcd 0x291a638c5bb0902 0x4241864c77833a)) (q (w 0x15bc2eb892298ff 0x64c14b80ac9903 0x175c1914c83832a 0x175c4d443238ade) (w 0x49437449a98a9e 0x1dfc3074c87823e 0x2dd62e08b749913 0xe92645c38f16fd)))))) (q (q (q (q (q (w 0x1445b04c8d80a6 0x323e475846496c3 0x11e2648c4df0e22 0x14741074c93825e) (w 0x59264ac05f052a 0x326607f8c978102 0x11ea64dc6130b9d 0x17f264ec12f133a)) (q (w 0x265e1ae8357132e 0x11ec23c840d0749 0x58a64fc5bb0892 0x142a650c07b024a) (w 0x138a651c571071a 0x592652c5910e9a 0x592653c15f009e 0x15843004ca98062))) (q (q (w 0x32b613586009957 0xd4a657c9690a21 0x2c944664cb1856a 0x32ce38884dc964b) (w 0x14820efc1df05e1 0x322265ac51f0126 0x3226466856f0dfe 0x57265bc4eb09fd)) (q (w 0x13f265cc0ff0102 0x153465dc52b09d6 0x2dee14c8b7a997b 0x2bf265fc0fd0dd1) (w 0x2e6c5d74cc18416 0x11a25cdc2c90b7a 0x16c1074cc3871e 0x34c02d86e8998b)))) (q (q (q (w 0x32d2663c311061e 0x33262dc852b09d6 0x332e2dc852b0b99 0x1aba666c5750c11) (w 0x23ac2ba838b07fa 0x24fc28543fd9236 0xd72667c4690d5f 0x139c1774cd19772)) (q (w 0x334e49f850e85df 0x2be44b3c9670b15 0xddc4c34cd58ade 0x2ee41a94cd789ce) (w 0x336e2a7892299b3 0x322a66ec3470f95 0x1d45b54cdf80ea 0x23ac4cc8af099c3))) (q (q (w 0x338e36783b295e3 0x182a672c9df0ef5 0x2cec22b4ce795f6 0x2c4621e8b1099d3) (w 0x13ca4e8c9d108ad 0x41465f4ceb89ce 0x12f42218c90997f 0x123c22a4c91894a)) (q (w 0x6a417d4ced8916 0x44c2334cef834e 0x33ce27585b699e3 0x1a7a67ac2bd05c1) (w 0x33de1708c3b9876 0x33e635487370a1d 0x273a572cae5029d 0x12ac6084cfb810a))))) (q (q (q (q (w 0xd841b18a709823 0x332267fcaad19fb 0x183c4378d018ada 0x2ab43bf887314fe) (w 0x184c2ff4d039912 0x26064c082e09a0b 0xd7a683c9d710cd 0x13d44374d098206)) (q (w 0x34360e882f09a17 0x11ea687c0630761 0xd8450b4d118b7e 0xd8c5f54d1386ce) (w 0x1dac3804beb86ce 0x34562af86008ed7 0xb8c68bc6310e5d 0x11e4206847a9a33))) (q (q (w 0x24dc34b82e09a37 0x347e043815c9a3b 0x207a690c5b90b95 0x316a691c87317d6) (w 0x142c692c739147e 0x34a657d850a9a4f 0x2be2603c29f180d 0xd9c1b1856f1a52)) (q (w 0xaf43704d298bae 0x34b637f86e49a57 0x1b92690c52b1a41 0x175c1b38365057a) (w 0x34c631882e29a5f 0x344e68981bd1a31 0x346623a805d08f1 0x1ec2699c05302c5)))) (q (q (q (w 0x1174240886b01ee 0xaf40788d1281ef 0x120407b87b1106e 0xe7423b40f790de) (w 0x16ec64d4d138272 0x34de2dd85cc9a6b 0xba40da81d11a15 0x34bc49b88370576)) (q (w 0xd9c1b083650bae 0x207c4c886f10e56 0x3044375899917d6 0x115c4c88d2e9a17) (w 0x34be1b0836501e2 0x142a69cc5bb0ba1 0x104c2c04d3b973a 0x34f6292851f0412))) (q (q (w 0x140269fc13908fd 0x11ea6a0ca11070a 0x3dc4314d4380b6 0x3516472858a81ef) (w 0x33fc4d24d4789e2 0x2696261836506c6 0x1e41d888ed19e1 0x35262dc85ce99ff)) (q (w 0x285a6a5c9a510d5 0x207c4378cfd1542 0xd9c1b0852f0a56 0xeb455083209a9b) (w 0x2cd26a7c36106c6 0x220a59ac36706c6 0x2be42eb8d518c26 0x1fc11d4d538986)))))))) (q (q (q (q (q (q (q (w 0x355e1ce847e9aab 0x15aa6acc92906a5 0x13ac2804d5b84e2 0x26064c084569abb) (w 0x1b3a6afc52f0ba1 0xd8c69349ad935a 0x21cc693c56f06ce 0x2ab467e886a9ac3)) (q (w 0x173c07b8d069ac7 0xd941b185350b72 0x21ac6b186fd109a 0x34945f540f78426) (w 0x213407b852b10e6 0x316a07bc86b085a 0x21ac2168363135a 0x14bc439853110de))) (q (q (w 0x219a07bc0f7103e 0x3de07b8d4b1a6e 0x21cc2b68cc90641 0x238c3bf8d530c12) (w 0xd8c23186f90dfe 0x175c43584c306ca 0x26b607b86131106 0x340a2c7c6ef0b1d)) (q (w 0x218c37e86ff085a 0x130c1b2836308c6 0x23344768c5a97d7 0x348a681c365085a) (w 0x266419085310a56 0x316c36886cf11c6 0x18c313881e8643 0x20dc1d78a9709d6)))) (q (q (q (w 0x342c6978aad10e6 0x30443d88d4f0de2 0xc842e888630902 0x21341b0887906c6) (w 0x26b443385bb10d6 0xc86435842d0bd2 0x35421d7c10102bd 0xbc207bc0f70642)) (q (w 0x140450883850076 0x24cc307432183a2 0x20e641c8cc8909b 0x5fa4d6c3a508e9) (w 0x3dc43f4a118202 0x316e07f816081ef 0x21fc683c5bd0ba1 0x130c6814d0b81ee))) (q (q (w 0x1f42691c86b1a07 0x34cc1d247d1824e 0x4bc23d8479081a 0x15bc69d4d2581ee) (w 0xc4423b83390976 0x349458985b5162e 0x21cc6918867025e 0xd8c2de8531168e)) (q (w 0x342c07b83670fea 0x1f4407b4b1790fe 0x1d5c19c8bea8fa3 0x1404435886704de) (w 0x21e4240852b1976 0x13ac07b87d1162e 0x2fae072815c8fa3 0xc5a3e8c7d110fd))))) (q (q (q (q (w 0x340c4334d0b8b86 0x21cc43f848110d6 0x1b823e8cb170fa2 0x15343004b1785b6) (w 0x304427884a11106 0xd844a188e311a6 0xe92469c86306ce 0x103428a8c1180be)) (q (w 0x16d42e8847908f6 0x4bc2e1830d0622 0x14d2206c48101ee 0x316c1af4d039a9a) (w 0x340c0ff822d193e 0x4bc2e185d11a9a 0x1f4443f848101ee 0x2822116c9a510ce))) (q (q (w 0x7fc1148c9f1a12 0x120407b812f0402 0x33f446986d08453 0x8a429a8b2d0b5a) (w 0xc142e8822d106e 0x103424080f70b86 0x219c3e8886f10fe 0x10b46934229934a)) (q (w 0x174441b8d4d10e6 0x170c11483130592 0x21fc24080f7025e 0x8a643589a510ce) (w 0xc4a116c5b50621 0xec0b0440d8402 0x14c64e47d18062 0x134a469c5c300a2)))) (q (q (q (w 0x16cc18949a58786 0x26745988b129413 0x2d1c2e885311a4a 0x4bc24087d1070e) (w 0x8a43fa8d4b10ce 0x8a643f80f70b7a 0xe1e0e880fb05d9 0x7723e8c66d03ed)) (q (w 0x5d41964b1384da 0x18b6164862c82eb 0x1c12596c91305fd 0x224400a800f0032) (w 0x11e41d08b049663 0x1c12582c5bf08ee 0x160262dc0f901fe 0xb2c1744c9d851e))) (q (q (w 0xab44b04cfd83a2 0x340e2e0830e92c3 0x148429185bf1209 0xe3c10b83b09a13) (w 0xcf44b74d239712 0x175c4814d258676 0xf40ee49038956 0x34be27587649a4f)) (q (w 0x1892626cc4d04ad 0x1c8a699c0eb01e6 0x1f0400780150032 0x1d763ae82e09a77) (w 0x17d25b1c61316c5 0x105423f4d4b8662 0x57a6a6c0ad0736 0x158c2814d518906)))))) (q (q (q (q (q (w 0x34be2968d2e8ac7 0x7126a9c5ab0bf9 0x188c333811717ea 0x17da6b1c6870d06) (w 0x25fc19882df04c6 0x3e436d426391fa 0x1b6a2fbc15f168a 0x32842fb811f1932)) (q (w 0x12ac49b8cb28bef 0x1fe4216843d0986 0x6ac0d484810ffa 0xaa410c4cb38bae) (w 0x21435487e70cf2 0x1e1c3f786db05fe 0x1f1c2fb8127023e 0x5940848063009e))) (q (q (w 0x6940d481a702be 0x184c40088171966 0x10f437b421981ca 0x2e2449f84688bef) (w 0x14bc40486f7871e 0x4dc3e34787834e 0xb2417580d30db6 0x237c4024cb39456)) (q (w 0x278e21689e29acb 0x32cc5d783470f8d 0x69c1c7850e9967 0x26f42f84d678356) (w 0x35a6402854f17fe 0x13d26b5cb5f1011 0x35b60d581a506ee 0x32cc4094d6f900a)))) (q (q (q (w 0x3ec08186da9967 0x35c64cc8b5e8db7 0x5524aac95508c9 0x234c0b14d7380e6) (w 0x202426186f691a7 0x1e1a37bc1a70b72 0x1bde37b85cd0986 0x14c43c3c4850ba5)) (q (w 0x117408986f7100a 0x20040a28cb30fde 0x35b46b887248def 0x14c429788051012) (w 0x1ff42dd85cd0ff2 0x1bde0d581a70dee 0x1fe24e4c9c908c9 0x10b439c8a3f14fe))) (q (q (w 0x20144048b89071e 0x20040d385310a5e 0x1bdc3d38c710ffa 0x1bf439b8d669aeb) (w 0x1fe4261838f146e 0x35d42e685b91012 0x1bdc3d38c710ffa 0x16145ed46f79002)) (q (w 0x1bdc3f386a90cf2 0x1bdc5b98cee8def 0x202237bccb30fde 0x306c29586731ae2) (w 0x204a5edc079019e 0xd4a37bc6130dee 0x1bdc4094d71853e 0x2e765ce850c8def))))) (q (q (q (q (w 0xe124f3c9e70c15 0x14c46b24d7587d2 0x1f9a6b2c4ab034a 0x6ac0d38d6517b6) (w 0x2ed25edc6f7102e 0x2a5c26e81090712 0x28fc4a3843b05fe 0x19cc33d86e111e6)) (q (w 0x69c03c8c1b0cea 0x306e21681ab0352 0x2da46b2c0e514a5 0x306c3f381d11a1a) (w 0x12ac5ed88df100a 0x69424087a70ff2 0x16ec22e8cb30fde 0x306e37b88170bae))) (q (q (w 0x1ccc02989730dc1 0x57c0b1850d0db6 0x1f1c40481290ade 0x2f6c6b487a70a56) (w 0x6ac0d481a70956 0x1bdc40b85d708ba 0x1fe42dd8c1b0ba2 0x10f437046db9002)) (q (w 0x1fe24b9c1ab0352 0x205c0d28801182a 0x130c57c4bdb8dee 0x34044044c1b8bae) (w 0x2d7a659c60915f2 0x1fe25afc1ab034e 0x205c3bc85d712e6 0x35de36d87fd0dee)))) (q (q (q (w 0x35e62eb84c30c11 0x1b6c3fe88011aee 0x15bc36dc6f7102e 0x33245ed88048def) (w 0x1b6c2b686f71012 0x12ac48b46db9002 0x1b6e36d88128def 0x279248bc08502c9)) (q (w 0x175c4b94bdb885e 0x14041f489f492e7 0x153c5ff4d7789fe 0x103c4824d7b900a) (w 0x5726bfc5211afb 0x360e0958d8180fe 0x35e26c2c56d0b15 0x32cc6b44d878ada))) (q (q (w 0x12ac3bc85d70986 0x1fe44b988010ff2 0xb3c18749739026 0xfc413885689967) (w 0x2ff62548bfc9ad3 0x35ba6c4c4c309b9 0x1c945af88090a56 0x175437089370e66)) (q (w 0x20025afc1ab0352 0x1ce437f84630986 0x14ac404838f1ace 0x29326c5c813087a) (w 0x362c4028bff130a 0x17f4250854d087a 0x16f42e68b5f0bfe 0x25cc40b8813087a))))))) (q (q (q (q (q (q (w 0x26444ab8a4c97ff 0x28da6b6cd6d0e5a 0x1b8437f8cef0c0a 0x1cec39987390d5a) (w 0x14ac404838f1ace 0x6ac0d48d6d100a 0x205c21e881316be 0x265c3e3480992e6)) (q (w 0x68c40485cd0b46 0x25cc40b8813101a 0x1e9a0d1cbff0fde 0x6a456b82e30432) (w 0x69636d87eb034a 0x205c40986130345 0x1b820d1c7f912e6 0xb3c5ac41a98bba))) (q (q (w 0x9ae13585688433 0x1ff23e3cc2b0f4d 0x1faa3f7c1a31a6e 0x35aa404c6db15ae) (w 0x26643958d7b0a56 0x6ac0d386970d3a 0x25ce2558a5c901b 0x265e3fc85311add)) (q (w 0x116c1b88cbb1ad5 0x174424087a701e2 0x17c42a6854f100a 0x205c40085d70956) (w 0x69c4cb87ef0c26 0x68c3fe85bb0356 0x266436d87eb0ff2 0x264434e872b0d2e)))) (q (q (q (w 0x69e31887730d3e 0x68c3fe84810f8d 0x69c3f3869d0cf2 0x68c69c87fc8357) (w 0x31c43e341ab8356 0x1a7433c81a30ffa 0x205a0d3c1a70fce 0x6ac0d38613101a)) (q (w 0x69c0d287f8834f 0x68c63887fc834b 0x20243d341a3834a 0x68e0d387f90346) (w 0xed20d2c03d0709 0x179c2db41a780c6 0x6ae19580df02e2 0x204a36dcafb15f1))) (q (q (w 0x8a43d841a38346 0x13a61b384e88453 0x1b72365c3670d95 0xfc46ad436786ce) (w 0x1e9e2dc8cb48dbb 0x33ca3d8c5c116a9 0x12bc60e47c78b72 0x460088c9e8fcf)) (q (w 0x32a23a0c53d0e81 0x16fc6a647eb8076 0x1fe62e08b408fdf 0xc821fec4c907f9) (w 0xefc21b43218a62 0x169429344378872 0xb341c344398a46 0x148e2618c88870f))))) (q (q (q (q (w 0xef21fec41f07f9 0x285a293c4a30952 0x1e44f547fd89ce 0x201658b84569003) (w 0x20263018d690309 0xc6c065864313dd 0x86c17182df04f2 0x19f43188a1505fe)) (q (w 0x68c0f582bd0d5a 0x86c12e82de901b 0xaf433e8631101a 0xa0c10d480d83d6) (w 0x2f3c0f58c1f050a 0x190c06586228507 0xb8c27a82ff004e 0x19cc4bf88e311e6))) (q (q (w 0xbcc07b82bd0cea 0x68c0f581bd09ce 0x18c44a7880c804f 0x190e17980f7057a) (w 0x190c39783a909e9 0x1a1c013821f0c87 0xa0c27381eb0a1e 0x2f3c29f81bd057a)) (q (w 0x14fc32140278346 0x7ac287821f179e 0x2c8c365428389ce 0x994142831b0d06) (w 0x30242f888d90c12 0x23f437086b10efe 0x33446d86f90dfe 0xbcc07b82c5022a)))) (q (q (q (w 0x1a0a066c1a3087a 0x182413282850636 0x1dfc60485f111b2 0x119c37c86ff11fa) (w 0x190430b8391022e 0x68c17980f70c7e 0x99418d8c548c83 0x1dfc60485f111b2)) (q (w 0x68c37c86ff11fa 0x17c413286828c87 0x24dc3bc87670e16 0xbd418d833d0dc2) (w 0xb6407a46b18346 0x1ac430687790dc2 0x190c231838f06ce 0x44c52d86230c4a))) (q (q (w 0x190417980f7022e 0x59c24946418346 0x182418d85750d2a 0x1dfc32b8c0911b2) (w 0x1bfc4ed864311fa 0x33432088db0df2 0xddc21e82f301ee 0x24da066c37306f2)) (q (w 0xbd4312816786ce 0x23641c8838f022a 0x23ac48d846308ca 0x124e0d182f301ee) (w 0x1bac2fa80cd08a9 0xddc1bc84930ece 0x153c1b340cd887a 0xcf413286e50d12)))))) (q (q (q (q (q (w 0x17d41c782f50636 0x119446c870b0be2 0x23ac48d877108c6 0x33422986eb1322) (w 0xb8a066c1a3087a 0x2bfc22942f58386 0x190621e83770927 0x190e0f68065043d)) (q (w 0x17fa358c1131615 0x23c2406c5e1096a 0x348c27a48138226 0x1bc44cc8aad0e56) (w 0x139c21e8a4d0dd6 0x253e1f48602902f 0x265e47988eb1659 0x293422b8d330a4d))) (q (q (w 0x345c27a49eb8346 0x243c46d49ef85c6 0x14c411a4a17829e 0x2cb60898b3295af) (w 0x2d0618d831d05f5 0x9e4509ca130a19 0x1fc1b6427984f6 0x2d7e1c7850a96ab)) (q (w 0x44c0a84bcf89ce 0x307645a8c3697ff 0x153c51c887d0e25 0x4341ca89ec9857) (w 0x27b60d188db08c6 0x13c261bc38f08cd 0x31562cd83750aa2 0x319e5c48c6705fd)))) (q (q (q (w 0x322608a82c505fd 0x250c2578a7708a5 0x18fc07a4c9f91fa 0xeca07ac1a30c2e) (w 0x18fe1c58a3707ee 0x325a0e3c25b038d 0x3ec0af4c978206 0x6400d4ca98246)) (q (w 0x32d63cf8015001e 0x12ac26e809f11b5 0x45408b80f4813f 0x123c26e4cef8226) (w 0xa042c8448d891a 0x165c6664cf384ee 0x34de4718758999b 0x97c3a04d4d8c62))) (q (q (w 0x2be26adc58b0b22 0x11c08d49339266 0x11da6b3c2fd05f6 0x18226b5c04f00a6) (w 0x25ba6b6c5dd098e 0x35be0d184c70992 0x137a473c2bf11cd 0x2cba6bdc4e107ae)) (q (w 0x68c5914b2f8346 0x29960d18a649647 0x1a30bc1a30c2d 0x68c30d40078346) (w 0x22160d188848c37 0x296a312c1a30c49 0x68c3114a5b8346 0x1a1e0d186868c47))))) (q (q (q (q (w 0x1a0a344c1a30d11 0x68c31046838346 0x18f60d1863c8c43 0x1eca121c1a30485) (w 0x68c61147b38346 0x30060d18c009847 0x25ba08ec1a30239 0x68c259496f8346)) (q (w 0x2eee0d18bba8967 0x349261ac1a31869 0x68c3ae4d258346 0x34ce0d18d328ebb) (w 0x341a0d1c1a31ac5 0x16e442c4d638a62 0x1ed26c5cd070ba2 0x22026c6c8870902))) (q (q (w 0x11926c7c0f901fe 0x19bc0fa4d918212 0xe4c2874d938c46 0x365648483128a1f) (w 0x95a6cbc0870465 0x16bc2f1831303f2 0x15bc5ce4d998b46 0x21c0b14d9b89ce)) (q (w 0x7ce33681f2810f 0x10b44d34d9d8d06 0x367e2168590934f 0x1d1250bc113142d) (w 0x22ac00c800f002a 0x368e31283bc9b43 0x369625b84b51a75 0x10746d3c38b0759)))) (q (q (q (w 0xcf44f38a149b53 0x253a6d5c1ef0af6 0x6f4171494f87ce 0x8ec01782349b5b) (w 0x9c613881849b5f 0x13c2545c1af1515 0x4bc1884b1f963e 0x12c26d8c5b50b4e)) (q (w 0xd9a6d9c6810e0e 0x36d61c783911a66 0x149208cc61b0231 0x36de2df82030742) (w 0x36e626084bd0dbd 0xc3418881f91451 0xdcc6d14a298b7a 0x1fae3f583849b77))) (q (q (w 0x3052206c5c10819 0x16cc1964dbd837a 0x27e43bd432d8b56 0x7ac305821b1b7f) (w 0x140a6e0c5d70ade 0x22f46e081b5070a 0x15242a283c51996 0x1f9c44284569b83)) (q (w 0x1f9e43c853b1286 0x29bc6e1c1e31629 0x1f9c35286d105f6 0x1afc448803f06ee) (w 0x3942a48547020a 0xfcf 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32039854985043496312889349),(3,1805979735667294212),(7,1053962173398220933),(8,9187514495383337353363),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(19,886396201694690895436865437737),(67,972870438513459345),(70,756695457309204614),(73,1121523314164293729),(79,37782510954693660796125206),(102,37783433291900095187034167),(103,8412530502476195242009),(104,124824616366432827151122451),(111,100067639189659),(122,19949194593122984313012228),(123,1491011),(140,19949268380100378662846468),(142,25994340335139282386731012),(179,124836643967869845626306610),(180,3579091739247529984008),(186,9224227823600260079763),(209,28317776298909169624835092882556359134184931999748),(210,13691822245),(211,180329101525060),(212,1878054926790836274),(213,623996137076612135549507199131),(226,10773348923201055662084),(227,10773348927599706152964),(236,936845489248256009),(238,810742502202318980),(239,8412530543713385087108),(240,1026919682631049348),(249,14646958014196714102790),(250,10847144907794660253702),(251,10847144912193109417990),(262,819750800968704134),(263,1035923583082487942),(264,1035927981531652230),(268,1126004372998119583),(274,936845491127328910),(275,563003285574426694),(276,548888),(278,1108001519562055830),(289,1806001728584532012),(297,125356876406952),(305,15385147558008279416877),(309,130307430383793),(312,130306893258900),(316,108210298300736012535848998),(319,1396146124410445839),(321,886454532439467932373360123940),(323,128452426897000134244352014),(355,14757656497436332810258),(362,837769598330101906),(375,1603350193733673028),(378,11363649242107861958661),(379,1107986125593763990),(390,104465886920854),(394,2892073),(400,9335174023513497837737),(401,563009333962194992),(402,1711436586065240109),(404,140754200363191),(405,1108009767241474203),(406,124807321968794),(411,15385147562959034818628),(431,80273342496835),(435,224307217989731),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(448,11953940565911115702276),(450,13691822212),(451,1031423831812808851),(460,12027736550504854511622),(465,1544788004811014224),(466,126457663250566),(471,118759403757718),(478,15053020595190753755202),(480,923326993851793540),(483,932334193106534532),(486,986377388634980484),(488,119860593524899),(494,12544276913065118244884),(510,27716673615),(512,99517413531796),(513,128452427041132916653998094),(518,1040432131183288470),(539,1712272),(540,1071984270166769830),(549,119861130453138),(551,9445872501804173271188),(568,69521167678161807717236870),(569,84114183200777),(571,999917878962077846),(574,3121521),(582,1585320401255948368),(585,3394583760616229994504),(601,168797668150216573936684183442075429158916),(620,1108003718115508383),(621,1711436585126035547),(628,222108194734179),(631,114852565098902885035974693),(637,15385147558008749203476),(647,1612345298024448007),(657,463924093772251198),(659,123314344747336099095494722),(686,13429788191944442740780),(689,8449626711987856973988),(691,138554371768524),(692,130307430383788),(693,138554371571884),(703,16040902830),(704,16040706222),(706,2097201),(707,1603350193599430733),(711,1914090322020401200),(720,1909593318791725106),(755,138555311210682),(763,3800484190580992409622),(779,1751936540138848260),(780,1333088032240467993),(781,1769950938648330244),(782,15053002578593220976646),(783,3449113),(784,1751958533056086060),(785,1823994134176776196),(786,1842008532686258180),(787,623997044066210344282984095880),(788,29319919505397767626555414),(789,1481701871268839432),(790,12282404885),(791,10920927384338228887560),(792,3547445),(793,1860016886029533206),(794,3137889),(796,3481873),(797,3514641),(798,1769972931565568044),(799,12619050174929571536904),(800,3726656681889508229128),(801,10920936384940078211079),(806,1126004372998119578),(808,3514649),(809,3547417),(810,118209782390943),(811,3318043),(812,1396149973036482579),(815,3318049),(816,3350817),(818,3219749),(819,3252517),(822,3252519),(824,3350823),(827,12950091770787864870978),(828,3481897),(830,3547433),(831,1396149973036507155),(832,14352044320389790793794),(833,1783483730447679532),(834,14499618272979467206722),(835,1819512527466643500),(836,1842030525603495980),(837,1878060425020194884),(841,3350833),(842,14942340130748496445506),(844,11400542730254677229576),(845,15385147558010427047996),(848,12581062294478367522841),(849,2548009),(851,3449143),(854,3547447),(855,1544795152240623686),(856,28413151353713248679698452),(860,3350845),(862,3350847),(863,129202415255684),(864,3187015),(866,3252549),(867,3252551),(869,218259904036963),(873,3023177),(874,1481734860644696132),(875,235850613440520),(877,197370525311070),(878,16913375373),(879,14610298737421724516418),(880,1878068121400131634),(881,120407194763404),(882,1927607717301207090),(883,80273342496875),(884,756685010740740136),(886,2941269),(887,3481969),(889,125906363785389),(891,12544348973408069525524),(893,188574633541694),(895,3514711),(897,1026900988382969956),(898,80273342496852),(901,25636462686),(902,113260906021007),(903,1134987379439861884),(908,1932097572764778528),(909,963850593599782998),(911,819735405523927094),(912,1035908187637710950),(913,684627416702812184),(915,549498534475718697),(916,3449189),(917,3481957),(920,2941225),(922,3449191),(923,3481959),(928,307042076661112988414421516332),(930,80273342496864),(934,3023201),(935,810728206269186100),(938,12752068753),(939,8634116662475879710870),(940,107605761626495690282967060),(941,1031448572636463213),(942,51177427936563469212387987540404125700),(943,136354073264332),(944,7268841412844082880644),(945,563005482785480745),(946,8560329705973257527465),(948,209464347951152),(949,1544768760739938326),(954,3137877),(955,1724912745834758166),(963,1153058409375514776),(964,210014908588079),(968,1035926876180766772),(979,9187550532977523703905),(984,1040432131183337631),(985,119998505593084561080893444),(995,9224493560170953719986),(1000,14647174191377277050886),(1001,86871217586308),(1011,1508151481191486600101661276388672274286111864029995802628),(1013,118760947622041),(1015,571993285661066193087746924678),(1017,126455917699124),(1019,3468379745758382317590),(1020,576949881743031782161245421718),(1022,13134545706772720951337),(1024,83572547723273),(1026,8458606640825314068308624958464037),(1028,1153060608130384020),(1030,17181941979),(1032,163284725137456),(1033,3800452665381587591193),(1035,31133566511758590756814889),(1040,3984933591627522580497),(1052,115461603292203209733185598),(1062,4058720597062372016160),(1063,1153050159749546129),(1074,12987070831176964505632),(1076,9076770979996204851223),(1078,12148162693),(1080,77380587561805233492656290),(1082,1117010915759415428),(1085,1026941673467609236),(1086,15385147566807594008612),(1088,136349240836228),(1090,262468981064678267941168398340),(1126,1540287703718486098),(1127,2892057),(1128,29319919527889374464344072),(1129,7969961814377993781383),(1130,968378385771700374),(1131,12148088965),(1132,210015110283326),(1133,1540282755446382614),(1134,114860497212369227316109380),(1135,563005484933226532),(1136,210013029818430),(1137,3416421),(1138,3023205),(1139,11363577188362718978073),(1140,11363577188362450542617),(1141,3383639),(1142,2810185),(1143,1481735960290443286),(1144,3800452665381587591190),(1145,3383607),(1146,2547993),(1147,1265545583842967574),(1148,18740379584583234373206036),(1149,25691961310803128658108438),(1150,3416445),(1151,1589839396126556220),(1152,37783433354953239219109968),(1153,4612172460519766794272),(1154,117661570228358),(1155,3456759802112509794809503356636015011421011972),(1156,1071984270166614182),(1157,26297272838392927807021076),(1158,210014909030462),(1159,2810137),(1160,1544786353395785750),(1161,1540282755446104086),(1162,1396149973036736534),(1163,972870438513442949),(1164,100615582834772),(1165,3383679),(1166,3137917),(1167,99516473827468),(1168,84122774044758),(1169,4612235518062315143248),(1170,1914083172644364313),(1171,141303955292256),(1172,1053947327709200543),(1173,1612349146651205702),(1174,563010432869728304),(1175,2810197),(1176,1927609368179417180),(1177,4501469478079372591136),(1178,1544781406935744532),(1179,1860053722890649650),(1180,227065996230718),(1181,3449141),(1182,1855536379099480096),(1183,2941271),(1184,107606942186586264648056868),(1185,3416405),(1186,2892117),(1187,3514721),(1188,968378385771675798),(1189,1878030185027371028),(1190,210015110414430),(1191,140754468577477),(1192,3449173),(1193,25692699239112873404039188),(1194,14094852763866106617878),(1195,140754468946013),(1196,29319845709414273399390228),(1197,210015110414398),(1198,6863004042621361627236),(1199,16577372308),(1200,1053944579265732770),(1201,120960037789850),(1202,11363577185613537116185),(1203,210563859578960),(1204,3023207),(1205,140754468831411),(1206,999899734335545494),(1207,262470492037476332793191841836),(1208,140754200232119),(1209,4612122914324513988628),(1210,1482899),(1211,77380587561800835177758882),(1212,84122639433780),(1213,210013633888318),(1214,1053947328648847525),(1215,3416373),(1216,25692699239116721896177684),(1217,1477224662806372369),(1218,2924885),(1219,30528992889958886600376340),(1220,8781695141206178586793),(1221,855784546259771542),(1222,9335160511064878760114),(1223,563006585048891472),(1224,3514709),(1225,9297843613625530097688),(1226,127554691555464),(1227,15237433991081509568534),(1228,3383655),(1229,210013231210558),(1230,116010759012502),(1231,9335052421375286984858),(1232,8560320698774472663204),(1233,15384967400829514850324),(1234,122609372602526),(1235,495449291633442864),(1236,563010433339342896),(1237,8560329678483520290951),(1238,609136020754362200886062203014),(1239,1044931332160143496),(1240,118759403757704),(1241,118207768879236),(1242,968374537145335958),(1243,29319919527918515347783700),(1244,12282405012),(1245,3121461),(1246,3121509),(1247,1391681012522254396),(1248,37783433282875301464145940),(1249,118757524668425),(1250,140748360679440),(1251,1433767),(1252,28412966863738020437475350),(1253,2793769),(1254,2531625),(1255,118757524570245),(1256,107606942218116409841975316),(1257,122609909481627),(1258,7896102784337810997390),(1259,1540284404713799750),(1260,1387154318989631508),(1261,3449175),(1262,1724930340168548422),(1263,3449161),(1264,4612172460519766851664),(1265,436899746087698440),(1266,3579091732649788833800),(1267,170982246301758),(1268,4501428926438655279142),(1269,462801633332184016474644802299873380966406),(1270,31240779577655527425639675988981227375052806209540),(1271,30528992813381748808515604),(1272,963862685744357416),(1273,76170960756909156876255428),(1274,9298226493818341236872),(1275,1044961022799618212),(1276,3449129),(1277,3023145),(1278,1661854653530554404),(1279,3984857034282483630116),(1280,7748434239112925577363),(1281,37783433354953239219011661),(1282,37783433305410893599178784),(1283,1387141674270367780),(1284,1108010315185176726),(1285,2793801),(1286,139102919516319),(1287,12282364063),(1288,120958427021465),(1289,108210298332287599078989862),(1290,1396149973036736550),(1291,28412966877248818111520788),(1292,2695479),(1293,15385071001765033975876),(1294,927838289993515144),(1295,10330415389651463372805),(1296,1932097572764876880),(1297,1724931989905834064),(1298,210023566794846),(1299,10920927384338698674214),(1300,616564868735153834017265303702),(1301,12282404997),(1302,208915598712924),(1303,13134568224770857803817),(1304,193520556818464),(1305,140754200363239),(1306,1026920778988101686),(1307,1540282755446382662),(1308,193520556802080),(1309,17180557328),(1310,1715922041267961924),(1311,3514697),(1312,2695465),(1313,1477224662940590105),(1314,180326417072136),(1315,1585320401456857105),(1316,12819292244),(1317,1531279404817883156),(1318,1531279404817883218),(1319,3121493),(1320,37783433354950489835864084),(1321,4706086072895540145821421006397460),(1322,114860497212360430753120276),(1323,11400650838089163833364),(1324,5132058759699407531524040141357188),(1325,1787965337157812228),(1326,4612100396326377136148),(1327,27808430157955459302195208),(1328,609136625549358428175966994566),(1329,17181302951),(1330,2150190453584585897409895756611588),(1331,37782916814591228576940092),(1332,999903583431549078),(1333,10330361346455935041553),(1334,117658348167263),(1335,1477219165248233497),(1336,180326417088580),(1337,1026919676791791668),(1338,1026920776303419446),(1339,14020088513049064480837),(1340,1589821251701473300),(1341,3726679202636424069152),(1342,120958829715596),(1343,1477236208819634246),(1344,12282405028),(1345,1661854653530554376),(1346,1950085029682266120),(1347,1950092727203282982),(1348,792728653180010605),(1349,8634116660276118233255),(1350,1026913082406707240),(1351,37783433354950489835978772),(1352,210014909079601),(1353,1441855),(1354,180326417088520),(1355,1477234008789426201),(1356,15200680126069894455316),(1357,1603349094557589572),(1358,12148047893),(1359,2531609),(1360,2924873),(1361,102770058244436240212721684),(1362,8620910554218544978298013603348521),(1363,1337628469735489572),(1364,11363577184513824161817),(1365,139104933036264),(1366,3481929),(1367,1711436586065633340),(1368,1062946280693858449),(1369,3578983624815705006100),(1370,1481731012152557588),(1371,139104932921575),(1372,1135025313866244220),(1373,1878051627853185044),(1374,29319845686869884097691656),(1375,9335097462319832473764),(1376,2810165),(1377,2793753),(1378,12544222866021097775172),(1379,1337586683192983560),(1380,1261030437799796756),(1381,1265559329550417942),(1382,1540284404713824326),(1383,1121531562716479640),(1384,1711436586065633372),(1385,26297162157928486757777430),(1386,15975263202941212065817),(1387,9187509969790390550692),(1388,10330424401798990340103),(1389,1265540635704983572),(1390,16020111946448387969286152),(1391,1396146124611698710),(1392,1603340847750209572),(1393,1261030437799796758),(1394,27808430103891370167156756),(1395,37783433282889047305846804),(1396,1040450824827363480),(1397,1333091880732508185),(1398,609133602681335011797570863156),(1399,1612349146651058246),(1400,15237506057473788264470),(1401,77380587633865579530985650),(1402,9445872513349582520501),(1403,1153060604975915181),(1404,210014909030494),(1405,3137895),(1406,1121523316177813670),(1407,187472101801992),(1408,1607853794636169276),(1409,4612235513112969052196),(1410,69823657410009289765077124),(1411,13135613059885548470292),(1412,27808430103891370167140360),(1413,3468402264857574031380),(1414,2941257),(1415,1062975421308764229),(1416,463918596079534102),(1417,810740302977540228),(1418,9076870067985174544455),(1419,126035018141776923609833493),(1420,12147007509),(1421,1531277205727518788),(1422,16040648878),(1423,3984951637364395507720),(1424,120957890240660),(1425,33551491928950896100589612),(1426,108211478892378172974219302),(1427,188570942341128),(1428,59378191638545),(1429,563006585048530982),(1430,31133234447846164322787348),(1431,2535563674877837207445473226784809),(1432,119860593524820),(1433,3800443658184345960468),(1434,24025817155),(1435,202317388111920),(1436,1612356293946564678),(1437,1535786853340037188),(1438,107603843818177957299265604),(1439,13134568224771730079753),(1440,1396149423549374502),(1441,15385399764537832022084),(1442,118757524684933),(1443,136904701681880),(1444,12148048025),(1445,1153050158340235409),(1446,16845807764),(1447,1153060607593193620),(1448,102768140539719436372426820),(1449,9076843046387409543207),(1450,63777072713835864866758788),(1451,4501501003276764282912),(1452,1126004372998078623),(1453,12147826821),(1454,15435948116),(1455,1612349146651181143),(1456,9076843046387410083975),(1457,1139547607070425236),(1458,8191210148874180280455),(1459,4612235516961729675312),(1460,15235195044),(1461,180324470497288),(1462,124806717800596),(1463,563009333223882800),(1464,8449626707038779580580),(1465,2097215),(1466,1040432131183132807),(1467,1135007721680199804),(1468,8191210148874180280465),(1469,1108016912255041711),(1470,202865264607240),(1471,463909247747497992),(1472,1612349146651205670),(1473,1040435979809628310),(1474,100615380787239),(1475,120957353230469),(1476,1612345298226176038),(1477,208915598712892),(1478,684626311486185496),(1479,1134986279256465449),(1480,1035907085977919529),(1481,79170474745897),(1482,792725353370058887),(1483,1026899886588960809),(1484,9445786904820662419615),(1485,1121500773102297223),(1486,4058747620860099018790),(1487,83572548050968),(1488,1153060609606426797),(1489,188571613446152),(1490,563010432869408785),(1491,100616455315606),(1492,1130533264211607716),(1493,1135032458745126981),(1494,125355601207437),(1495,1121500773102297238),(1496,12148162713),(1497,1153060609405518005),(1498,9076766473646993752159),(1499,9445872501804106162344),(1500,1053944579265675409),(1501,14647012062339038109700),(1502,139101979492492),(1503,1612345298225913897),(1504,15053020599039849799746),(1505,1747430194417139756),(1506,120960037585041),(1507,139104060407987),(1508,9261373529272213880982),(1509,1657385142790520909),(1510,12101519022650443505689),(1511,1612349146651205719),(1512,1126004372998103199),(1513,633901773306137335985597571217),(1514,6493970066010503446663),(1515,1967591821003108708940709036761096),(1516,1585320401255964704),(1517,3579091727149680435208),(1518,3023129),(1519,118209647992979),(1520,136351925542928),(1521,837769598127751184),(1522,136352194052112),(1523,194072191680574),(1524,9076798002144061571143),(1525,84122706968597),(1526,1333091880732491801),(1527,1117015317564457119),(1528,196819494412358),(1529,812187196989031197201966596121),(1530,11437229051169969717255),(1531,202326045212752),(1532,792728651904958600),(1533,963839046244343894),(1534,1585320400853245984),(1535,10330568524683177787400),(1536,114852565035847539765919788),(1537,15385147562959034818596),(1538,16040730798),(1539,17180385329),(1540,208915598762076),(1541,7969961827575153287318),(1542,1711436584052031547),(1543,136347831246941),(1544,126457663250599),(1545,210013029539887),(1546,563005485268770852),(1547,13134568224769045602309),(1548,195720251220004),(1549,1720443784045273175),(1550,1026940575633997924),(1551,1612345298225864751),(1552,10330559509787811454981),(1553,6896281739058667973788143892611076),(1554,13208332681420103868486),(1555,1607835650211070020),(1556,1603340847884836932),(1557,4612140935322240581664),(1558,210013029646395),(1559,14020088513049668231213),(1560,114861087508179586625601596),(1561,1477234009393643528),(1562,3456759802610970293228846808983953707041439748),(1563,1540287703248683030),(1564,10920927381589449711621),(1565,1391629878721429524),(1566,972895723387936791),(1567,1720442134375030846),(1568,195720251220036),(1569,210014103388219),(1570,981902380337037398),(1571,3579091732649654616072),(1572,1531274456948449348),(1573,139104865722574),(1574,76473266007791356970631330),(1575,74961370777932934717628548),(1576,154486752968712),(1577,1715930838434857028),(1578,195719848419405),(1579,999917878961684551),(1580,936845489248256133),(1581,84122639843412),(1582,1657393389127729200),(1583,1026921332502528168),(1584,138555311210687),(1585,180333127974920),(1586,10335912029),(1587,31133566489222998084861974),(1588,14942340134597927993410),(1589,14610298741271156064322),(1590,227057339318334),(1591,14027423943),(1592,140754200223897),(1593,1482915),(1594,14462706768234515324934),(1595,1585320401456799761),(1596,1265564827913945120),(1597,29319919473846178935898120),(1598,609136625549340423124380074134),(1599,104465886920727),(1600,563009333962178640),(1601,67102983763327300746215558),(1602,9297978721614351212598),(1603,6198822165229935296552),(1604,1396163716931960851),(1605,463918593596334088),(1606,126457663250569),(1607,1860038328989663254),(1608,4612122917624860639254),(1609,74357129233564152391721113),(1610,131404995559591),(1611,972877035583185029),(1612,118757524643973),(1613,139104933036248),(1614,16040706225),(1615,15385147574503101579341),(1616,972864940955279495),(1617,196819494387791),(1618,4058720595962860273696),(1619,118757524668551),(1620,972895729159970963),(1621,1139548160047939757),(1622,1139548159443607725),(1623,1661888742552027174),(1624,12752101521),(1625,1107989974488637606),(1626,981897982155816976),(1627,1062977070912282788),(1628,84122707042437),(1629,1121526065091354820),(1630,1121523316177797229),(1631,815243901531111464),(1632,9187519006128649724039),(1633,1540287703718486038),(1634,1035923583082487959),(1635,609123930057148854216512536616),(1636,1121527164602982497),(1637,140754200355045),(1638,210013029818447),(1639,33249260510085932839911446),(1640,1153050159950872721),(1641,1544791303614152742),(1642,549498535080083536),(1643,3800484189481279455252),(1644,1053946778892910737),(1645,4612235518061845381200),(1646,105015642751016),(1647,463918593596399633),(1648,180324470562833),(1649,226504764604424),(1650,3137865),(1651,197370525368382),(1652,32644723813297375276466196),(1653,1603340847884836900),(1654,1531276106215890964),(1655,26296571794562482562048004),(1656,12617964804669589348377),(1657,202315508604967),(1658,1387141674270367764),(1659,18135842874288826065534996),(1660,1400676115538296870),(1661,118758598451333),(1662,125906632220841),(1663,26297162157935633918926873),(1664,1121523316177100897),(1665,1040435979809603750),(1666,139105000169692),(1667,136904768684215),(1668,71939646596776409689276550),(1669,7932955736241568268438),(1670,125906229469332),(1671,180329101443140),(1672,8523368657784919343254),(1673,8191327264457945768071),(1674,1139548160047939789),(1675,2924853),(1676,9076798002144061571207),(1677,9076770979996205965462),(1678,36875853429412795251048468),(1679,761192459732680849),(1680,1153058409308528856),(1681,886464203846024866999950450725),(1682,262470492037476332793527459884),(1683,887308094182588581),(1684,68726389719107),(1685,15385134050509878386741),(1686,1544801748974714930),(1687,1040457421293019305),(1688,1950087779065298964),(1689,15089819494550180372486),(1690,139104932790487),(1691,126041880375618785197236244),(1692,136904768684247),(1693,981897982155882520),(1694,74357498236005669179801735),(1695,74357129229057803179778183),(1696,9335097462319832400004),(1697,74356907868128918665224327),(1698,196270208417872),(1699,4058770140507771895876),(1700,140754200355032),(1701,14020088513049064284205),(1702,130881605044285370578313236),(1703,138553766576195),(1704,1117010365600940180),(1705,140754468831459),(1706,8560081976655523029127),(1707,74357129229057803783684231),(1708,1053939081371992223),(1709,7464233776522707283905759834374210),(1710,1044962122512498852),(1711,1121531562649387177),(1712,15435694147),(1713,1121522215793647785),(1714,4706086072895540253909463344054357),(1715,767606847874518221259964350482),(1716,15906668685),(1717,999917878961578119),(1718,210014103625815),(1719,262472003526792244406432153644),(1720,1556529),(1721,10330361346455935025169),(1722,15906414724),(1723,76170886956420410062962824),(1724,1720443784515035223),(1725,1585320401457225760),(1726,131406002446470),(1727,609136625549358436973200851078),(1728,761192459732680839),(1729,824251650810216583),(1730,202326179414096),(1731,1720506457684451415),(1732,1585320401323090000),(1733,1121523865060425782),(1734,1121515609998917656),(1735,136349710721158),(1736,1540314091997552722),(1737,252559716987521837668862312452),(1738,74357719601440899416244374),(1739,6494015113553259995281),(1740,626473528607483716876891340950),(1741,463926293265104934),(1742,262460819745340580137078677510),(1743,202317522280496),(1744,119860593524832),(1745,262470492037476332790507159556),(1746,1139532215585275928),(1747,1477228511902687300),(1748,1477234009930588228),(1749,549495783079452719),(1750,11363649242107862130708),(1751,1044931881915957381),(1752,968389931113570457),(1753,262472305979671137239970709570),(1754,247617931981227830882779701269),(1755,8560329705974398263431),(1756,119687567288493311217205314),(1757,2150158272886700103058918511525892),(1758,4612140935321770958889),(1759,3137833),(1760,42540346767009651536662475018676338729),(1761,9076870067985173766183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652660,get4 s2652660 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652660 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30e41bc81bf154d 0x153c41787e71122 0x317c42e89a90aea 0xce414f824b0a5e) (w 0x15142a585fd1192 0xf141e78ccb183a 0x16e41a885cd0796 0xbc417482cd0576)) (q (w 0xf3c17881011a76 0x3682125c3cb078a 0x30740da8891182a 0x1f9e1e583c5079e) (w 0x34ec553c0cf1b41 0x23243f3824a9873 0x15142a585fd1996 0x44c17e424b86a2))) (q (q (w 0xd1c3f047e7857a 0x23226e3c85d1b8b 0x14bc41785fd1b7a 0x152c66487a7183a) (w 0xf3c1e583c50a8e 0x224445585490a8a 0x92e125884706a2 0x17f26e4c09d02f5)) (q (w 0x13fa2a5c5450a96 0xf1427e81a5834a 0x2baa6e5c5490a8a 0x15242a38a431b86) (w 0x3736197896e9b87 0x88a6e7c0531209 0xe8469f4dd1837a 0x374e48285289a7f)))) (q (q (q (w 0x319a125c24b1189 0x26e415d885d03d6 0x30740e7882f10da 0xf2c1e283cf03b6) (w 0xd3a633c10305e2 0x319c6228129025e 0x2d6c081815d0212 0xf2c1e2825504a2)) (q (w 0x12044624c67879e 0x175c26180cc9bab 0x130c37d8acc819b 0xf144488da1071e) (w 0x232419c83cf0796 0x375444f83510a96 0x375612588bd0df7 0x57c17580dd0d7d))) (q (q (w 0x37546338101194e 0x59206ec24b117a 0x882633c16301a6 0x7ac50a8dd58d46) (w 0xa7c0318231105e 0x7ac6ea82fc9baf 0x4941a74dd9857a 0x375c0b18c670d7e)) (q (w 0xce412a825105e6 0x374423824b117a 0xd3e1a888c50ba6 0x376e090812b0d7d) (w 0x23141a7897110b9 0x25c667d834f86a2 0x14124e7cdd7139d 0x6f40b288b50076))))) (q (q (q (q (w 0x376410d8063036a 0xbf43548679139e 0xaf44b8882f03d6 0x2d140848dc510ba) (w 0xce42a2829f069e 0x374423824b117a 0xd3e0f58a1481bb 0x368444f843d0a45)) (q (w 0xf2c1e284811122 0x367a4b8c339079e 0x1bec06e49cf8ade 0x243206ec24b117a) (w 0x371648d86fb8bae 0xce414f856f1351 0x152c464824b117a 0x279c3f349a986a2))) (q (q (w 0x211c44f85d70ade 0x173442e895d0b76 0x944298832909fe 0xce42a4854504aa) (w 0xf2c1e780dd1a76 0x232412588bd078a 0x26a445a83510a96 0x21b46e04255918a)) (q (w 0xd3c17d88470576 0x7ac575867311e6 0x371c2a588c90672 0x26a445a8255105e) (w 0x22f406e8d3b118a 0xf1414f83510496 0x1f8206ec3cf0796 0x956622824b8276)))) (q (q (q (w 0x21724aec0f102a1 0x26a60f181eb061e 0x319c0b1812d0d7d 0x17243f587c093cf) (w 0x140c4628aeb0fd7 0xf1410d81b509fe 0x319e41785490a8a 0xf1429b80790fd5)) (q (w 0x1e469d47eb905e 0x1fac27f803d1bb6 0x15141e783cb078a 0x217418685070a92) (w 0x1fae0f1882f03d6 0x1f040b280391bb5 0x140c29b80790b92 0x151403187eb09fa))) (q (q (w 0x217418685070a92 0x1fae0f1882f03d6 0x15bc49684c304a9 0x184c4648da1085a) (w 0xf2c1e2829f0a6e 0x54212ac507079e 0x95427f4dc18ca6 0xc343f58223036a)) (q (w 0x319c0f181eb10ba 0x3742a48545053e 0x368212ac82f116a 0x95433e8753139e) (w 0xf3c1e583c5053e 0x1fae62b851084ab 0xd5a4e7c54b1191 0x155c4b74c5781ba)))))) (q (q (q (q (q (w 0x95612a8c5698cf 0x1cc6288873115d5 0x26a62e182c91351 0xb7c19d8265004d) (w 0x23cc4bf82bd069e 0x238c27986731332 0x9e27381bd0cea 0x23222a5c6130a95)) (q (w 0xc426e3c54b0a9e 0x13ca662c30f198a 0x139c33a88e31b8e 0x95441781bd118a) (w 0x2174125830c9b8f 0x371c10d81e303d6 0x95406e829f037a 0xf2c1e78c45105e))) (q (q (w 0x26a442e424b878a 0x2cac46449a983d6 0x31c461c4dc78c26 0x311427689a91b8e) (w 0x26a61e283cb079e 0xa7c4d4824b108d 0x231412a882f01ba 0x92e2d48bb081bb)) (q (w 0x36842a784c30645 0x26a61e783cb078a 0x2fb261cc54b1191 0x23226e3c69d0cf2) (w 0xa7c462854b1352 0x231206ec25501ba 0x25ba12ac8c90a96 0x13cc130831b0916)))) (q (q (q (w 0x2abc651827d0be2 0x139c595854f0b0e 0x26a62eb88790a76 0x30726ebc5311b95) (w 0x246c3058dd71352 0x1d1c47188fd1332 0x10c449685910e92 0x15bc1e783cb078a)) (q (w 0xf3c1e58cb50bae 0xadc14f88c5078a 0x370a06ec25501ba 0x1d4c3a5867d13be) (w 0x153c6d0842d0b26 0x16e414f8c9b1192 0xf141e7852b183a 0x22f4297882f0796))) (q (q (w 0x172462b425581ba 0x273416f425584aa 0x26a60de82bd0446 0x151c12a87a71155) (w 0x95606e88bd0a92 0x11a262bc113132d 0xec1c24cb58226 0xf1417885031b87)) (q (w 0x23122a2c5490a8a 0xf2c1e78d3b04aa 0x1e9c6d04255878a 0x376625588909baf) (w 0x30742a785d71202 0x376e1e583c5079e 0x368421684c31872 0x151c4628dd70a56))))) (q (q (q (q (w 0x15241e783cb078a 0x2d9a61cc0dd117a 0x175c6d0842d1bb2 0x307464d88c90a9e) (w 0xa7c6eb852b0902 0x16fc12a85490a8e 0xf141e583cf188a 0x30e446280dd117a)) (q (w 0x13fc69384fc81bb 0x2d9e07f815c84ab 0x66261cc11508c9 0x267423c4d2780b2) (w 0x377e093830c9bbb 0x5fa6f0c12902b9 0x26b2019c1810066 0x189436649ad9a32))) (q (q (w 0x1ff61bb87fc9bc7 0x17c2592c38f1649 0x2f3a6f2c5d9094e 0x4bc1864de78b06) (w 0x37ae2d482e89bd3 0x83a63fc33918fd 0x350a115c0510456 0x26645924d4380be)) (q (w 0x25c41ad4b2591d6 0xf2c1e28dd7117a 0x151c06e8549079e 0x276c661435b8ba6) (w 0x130c0898d790ef6 0x17342dd889f0ade 0x151c2a487a7117a 0x22ac1ad87c1139e)))) (q (q (q (w 0xd6c194885c86b7 0xf16216892286b7 0x372c2168cdb1169 0x1e9c45e856f0bae) (w 0x224425585490a8e 0xd6c30988c91156 0x16544cc8b5e86b7 0x10b427089330e22)) (q (w 0x2b521e5c4c30ade 0x137c5ab871d0b32 0x151e311866e879f 0x1526261842d1441) (w 0x376a499c0dd06b9 0x25c621684ed0986 0x325c35f807b13cd 0x37645b749cf9952))) (q (q (w 0x273e4e7879f0552 0x279e4238dbd1121 0x153c4b8889f139e 0x273e216854b1192) (w 0x1f044b880cf13cd 0x20bc49985c9139e 0x152c464835b0a5e 0x10b4640497189da)) (q (w 0x14324f3c54f139f 0x238c39a8ceb042a 0x22f46ec89e69443 0x26643948aa4992f) (w 0x139c3b3876d0ede 0x23244b88c96954b 0x1c924b8c8ab0a96 0x2d7a64bcceb1b8a))))))) (q (q (q (q (q (q (w 0x276c39a88cd0b36 0x330e2618d790ef6 0x7ac288886905fd 0x12ec154892c90d3) (w 0x1afc03d8d6b0f3e 0x4a40b18011168a 0x10b42e48531105e 0x22ac2b78cc3113e)) (q (w 0x22d429588bd1266 0xd6c2a588c912e2 0x87c6df86fa8d7f 0x15141a981b50672) (w 0x31a44f4454581ba 0xcbc1a986870672 0x3c415e8dab14ba 0x1f0403c8545108e))) (q (q (w 0x14ec0f587e10d7e 0x14c441780dd10f2 0x32042ab85550bae 0x224429588bd0956) (w 0x152c46488ab085a 0x3761ad8971116a 0xc342da8d43041d 0x1f841a3813b198a)) (q (w 0x330c44f80dd10ba 0x17142e488ab0ade 0x14c429588bd1266 0x152c4648971116a) (w 0x362206ec35b04a2 0x2a841d64251885a 0x424647435b89e2 0x154c2a8896e8a77)))) (q (q (q (w 0x244448987768a8b 0x17c45278a4c8a97 0x1dde4ee8af88d7f 0x2d7a3cfc6d31485) (w 0x1ddc3bd859b0e6a 0x1dde1c7856f15f2 0xb7a3e0c07b02c5 0x1641d247e1837a)) (q (w 0x211e1bb8456905f 0x32d242ecbbb0d05 0x42c0a748798986 0x227e0f18b809123) (w 0xb7a455c0e71b45 0x15e430448b5857e 0xddc4d14579898a 0x129c62448bd81e2))) (q (q (w 0x1cf2489c3771193 0xf6c271473d8c42 0x53a499c425076a 0x78c18749719776) (w 0x18660f5861893bb 0x293e1fb85750b21 0x1372624c0790769 0x7a452d4c8f885a)) (q (w 0x177c4b74cb58d06 0x176424585f099b7 0x13842528bc09b7f 0x4443124dc589be) (w 0x1b452d4dcb821a 0x37660f583009baf 0x376e2ed832f0be5 0x10844b74ded92de))))) (q (q (q (q (w 0x37c62eb8af89bdf 0x162a6f9c5571a49 0x296a6fac59104be 0x2eec17e4df78722) (w 0x18f43354df99a4a 0x37606e88c49bf7 0x23161fb83f90759 0x327a6fdcdfb03e9)) (q (w 0x4046a84c9f887a 0x37fe2ca850c9bfb 0xcd2700c56f15f2 0x2d9a701c6210d66) (w 0x45c52d4b67810a 0x9f4142850c9c0b 0x359c00386469c0f 0x1acc19e86208c8f))) (q (q (w 0xddc5a14d67866a 0x382e0798a5a9c13 0x3836032811102a1 0x150c12082c7126d) (w 0x27b41ca8c248483 0x1c52d82410dbe 0x1e4cc88eb087a 0xef2120c43d108d)) (q (w 0xe44163c6251226 0x27b64a18846872b 0x7da612c5dd126d 0x383e10f822304ee) (w 0x542708c0730445 0x17543044e1380ca 0x1f9270bc6011c2b 0x71c1104e19974e)))) (q (q (q (w 0xea40a841c7843e 0x5bc0c84e1b88ce 0x10f470d84569c3b 0xef41c886249c37) (w 0x175c64f83bc9c3f 0x211a710c4c70992 0x1af419f4e2381e2 0x3896080887a8d7b)) (q (w 0x389e1bc838b1b45 0x24da3e8c7d10d05 0x2e144bd431f863e 0x28941ab4e299c02) (w 0x6bc12b4a258bfe 0xc441898341068a 0x150449b4e2b81ba 0x19ac7074e2d8a86))) (q (q (w 0xfd41fd858a9c5f 0x124114811887f7 0x389c6da8c248233 0x3ac21e837706e6) (w 0x36d61a38356984b 0xcec6164e318fb6 0xaf40db8906985b 0xb1c1b34e33837a)) (q (w 0x28403042c78c4a 0x177c18d860c9c6b 0x38e634a84e89c6f 0x38ee15382a30d05) (w 0x38f625784a70dbd 0x83a45ac32f1169 0xe447134e3f80ae 0xd45894e4186e6)))))) (q (q (q (q (q (w 0xd3c30385109627 0x18140b34e4383d6 0x59e17f82fd03d6 0x18161c880690761) (w 0x1962722c1eb0a21 0x15840ee4659822a 0x95e06e82569c8f 0x1d5a494c0dd1251)) (q (w 0x374313475781ba 0x27ce06e89f28c4f 0x2d2a4bec0dd12f9 0x3745cc4b4b81ba) (w 0x3e06e800e9733 0x213a438c0dd10e1 0x3745e9484f81ba 0x25de06e897697a7))) (q (q (w 0x525dcc0dd1771 0x37400c401581ba 0x336606e8cd88033 0x2582668c0dd19a1) (w 0x374626496181ba 0x356606e8d58989b 0x2a2a514c0dd1451 0x3746cc4a8b81ba)) (q (w 0x36661eb83ac81bb 0x119a724c2c3126d 0xb0c18f4e4b99de 0x45c1c88466863f) (w 0x39262ed8e489c9b 0xc32727c00f0e9d 0x389441f4e51826e 0x18845e14e538f72)))) (q (q (q (w 0x31061bb8c409787 0x30da72acc7310e1 0x54727492f925e 0x4240af4e4f8032) (w 0x39664b083529caf 0x643744e5b9252 0x73411e4e5d801e 0xd5c1a089609cbf)) (q (w 0x3c43d74e6186ba 0x166416f4e63906a 0x399e34483669ccb 0x20fa6aec52d1ab9) (w 0xbb2734c7b901e2 0x13d2735c1b1035a 0x3c43dd4e6d89ce 0x343e94e6f9082))) (q (q (w 0x153c27b4e71802e 0x35760e88d5c9ce7 0x39d607c80ff0e89 0x25473bc16f04ad) (w 0x2a0273cc18502fe 0x7247154e7b83a2 0x95a73ec2f112be 0x39621a5c34d0696)) (q (w 0x5472e4e5982de 0x39fe1a082569cbb 0x7d2740c5730b21 0x322432c8e8384fa) (w 0x372c1fa83bc8cb3 0x3bc2708bd91af6 0xfd61b184c3028e 0x6525ecc2011a05))))) (q (q (q (q (w 0x396a02ac19700aa 0x24a402a4c8982de 0x32240bf40559912 0x372e1a982b11af7) (w 0xd4c1f782b70139 0x32244948d7b02f6 0x1fc092815c813b 0x7e4100822a9af7)) (q (w 0x49c6ef835302ba 0xac4494422b868e 0x39fa6efc35706ba 0xa040fa4e5b868a) (w 0x36ee1bc8dba83eb 0x39fe07480ef0c49 0x3a1608681111b75 0x6a21a6c34d1315))) (q (q (w 0x29a412b41a986ce 0x15dc2c64a698696 0x3cc52d8e3c9d0f 0x3a2622b845301d6) (w 0x3a2e1c78b2708c5 0x39c2746c3670dc1 0x2e9e00981af174e 0x39c66d781e10469)) (q (w 0x712747c4a31c81 0xce46b84e9184c2 0x36ec31281a89d27 0x22020d4c37906ee) (w 0x149274ac1370262 0x14826bfc52f1afe 0x14243054e97963a 0x24ac49f8c368a13)))) (q (q (q (w 0x164274cc8430f22 0x49c3e64e9b8e9a 0x236c1fa84629d3b 0xfd621e86ff128e) (w 0x148a74fc4c3107d 0x103418888430672 0x574042874f05a2 0x10f46c1883f1d3a)) (q (w 0x9945e145238b7a 0x17d42f8831b050a 0x175c25588d9129a 0xa162428c9a84cb) (w 0x1dc43bf82651096 0x148c3d6883f07ea 0x16f4072845d1d3e 0x1f8a1fac62d1092))) (q (q (w 0x335c39045239d2a 0xd2c381830f0402 0x6d42de843d026e 0x360e57d85108c5b) (w 0x148a74ec56f0df6 0xb2473e452391ae 0x3a860e48e5a9cfb 0x7fc189830d1bd6)) (q (w 0x148c73e80fd1102 0x148e164881511ae 0x396c5cd862d0281 0x39ec0e482c908ba) (w 0x41407e81011502 0x2ebc7508a808283 0x148c4dc8c730282 0x373c11d414187ea)))))))) (q (q (q (q (q (q (q (w 0x1d9414c8b1c8a47 0x16cc186852f1212 0x2fc2316c5bd0626 0x1dc413246ed8dda) (w 0x115437589911236 0x184c7304e7d8956 0x20fc73e884b1d43 0x21243f6843d1d3e)) (q (w 0x28ca0a0c3f50282 0x340442143f58a5e 0x2afa73ecaf90c12 0x1d43d04e9f839a) (w 0x47c09288809d47 0x23f43bf82649d4b 0x130c46d86f90dfe 0x235c200809c9d4f))) (q (q (w 0x44c75388ac8803 0x205420081010f86 0x3a9e0a0885f0fc6 0x33c2687caad1a1d) (w 0x235c7524cd399a6 0x24bc5264dfd9bfa 0x6743d0492f887a 0x100407288469d53)) (q (w 0x1be44a187e3102a 0x3aae21e84c311b6 0x2c2c07284010fc5 0x3aac4564ead902a) (w 0x1f8c6fe87c29d57 0x117442f8eab0226 0x1bfc70d4dfd8282 0x1aac4a186511d57)))) (q (q (q (w 0x2144404eaf8d4a 0xe1c0808d7b02ba 0xff41c58ce29d63 0x1f8c75887c299c7) (w 0x2ce2758c1090226 0x158412b4b398ade 0x3ad60e88b489d67 0x31dc119807d0f41)) (q (w 0x235c12b888103f6 0x128438886010ac2 0x1f0c46d8ead11d6 0x16bc67e881512c2) (w 0x130c0e882e9059a 0x232c45b88ad1d6a 0x2afe55f825683f7 0x22dc7538eb103f5))) (q (q (w 0x7ee0a0885f1bfa 0xa2467e8b69157d 0x1c7a55fc239047a 0x2a6c5684cfd823e) (w 0x1de426182649537 0x29344c887711686 0x29d442a84ab087a 0x996276814110c2)) (q (w 0x1d12066c4ab0199 0x3343ec8d7b12ea 0x9945a481cf0202 0x21403f870e9bfb) (w 0x3a2c00f8cee9d4f 0x3ab621e85f719ae 0x2a2c4b08ea70475 0x14bc5d882cb059a))))) (q (q (q (q (w 0x6d40e48ead1182 0x206407b84c31692 0x3ab645784ed1756 0x13d461b802519dd) (w 0x250c47188eb08ae 0xe3c1d686d10d9e 0x3ab2677c43d09ce 0x7ec0a082651bfa)) (q (w 0x404686885684cb 0x1c0c08f87da9bfb 0x1d1404286269d5b 0x7441c38d7b16da) (w 0x33408088a50fb2 0x3ac62e4823c96db 0x37f275bcd7b0fb5 0x9940fd814116da))) (q (q (w 0x37f606688a496db 0x22e275ccd7509fd 0x9961328b6d1d6a 0x29d41c786ed08ad) (w 0xeb2376c43d10b2 0x26145a84b6d8b06 0x7c07a4b3d967a 0x45c3968a3f0762)) (q (w 0x335c2fb84f5022a 0xddc21e84e7071e 0xddc3098b3c81eb 0x2d4613281fb087a) (w 0x2932613cc2709e9 0x25141284eb5928a 0x2d4275eca4d1d77 0x3adc3814b518202)))) (q (q (q (w 0x4040e78bb1059a 0x2afa5a8cb4916a2 0x350255fc1d1132a 0x2afc042807f06de) (w 0x2d4429881d1070e 0x330a132c26503f6 0x218442a88590ade 0x30dc49f8bce870f)) (q (w 0x1ee445381130ade 0xe3c2b78cce927f 0x1f14460811309ce 0x10f449f80cd0986) (w 0x2afe6fe88b8927f 0x17442978387127e 0x50422e8485127f 0x2d466f5826503f6))) (q (q (w 0x3a1a6a0c0f50f79 0x37043804dfd8f12 0x12bc25380069b83 0x44406580ef0e4a) (w 0x17dc66b84f5184e 0x10f43d7885909ce 0x257a003c37701ee 0x7d41814c2781ca)) (q (w 0xef469286710c16 0xe2c263855b0ab2 0x393467888db09ee 0x1ab4475891b0e56) (w 0x1bd437586f10b3a 0x175c6138457130e 0x1c6a081130bee 0x16e40da80f7087a)))))) (q (q (q (q (q (w 0x44c2fb400786ee 0x1c43087c51182 0x84c49f85b9036a 0x12145a881fb0282) (w 0x215a003c26508ba 0x1e0a08007157e 0x21640fac52f1b15 0x3a2c0a686ec8607)) (q (w 0x130c18185070796 0x11743d7848510aa 0x357a0a6c377087a 0xe4425943038b72) (w 0xeb46d484a901de 0x2ab45268b1b08ae 0x236c37c86fd1286 0x1ef408984c3085a))) (q (q (w 0xf2e1bb843d114e 0xddc3dc842d19dd 0x13c46f383ac8ab3 0x1bf44718aad0e6e) (w 0xe3c2ac8cf10df2 0x121418183cb09ce 0x10f422e8377029a 0x9940fd814101ee)) (q (w 0x1632003c0070bd2 0x1654667414d84b6 0x130c2b7838f0eee 0x121445283031162) (w 0x1c42b87bb0226 0x9940fd814108ba 0x13fc01d8d74800f 0x16a417683cb8a02)))) (q (q (q (w 0x74456785598b4a 0x7ec22e80070a62 0x72412b400784ca 0x7ee17582f10596) (w 0x184c68285a30b99 0x15cc0f7850c84cb 0x1bb62aa8c668ce3 0xac449fc92906ad)) (q (w 0x2b3e066883e957f 0x24140fe85810a3d 0x337a58dc5b91afe 0x2b3c41a4b51853e) (w 0x2b3e003884b0282 0x24c259dcb3b08a5 0x114c59d89910b2a 0x160c27849318a9e))) (q (q (w 0x29cc2738e99075a 0x1e44421843d1082 0x319e30983f4984f 0x1bf44718aad184e) (w 0x212456788db0df2 0x309e003883f0986 0x2ab45268da90a4d 0x1be437e86251286)) (q (w 0x3d44668e8b0042 0x1b3c6d44021887a 0x319c42140f587fa 0x309c08a81170042) (w 0x50441a80f70986 0x210441f8849159e 0x356a010c00714e6 0x12a42518cc90ada))))) (q (q (q (q (w 0x1c441d682510f22 0x1bf44758aad0dde 0x3d421684ed1092 0x2b346338790999f) (w 0x1fcc5af47919092 0x15b45fb4acd9086 0x16545668cc91976 0x1bbc3bf83711cfa)) (q (w 0x1bf437f8ccf0e6e 0x17a407b84c30f22 0x5040108849085a 0x86003883f159e) (w 0x20d40108113184d 0x2f023c8c141000e 0x255c26e8b0b1cfe 0x1fcc7008d6d03e2))) (q (q (w 0x1c443bf88430b46 0x1bfc1fa85cd0e6e 0x236c30986fd11d6 0x44c3c885310986) (w 0x3dc567883f0042 0x50400388351092 0x86140860a800f 0x5067268391164d)) (q (w 0x27ca3c8cc5102a5 0x2ab41d94acd870a 0x2c9e1bb8b3a959f 0x17f41ab85611251) (w 0x1be44a188049677 0xddc21e8c370bee 0x3ac163480589ce 0x115c27883fb0722)))) (q (q (q (w 0x254439486ef08ce 0x1d9c3b6876f11d6 0x2c0c55788050386 0x153c53384af06ee) (w 0xfec1ca42c7887a 0x23ac4c8874908ce 0x3cc392872d11c6 0x165467484f101d6)) (q (w 0xddc53384af058e 0x33a2163c54f087a 0x19c0a8439581ca 0x2c0e2b6843894cf) (w 0x1f9a316c2010c59 0x386a5afc1131d5e 0x1a7c47586511322 0x309e4748bf78d2e))) (q (q (w 0x28a2628c2011afd 0xce46364a298696 0x333e2d2850098db 0x29fa66bc12519f9) (w 0x339c5c04cdf8da2 0x33be0318bea99cf 0x8e467ec2890421 0x78c17f4d05847a)) (q (w 0x4c409b870e9a83 0x357e09387d88263 0xd1c51482b106a5 0x357c3ec88031453) (w 0x34943054d5f915a 0x1d9c64f877f064a 0x1be437f84c9098e 0x30dc3bb838f15e2))))))) (q (q (q (q (q (q (w 0x35d62eb843d0ade 0x362e6e5818902fd 0x246c28882f90c15 0x36ec22b86eb1332) (w 0x35d426484c7022a 0x10f42b78777071e 0xac402a4da98bae 0x24c42508d8a80ab)) (q (w 0x35da6c5c43d06ee 0x22940e98d7789d6 0x229c73a85c91b16 0x5141148d7519f6) (w 0x1d1404288030212 0x21543ec8125023e 0x372e0038d5f115a 0x3a245f58d0f0de1))) (q (q (w 0x45408b8dbb1b52 0xe3c6ba84c9098e 0x514114843d0eee 0x282c7444d0f8bae) (w 0x50621e814116d6 0x13ac4f983bf1635 0x5041b88377114a 0x18c3cb843119c6)) (q (w 0x11740ae8d1f1af6 0x229c3ec81450452 0x34f20a0c0071a1e 0x3224196819100b2) (w 0xac44b0835100aa 0x39d40ad82030476 0x200c2e385c90282 0x215468788a70fb2)))) (q (q (q (w 0x1c6af88ad1b96 0x57c03f8e7480ab 0x1566e5805502c6 0x41a0a0c29f0b21) (w 0x50e06981430012 0x1ab41fe8d250fcd 0x1bd437584af094e 0x129c4b74b1b8662)) (q (w 0x2c6c22b4c89895e 0x153c1bb82c7151e 0xb1e2eb80f1087a 0x33a445384e518a1) (w 0x11742a78377100a 0x2c6e45685bd087a 0x229468fc5310ba1 0x42409b85bd1636))) (q (q (w 0x2d1c4534b1b915a 0x362c6ba8d3d914a 0x121458d814310aa 0xb5c734880308ba) (w 0x21ac3ec85d7115a 0x50e02a80070212 0x35d416384851a79 0x44c43588ad08ba)) (q (w 0x1f6451488550f72 0x1540a188ad1006 0x249c4654055800e 0xddc498405580aa) (w 0x74c6bb8d048287 0x10b41d188cc858f 0x130c216809e8747 0x2e9c514409f8212))))) (q (q (q (q (w 0xe8c31687dc9263 0x2a3a1d1c4ab087a 0x10f42eb8d790b06 0x246c38984dd0956) (w 0x2c6e22a86eb1286 0x15430a89310745 0x27e02a809f0986 0x361a163c531058d)) (q (w 0x215c3888cc91236 0x3340a18251070e 0x2c6a1d1c4ab087a 0x32f2498c4ab087a) (w 0x185258dc58b06e2 0x27e04f80550746 0x29141d6804513d5 0x10f45d588b901ea))) (q (q (w 0x1bf455686f91286 0xb1c38743a3885a 0x1f94092811f1d4e 0x236c5bb80070746) (w 0x1f1430a82290212 0xb1e02a809f0986 0xe3c46685950d5d 0x15bc26186af8eee)) (q (w 0x2e9e31688c1119b 0x304c2ae85df0e79 0x367c2c5860904be 0x3324128856d0952) (w 0x1bbc388877f09da 0x1bf447586ff0746 0x2334460842d0986 0x1ac0cf43a3887a)))) (q (q (q (w 0x2ab43898a4509c2 0x189422b86f11286 0x149c71386611a66 0x8a421e84a90946) (w 0x114a035c38b085a 0x137438989430352 0x393408a838b00d6 0x23341d188db08c6)) (q (w 0x130c114843d085a 0x2e9c39ec861057a 0x1c21e809f058e 0x24c204fc61500aa) (w 0x10cc27142c78986 0x3c41634931833a 0xe8e1d188da974f 0x2e9c26188830212))) (q (q (w 0x1540038615013e 0x304c51487e49827 0x185404f8ba71032 0xe8a609c00700aa) (w 0x130c60988610226 0x1c04f8ba71106 0x32ca02ac61500aa 0x13c204fc96106a2)) (q (w 0xddc402892f0bd6 0x30dc37c88e309ce 0x2afc3f143a3887a 0x201602a881506ba) (w 0x251622a894509b9 0x309a55fc5bd18a1 0xca2609c11301e2 0x14bc2e94c278a62)))))) (q (q (q (q (q (w 0x33a46778b1e8ba7 0x2f3c5b68ce8963f 0xfd446084e7071e 0x1bac3788999155a) (w 0x309c45c8bab08ae 0x14c42e64b6d887a 0x44c2618b0a98a3 0x202c6ef87dc9967)) (q (w 0x2c7a677c3f5197b 0x4243dc854f06ee 0x139c21e838f0746 0x201402a800719de) (w 0x2c7e25581428747 0x36e21d1c43d0746 0x14bc4534cef8cda 0x153c6744d3d900a))) (q (q (w 0x3c421e837709ce 0x51422e87869abf 0x35de6d781e08f0f 0x1e1a6bfc5b91afd) (w 0x201402a8d5f1a7a 0xe8c5d380070746 0x309c45243a3800e 0x35d40848d0e8f0f)) (q (w 0x1642687c387114e 0xa7c5cf8e210e92 0xd745a58da91a66 0x1e943bb8d75022e) (w 0x1ea43d787bd0ade 0x1e1c11483f51a1e 0x1c02a88050746 0x201c73047878bae)))) (q (q (q (w 0xfd41c34b9f90ae 0x1540668b9f184e 0xe1e3c383a3100a 0x44c7578b7305f9) (w 0x2d443c74787857a 0x21643e78b4b06ba 0x309c1fa87870fe2 0xe8c4028055114a)) (q (w 0x2e9c003838701e2 0x39821c3c007070e 0x1c457873d1032 0xe8e1c3880500aa) (w 0x2db44308b730fcd 0x1cf607886f50d5a 0x44c0da8bf71551 0x17344308ccf057a))) (q (q (w 0xdc45d58531184e 0x15421e873d08ae 0xe8c0788387100a 0xe245814055800e) (w 0xe8e67d8ea4870f 0x39439ecab51489 0x58c6a880630f0f 0x201621e845d0746)) (q (w 0x120c1bb87c30fc6 0x356255ac45d115a 0x13f42808561045e 0xe8c402816306e2) (w 0x13ac29687e3102a 0x22b424188cd117e 0x22dc22e87c3087a 0x1642117c055156a))))) (q (q (q (q (w 0x1bbc2c943a38866 0x2ad60518256900b 0x22b23b5c76b11b5 0x3743264b038986) (w 0xd4c15889611cb2 0xadc50740dd868e 0x19360ce87a10fc6 0x259471b82611acd)) (q (w 0x193442f8c131222 0x18c4388877f1462 0x236c38088eb0dfe 0x3743f1464d8bd2) (w 0x1934084811310be 0x1c1178b03115a 0x149a06ec81500aa 0x984701422f9a66))) (q (q (w 0xeb2488c31b0c9b 0x5b40c04a318722 0x2db658e8cc896a3 0x1c4c51b806b04a1) (w 0x2e7e375894311d6 0x304e1fe87470b15 0x309e06e861300a9 0x27aa357c56f0d5d)) (q (w 0x1bf44a18aad1462 0x28c61bb843d0df2 0xddc667c62506cd 0x343e4c08d1d06f2) (w 0x1d362c5874d09c1 0x32f468ec43d1199 0x1f6265ecc2707ea 0x309c65e88031bbe)))) (q (q (q (w 0x2dce5b9876a997b 0x9842ff8b231c29 0x18c43bf88e912ca 0x128c25487010dfe) (w 0x2c2c232833b0942 0x3c421e84c30ed6 0x255c5854d3d857a 0x26641414d5f81e2)) (q (w 0x9c17186971acf 0x38ca6bac2bd037a 0x16141104d878376 0x36a622884dc9b17) (w 0x2cca6dccb3b0f95 0x390c2314b3392ae 0x372e47988eb1332 0xd5c145880312ed))) (q (q (w 0x379e22a84a106ba 0x2fae5f580631b15 0xd741ab828b12ed 0x379c5f58e689b17) (w 0x4246e586730dd6 0x347441381eb15a6 0xb5c65e843d071e 0xddc4a94beb857a)) (q (w 0x332c4524dcb837a 0x10f46e58de7914e 0x88a70dc827057a 0x1ab433e82fd08e6) (w 0x128419c84530dea 0xd744048357053e 0x379c27681bd06ee 0x39a407282bd087a))))))))) (q (q (q (q (q (q (q (q (w 0x11ce16b88271c36 0x11944f58115173d 0x10b407a8a311c9a 0x28cc295882906ee) (w 0x130c114843d1056 0x23ac72089d6973f 0x260468786970bba 0x115a4c0c43d05c2)) (q (w 0x26444eb84551d1e 0x10f434b869f11d6 0x1ab418f8d869a1f 0x118a18fc6f50dd6) (w 0x177c72086e50dfe 0x115422b83350946 0x185c1b386b3063e 0xb8c13081bb0c4a))) (q (q (w 0x45408b89811a1e 0x10f415e8dcb0986 0xb8432682e28d67 0xcec19e87010c62) (w 0xaf4359876b11b6 0x10941da46b38986 0x18fc2ee8c25077a 0x23ac49b8aad13ae)) (q (w 0xaf421e86eb0de2 0x1de44cd476b9a66 0x149c22981a91b76 0x10745d184629303) (w 0xd5c19c89810716 0x10f40ae80630ed6 0x3ac07284c3057a 0x1dae08b8d330212)))) (q (q (q (w 0x12143de8b470f75 0x34cc22e83670ed6 0x27aa3b5c229022e 0x250c4758a3f0c7e) (w 0x88c33a86730cf6 0x574031835d053e 0xddc0de80e5087a 0x12146a487bc8c7f)) (q (w 0x45c31f876a9303 0x11744c082290212 0x130c5cf86b316e6 0x8a465e85e908e6) (w 0xc7a239cbeb057a 0xb8417181bb199e 0xc7e15e86f50c62 0x121231fc9290329))) (q (q (w 0x260664d876b88ba 0x246c23281091c51 0x21625b9c8eb1332 0x28ce2e68a330b7a) (w 0x12845cfceb509b9 0x13b4404842d1747 0x149c389825097d7 0xe444f58d331286)) (q (w 0x10b407a8a3113ae 0x2faa4f5c377087a 0x2fae21e84c301ca 0x309642c852b10ad) (w 0x140c667c3710925 0x158425080771aa6 0x396c4bb842d0f36 0x38c4295880b109e))))) (q (q (q (q (w 0xa2c612834112fa 0x28cc5f5835d06ae 0x20a25f5c43d08e6 0x2fac415852b13d6) (w 0x11cc65e8a330452 0x1dc218864097d7 0x202442784a10f2e 0x200c42a8de70a56)) (q (w 0x3945f58827114e 0x2fae2398cbd1466 0x260a5b5c07716d5 0x3aec22a4c25885e) (w 0x15344024d0f887a 0x128451286030efa 0xd7414f842d1a1e 0x213c3cb48058986))) (q (q (w 0x115c3788aad16d6 0x2294401885506ee 0x201441388a70a56 0x11cc21e8a3317d6) (w 0x2152402cd1d197a 0xd1c3ec4a258b7a 0x2014519c85506ae 0x19f46b3447388e6)) (q (w 0x6f4279872f0e4a 0x2614517480589ce 0x2fae21e8ebc930b 0x2fac6a4c4a11011) (w 0x2d3a6b3c83f1082 0x2cf2227cd67089e 0x13e44b54b3d86ee 0x20fa4b5c2f105d6)))) (q (q (q (w 0x25ac5a7c843119a 0x173421e844f0a56 0x20fc5f58840889f 0x10f44af8b4e92d7) (w 0x2bd2227c44f0b72 0x1eb44c08bb3090a 0x12844bb495f88ba 0xa2c72a87ed12d6)) (q (w 0x2bca4b5c35d06ae 0x2bdc12b85e30596 0x25ac2958b4f18e6 0x10f41ab835d0516) (w 0x205c421496b8b9a 0x2ecc4208a731036 0x1fb459d87cc902f 0x17fc25088170202))) (q (q (w 0x257c4b585b90b46 0x113e2398cbd089e 0x367a239cd7d14c1 0x184c22748178dde) (w 0x257e0ce8a6a889f 0x12843bf8e150bfd 0x25ae46d8b0b0dfe 0x88c3ac858909b9)) (q (w 0x19f4318872b0e26 0x52c37a86f11286 0x6f407883cf08aa 0x1e046a68778879f) (w 0x180c2ea854d0c12 0x25ac1e784a10bfe 0xf3e07884c3087a 0x182622781451301)))))) (q (q (q (q (q (w 0x1e6c4058bb906b1 0x67469e85e30672 0x285c07b8d5f0fee 0x3c426182f30226) (w 0x25ae0ce8d728eb3 0x26060ce8a47119e 0x79c2ef86bd1781 0x2be44bd8d6d09ba)) (q (w 0x266448d87131c02 0x10f422a86eb1286 0x2e6235ec56f0986 0x180c2f1856117c6) (w 0x260435e84a10bfe 0x3dc2b783cf10ae 0x130c07887cf0fe2 0x1e645a587da879f))) (q (q (w 0x16744c346bd900e 0x29ae0788b5e8fe3 0xaf4078843d1b95 0x1924344816695e7) (w 0x1e44b28151036e 0x194c10b815082cf 0x2fdc4e4870112ca 0x10f408982bd11b6)) (q (w 0x370446d421781e2 0x88c3368e3a8e03 0xcf40b34b4f9c1e 0x29ac7578bf70676) (w 0x3c421e8113057a 0xd846dd4167842e 0x29ae6398b62842f 0x1d6442c83cf1039)))) (q (q (q (w 0x16e4309844f197a 0x20d21e7c6090b7a 0x1d6626188431026 0x1f3c4c08b4b0f1d) (w 0xbac25080e50d62 0x184c3ac8c730bfe 0x16f42dc85a90b46 0xf3c304844f0986)) (q (w 0x1fa46dc8bb28d63 0x32f41e786b11036 0xf3e30485a30c26 0x1152358caf302cd) (w 0x13cc396899112ae 0x6f427385fd0a9a 0x10f4358885910ae 0x59c51246b181e2))) (q (q (w 0x168c30986b109da 0xf3c30485bd0b72 0x44c5994167889e 0x3c40b3881d1056) (w 0x168c309844f197a 0x59e30485bd0b72 0x20fc227c6131765 0x200c59d87d88d63)) (q (w 0x18242d186b10c26 0x33120b3c167079e 0x1e9a1e7c30f14c6 0x1e438046098ada) (w 0x1c2a358c0f10986 0x130c46d86ff0efe 0xb6c11146ff82ce 0x1e043bc867d0dc2))))) (q (q (q (q (w 0x18c1188611105a 0xd5c0ae829f0672 0x14fc2a180e506ba 0x233445d470b8a82) (w 0xddc67447598a56 0x173438587591166 0x184c2a0853d087a 0x59c22e82850986)) (q (w 0xe5237fc6ff0212 0x1d644598b3d06ee 0x17342a0853d087a 0x59c30986ff108a) (w 0x18421cac1671152 0x1de4232850d05f2 0x1f7a308c6f90e66 0x37ac137880f127e))) (q (q (w 0x184469588450bfa 0x14fc2a1843d0986 0x22ec2d186130a82 0x22a42de885b0b72) (w 0xb8a0b3c167072a 0x5421cac6311b0e 0x29c12b4611953e 0xc7e18f84548dff)) (q (w 0x1c2e08b81e91391 0xbf23accdb50fc5 0x18c08482230d46 0x5940af829f0672) (w 0x372c072835d06ae 0x1174241843d057a 0x1d6442f4813837a 0x204e06e88311026)))) (q (q (q (w 0x1f0c40988711091 0x13b40b380dd102a 0x1c4429d815e9027 0x1284667453b81ca) (w 0x25dc28180770862 0xa2c2b082670f42 0xd5c1ae893f1696 0x22dc21e87e3102a)) (q (w 0x22dc27580dd1062 0xa2e0b388bf1026 0x58a409c4a11c49 0x3d40318a311b22) (w 0x10f44f583770e7a 0x14ec6874871885a 0x217a29dc43d04a2 0x16bc2ea87b11a56))) (q (q (w 0x1b7c3008c4d0d96 0x367c2c985750a9a 0x205437c86fd0dde 0x217a365c42d117e) (w 0x4240358757022a 0x1b2c4eb84650722 0x128445f8229087a 0x59c3f184a30952)) (q (w 0x1dc1b8878680d7 0x9a45f08503030a 0x1ac124856104ce 0x374418829f06a2) (w 0x8a443888b709d6 0x10f429d84a1117e 0x2c0c456845d0906 0x1ae0b387c30516))))))) (q (q (q (q (q (q (w 0x1acc3fb80e51cad 0xd1c3f1428b90be 0x1ac1a983390516 0x37441887c30452) (w 0x120c2f488ad1606 0x2faa035c16708ba 0x2202145c4ed1026 0x2d244ba8ca703b6)) (q (w 0x212414588b70202 0x1f0c456848300d6 0x1ae0b3845d01ba 0xa2e27e8e470a01) (w 0x340a241cd330d99 0x258411d453b859e 0x1c4c26e46b3932a 0x59c461806a8d97))) (q (q (w 0x1b363c08e0080d7 0xc3414f81e30439 0x246c700421d86a6 0x37441847879332) (w 0x10f446688ac81bb 0x1492035c06b02ce 0xd0c5e847b19d2e 0xd1c74a8b8290e3)) (q (w 0x259474888e8919b 0x3a12331c663127f 0x1e4380873d19c6 0x343c251842d087a) (w 0x2c0c45680f101ba 0x59c461887f1092 0x396c1ab473d80d6 0x1c446d48c4892af)))) (q (q (q (w 0x1c0437e88eb155a 0x1c0603c811311b6 0xb2443688cd0fc5 0x1abc45f870110be) (w 0x22b406e842d087a 0x1ac0b388c31606 0x17046ca406b8e7a 0x59e10c825681bb)) (q (w 0x1c062f084b50c01 0x1d5a1c3c1e3070d 0x108c270473d8696 0x23362f18eb28847) (w 0x18042b0834b02cd 0x17ec2d5825482cf 0x15bc6648858932b 0x2423949c98ada))) (q (q (w 0x7de2a381f693af 0x151e2ff88cd0c05 0x24145c3850515 0x27ae2b08602919b) (w 0x2a520b5c49102d5 0x2904522449180d2 0xb7e0db82de944b 0x112a24dc49b02ed)) (q (w 0x374a070c0e1093a 0x2ae05580a70536 0x221224ec12719ad 0x16fc63e488586ca) (w 0x29062e18ddc9463 0x1bb20fdce6b03f5 0x14f42a246ed8a7a 0x2ae14980aa8a8b))))) (q (q (q (q (w 0x196213cc1ef04f1 0x107c6714659800a 0xa0e0de828294c7 0x2ffa0d4c3610351) (w 0x16745434af380f2 0x15bc4bd8b9d0f02 0x109c0388da2950f 0x6a60d484569607)) (q (w 0x16ac2f18e9f04ad 0x9ac1ae4b3382ce 0x2de4534426b8bfa 0x2c0c1d84b3d8696) (w 0x18cc3244b03875a 0x2d8e0dd82e29693 0x44c669859d15a5 0x2896512822296f3))) (q (q (w 0x1aa25ccc2171605 0xddc1ad4bb38dde 0x46608c846486b7 0x1e456ec1bd15b9) (w 0x43461d82e297a3 0x25fc69b4be38582 0x2fde1c48c6297d7 0x53a5ffce9b09c1)) (q (w 0x14ac55b4c3b919e 0x31f66da87a498c7 0x32f603c842d18f5 0x25da667c06b1125) (w 0xc4a4bbc359055e 0x170439e81b1035e 0x334e05281988e7b 0x2940cc84070189)))) (q (q (q (w 0x2afc02e876499af 0x2b3c3274abf8a5e 0xdbc1b58764959f 0x110c62a86de99c7) (w 0xff4674c4650f66 0xb82687c8eb0986 0xe1c4aa4d2b857e 0x23ac48d8879132e)) (q (w 0x65a1c3c4c30226 0x1024203829d1cee 0x34de035883a932f 0x387a4cac9eb1329) (w 0x27ae1da83b306ea 0x118e1b1836508c5 0x38ba69ec05d0619 0x1b0c1c04d4d8c36))) (q (q (w 0x2440b687049abf 0x68a6b3c17f030a 0xa120d1c1bd036e 0x35b6667845d0b72) (w 0x68a6b9c6131b15 0x68e17980f7057a 0x285261cc4451871 0x1826bec33d03ca)) (q (w 0xe7e1cf8529082e 0x2fd205fc0a1017d 0x396c3ab4bf5822e 0x2c3e2a68b0e9b23) (w 0x33d23f0c2bd0fc1 0x6626cac14f153e 0x28c66b819113a6 0x335e0e482e893a7)))))) (q (q (q (q (q (w 0xeca567cacf02a9 0x166c67c462b8c56 0x149267ccad305fe 0x167c67c4d419a82) (w 0x2bd42274b7996f2 0x2e2257ac5cf089f 0xdec27a4b8983d6 0x44c5bc44f5837e)) (q (w 0x2de267cc1eb16f3 0x20225bcc1eb071e 0x2b6c5794da381ca 0x36a669282fc95b7) (w 0x2dca6dcc0e502a1 0x1aba5b9caf90b2e 0x1e1a357c7770b2e 0x31cc3f6477783d6))) (q (q (w 0x37060f187869b77 0x29126e5c07b02b9 0x14da038c07106f6 0x6d4281850509d6) (w 0x164c11183710a9a 0x141615480771306 0x14de340865b033d 0x33a24c1c2b70465)) (q (w 0x365c00d4ce98716 0x3400981ad035e 0x4547024d97802e 0x14f429f858a9ba7) (w 0xe242308d409bbb 0x3b4073862488c3 0x2dce48d8b729a83 0x10d41f283e109f9)))) (q (q (q (w 0x1acc1a0853a9c03 0x10ae215858a8a77 0x11a2702c2a91c21 0x130c3574ce999d2) (w 0x3856310868c9c23 0x12e219bc377066d 0x10b46ee4e1b892e 0x38862408d069c3f)) (q (w 0xddc4f7859f130d 0x8b423c4987837a 0x30442088198845b 0xce425d860e9c4f) (w 0x11da717c30d1482 0x243425d88bb0a2a 0x243629f85430c1e 0x11ec26780931821))) (q (q (w 0xc443ef85b508f2 0x246c717890d0672 0x22a46838e1f0e8e 0x120409785c30a7e) (w 0x1f7a486c85b1186 0x4f43734e318276 0x4ec1884e33826a 0x390630583390fbe)) (q (w 0x3902721c8e31831 0x150e2e1853f0a86 0x2a040eb834b0fbd 0x38c440788c3175e) (w 0x38ce5158e32975f 0x78c5c08afb0a85 0x38cc20683131176 0x2ebc45980cf105a))))) (q (q (q (q (w 0x22a416485c30a7e 0x32f22a1c7bf113a 0x2ebe422882d01e2 0xc44719c2cf19b1) (w 0x6743ef879d068e 0x170c4078e31175e 0x11fc2da82f6975f 0x2ebc25d87df0276)) (q (w 0x28a25d7c5c3111e 0x2ebc3ef880f0276 0x144c45d4baf9186 0xd1c18681e30126) (w 0x14f42558a991332 0x3c41c485410a7e 0x27664ec84548a27 0x29ec38b86ef1ab5))) (q (q (w 0xeec1db83b91472 0xee621688770a7e 0xd6a43bc5311665 0x21da1adc5410a7a) (w 0x2acc416434d869a 0x12841ad88b3069a 0x144c463842d0772 0x1f7c09d888f01e2)) (q (w 0xd361c48845101e 0x2ee4208840518b1 0x24c02f8c110dce 0xbdc18682d1059e) (w 0x1f7c3ce813b068e 0x203c5d7834d033a 0x53a1a6c8c30b86 0x150c1a6435b81e2)))) (q (q (q (w 0x227448687bf1152 0x20e4421434d90b6 0x144e0f28cb48773 0x11e423d84cf0749) (w 0x144c5dd82fe8a87 0x20e615e80e701da 0x21de19e81ef19cd 0x1d140668d390e35)) (q (w 0x8c462d8d8f01f2 0x24365b3816302be 0x120440180cd0ffd 0x56c04e88150ff6) (w 0x39d4066871a813b 0x316c6c780f90902 0x2d9c486809d02ba 0x1fc19c83530562))) (q (q (w 0x17c106409d82c6 0x3aaa486c5210a3e 0x1e4a53dc6511322 0x27444204ab380ee) (w 0x1ac3fd4b3394e6 0x2ebe4b0835496cf 0x1e431782770445 0x238c6144cb5837a)) (q (w 0xb3c1838bae99cf 0x36bc044823a860f 0x30a61bb8c28975f 0x2cc269cc6d111c6) (w 0x2282718cc4500d6 0x16c42944e4180d6 0x39562df84751c8f 0x183a5e4c5a31791)))))))) (q (q (q (q (q (q (q (w 0x116a72bc4c50aea 0x194c07781550046 0x39ae38989430e3a 0x74c2808031046d) (w 0x1de4510877a846f 0x139c6f8856f0646 0xd1c4a44a218a9e 0x39de2f181749293)) (q (w 0x25ba16fc33105bd 0x164c10d83d704c2 0x86c1538bc28437 0x10401188848437) (w 0x53c0aa845b08aa 0x16a42da84748047 0xdac1b684748083 0x3a1e25587049d0b))) (q (q (w 0x3a26429806b10a1 0x1572282c4310a09 0x2f2a3a1c6890e86 0x14ac28044298852) (w 0x82c524830c9797 0x4ac62d4e8b98b6 0x36d43ea4c5b9d16 0x172448c815e9d17)) (q (w 0x2d82745cc5b1d16 0x254045820b1412 0x36440ae81850132 0x18b47458c5b0b7a) (w 0x372504c7fb1232 0x91410387570532 0x222c680894c98b7 0x2404388854f1236)))) (q (q (q (w 0x2824250842d04a2 0x2252504c5d70986 0x28267458a09156e 0x3a2c5048e21110d) (w 0x1443824a099112 0x58c1688b45061a 0x1f542de82f7068e 0x32be6578d9e956f)) (q (w 0x3634680ce111111 0x28244468145156e 0x2ade0e582329413 0x2822745cb230b15) (w 0xbcc0fa49199232 0x1c145248b9a83eb 0x2826164897510da 0x20ec3b183311b99))) (q (q (w 0x1c9c25684a51412 0x10b42a78a631202 0x1e414288950bae 0x384444681f51046) (w 0x223c43184c3090a 0x1ed422e888b0b7a 0x27d20fac8891232 0x33c41242858062)) (q (w 0x29cc624881a93eb 0x166c4234a099076 0x7ec3f64a49930e 0x373612680e501e2) (w 0x9340d78b6d15f9 0xe3c216862896db 0x36661ed8d989d1f 0xf42265c6770995))))) (q (q (q (q (w 0x3cc32343d1888e 0x382a323c2bd01d6 0xe4c288467781d6 0x110422a4e0b83e2) (w 0x10fc703896e9d23 0x3a5640787f50b36 0x66433984bb0eed 0xd4c14f80bb0442)) (q (w 0x21c37481eb00c6 0x5c3d481630026 0x27415c4087801a 0x326c40c808706a6) (w 0xce440a85bb0902 0x1c6c3e4824d048e 0x344908013002e 0x142449b40878f52))) (q (q (w 0x110422a86eb1236 0xcbc31e86450236 0xaf42558a5d0662 0x200c2eb81ef03e2) (w 0x203c2dd8c9b1032 0x3400980170e36 0x3400b80131102 0x2ee2408880813b)) (q (w 0x5c3d4871b013a 0x365a04ec013001a 0x191c04e411b856e 0x21c17e8a1503e2) (w 0xed2043c2bd0fea 0x10c41bb854f1a72 0x3400b8ad70e06 0x2760d781ad0026)))) (q (q (q (w 0x12040b182310ba1 0x8c63d488150b76 0x120464d809d1031 0x8cc03188150b76) (w 0x1ea40d781ad0462 0x27408d801a813b 0x1ea4009800d002e 0x18c2408162813b)) (q (w 0x1ea414f8221102a 0x206454986fa8237 0x1ea42dd84811936 0x1ba40f588150236) (w 0x1ab433c8781013a 0x5c38d80870d52 0x1ea400689210026 0x4c00680170e0a))) (q (q (w 0x20640668802810f 0x21e04387fb00d6 0xe9204ec4bb17d1 0x12743e9411b880a) (w 0x1bec63f8af08463 0x1f4a126c91b0ade 0x3400b849d868e 0x8c418645098026)) (q (w 0x5c043871f0a12 0x1ea40d78013001a 0x6b44fb40879b76 0x8c627f856b0366) (w 0x14a41cd83d114b1 0x130c405871b0b7e 0x3400b856d0ade 0xf460d981af0026)))))) (q (q (q (q (q (w 0x342c284c13b0fa5 0x4c00681b1002e 0x38443904645835e 0x340d880171a06) (w 0x19143ff81af0026 0x3400b871f093a 0x361429441b18026 0x10b40d981af0b72)) (q (w 0x2a5420881d8893b 0x6c1c48905080a 0x164c14f82a9093a 0x1ba45b388190a9e) (w 0x4c00680171afe 0x117421681b3035e 0x205437e86ef155a 0x6c031898283b3))) (q (q (w 0x2e240ce83b30fd2 0x7643908087071e 0x4c006801709c2 0x2ab421681af035a) (w 0x23ac38886fd0e6e 0x236c38241d98362 0x4c006801703b2 0x1fa415b8ad683b3)) (q (w 0x3a3c0ce8cf90036 0x2db43908087071e 0x6b4009800d002e 0x76440381b1035e) (w 0x6b4123823083b3 0x76444042318366 0x766009800d002e 0x91e25583370d95)))) (q (q (q (w 0x5c5b687030ff6 0x20642168013001a 0x44c043880b16ce 0x5c44081b103b2) (w 0xaaa0ecc013001a 0x37c4390449d9c2a 0x5c40c82310a56 0x1c82322c013001a)) (q (w 0x2a5c1c48afd0eee 0x6bc009800d002e 0x260e62887e88f93 0x277c32286130f92) (w 0x137438887151236 0x1c6c2dd81b1085a 0x4c00b800d03b2 0x33543904645902a))) (q (q (w 0x17fc5b6854d0baa 0x3400b86130c06 0x3a1c40c47c98026 0x5c006842d0f92) (w 0x191425088150026 0x12045a3880a8c8b 0x19143e4c7a9010e 0x340ec871b102a)) (q (w 0x91a322c013002e 0x29e426e4247885a 0x20643098d4913ef 0x41c1bb80f1048e) (w 0xb5c40a842d0ff6 0x3400b86450e06 0x29660a28dbb0026 0x1c124a7c613129d))))) (q (q (q (q (w 0x120464d8819048e 0x19143818a590f52 0x76438d88150b76 0x766009800d002e) (w 0x21a322c6930555 0x310a52cc6e916f2 0x3c45244a798676 0x1b443a789431493)) (q (w 0x5c3818bcd019e 0x2562549c013001a 0x202400d84a1033a 0x37341ae8107056e) (w 0x1c8c54987e918e6 0x1c0c1bb861318e2 0x5c006871b0ff6 0x2c544054a938026))) (q (q (w 0x248c6408a7f0ada 0xcdc2a785d70da2 0x16ec54988190956 0x6cc0d784c30e36) (w 0x5c38181d9085a 0x22043fd8013001a 0x6be009800d002e 0x184c2dd80791305)) (q (w 0xcf437649838f92 0xdcc2aa88dc9527 0x3400b888091bb 0x14c43f44ad78026) (w 0x260c3e4823100f2 0x14c403c86e89307 0x1ac3908231010e 0x2b5c4c187ff16da)))) (q (q (q (w 0x1fec009800d002e 0x14c452c4983835e 0x5c5b682310e42 0x1ac4408013001a) (w 0x6c4009800d002e 0x54252cc1af0ff6 0xed410b8e7f0216 0x194c4cc89df1c16)) (q (w 0x162c3a987470e96 0x140c2a6855f07a2 0x203c3fa81b3035a 0x260c3fd81b1085a) (w 0x131425f81af0f92 0x3452c871b15ae 0x2bc60ec8013002e 0x3456b894f0709))) (q (q (w 0x277c1b983b4929f 0x162c578874b077a 0x1fec216880f0fea 0x153426284bf1306) (w 0x764281855f07a2 0x253c280852b0e42 0x6bc56b81b3035a 0x766009800d002e)) (q (w 0x1c8440c854d1901 0xf46009800d002e 0x2bac12e8b411d29 0x1a6c4cc8ca305f6) (w 0x167c2cd86ad0cfa 0xf4c36c86d10d9e 0xdc41c28a450926 0x1c840f583d10a06))))))) (q (q (q (q (w 0x12ac298852b0dd2 0x1f240ec88190462 0x260c52c871b15ae 0x5c0d887fb035e) (w 0x6cc0d68013001a 0x129426d400d885a 0x238c57082f48027 0x33c200bc1c312fe)) (q (w 0x1a8452441af9582 0x3440141b1837a 0x1db43948c28801b 0x76632a87d28367) (w 0x170c09d8347062d 0xc5e09d8b3c8463 0x13c21e8c52f19c5 0x139c66a8493874e))) (q (q (w 0x14c4381854f17e2 0x2e143c344db8bae 0x341e8872112f6 0x14bc28f43d19236) (w 0x183c4bd856d0e42 0x183e006836b06de 0x11fa34dc4af11b9 0x11fa350c4bb0a12)) (q (w 0x11741b6836b1242 0x1fd6651896e8f93 0x11ec401c5bb1101 0x26cc006836d06d6) (w 0x3bc31140bb8176 0x7a40e3480f81d2 0x253e295888091bb 0x149428f82950b01)))) (q (w 0x1ba40d887049307 0x33c3a7871f0363 0x81c0fe86e91b42 0x1c8c22e83c1079a) (w 0x260c4a787030176 0x341b583c71006 0xa5986de 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,32039854985043496312889349),(3,761166616981053492),(6,163),(7,119860593524869),(8,9187514495383337353363),(9,1711436585126076507),(10,119860593524871),(11,15385071001762416197637),(12,119860593524883),(13,657604719426961424),(16,1720442132025958439),(17,56497869158019043824780075127055523860),(19,10957829906074121445417),(25,14765211781),(32,999917878962077875),(42,1135000021944164437),(53,16979255381),(56,1477236209624621061),(67,10939588632),(70,756695457309204614),(73,1121523314164293729),(78,9076770979996205047879),(79,77682560532580239504883874),(85,74357461319992923332534415),(93,968358042323173508),(95,7674561686727914750087),(102,563003285574426679),(103,8412530502476195242009),(104,124824616366432827151122451),(110,8781695141205171814550),(111,100067639189659),(112,14363025563),(122,53332153065540),(123,1491011),(140,6936816843473419098913175859511300),(141,126457864577158),(142,25994340335139282386731012),(152,9297983259302731743356),(160,202322018680912),(161,563005484933226578),(166,1657385143259996197),(179,626473226191728011716364353695),(180,3579091739247529984008),(181,155037515333659),(186,9224227823600260079763),(209,421967749017621098016838501415330152333316),(210,8707908163813707972805),(211,180329101525060),(212,567647482364134199429297823657957745901574),(213,623996137076612135549507199131),(215,11400479695804758941721),(216,415991983936625648764983877657),(217,1715930838569099349),(226,10773348923201055662084),(227,732948758531360015135107252228),(236,7932924209942517301380),(238,810742502202318980),(239,8412530543713385087108),(240,1026919682631049348),(249,14646958014196714102790),(250,1121521663822454868),(251,252559717282696764445979361284),(253,99517480640660),(262,819750800968704134),(263,1035923583082487942),(264,1035927981531652230),(267,32039855016569794759639046),(268,1126004372998119583),(269,275397331484014561838581438164485018375809367177240614),(270,89467521238471766490513416),(274,936845491127328910),(275,563003285574426694),(276,548888),(277,824251651212910740),(278,74357129233564151049543830),(279,2150175606465360032561456377667590),(280,968374537145335967),(283,70126147164344535259332741),(288,1531279404482338836),(289,1806001728584532012),(291,563005485268844629),(293,16577372313),(294,124828343131207704517468230),(296,193520556802135),(297,125356876406952),(298,71335183677961894102401192),(299,102266259734690),(305,15385147558008279416877),(306,139104932921564),(309,1153060609606844620),(312,130306893258900),(316,13209264929289064030255),(319,1396146124410445839),(321,108209781791927237838544937),(322,76171071437359853291774085),(323,128452426897000134244352014),(325,626467786025566779028117192836),(355,563003285574426644),(362,837769598330101906),(367,11363757328498919055401),(375,1603350193733673028),(378,11363649242107861958661),(379,1107986125593763990),(385,136904701575337),(387,9445557222888732639383),(390,104465886920854),(394,2892073),(395,67103315912816914985115793),(399,9683585821450591509414400682405709428968696987654),(400,9335174023513497837737),(401,563009333962194992),(402,1711436586065240109),(404,140754200363191),(405,1108009767241474203),(406,124807321968794),(411,1878069770869022805),(421,860288145685758111),(422,7181353014),(423,11437445230550093045801),(429,10330559516384881221654),(431,80273342496835),(435,224307217989731),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(448,11953940565911115702276),(450,13691822212),(451,124830151204845509595815961),(458,4828533303230471600638823159468897101288718342),(460,12027736550504854511622),(463,609136323133350497794323972231),(465,1657385142521823249),(466,126457663250566),(471,118759403757718),(476,7748497031952146771624041587916852),(478,15053020595190753755202),(480,923326993851793540),(482,4612235518062315184220),(483,932334193106534532),(485,1044961022799282325),(486,986377388634980484),(487,77380329289352912462823592),(488,8377251715762295926953530564313182),(494,12544276913065118244884),(506,140754200354985),(509,202317387915335),(510,27716673615),(512,815244452159545492),(513,128452427041132916653998094),(518,1040432131183288470),(529,12986944728737727643665),(532,1657385142790660173),(533,1657385143260258321),(539,1712272),(540,1071984270166769830),(549,119861130453138),(551,9445872513350790480053),(560,51512574883901990418802218112551149618),(561,188022797295683),(568,69521167678161807717236870),(569,4990064567963310287404147288637574),(571,999917878962077846),(574,3121521),(577,12064553466461813907462),(582,1585320401255948368),(584,1477234008789426183),(585,13134568224772871299143),(589,1004404982089474194),(590,32038674262801896899411984),(601,168797668150216573936684183442075429158916),(613,262472306053458114634320543810),(620,1108003718115508383),(621,487343505127493230885972511569975161184350),(628,222108194734179),(631,114852565098902885035974693),(634,1603336999258103813),(637,15385147558008749203476),(642,911223011752837792167079780369),(644,7932924193449842884740),(647,1612345298024448007),(649,2150098843603716459575852614696964),(657,70125593671962976278880422),(659,123314344747336099095494722),(667,262470492037476332791513939984),(669,8560329682331811233928),(673,609136020532996765649718132870),(674,32946955232168386186657838),(675,9445872502353861918882),(676,235851754471511),(677,14130629346659406372886),(684,1112516666678747300),(686,13429788191944442740780),(689,8449626711987856973988),(691,138554371768524),(692,130307430383788),(693,138554371571884),(700,1720442134777831503),(703,16040902830),(704,16040706222),(706,2097201),(707,1603350193599430733),(711,1914090322020401200),(720,1909593318791725106),(745,1153058409308422313),(755,138555311210682),(763,3800484190580992409622),(770,1477228511097069575),(772,9187523510829667180641),(775,7748497037089675784720579562291262),(776,1391626030229389320),(779,1751936540138848260),(780,10920936392636995239961),(781,1769950938648330244),(782,15053002578593220976646),(783,3449113),(784,1751958533056086060),(785,1823994134176776196),(786,1842008532686258180),(787,76171514145718916993065096),(788,29319919505397767626555414),(789,2951794321361308139528),(790,1121523313090568342),(791,10920927384338228887560),(792,3547445),(793,1860016886029533206),(794,3137889),(796,3481873),(797,3514641),(798,1769972931565568044),(799,8191129076934062063766),(800,3726656681889508229128),(801,10920936384940078211079),(802,15089657353967874932752),(803,51509329334361160360861263421866418182),(806,4575269945379467411493),(808,3514649),(809,3547417),(810,118209782390943),(811,3318043),(812,93702598165064096694992915),(815,3318049),(816,3350817),(817,7870337527507329603326250598998020),(818,3219749),(819,3252517),(822,3252519),(824,1612345298024587311),(827,14647097636781151133702),(828,3481897),(830,3547433),(831,1396149973036507155),(832,14352044320389790793794),(833,1783483730447679532),(834,14499618272979467206722),(835,1819512527466643500),(836,1842030525603495980),(837,1878060425020194884),(841,3350833),(842,14942340130748496445506),(844,11400542730254677229576),(845,1711554783766814797),(848,4990005140191114902469456245588063),(849,2548009),(851,3449143),(854,3547447),(855,6912983127),(856,29319661241958691084902422),(857,1044937379474096264),(860,3350845),(862,140752789995536),(863,37783433354955438108090450),(864,3187015),(866,3252549),(867,3252551),(869,1873550777609060432),(870,1945751858518409254),(873,3023177),(874,1481734860644696132),(875,235850613440520),(877,197370525311070),(878,16913375373),(879,14610298737421724516418),(880,1878068121400131634),(881,120407194763404),(882,1927607717301207090),(883,80273342496875),(884,756685010740740136),(886,37782953658532082238308398),(887,3481969),(889,125906363785389),(891,12544348973408069525524),(893,210015110357054),(895,6862963503626974257287),(896,16980476123),(897,1026900988382969956),(898,80273342496852),(901,28412966863738020437499911),(902,113260906021007),(903,1134987379439861884),(908,1932097572764778528),(909,963850593599782998),(911,819735405523927094),(912,1035908187637710950),(913,684627416702812184),(915,549498534475718697),(916,3449189),(917,3481957),(920,33249260383959851418828825),(922,3449191),(923,3481959),(926,1040432130780553366),(928,307042076661112988414421516332),(929,307042076882518952194490089516),(930,80273342496864),(934,4058770138308480204832),(935,810728206269186100),(938,12752068753),(939,1040435979809554582),(940,17181900983),(941,1031448572636463213),(942,51177427936563469212387987540404125700),(943,136354073264332),(944,7268841412844082880644),(945,563005482785480745),(946,8560329705973257527465),(948,209464347951152),(949,14563868759),(954,3137877),(955,1860043277261529129),(963,227056064118822),(964,210014908588079),(968,2951785314162053398536),(975,1661872247662780441),(979,9187550532977523703905),(984,9076843046387410387110),(985,119998505593084561080893444),(992,972861642219069575),(995,9224493560170953719986),(996,609133602644225326126745043076),(1000,262474118076966323544475885574),(1001,86871217586308),(1008,11363649245956488470569),(1011,11437373172956055117849),(1013,886432171481282684980134993958),(1015,571993285661066193087746924678),(1016,30528513261094473547677716),(1017,126455917699124),(1018,59485103001838242485635442527357485100),(1019,3468379745758382317590),(1020,576949881743031782161245421718),(1022,13134545706773861802025),(1024,83572547723273),(1025,1112507315259490436),(1026,3984960646211910934569),(1028,1153060608130384020),(1030,17181941979),(1031,14942245541958624911366),(1032,163284725137456),(1033,1026920232118329437),(1035,233653603672112),(1040,3984933591627522580497),(1047,126457663250575),(1052,540419908405385789073630399235132445892629),(1059,1531279404348096532),(1062,4058720597062372016160),(1063,140749770604689),(1070,2150098843603716468584700197396484),(1074,12987070831176964505632),(1076,487335862005628162752420601185521883299881),(1078,12148162693),(1080,137451504312479),(1082,1117010915759415428),(1083,4501501006575768625199),(1084,12618009843414642122777),(1085,1026941673467609236),(1086,15385147566807594008612),(1088,136349240836228),(1090,32039670540121858879045636),(1096,10330424396850718212115),(1103,1612380483202375781),(1109,17614096554156082120614521895129235460),(1114,1387177408666705956),(1118,15385039467769401614361),(1122,180326282944580),(1124,1531292598890307652),(1126,626467786025566779028117192839),(1127,2892057),(1128,29319919527889374464344072),(1129,7969961814377993781383),(1130,968378385771700374),(1131,12148088965),(1132,210015110283326),(1133,1540282755446382614),(1134,6004316229889011973992486036103172),(1135,563005484933226532),(1136,210013029818430),(1137,3416421),(1138,3023205),(1139,11363577188362718978073),(1140,11363577188362450542617),(1141,3383639),(1142,2810185),(1143,1481735960290443286),(1144,3800452665381587591190),(1145,3383607),(1146,2547993),(1147,1265545583842967574),(1148,18740379584583234373206036),(1149,25691961310803128658108438),(1150,3416445),(1151,1589839396126556220),(1152,37783433354953239219109968),(1153,4612172460519766794272),(1154,117661570228358),(1155,3456759802112509794809503356636015011421011972),(1156,1071984270166614182),(1157,26297272838392927807021076),(1158,609138438975003871658447847592),(1159,2810137),(1160,4575269946479180365861),(1161,1531292599561445461),(1162,1396149973036736534),(1163,972870438513442949),(1164,136901479833684),(1165,3383679),(1166,3137917),(1167,99516473827468),(1168,84122774044758),(1169,4612235518062315143248),(1170,1914083172644364313),(1171,141303955292256),(1172,105014904504479),(1173,1612349146651205702),(1174,563010432869728304),(1175,3800484193329906098198),(1176,1585320401322582033),(1177,12987985061900783452168),(1178,1544781406935744532),(1179,1860053722890649650),(1180,227065996230718),(1181,3449141),(1182,1855536379099480096),(1183,6247705145133938837241673724141572),(1184,107606942186586264648056868),(1185,3416405),(1186,29319919527918515348176916),(1187,3514721),(1188,968374537145278614),(1189,1878030185027371028),(1190,210015110414430),(1191,8597223195766454009988),(1192,3449173),(1193,25692699239112873404039188),(1194,14094852763866106617878),(1195,140749770686626),(1196,29319845709414273399390228),(1197,210015110414398),(1198,10330559516384411435016),(1199,10330613552982870114321),(1200,102266461036706),(1201,120960037789850),(1202,11363577185613537116185),(1203,210563859578960),(1204,3023207),(1205,10330613552982870097937),(1206,999899734335545494),(1207,262470492037476332793191841836),(1208,983009018435182895615164186628),(1209,4612122914324513988628),(1210,1482899),(1211,9445872497404046229649),(1212,84122639433780),(1213,210013633888318),(1214,105015844151461),(1215,3416373),(1216,3579091711206292094993),(1217,9076843046387410649286),(1218,12581165902559571255337),(1219,3726683702385613021204),(1220,8781695141206178586793),(1221,855784546259771542),(1222,9335160511064878760114),(1223,563006585048891472),(1224,3514709),(1225,9297843613625530097688),(1226,633901773380113489856956891304),(1227,4239536171769933726358021562687630),(1228,3383655),(1229,210013231210558),(1230,116010759012502),(1231,9335052421375286984858),(1232,8560320698774472663204),(1233,15384967400829514850324),(1234,122609372602526),(1235,495449291633442864),(1236,30527590802285351592599560),(1237,8560329678483520290951),(1238,74357424408491479600349390),(1239,1044931332160143496),(1240,118759403757704),(1241,118207768879236),(1242,968374537145335958),(1243,29319919527918515347783700),(1244,12282405012),(1245,3121461),(1246,3121509),(1247,1391681012522254396),(1248,37783433282875301464145940),(1249,118757524668425),(1250,140748360679440),(1251,1433767),(1252,9187509973085032554550),(1253,2793769),(1254,2531625),(1255,563009333962219612),(1256,107606942218116409841975316),(1257,529895767284616583844417642632),(1258,7896102784337810997390),(1259,4990064567963310287404147288637573),(1260,102770058275970783923052564),(1261,3449175),(1262,1107989974220161063),(1263,3449161),(1264,4612172460519766851664),(1265,436899746087698440),(1266,3579091732649788833800),(1267,563006585048932444),(1268,4501428926438655279142),(1269,446468079719961639672241948649216935002116),(1270,1878056575655624724),(1271,30528992813381748808515604),(1272,963862685744357416),(1273,9298203974172413624516),(1274,68916667739741308687400985),(1275,29319919527918515213860884),(1276,3449129),(1277,3023145),(1278,1661854653530554404),(1279,3984857034282483630116),(1280,7748434239112925577363),(1281,37783433354953239219011661),(1282,37783433305410893599178784),(1283,1387141674270367780),(1284,99140329734437501154000921),(1285,2793801),(1286,139102919516319),(1287,12282364063),(1288,120958427021465),(1289,108210298332287599078989862),(1290,1396149973036736550),(1291,28412966877248818111520788),(1292,2695479),(1293,15385071001765033975876),(1294,927838289993515144),(1295,10330415389651463372805),(1296,563006585048907817),(1297,1724931989905834064),(1298,3578974621465345032200),(1299,10920927384338698674214),(1300,9187302800358770991254),(1301,12282404997),(1302,208915598712924),(1303,13134568224770857803817),(1304,70126220933327874010955926),(1305,17180655670),(1306,1026920778988101686),(1307,1540282755446382662),(1308,193520556802080),(1309,17180557328),(1310,1715922041267961924),(1311,3514697),(1312,8191327264456335212694),(1313,1477224662940590105),(1314,180326417072136),(1315,1585320401456857105),(1316,12544240880417660805145),(1317,1531279404817883156),(1318,1531279404817883218),(1319,202316515500080),(1320,37783433354950489835864084),(1321,4706086072895540145821421006397460),(1322,114860497212360430753120276),(1323,11400650838089163833364),(1324,69823398970918283756224644),(1325,1787965337157812228),(1326,4612100396326377136148),(1327,27808430157955459302195208),(1328,609136625549358428175966994566),(1329,5839118344),(1330,2150190453584585897409895756611588),(1331,1261021641035644935),(1332,67102135280663800927477910),(1333,139104932503700),(1334,117658348167263),(1335,1477219165248233497),(1336,180326417088580),(1337,1026919676791791668),(1338,1026920776303419446),(1339,14020088513049064480837),(1340,210014103363639),(1341,15827698275141298602004),(1342,120958829715596),(1343,1477236208819634246),(1344,12282405028),(1345,1661854653530554376),(1346,1950085029682266120),(1347,463922442826866726),(1348,792728653180010605),(1349,1040433780048076967),(1350,1026913082406707240),(1351,37783433354950489835978772),(1352,210014909079601),(1353,309517956370694817696558039095),(1354,180326417088520),(1355,1477234008789426201),(1356,15200680126069894455316),(1357,114861087508179586625798212),(1358,12148047893),(1359,2531609),(1360,2924873),(1361,102770058244436240212721684),(1362,14056914439506230026281),(1363,564566551972279794847914991641),(1364,11363577184513824161817),(1365,139104933036264),(1366,3481929),(1367,1711436586065633340),(1368,1062946280693858449),(1369,79170474680329),(1370,6862963503626974273679),(1371,6494033129601170997381),(1372,1135025313866244220),(1373,1878051627853185044),(1374,29319845686869884097691656),(1375,75264155684703895750516887),(1377,2793753),(1378,12544222866021097775172),(1379,1337586683192983560),(1380,1261030437799796756),(1381,1265559329550417942),(1382,9298203974172413624452),(1383,2951794321361308123144),(1384,1711436586065633372),(1385,26297162157928486757777430),(1386,15975263202941212065817),(1388,10330424401798990340103),(1389,215418191521255943320585314324),(1390,250079908047615781915729231880),(1391,1396146124611698710),(1393,1261030437799796758),(1394,27808430103891370167156756),(1395,37783433282889047305846804),(1396,1040450824827363480),(1397,1333091880732508185),(1398,609133602681335011797570863156),(1399,1612349146651058246),(1401,10330568524684251570196),(1402,1153060609539637429),(1403,1153060604975915181),(1404,210014909030494),(1405,3137895),(1406,1121523316177813670),(1407,187472101801992),(1408,1607853794636169276),(1409,54500497985452321573822414011513323526),(1410,69823657410009289765077124),(1411,13135613059885548470292),(1412,27808430103891370167140360),(1413,3468402264857574031380),(1414,2941257),(1415,1031448570488528965),(1416,463918596079534102),(1417,98967322140813),(1419,126035018141776923609833493),(1420,12147007509),(1421,111230362923552006816268357),(1422,16040648878),(1423,563005485268770898),(1424,120957890240660),(1425,33551491928950896100589612),(1426,1860043277261791270),(1427,3984951637365872042066),(1428,59378191638545),(1429,563006585048530982),(1430,31133234447846164322787348),(1431,2535563674877837207445473226784809),(1432,119860593524820),(1433,881516075078384004131841277972),(1434,24025817155),(1435,202317388111920),(1436,196820836606022),(1437,9445872513899337891999),(1439,13134568224771730079753),(1440,1396149423549374502),(1441,15385399764537832022084),(1442,118757524684933),(1443,136904701681880),(1444,1265541735216627734),(1445,140748361293969),(1446,16845807764),(1447,6003855716798971411809181540352006),(1448,120956950569100),(1449,9076843046387409543207),(1450,63777072713835864866758788),(1451,4501501003276764282912),(1452,1126004372998078623),(1453,12147826821),(1454,15435948116),(1455,26297272802364132197343252),(1456,9076843046387410083975),(1457,11363433067675876753413),(1458,8191210148874180280455),(1460,15235195044),(1461,180324470693905),(1463,563009333223882800),(1464,8449626707038779580580),(1465,1860087258330939479),(1466,1040432131183132807),(1467,1135007721680199804),(1468,463918594066292761),(1469,1108016912255041711),(1470,202865264607240),(1471,463909247747497992),(1472,1612349146651205670),(1473,1040435979809628310),(1475,120957353230469),(1477,208915598712892),(1478,684626311486185496),(1479,1134986279256465449),(1480,1035907085977919529),(1481,79170474745897),(1482,792725353370058887),(1483,1026899886588960809),(1484,54500497985454437489163651991176626182),(1485,1121500773102297223),(1486,4058747620860099018790),(1487,30528956037008634526974032),(1488,1153060609606426797),(1489,66796878212911997838311504),(1490,563010432869408785),(1491,4612122915425703338009),(1492,1130533264211607716),(1493,1135032458745126981),(1494,125355601207437),(1495,70124191552762044587573382),(1496,12148162713),(1497,3023159),(1498,9076766473646993752159),(1499,9445872501804106162344),(1500,102266460979345),(1501,14647012062339038109700),(1502,139101979492492),(1503,1612345298225913897),(1504,15053020599039849799746),(1505,3910984495093021786156),(1506,120960037585041),(1507,139104060407987),(1508,1130522268155822230),(1509,9187519006130528878756),(1510,12101519022650443505689),(1511,1612349146651205719),(1512,30527332525343723378384916),(1513,77380587363621010089959569),(1514,6493970066010503446663),(1515,1967591821003108708940709036761096),(1516,1040435979809603753),(1517,3579091727149680435208),(1518,3023129),(1519,118209647992979),(1520,136351925542928),(1521,26296092093637178211598355),(1522,136352194052112),(1523,194072191680574),(1525,15385071001762416369684),(1526,1333091880732491801),(1527,1117015317564457119),(1528,196819494412358),(1529,812187196989031197201966596121),(1530,11437373169107428777991),(1531,180333263233032),(1532,792728651904958600),(1533,963839046244343894),(1534,1585320400853245984),(1535,4058720597062371901472),(1536,114852565035847539765919788),(1537,15385147562959034818596),(1538,16040730798),(1539,17180385329),(1540,208915598762076),(1541,7969961827575153287318),(1542,1711436584052031547),(1543,136347831246941),(1544,126457663250599),(1545,495455338477781071),(1546,563005485268770852),(1547,13134568224769045602309),(1548,195720251220004),(1549,1720443784045273175),(1550,1026940575633997924),(1551,1612345298225864751),(1552,10330559509787811454981),(1553,6896281739058667973788143892611076),(1554,1477234008655208465),(1555,1157518020081016917),(1556,1603340847884836949),(1557,4612140935322240581664),(1558,210013029621815),(1559,14020088513049668231213),(1560,114861087508179586625601596),(1561,1477234009393643528),(1562,3456759802610970293228846808983953707041439748),(1563,1540287703248683030),(1564,1540282755446136851),(1565,1589788262325731348),(1566,972895723387936791),(1567,1720442134375030846),(1568,195720251220053),(1569,210014103388219),(1570,981902380337037398),(1571,3579091732649654616072),(1572,1477224662806372377),(1573,139104865722574),(1574,9335115471767049961634),(1575,74961370777932934717628548),(1576,1153058410315161769),(1577,1715930838434857028),(1578,195719848419405),(1579,15237433991081509568537),(1580,936845489248256133),(1581,1044962119425319062),(1582,1657393389127729200),(1583,1026921332502528168),(1584,138555311210687),(1585,139104932913381),(1586,10335912029),(1587,139104932913321),(1588,14942340134597927993410),(1589,14610298741271156064322),(1590,227061969928302),(1591,14027423943),(1592,140754200223897),(1594,14462706768234515324934),(1595,1585320401456799761),(1596,1265564827913945120),(1597,29319919473846178935898120),(1598,140749770522648),(1600,563009333962178640),(1601,67102983763327300746215558),(1602,9297978721614351212598),(1603,6198822165229935296552),(1604,2535563671855448907461402672087084),(1605,463918593596334088),(1606,126457663250569),(1607,193520556818524),(1608,4612122917624860639254),(1609,74357129233564152391721113),(1610,131404995559591),(1611,4612172463818771251236),(1612,118757524643973),(1613,139104933036248),(1614,16040706225),(1615,15385147574503235821645),(1616,972864940955279495),(1617,196819494387791),(1618,4058720595962860273696),(1619,118757524668551),(1620,972895729159970963),(1621,1139548160047939757),(1622,1139548159443607725),(1623,4058747620308732477478),(1624,12752101521),(1625,29319845718424220560728084),(1626,10920927384338631565337),(1627,1062977070912282788),(1628,84122707042437),(1629,1121526065091354820),(1630,3579091711206761898004),(1631,815243901531111464),(1632,9187519006128649724039),(1633,563010433473847383),(1634,74357424264358147099312296),(1635,609123930057148854216512536616),(1636,1121527164602982497),(1637,140754200355045),(1638,210013029818447),(1639,16980574295),(1640,140749971931281),(1641,8191286718314182787217),(1642,549498535080083536),(1643,99517749108905),(1644,104466088214673),(1645,304565289519188591122839879724),(1646,105015642751016),(1647,1873552976028237894),(1648,180324470562833),(1649,574474000446768720772995268740),(1650,3137865),(1651,1878060425154437188),(1652,7221384601927126756510013075931140),(1653,1603340847884836900),(1654,1531276106215890964),(1655,89162190343223924555874370),(1656,12617964804669589348377),(1657,202315508604967),(1658,1387141674270367764),(1659,18135842874288826065534996),(1661,118758598451333),(1662,1035927981732978822),(1663,26297162157935633918926873),(1664,6912925780),(1666,70126183859670450447646854),(1667,136904768684215),(1668,71939646596776409689276550),(1669,7932955736241568268438),(1670,125906229469332),(1671,8377516611656371974833502456823812),(1672,8523368657784919343254),(1673,8191327264457945768071),(1674,1139548160047939789),(1675,2924853),(1676,9076798002144061571207),(1677,9076770979996205965462),(1678,56631359103061),(1679,1121531562515169449),(1680,1153058409308528856),(1681,886464203846024866999950450725),(1682,262470492037476332793527459884),(1683,8191250689517163823239),(1684,68726389719107),(1685,1387141674538803220),(1686,1544801748974714930),(1687,1040457421293019305),(1688,1950087779065298964),(1689,15089819494550180372486),(1690,139104932790487),(1691,139100301221940),(1693,981897982155882520),(1694,896320791733649543),(1695,74357461301979076927676551),(1696,15089733919008555704326),(1697,9076770979996205637767),(1698,196270208417872),(1699,4058770140507771895876),(1701,14020088513049064284205),(1702,49183504813245866964854251157456994308),(1703,138553766576195),(1704,1117010365600940180),(1705,140754468831459),(1706,8560081976655523029127),(1707,74357129229057803783684231),(1708,96768567296159),(1709,7464233776522707283905759834374210),(1710,1040457421158785193),(1711,14315123807345938309124),(1712,15435694147),(1713,1121522215793647785),(1714,4706086072895540253909463344054357),(1715,8117283546146546958420),(1716,15906668685),(1717,999917878961578119),(1718,139103724306519),(1719,262472003526792244406432153644),(1720,1556529),(1721,139104932823202),(1722,3800484172986658922516),(1723,574473093641755076055350427813),(1724,1720443784515035223),(1725,761195758468890759),(1726,1396146124611772457),(1727,75264155684703894810968198),(1728,761192459732680839),(1729,1724939137335214118),(1731,51509734935509093791522631834990166022),(1732,1585320401323090000),(1733,140754468700322),(1734,1121515609998917656),(1735,136349710721158),(1736,1040432130780577942),(1737,252559716987521837668862312452),(1738,18135916674775919785852948),(1740,180326148710470),(1741,463926293265104934),(1742,262460819745340580137078677510),(1743,202317522280496),(1744,119860593524832),(1745,1153060608130383893),(1746,1139532215585275928),(1747,1477228511902687300),(1748,51509734994936261081140763764432666646),(1749,549495783079452719),(1750,11363649242107862130708),(1751,1044931881915957381),(1752,968389931113570457),(1753,262472305979671137239970709570),(1754,17181368479),(1755,8560329705974398263431),(1756,1261089810957910024),(1758,4612140935321770958889),(1759,1711436585126060123),(1760,227060359159902),(1761,13691822229),(1762,1010265462141159845005571407904),(1763,1391638675888308249),(1764,7527046285881733415044),(1765,689133216293068935),(1767,117661570228361),(1768,10920927384338698674184),(1769,14647106643980540108804),(1770,1400645875143065608),(1771,119988322751631005075972102),(1772,11437445230550092947478),(1773,1711436585125765173),(1774,24696938576),(1775,140748831080607),(1776,968361341327933576),(1777,1472713363241877508),(1778,1711436585126027349),(1779,1153058400650428512),(1780,968378385771577497),(1781,16577372324),(1782,517249969098023311461261407400700556984364),(1783,2150175605558518084890695901233196),(1784,210015110357086),(1785,2535571103424878000936832075292727),(1786,202317522141229),(1787,14647106646730057334788),(1788,4427119889657407211445616782257457991342301188),(1789,262474118076930293647676858374),(1790,1720577375983206447),(1791,1612356293946564646),(1792,1044961022799651022),(1793,4575269945379467411500),(1794,1333088032106160145),(1795,1612345298024652847),(1796,1878100557194559573),(1797,1612349146650828807),(1798,10330568516986596392967),(1799,732949363068065805943653335046),(1800,6913007703),(1801,10330361342607443001351),(1803,14094452012776959098974),(1804,1135007722552606844),(1805,138553297830043),(1806,855786744209129614),(1807,24696938593),(1808,1121523864993980569),(1809,12544240880419607060505),(1810,1026941673467609241),(1811,69521425878530695246373014),(1812,14094924861596077187166),(1813,1107986125593870486),(1814,227056332455986),(1815,115460385735011465050636398),(1816,1139530566855147724),(1817,855784546528149649),(1818,59847953106111429574983815),(1819,210013029638203),(1820,262474119626695511910847709250),(1821,1783483730447704105),(1822,119688268305299409180672066),(1823,1035923583082487951),(1824,139104865665109),(1825,229255355867172),(1826,13208364209364596613161),(1827,9076870067984168173734),(1828,15237573608719084118071),(1829,6936799510801269084695825272184836),(1830,1540278906819895303),(1831,981897982156111924),(1832,855784545655709831),(1833,8412706181894996656152),(1834,71939609662750368669941926),(1835,210013231112254),(1836,855776848805879963),(1837,105015642783906),(1838,981897982156013608),(1839,8560320671284534255752),(1840,140749770662050),(1841,6715425574331791884309),(1842,1387176309222187044),(1843,32040297805993102333558828),(1844,810731502253547541),(1845,13023815693936053395461),(1846,1603338098971279396),(1847,8412526029114077519893),(1848,70126110063690805182537894),(1849,1603350193599184932),(1850,84122639843424),(1851,9334908288042517389459),(1852,8117351107838478549137),(1853,125906363785385),(1854,945861454095721041457677320244),(1855,15089819494548301324294),(1856,1657381293090275375),(1857,10847144917140509089798),(1858,609133602681357510002217107588),(1859,5387052824449413554269),(1860,139102583701558),(1861,7464194160325460987491691713216556),(1862,126045569787484474801012786),(1864,1531274456545263635),(1865,516145),(1870,563006582968270886),(1871,9335097462319832473769),(1872,1139547607204700322),(1873,136349105725449),(1874,1116980129031184516),(1876,1116971878934913049),(1878,8412404431376664789092),(1879,11474266673745844420628),(1880,77682671366166519336960136),(1884,8560320698773935521924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652660 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260c106852f1101 0x341b583c71006 0x375a106ca5906de 0xb0415f8e3b00ca) (w 0x6f46d68a27043e 0x260c4a7853880cb 0x341b583c71006 0x14e6106820106de)) (q (w 0x1e431789cb1491 0x179c30983549397 0x16dc12982e904ce 0x1c3a52cc2c918be) (w 0x272c3824ac19936 0x1ba429c8a590e9e 0xdb40f1820d0402 0x2ec3918339079a))) (q (q (w 0x200c4c1894f0e06 0xdbc006836b078e 0x14e6284830c841b 0x6c2106c20d0672) (w 0x83438f88810a5e 0x253c38180bb0e46 0xdbc401836b1306 0x1ba20d8c00d078e)) (q (w 0x220422e852f154e 0x260c4a781b10e9e 0x1c8c401836f06d6 0xf341e383c10176) (w 0x377c3e941b1801a 0xaa45eb420d801a 0x6c03c842d033a 0x368405d87231696)))) (q (q (q (w 0x341e683c1078e 0x253e3e9820d0dd2 0x253c38f82c9079d 0x6c44018339041a) (w 0x1c1446f8702841b 0xda41b785c913e6 0x341e086130e1e 0x1df414f8816879f)) (q (w 0x11d425d8af906a6 0xba40da83cf0ade 0x1d7c309870f1d0e 0xdac1b785b70baa) (w 0x1c84401833906da 0xf041e38da10362 0x205e106800d079a 0x1cd426d88690dd1))) (q (q (w 0x1de43bd86ad11c6 0x174425d8af90f02 0x341b6836b08ea 0x6c4390856f1006) (w 0x279c38144db8bae 0x3a1c26d85c913e6 0xda41b786130e1e 0xf1c6d081b10e42)) (q (w 0x83400683cd0782 0x205c15d81d90e3e 0x12ac4f341d99102 0x31443bb86e8841b) (w 0xb5412485fd0ad2 0x184c57c85d50b6e 0xdbc25d8df10e1e 0x6c4390880306da))))) (q (q (q (q (w 0xf341e3875f03b2 0x246c38f800d0782 0x14c430989f289b7 0x5ac4fb456998a2) (w 0x195c293844101a2 0x1a1c344868314b6 0x328c4f781c10386 0x15a438184e706ee)) (q (w 0x7c421680f10dd2 0x368417f870503d6 0x266426d847f0212 0xd7c373836f11e6) (w 0x200c1b6836b06d2 0xf1c3af81b10e42 0xcec00683c1079a 0x1d3c38f82bd067a))) (q (q (w 0x136e05d872303b2 0x1d1c2b4cd711b3d 0x15bc19c8da1102f 0xf341e381b10e42) (w 0x136e26d800d0782 0x1aa435687370d99 0x21a603c895c8d9b 0xdac23f81090e0a)) (q (w 0x1d6c60e48df86da 0x10b45e681dd0b16 0xc341078705048a 0x1d1c46f84d30276) (w 0xda41b786490d9e 0xf341e083c71b42 0x1d6e3a78213001a 0x1d6c3c381e30a71)))) (q (q (q (w 0x200c05d87230672 0x7640d887210ade 0x184c18340bb89b6 0x37c40f1870f061e) (w 0x205c48d878707a2 0x200c19c80bb0dd2 0x36840d887210ade 0xf041e3875f09b6)) (q (w 0x136c350800d079a 0x341b6836b1006 0x260466c801a8177 0xb3c0788a290dd2) (w 0xd1c32a82f70e9e 0x12ec26987230e0a 0x142423d847f0902 0xf1c2dd836d06d6))) (q (q (w 0xf1c6d0800d079a 0x6c600683c1079a 0x1ba20ecc8d91581 0x2d1c29887211bb2) (w 0x3a1c2e88ad1183a 0x23f464d870f0bae 0x7643c087790d5a 0xdb41b5847b0212)) (q (w 0x6c438f85bb0176 0xf341e083c71b42 0x184c38741d9801a 0x137400d8e871696) (w 0x14ac067430798ee 0x183c39086e91306 0xc1c388891b12f6 0x2ec22e836b06de)))))) (q (q (q (q (q (w 0x10b424087230b76 0xf041e38da103b2 0x6a2183c00d079a 0x246c4bd88e11cae) (w 0x6a638987111286 0x1c3c0c7861312ed 0x6c25084ab02fe 0x43c0d48c7709ba)) (q (w 0x1b9c35689150cfe 0x3407882bd085a 0x260c2958c1c8037 0x25ec4708721108e) (w 0x3c400d86f50f02 0x1c14183874f020e 0x134c0ec84810e46 0x16ec05d836b06de))) (q (q (w 0xf1c6d081b10e3e 0x6e00683cd0782 0x1e0446f860f0dd1 0x245435586ad0ca2) (w 0x1c8c09f83070e9e 0x11fc74281090902 0x2ec1b6836b0036 0x340d8871f0b76)) (q (w 0x110403382168037 0x194422a845b02a2 0x1a9435584d71286 0x4fe078891511f6) (w 0x12ac19383cf06ad 0x341e6870f0bce 0x25f41ae41a98e0a 0x184c2f181d986ae)))) (q (q (q (w 0x16dc17481b50352 0x342dd836d06de 0x184c59d826a8353 0x9a40c04307801a) (w 0xd741ab89290312 0x1c844c787028313 0xda41b7898313e6 0x341e083c706d6)) (q (w 0x17240c442698e1e 0x1c3c25c84ab04d2 0x36842168705060e 0x341e683c1078e) (w 0x4fc3a781a90b5e 0x1f4c08487230e0a 0x131423f8e850f92 0x368400d84bb097e))) (q (q (w 0x1b9c2dd81b10e3e 0xf341e3836d06d6 0x220405d800d0782 0x2ee25584dc8037) (w 0xc9419881c11cc9 0x6262978982827f 0x311437380070e09 0xf341e083c70036)) (q (w 0x33120d4c2d7001a 0x6c663085e7049e 0x9a612783271989 0x6c71881a90361) (w 0x16dc1e383c1079a 0x341b685bd0592 0x32ec60e41b186de 0x94a183c54d0a9e))))) (q (q (q (q (w 0x6c44c185e70a56 0xdbc2de82c90b6e 0x38c40d4836d06d6 0xf1c1e083cd0036) (w 0x2b0c42341b1801a 0x36a2193c43d15e6 0x129c2578e3d1ba6 0xe2c4628a3686db)) (q (w 0x6fc0dc859d06da 0x2ab43958e7309e2 0x1bac37886ad11d6 0x392a0dfc3770dea) (w 0x1b3c47188eb182e 0xe2c20f8a7f0da2 0x389469d436d887a 0xd7c4758e4d1cfe))) (q (q (w 0x39443d43cf887a 0x12840df845707a3 0x10f41af86e70d7e 0x14ac38183770e3e) (w 0xdac1b785b914c2 0xc1c0d486e90362 0x1c141b48e310e1e 0xf041e3801b188a)) (q (w 0xef20dfc00d079a 0x1284257836d079e 0x1cb44c8845308ae 0x16542ec84f10e4a) (w 0x14ac3818377037e 0xdbc2dc830714c2 0xdac1b4835f0dce 0x10f40d486e905ae)))) (q (q (q (w 0x6c718870f188a 0x341e383c1079a 0x6fe0d8871f0e0a 0x38c438784ab1b41) (w 0xf1c1e0801b0e0a 0x2c0a183c00d079a 0x45c08a82170daa 0x2c4426484c7087a)) (q (w 0xe3c0f583070d5e 0x6c438f81bf0e42 0x1b9c0d486e90e0a 0xf1c00d8c4506be) (w 0x45600683cd0782 0x45e1388b210a05 0xf1c00d8d1d1889 0x1d1400683cd0782))) (q (q (w 0x10b419b8cde8353 0x13dc16e8c308363 0x250c47188fd108e 0x36f46d041bf86ee) (w 0xc1c0c486e8860f 0x4543a7836b06de 0x1c3c0d487210b72 0xf0400d8c4500d6)) (q (w 0x45600683cd078e 0x45460e852b13e5 0xda41b781a90e42 0xf1c00d8c4500d6) (w 0x6e00683cd0782 0x1c1208ac26716e1 0x119a00dc8810036 0x110c72441898b2e))))))) (q (q (q (q (q (q (w 0x165c2ca8b268353 0x4ac38d43078be2 0x21438d41218242 0x39c30d435f80fe) (w 0x10f40d788e886d7 0x16642cf8ae6835f 0x30e21b6ca5705ca 0x2f8a1b7c65919de)) (q (w 0x25021e0c0e7037a 0x26aa1e3c94311c6 0x2b1c11143cd80fa 0xf3e25684e28447) (w 0x2b6a233c1eb15bd 0x102c05e44d3857a 0x107431444db818e 0x2d240a945098982))) (q (q (w 0x160229cc06703e2 0xb3c12b460f848a 0x2b1c31746299c56 0x36c0bd465980f2) (w 0x125c0bb40db81a6 0x1a861978512892f 0xe0236ac039122d 0x13ac5e546e787aa)) (q (w 0x274c1448e348dd3 0xb9a144c0a113aa 0x11ea38fc25d04b6 0x373c4d747218246) (w 0x16e44c185810126 0x233c57147238826 0x2d4c234474f89c2 0x11a608988eb18ae)))) (q (q (q (w 0x1ca4278859b0d7d 0x175c35fcad10eda 0x1d242ca868a8eb7 0x1a2e2a7858b1246) (w 0x1f323e4cd371095 0x212c3f686131bbe 0x200e24083028fa7 0x11bc62d8b1d01b9)) (q (w 0x237e09d87cc918b 0x2c1409c81331d09 0x29140348398922f 0x368a4a0c42d14fe) (w 0x210450d8b330942 0x2baa4a7c8e31286 0x14a40f185858b0a 0x16ec4a7854d1aa6))) (q (q (w 0x1b4436c867d1992 0x31c43d68079148a 0x1f2441e884b0c26 0x393c1cd87d31036) (w 0x15343018701096e 0x1e452286d1129e 0x206c3098c710f5a 0x1f2441e883b0fa6)) (q (w 0x20ec5398cc91096 0x33443c647019992 0x367c2fe82a90bc6 0x28fc4a787510a9a) (w 0x20ec5048a730da2 0x184c63887ad0fda 0x206c3e4883d1096 0x1c042b6842d0fa6))))) (q (q (q (q (w 0x1c0642586131996 0x1e1c0e3866718d5 0x20d40f58845106e 0x31241bc837312ae) (w 0x1d1c3a5867d13be 0x15342b0858b0ea6 0x1eb403c84ed1086 0x206c3e4883d18e2)) (q (w 0x1c043f9883b0fa6 0x1fb44258613085a 0x1ab439a8a12838f 0x1e043bd81eb129f) (w 0xce41a3860b106a 0x17f42ea87cd06ae 0x1c0442187f3038e 0x1f4c40d884b0c26))) (q (q (w 0x16ec29a8aaa838f 0x212c3e4883d0fa6 0x71e41f81c70e02 0x932380c2b103c1) (w 0x20ba126c51103c6 0xfe426547c98822 0x1ca4249892a8fa7 0x139c3b3876d1332)) (q (w 0x14041f482848927 0x39f2142c1d309fe 0x137442087111236 0x71c2eb84ab048e) (w 0x39f442043e9885a 0x1c4447e891b15a2 0x1bc1da45018e26 0x24ae5868510905f)))) (q (q (q (w 0x246c57c4957952e 0x175c280495d8e22 0x23fc26e4501838e 0x10cc63c48ff8956) (w 0x38f24c7c19d12be 0xb0c28949ab9bee 0x26be0da8a888587 0x272e19d833d1785)) (q (w 0x1404647460d8c1a 0x274e255883a8a03 0x153412a49e7838e 0x1dea509c923048a) (w 0x253e3058781129e 0x12fc26286ed139d 0x253c19e833b106e 0x7ac28081c70bae))) (q (q (w 0x20f24e7c1c713a6 0x273c4244a1b9986 0x13d627a8884939f 0x273e28387f3139d) (w 0x153c2788a731075 0x86a514c841038e 0x1dbc5688aaf1682 0x1cac356867d0e92)) (q (w 0x20dc514872f11c6 0x21042a785d7108a 0x27fa10dc575038e 0x34924ffc1b9054e) (w 0x280e2eb86071406 0xbec35283371075 0x20dc10d859d1406 0x27fc2bb8575108a)))))) (q (q (q (q (q (w 0x71c420854f085a 0x129425f89008437 0x21042a785d70436 0x210c5a3842d038e) (w 0x20ea10dc849139e 0x71c5a388410362 0xe2442489cf1086 0x12ec2618aec93ff)) (q (w 0x280c123883a9407 0x78c4ff85290b62 0x21042dc856d0436 0x71c4e78843168e) (w 0x153c0e3421b9092 0xf124ffcb471082 0x210c10d89ff13ce 0x21240e385d7139e))) (q (q (w 0xd1c09d822c8437 0x1362116c4bb0f9a 0xfa441d43c58b7a 0x1fcc6c18df089b3) (w 0x11ec1c485151086 0xc342da81e30ba2 0x237c3e6834705ee 0x20d42de81c7045a)) (q (w 0x212210dc8490436 0x86c41e84c309b2 0x8b61228e708437 0x12ac56884931245) (w 0x1fcc41d854f0bae 0x71c42083031086 0x145610d881b1092 0x210c3f985bb1435)))) (q (q (q (w 0x14542988b470ba2 0x86c40d8849038e 0x6ce0d983068437 0xee228ac54b11b1) (w 0xee60e385d70df6 0x31241bc88dd042d 0x1ab433e89df0cfe 0x199c1dc87810ef6)) (q (w 0x15542ab8c6b1a4a 0x20dc56885f11082 0x1e421685d7108a 0x131425f81c70956) (w 0x1bb4491454b87d2 0xee419d833d0c0e 0x1db448d89df1412 0x12fc262854b0ece))) (q (q (w 0x175c41b84ab07d2 0xfa640d842d038e 0x248a2a5c2a70b25 0x20ec26c84ab0c0e) (w 0x20dc37685d7085a 0xcec42481c7067a 0x129425f85008fe7 0x21e2280c849038e)) (q (w 0x274c26e481b8716 0x13144a6877f128e 0x21240e385750842 0x20dc28087f2906f) (w 0x130c08985148a03 0xee456888408fe7 0x1bac4c8891b0ee2 0x314a41bc1c70bae))))) (q (q (q (q (w 0x293456888438b36 0x21064208a730a9e 0x24a404a81cd04e5 0x15343c68755056e) (w 0x23f44a385f11262 0x21041dc87790efe 0x1f3424087ad07d2 0x175c3f680cd107a)) (q (w 0x86c41d84ab106e 0x86e4248501038e 0xc3423f80931c4d 0xf141a3813b0b6a) (w 0x16f426c84bb0f9a 0x86e424821b106a 0x86c41e84c309b1 0xefc4c1421b9092))) (q (q (w 0x86e10d883e8773 0x138a071c2d301c5 0x170c23f43e99876 0x19c52d44d98276) (w 0x170c649450180de 0x110428982fe8f1b 0xe3410b47ad8b3e 0xc2423f47cd8726)) (q (w 0xe2428547ed8b6a 0x20d621d859b08ea 0x1d5a41bc3bf1349 0xdcc56247579962) (w 0x2fe03d80be9077 0xeb41da80450731 0x131420e84dc907f 0x21063c38710883b)))) (q (q (q (w 0x1c0611d87010471 0x2116275852d1b6d 0xc4a424c3a11a21 0x21e62e182d1026a) (w 0x11e41c484bb13c9 0x339c3a448dd88f6 0x26964b4858a91bf 0x2ee24e7c1870179)) (q (w 0x1dc0cf49d394fa 0x238c47e8c3093cb 0x27fe14c858093cf 0x237e2b788df0b19) (w 0x280e275852d1d3d 0xde01b83eb0709 0x250c1bb854f13a1 0x3b41b549d191c6))) (q (q (w 0x2826094816286d7 0x286e68d8c8d08f5 0x28a65dc83431c39 0x27ba386c70d0321) (w 0x111c4c64a378b36 0x40148e0e931b 0x1a0433586c30702 0xf242c04a4d8d0a)) (q (w 0x75c2b14a578bce 0x1bce3798e5a8ac7 0x1704105830f001a 0x1bcc5c145c18592) (w 0x21b400d4a59801a 0x26e42e08a5901a6 0x41400d45c18592 0x1ac3db486d81fa)))))))) (q (q (q (q (q (q (q (w 0x1ac4124a598f6a 0x39044494a739046 0xfc41f58cba94fb 0x2c7412785e687d7) (w 0xefc1e184d087e3 0x2a9e0928dca9513 0x76c17582cd0035 0x3a0c17f4aab85e2)) (q (w 0x5bc0cb4ac185fa 0x2b162de8c9a9587 0x482563c61318e1 0xd144c54121825e) (w 0xbde2de82f69317 0x39da4a4c13b1291 0x11243904ad78686 0x1d0e29e87428e43))) (q (q (w 0x234a48bc5bf122d 0xb3c134412b8256 0x14261c5850884d3 0x1eca1e3c377078d) (w 0x102c4cb47b388c6 0x14e6087853891a7 0x191a231c46319d1 0xd943d646478452)) (q (w 0x1416109850486cb 0x2f623d6c3f91a49 0x3c00d49979cb6 0x2b7e0b8816d15b7) (w 0x2b867168e390dc1 0x13ac6ae81d11d71 0x176424585f495cf 0x51c4ed84648917)))) (q (q (q (w 0x15bc57c8b570ef6 0x43c73f4aed8986 0x2242578c15502a6 0x1bc03386251cfe) (w 0x96c279489195e2 0x1bbc3b687290b26 0x1d1212dc59b0ede 0xbf2578c123025a)) (q (w 0xbc218ec31d0636 0x2de44534b038206 0x24a404a8180961b 0x1f9c3d684649623) (w 0x44c47988eb19e2 0x1d0e3a1858a8f5b 0x15fa58acced0995 0xe740cc84190532))) (q (q (w 0x1ac446439d8272 0x1b9c1d8457f9136 0x32ec45c46e78766 0x10f449a8c369643) (w 0x2c9e17b87e4926b 0x253a599cc271bbd 0x21a259dc1eb0ade 0x243e21e8c37121e)) (q (w 0x261c37a859d15a9 0x292607881bd1492 0x2b564a188e3160d 0x254a583c9051305) (w 0x42459347f18fe2 0x227e4cc889e964f 0x12e259ec19d0f45 0x2d260c08193092a))))) (q (q (q (q (w 0x2752098c13105ed 0x2ac14c890500ba 0x2b32055cb1d081e 0x260c53083bf0012) (w 0x2d4e05589d589d6 0x11742958cc909d6 0x1f9446585b905e6 0x12e40bf4b67915e)) (q (w 0x149a5b6c3bf0792 0x254c6998b9f01ea 0x220c4638bab085a 0x22e445784c3087a) (w 0x23045b388b9037a 0x10f445784c30e16 0x384442582bd1066 0x10b45cf40f5915e))) (q (q (w 0xce41298cd88e17 0x44c4c787f70f46 0x10f438547f78f8a 0x212e45784c31172) (w 0x130c42588130fed 0x3d441988af1032 0x275405587e48fef 0x14ac2dc82f308ba)) (q (w 0x232c3fb8cc909d6 0x23c23fbc8af1182 0x22bc425c1130986 0x2a525b3c7f71066) (w 0x1b3c080815d00c6 0x22bc084838f164a 0x1f1441987f703d6 0x20ca07ac0f516ce)))) (q (q (q (w 0x130c3fb80f511e2 0x28ac09840f5915e 0x232c0e382c90fca 0x22bc41986b10263) (w 0x2c9a0e3c0f510c2 0x1f941a381c71c66 0x26043d188cb1032 0x4c445784c301e2)) (q (w 0x4c641980f510c2 0x82c1cf85810f4d 0x172470888c118b6 0x32e4387807b02c6) (w 0x20642d982d1109e 0x3d443088cb0b7a 0xf9c59041c7915e 0x128425c83ed0e16))) (q (q (w 0x3e40bd818502e6 0x2545ca870f041e 0xc4c1a282b51972 0x10f40e383111c56) (w 0x3d443088cb0b7a 0x5720b9c8af0986 0x71e00580f90116 0x1ba445c8ba30309)) (q (w 0xbc0158e111182 0x10f407f815d0062 0xd1645784c31196 0x38620e3c1c70e1d) (w 0x218470888c10416 0x71a358c8af01ea 0x22bc3d18433068a 0x21845bb81730d62)))))) (q (q (q (q (q (w 0x3d609887c501ea 0x285a098c1bb0c49 0x5ce757890b08c2 0x156463805501e9) (w 0x1c3a07aca890331 0x85a0e3c08100f6 0x116c22a843f0882 0x1ac616489b4868b)) (q (w 0x228c4658481075d 0x228c55c889500aa 0x22121d7c89500aa 0xddc22d884707be) (w 0x13b406788968e17 0x161c27a4819907a 0x292440c44f58b36 0x187673f861c8b0f))) (q (q (w 0x2ada29dc2010a75 0xd061a08e5b12c2 0xf3a40cc07911a1 0x130425e83bd1782) (w 0x10b45b743cf9b8a 0x15cc0f3850c907b 0x153c0098bc08ae7 0x23c61c58c3291a3)) (q (w 0x6d457e8bf70dd1 0x27e41108bed03c6 0x11e2485c07913be 0x22424dac1090876) (w 0xcdc38949f98ca6 0xfbc0bd4a179472 0x2a2618a8e0487df 0x2a561df83c90971)))) (q (q (q (w 0x1442485c90b0e95 0x17c2288c27704f6 0xf6625684dd07b2 0x299a55bc5570a95) (w 0x97c24e4ab9821e 0x336212fc58b0b22 0xbaa24ec17b02de 0xd5a590c2cd01f6)) (q (w 0xf6c53b4b258c26 0x24a40eb82f094ef 0x2dc60928eac96cf 0x5b412b82890e05) (w 0x2dc4403819102de 0x201c4944289812a 0x133c2668c1c96ef 0x16c46980c49707))) (q (q (w 0x77a02dc703009e 0x77e0728e6f0802 0x12ac40381131616 0x10060a2806b1172) (w 0x28a20efc80703bd 0x2c2c08483530172 0x254403834b0976 0x229403588b90956)) (q (w 0x25c5c188991116 0x100442b814503be 0x25c4528b831132 0x254048888b0976) (w 0x5b403d87028173 0x25c5c181910512 0x24405c87bb16e2 0x126407c80e283bf))))) (q (q (q (q (w 0x63460e82570e06 0x201c05280a30142 0x1eec5b88097012a 0x77a05cc0910172) (w 0x25440380b91252 0x2ee402d8c1c8173 0x2b0c0cc817102da 0x2e40488097032e)) (q (w 0x16e40380951252 0x1c0c2f282d316b1 0x28c0508c1d04ae 0x201c494805b014a) (w 0x16e0488097012a 0x25fc54c89af12c9 0x25ba05cc6a511e6 0x30fc22d828114ee))) (q (q (w 0x246c4c887730c16 0x175c34b869f0c62 0xa42a68a5081c7 0x25940da890704e6) (w 0xbf450a810f01c6 0xaf452e832f0172 0xad41a388570bae 0x128425a88b9114a)) (q (w 0x32402d886f1166 0x3e43dd80e50672 0x122444580fd0436 0x30745bb8b1104b2) (w 0x38e052816d100e 0x251c0b8c41d0689 0x2594087869f1322 0x9cc05c81b5122a)))) (q (q (q (w 0xd1c5dc83ed10ae 0x12ac49483431622 0xce402d88071166 0x2ef445c40b98436) (w 0x1eec07188a50172 0x39407c80fd1116 0x16c0bd816d00b6 0x1ac44c40e382da)) (q (w 0x64c02d8b831692 0x2e445c41df9116 0x3940ef84b7114a 0x2c44445805b02f6) (w 0x5ec07c80fd0f76 0x5b402d880701c6 0x349205cc05b01b6 0x1372071c8e1199a))) (q (q (w 0x1ab44a38d7d1bde 0x215c07187810efe 0x22cc21f88b705ee 0x77e52e833110de) (w 0x11544a18713191d 0xadc18c882903be 0x229445c83531772 0x307444583d3096e)) (q (w 0x39406b84bb014a 0x64425084950436 0x60448f817b032a 0x201c0b680b901b6) (w 0x1ec73740b980b6 0x250c5148455017a 0x134426e81390e26 0x16c40384ab085a))))))) (q (q (q (q (q (q (w 0xefc16b84bb0142 0x2e438188a50786 0x250c2c186ca81b7 0x77e2558455151e) (w 0x39bc05f84070869 0x229444c8d7903be 0x1c0c02d80db1706 0x175c16b84bb0172)) (q (w 0x2264255825083bf 0x251c06d8b83114a 0x61206dc1df0efe 0x274c50e41df820e) (w 0x201c0ef828180f6 0x133c16b80a100b6 0x2e43818b83096e 0x16c40382808513))) (q (q (w 0x2e0c25b84cf0142 0x2e0c25b805b03be 0x36c45c806b1132 0x36e05c870305ae) (w 0x36c21e82891131 0x394666834483bf 0x1c440c289431236 0x12ec21684dd0e26)) (q (w 0xfc02d88b30956 0x2e438180db114a 0x30a0efc1df1172 0x4e40ef83e31452) (w 0x36c21e88991706 0x1c0c050805b100e 0x24a456140db8172 0x6a0efcbb9056a)))) (q (q (q (w 0x2ce457c42819092 0xad616282c28513 0xb0e64d8613089d 0x228c162c0551129) (w 0xf8e25584548633 0x32ca200c0f112e5 0x352a203c0f10956 0x842227c2df1376)) (q (w 0x9e414342118522 0xcf413f857b03de 0xc7413e864c84f3 0xcd213fc2ff05fa) (w 0x2eec35a8c6b185a 0x11541ed802904fe 0x98416e82bd08ae 0xa46653801a850f))) (q (q (w 0x10560ca84150321 0x4d609e81350035 0x2c0a244c3af0f89 0x1ac3ea41d583aa) (w 0x251421e8898892b 0x1266255842d048e 0x9042a783771309 0x90644b88a5104e)) (q (w 0x30142c084170449 0x160448644d1848a 0x26322f2c2450b07 0x76c12a46cb85aa) (w 0x27cc2b5838509fe 0x9141048905077e 0x13ac48685210a3e 0x234e02e81988413))))) (q (q (q (q (w 0x398a483c52b15cd 0x18c6e78a5f0902 0x93c0fe83890d66 0x12ac2dc85811306) (w 0xe141df8371085a 0x218442a87a7120e 0x318c4288b47050a 0x66248fc52b09d6)) (q (w 0xa6c3e7885308de 0x260c4ff84bb0986 0x15341df89010b02 0x247c65d89f30bae) (w 0x16e442884ab085a 0x1e9c6318861168e 0x247e29584eb10aa 0x116a455c0ed1155))) (q (q (w 0xefc2c049739416 0x95401e8245070a 0x6643e7403d89fa 0x11bc58e89ff0536) (w 0x16e44ea8ae908da 0x13ac42a87a718c6 0x247c5a384810a56 0x35e42a4877e89fb)) (q (w 0x318c43084fd10a6 0x13ac42a87a70ada 0x2c6c52244fd8a56 0x13ac3d3856d085a) (w 0x1df44ef86ef0a56 0x12ac42845498ef6 0x2154631886109fa 0x82c69e8cc089fb)))) (q (q (q (w 0x261648c87b4923f 0x952316cabf0c59 0x102421a456b8ad6 0x18c44a18aa28813) (w 0x18b24d7c7530e92 0x8046b18d2f118a 0x2312505c52b09d6 0x3c437b4a51992a)) (q (w 0x297e48f89048def 0x2bf448f88c51209 0x2d1c103857d0532 0x81e29584eb0f4e) (w 0x2d1a06cc0d916d9 0x60a48fc145090a 0x370c1e2800b02ee 0x247c3f68acd006e))) (q (q (w 0x15ac4f984b90492 0xefc1e484130a4a 0x16e41038581163a 0x14ac27587a70b82) (w 0x60e27e8ccb0c26 0x14ac71083c50f49 0x112c07080d8840f 0x92452b85b7040e)) (q (w 0x16041df83c90ad6 0x282c2e085b916f6 0x332c30984eb0f4e 0x2458340d98a56) (w 0x27cc13781dd077e 0x13ac2dc8cbb0dd2 0xc240ae40e18a56 0x15ac1228b1d0a4a)))))) (q (q (q (q (q (w 0x16e41c1803b0062 0x14ac27587a70b82 0xee5058ccb0c26 0x1d841df8c5b0b01) (w 0x1214070803b159a 0x282c5a3800d0b82 0x332c30984eb0f4e 0x1fb201dc0d90a56)) (q (w 0x294429289830826 0x282c0c180d90076 0x13ac2dc87a7168e 0x61201dc4fd0a56) (w 0xefc1e48dc30972 0x297c4c140d9806e 0x13ac2dc80d913fe 0x60e66586130a56))) (q (q (w 0x39d44828a950309 0x60c290851f0416 0x1ee424080e1006e 0x170429584eb0b72) (w 0x3866658613168e 0xf2c0c24183923e 0x87c22d81b50942 0x1b64368867d1286)) (q (w 0xe2446283b103c6 0xdc45a3888909d6 0x260a103c52b006e 0x13ac2dc820701b2) (w 0x3c441380790c26 0x38429581831112 0x36666585c10436 0xefc6c8846f1305)))) (q (q (q (w 0x32ec37489f304de 0x332c309818301b2 0x13ac2dc800d168e 0x1ac44b40d98a56) (w 0xec06c84fc81c3 0x18b201dc4fd1416 0xc342d9876508de 0x341c10085b9061e)) (q (w 0x16e404f40d98a5e 0x14bc1948201001a 0x60e13680c2813f 0x34c0c181fb03c1) (w 0x8ec027808919c6 0x3404f8daf046a 0x27fc20b8c050402 0x2c743b285b3081a))) (q (q (w 0x14bc01d80d90532 0x34e0ac853a809f 0x1d942d9840d009e 0x14bc6838299163a) (w 0x60c4cb404f81b2 0x34c04f8235175e 0x10442028201001a 0x14bc683846f120a)) (q (w 0x262406e890900ba 0x13e2978201009e 0x1b4414f81a70479 0x12ac19b8b6f036a) (w 0x21442168c1506ee 0xec42b852f0a9e 0x13e027885510c2 0x3b400b86d11489))))) (q (q (q (q (w 0x50a00bc06f06f6 0x13a02ec4ab087a 0x10ec23a404f98ce 0x91c0a183890976) (w 0x381204fc4ab0362 0x2a5a069c2a91022 0x1b443178b4f0096 0x3660de80790cea)) (q (w 0x215206ec0771449 0x12845a14159819e 0x2f3410d86d1176e 0x215453a842d1492) (w 0xec42b881d0c26 0x86c22e81588307 0x21520acc8571492 0x564429843d163e))) (q (q (w 0x60c4308857103a 0x1520acc03b009e 0xec42b806b00ba 0x2b1c430418390aa) (w 0x214c2408855013e 0x16e40ac87af0306 0x21220acc03b10ae 0x259c6bc41838272)) (q (w 0x5660ac8850834f 0x3ec0908b750035 0x221a07dc2c90206 0x29cc44c8a591492) (w 0x6c09b8b748403 0x81e1648a2b12ea 0x1fe2136c1350501 0x9be09a826d05a2)))) (q (q (q (w 0x1b7a140c8f113d5 0x39c0a485010a12 0xc260348a248293 0x4243a7809d0c55) (w 0x285a194c07911ba 0x13643e5437b8956 0x2c7c25d83890876 0x208c41482470362)) (q (w 0x184c6da41b19066 0x11ea0d8c1b10f96 0xe0e18685b50126 0x564027803b0361) (w 0x1c8404988788363 0x82c4ce43b18b72 0x210a105c26d0036 0x12ac1838b1f06ee))) (q (q (w 0x10163dd826d8a9e 0x4bc1d88b450415 0xe0a1d8c1590902 0x4ec2dc83c5068e) (w 0x82c224826e8707 0x5641c187a48417 0x2e841aa426f8762 0x184c1e283470b5e)) (q (w 0x9bc6c684050f8a 0xec43d2813b0e7a 0x9be22e81590076 0x3c452489810d79) (w 0x31dc66887928763 0x1e410f867b128e 0x17241d8888b037a 0x1fb425d84cf1306))))))))) (q (q (q (q (q (q (q (q (w 0x16cc18681e30126 0x19541e283470436 0x346c882490b72 0xbac5ba886c8127) (w 0x24c3ea43b18592 0x29241d8821a881b 0x5640d8826f081a 0x9bc04987db0076)) (q (w 0x24e0ac81b10076 0x1f921d8c3830fb5 0x326c1c183b1013e 0x24c1c187d50b72) (w 0x86a049c03b02b2 0x29243ea4383819e 0x9dc02587d08763 0x1e431586590446))) (q (q (w 0x86a111c1bd085a 0x4ec09a8a2b0762 0x6c413781590126 0xec049813b0fb6) (w 0x24cc526409382b2 0x19e4556871d0dee 0x193c32984bd1286 0x1e443a785090c96)) (q (w 0xd4a0d8c07915c6 0x9be1a384a113a6 0x1c743298db90939 0x1e6402d826f1b12) (w 0x3428381b1033a 0xd1c03c88b310de 0x5146b688b90fb6 0xec0498899085a)))) (q (q (q (w 0xc54575405b82b2 0x1e645cb819d148e 0x9240f184c319b2 0x16c0848d91061a) (w 0x3444c87db068e 0x16e01d809302b2 0x28fc60c80130501 0x19d433d88e311fa)) (q (w 0x444311866f1c1e 0x141c4438079021a 0x17a46a78a490126 0x153c00b842d0076) (w 0x24c44341b1837a 0x23b4231426f9492 0x135c00980e70502 0x238c47e887d17d6))) (q (q (w 0x10b40de80d90446 0xcc42a7801700f2 0x3062009c763065e 0x9bc0098ddd11ca) (w 0x141c2f48d4f0362 0x4e21681bd0076 0x2a5c073804b03ed 0x54465a862f00e2)) (q (w 0x1cb4329867d147e 0x19ca06cc0790e5e 0xdac3358e0f1a1e 0x1e40de8a970722) (w 0x6c607680d9118e 0x3b40d88d0f0d9d 0x277206cc0d9118e 0x19e417180650576))))) (q (q (q (q (w 0x544325864f12fe 0x231c3f2834701b2 0x5142838d6d1a9e 0x221c03c842d037a) (w 0x4c52481590b72 0x19601d809300b6 0x87426187190cf5 0x221c6b687e5068e)) (q (w 0x42403c8145028e 0x36b40f1869881b3 0x2c9c1a382bb061a 0x1e40a28d6d0fca) (w 0x36d43eb41b18212 0x3640d888a30c26 0x10b40de815900ca 0x24c02d80131492))) (q (q (w 0x16e03589848027 0x213c14f80dd0f29 0x166c3f8406586ba 0x184c03240d9930e) (w 0x36f41bb831900d6 0x15d46094065837a 0x1a1c25684a50d2a 0x10b42eb87271202)) (q (w 0x3403289848363 0x7de2a9854a80cb 0x19210ec3471ca1 0x1960ac80930026) (w 0x9446998e8d0e25 0x12ac47f839105b2 0x10b421e82270932 0x88e2eb88990986)))) (q (q (q (w 0x22e41148507130a 0x4c032889900b6 0x4e04981590076 0x29cc419805d1045) (w 0xec0098829104a 0x331a009c093009e 0x16e451582eb19ba 0x161c3db405b8592)) (q (w 0x221c16482eb01f6 0x130c24c40659132 0x3940fa806b00aa 0x16c164806505d6) (w 0xec04980130436 0x1f62009c159009e 0x39d40af405b840e 0x196240812f0256))) (q (q (w 0x12bc1de841f1b4d 0x181422989131a66 0x19444b8241087a 0x39cc3968a3f1322) (w 0x6f4454886b06ee 0x16c10d88a5104e 0x1ee452488a480cb 0x209c02d821b00ca)) (q (w 0x38845a2820a80cb 0x29243dc8481025e 0x194457806b112e 0x16c10d8827114a) (w 0x4c01d81591112 0x29243e54013809e 0x13d201dc7d50fb6 0x2ab439583b500d2)))))) (q (q (q (q (q (w 0x6f406c404f86ee 0x12dc598405b86ee 0x386c0bd4065896a 0x36600586ca8127) (w 0x160453083bf1199 0x2aaa07dc4eb163a 0xc4313415990da 0x13ac5738d5d0642)) (q (w 0xab411a40318a56 0x345c73941f583fa 0x2a6a103c1bd1b5a 0x82e2a788e311fa) (w 0x23ac556836f13d5 0x1924327837511e6 0x142464881530f22 0x90608982f301ee))) (q (q (w 0x19bc0a788f51581 0xbcc07b86950292 0x19c0898509057a 0x13ac14289068293) (w 0xee4566426f8a5e 0x13ac66482850156 0x37b2140c52f0b72 0x96c07142d9864a)) (q (w 0xb643b3891b126e 0x15dc2ba87a709ca 0x129425681a70ada 0xbcc07b842d1202) (w 0x130c2eb8013057a 0xa04445825b8a9e 0x2224443821b111e 0x1f5463388950a5e)))) (q (q (q (w 0xab46aa8704862b 0x7ec4ba88d703fa 0x14bc40183150202 0x33400943158f6a) (w 0x28b21b7c3150643 0x2c7c1bb854f1086 0x12ac3eb82811132 0xc641b78c670632)) (q (w 0x1f62140c31518ce 0x341b7c8a91666 0xa061408897062a 0xbf417d80470c8d) (w 0x32dc3dd4047857a 0x1f1a17dc54d0a9e 0x8b21d8c5e305a6 0x8b658e8c9d0a3a))) (q (q (w 0x319c3e284050629 0xa6c0cc43158f72 0x27fc3d2846f08da 0x2b341df89830b02) (w 0xc542758cc9050a 0x319c3dc852f0b72 0x260a18ac2810606 0x11340df422d845a)) (q (w 0x6fe2a7820b13a2 0xa0614088030629 0x1f6218ac9bd1459 0x1164072815f0252) (w 0x254439484f10b36 0x22942a78a2d0eda 0x2d1c4528377168e 0x1016096801a8773))))) (q (q (q (q (w 0x2ca457880810f2d 0x81c072815f02ca 0x394c1bb854f057a 0xee425088a5104e) (w 0xee61408013168e 0x289c03486771c75 0xb7c45a85130c5e 0x3cc397867d0c62)) (q (w 0x153c10384f701d6 0xddc15e82f301ee 0xee43dc4207837a 0xee424087b88773) (w 0x50c2508e528773 0x22a400984ed040e 0x225c21e8281104e 0x2ac3ec42078772))) (q (q (w 0x13ac295820913aa 0xbcc2dc8207114a 0xee42f482810026 0x38444442079112) (w 0x81c45787b9158e 0xbf415a830081c3 0x2c12103c2f301ee 0x153c35f42b5880a)) (q (w 0x6c2180c5d706ee 0xcc435041b18986 0x2c121dcc2f301ee 0x1b4215ac2b50246) (w 0x208a202cc25078e 0x1de415e8dad066e 0xcde46c87810c62 0xe840c180511c8d)))) (q (q (q (w 0xcdc10d8ca90036 0x57c15a80e50976 0x340948a09168a 0xcde04f87d480a3) (w 0x16e419c89ff00a2 0x38400984810502 0x12042dc8336881b 0x12b447e82d88823)) (q (w 0x1d2429f8575094a 0x164c4968b6f12f2 0x112e216854f0bae 0x153c22584ab1079) (w 0xad425d815f053e 0x4a40288b45067a 0x10341a98c9d0822 0xa0417980f70b72))) (q (q (w 0x3840098481001a 0x10440948c0a80a3 0x120407080510736 0x1c4448d80e280a3) (w 0x13741e9843f0aae 0x12ec5c189451202 0x2d140af82b501ca 0x3dc25587db0252)) (q (w 0x22cc2eb800d05e6 0x384028888b085a 0x1460098481168e 0x4046548b5b0521) (w 0x4a45a242919362 0x5940e38b8e856b 0x57c4e18123144a 0x225402d8bab01ca))))))) (q (q (q (q (q (q (w 0x12045a388b9037a 0x20cc56383af0436 0x3841408ac700a2 0x9ac49c871080a3) (w 0x12dc19c84c304a2 0x332c6c583570942 0x363444a87fb0c26 0x326c18c41c781c2)) (q (w 0x71e02885b9038e 0x86c3ca81bd01b9 0x16bc2f18bb119a2 0xa7c6c584b704d6) (w 0xddc44c87ff06ba 0x1ac5398ccb1132 0xa040e383190c26 0x1dba06ec05101c2))) (q (q (w 0x1a2c18383ff009e 0x153c1bb8247163e 0x1f5a027c42d0956 0x14ac66489d50156) (w 0x16e4027889909d6 0x20942f4801305e6 0x144443889d0502 0xc8407041c781c2)) (q (w 0x153c26189e0848f 0xa0440982471116 0x38406e842d038e 0xcbc2a781b0848f) (w 0x223c41187630662 0xa0407082f301ee 0x38402e80dd0026 0x91c10d80dd038e)))) (q (q (q (w 0x6c4111888a8363 0x3dc28382470436 0x144070801305e6 0x30455941b181ba) (w 0x208c2a48c9d1c02 0x35e4207805907d6 0x2d844ea8acd019a 0x33242b684730012)) (q (w 0x71c0d884eb0a56 0xa0400982f30b72 0x3742f4805101c2 0x162c272860880a3) (w 0x1aa447186ef09e6 0x1443da40598d4a 0x1ac06687c48183 0x14407080130182))) (q (q (w 0x1efc02787b48183 0xa0402887ab01c2 0x3763098bb6809f 0x37410d8da300b5) (w 0x184c27682810f56 0x14402787b50f8a 0x1a424189408363 0x1b446d28a4507e6)) (q (w 0x3dc0de805b078e 0x12841bb87ab05e6 0x20045a587a4838f 0x38243d486d1148a) (w 0x6c425081c70436 0x1f1430987b506ee 0x3840098507009e 0x14406082810f56))))) (q (q (q (q (w 0x16e42be80fa809f 0x3ee295801305e6 0x1440278c630f75 0x153401e82fa8363) (w 0xa0421685d71246 0x33242b6852b09d6 0x384250804f0f76 0x71e02881b10f8a)) (q (w 0x5664ea83a102b1 0xbcc2dc81b1038e 0x3043db82810026 0x14402787bb0a56) (w 0x16e413281588363 0x566295801305e6 0x175c2558a131639 0x15b427587c513aa))) (q (q (w 0x3c14541c78f6a 0x3ec2ff855f0bc2 0x16e40e38613132a 0x144140801305e6) (w 0x384664852b09d6 0x10b406087b702b2 0x14402787bb0502 0xd12007c1b101c2)) (q (w 0x2684374404f83d2 0x306175821a80a3 0x86a070c05d0f25 0x183c12a41018202) (w 0x6c61bb882282b3 0x30a0e3c16d0335 0x88e64e85810536 0x91e4138cff112d)))) (q (q (q (w 0x225a00ac01515b5 0x27c419426593ea 0x117406788231052 0x2294067882884d7) (w 0x29cc02e87f68503 0x17641388231052 0x52103cbbb040d 0x153c3ad40158032)) (q (w 0x13c439585a08033 0xc1e1e889d085f7 0x1b4420f83fb0759 0x275c56643218e92) (w 0x2432104c4eb0412 0x1f1c1f885e7049e 0x6c56682cd0786 0x4c17989d509d6))) (q (q (w 0x15d442643d18b72 0xfee63586df07e3 0x29bc342803f18e9 0x21ec368832110da) (w 0x128425384af060e 0x209c1bb854f0032 0x22bc45288891152 0x3dc283845d04d6)) (q (w 0xc0c007801305e6 0x9ae2dc8b470586 0x3a412389ab0031 0xddc21e8a6301de) (w 0x22244548079064e 0x3a617980f7114a 0x222c4c78cd901c1 0x94c19c80cd001a)))))) (q (q (q (q (q (w 0x17407484c30a2a 0x9ac18c82650226 0x4c28382c3168e 0x17610d8303001e) (w 0x142070c3ff0995 0x27a2028c52b09d6 0x28f456840e9976a 0x39ca077c4af06fa)) (q (w 0xddc47189d11632 0x14940558520848f 0x3c0a2876a8157 0xf34436426580ba) (w 0xe62135c1fb056e 0x21ec537886d007e 0x1e5c363826b104e 0xc842508ce11c7a))) (q (q (w 0x153c12380190da2 0x16e428385cd124e 0x3c00982f301ee 0x22241bb84ed1152) (w 0x2742135c21b04ca 0x37417888af01ca 0x382470284a1036a 0x2dac36c86d10cfa)) (q (w 0x209c1298cd10f2e 0x34007852f0b92 0x174444837709da 0x14c00d40dd8436) (w 0xa640628c590872 0x271c1a9841b052e 0x1e5c36382af17e6 0x1b441908ce11c7a)))) (q (q (q (w 0x249c2a782470032 0x25d406e85cd04d6 0xbcc07b85b90a0e 0xddc454800f0026) (w 0x31610d82651112 0xf440ed83cb05e1 0x3764ea846b0742 0x13ac29580310c26)) (q (w 0x225c06288a51bce 0xbcc2dc850704ca 0xc610d805d0026 0x31615381b917d9) (w 0xbcc2dc80dd0909 0x17400781450026 0x332c309852b09d6 0x84c06780dd8436))) (q (q (w 0x33e10d8031001e 0x184c41984ab0031 0xddc01885b90b9a 0x24a457b88328373) (w 0xd740ce835706f6 0x17243e58b4b0f16 0x37441182810372 0x34018805d001e)) (q (w 0x1f92067c0cf0436 0x175c30640dd84da 0x131425f83bc8373 0x1a6c2f885570372) (w 0x250c47e891b1122 0x1c7438987110ca6 0xbcc07b8865140a 0x6e625585d7085a))))) (q (q (q (q (w 0x6d42b68d4509e5 0xe842728b690872 0x235c00d82031b6e 0x2254216854f12ea) (w 0x2d644b042539116 0x1f6a132c92906a6 0x335c132826b81ba 0x6c6db85ab0b66)) (q (w 0x9bc129897511ae 0x1740078145090a 0x319c297800d0062 0x5143b580cf0436) (w 0x152a018c05d001e 0x23c202ec0c513f6 0x316260838b11de 0x137a067c55518d1))) (q (q (w 0x1c4c2808c4118d6 0x250c08584250e56 0x2b9458489590de2 0xddc17980f71496) (w 0x17c4549860a84a7 0xbcc07b87710efe 0x39fc4b8426f8bae 0xbcc07b8ad91842)) (q (w 0x264453c826e8503 0x4a14bc6eb1236 0xa2a14cc56d14f2 0x319c10040d981b2) (w 0xc400781451ada 0x13ac0d28cba8403 0xa5429141a58a56 0xa562c08c9d1306)))) (q (q (q (w 0x2bf2100cc630401 0xa2c23685611516 0x8041e1899f034a 0x37c2da852b09d6) (w 0xc416b82d50016 0x5f2005c01305e6 0x35c005801507d6 0xb5c17980df05aa)) (q (w 0x562005c0130062 0x263400a855f18ce 0xc416b85b90016 0x80429584eb1992) (w 0x12d425b80148017 0x1f62005c00b01af 0x11bc236801b038e 0x27fc4c1829b046e))) (q (q (w 0x2a2c12b8d09193a 0x13ac2dc8a03108a 0x804005800d0a56 0x36606c80148017) (w 0x3642af85e504a9 0x4c17985b90016 0x13ac100803105ae 0x16e42c1400b8a56)) (q (w 0x14ac275801305e6 0x35c24f40d9849e 0x111c195898308da 0x178c29584eb0b72) (w 0xec206fc2010016 0x32ec0e983690892 0x37c00a855f00a2 0x80400580d9108a)))))))) (q (q (q (q (q (w 0x319c07d400b801a 0x3c0a28ae90a3e 0xb5c29584eb0b72 0xe62005c00b0062) (w 0x128406b89e307e6 0x3941b586c91012 0x366445807915ba 0x7a406c819d1389)) (q (w 0xaf417980f70a0e 0x5140188d6d0026 0x1fec444800b001e 0x7dc70140df8c26) (w 0x1d4c3f08d7d1682 0x19cc33e897f11e6 0x1e406f862f0cea 0x17a42168c671046))) (q (q (w 0x2224009800f0062 0x37e447800b1116 0x3ee4528a49104d 0x56650f8a9f05e9) (w 0x42c0878a5b0a02 0xbcc07b88fb07f6 0x128c254842d057a 0x5620bec0f104a6)) (q (w 0x26bc2c5415980de 0x1a0c2ba85530382 0x1aac56041a58dbe 0xd6c3c8865100ce) (w 0x5640d2866d1776 0x128c0be833b067a 0xbcc07b82530952 0x5f621680f1057a)))) (q (q (q (w 0x2b0422089ed0d49 0x3dc3368bbb14b6 0x28dc4a941a585e6 0x6943258a66838f) (w 0x193434188bd1776 0xbcc07b833b067a 0x6960e080f1057a 0x19c48a8a190769)) (q (w 0x315444241d3821e 0x238c3c088471cae 0x7de35286ad1286 0x364c1da86d319e5) (w 0x19fc17e8a150296 0x3dc0d281d303ee 0x71c0be842d05e6 0x71c0e182bd01e2))) (q (q (w 0x20b441481b102fb 0x30b20d2c0f1057a 0xb8c22d864d09ae 0x268c48d8d7d02aa) (w 0x1ab432986311286 0x312436c86d10d9e 0x10b403c80f1057a 0x184c0ce86bc83a7)) (q (w 0xc406f800b1492 0x9fc47441f7801e 0x25fc4798bbb05c6 0x32f4325864918d6) (w 0xde41b981f702aa 0x1e452488b303a6 0xaf417980f7034a 0x2c06f8c6701e2))))) (q (q (q (q (w 0x4c00780310bd2 0x19440a841f78a0e 0x319c41342378d56 0x37c0fb88a51492) (w 0x2e005800f0062 0x208a06fc0ed02b1 0x19620acc00b0606 0x3620fbc10f03d2)) (q (w 0xbcc07b85070c26 0xc46b68013057a 0x7dc276800f028a 0x3c018801302b2) (w 0x36b40a382fe81b3 0x19d4339897f11e6 0x56603c82bd0c5e 0x312452d83750dbd))) (q (q (w 0x2ab44cd8e5700e2 0x36b434b869d1236 0x3dc085814705f2 0x56421682bd05e6) (w 0x7de3088dac828f 0x39540ef840918b1 0xe6c26780a5122e 0x1960068065096e)) (q (w 0x20240a380e503ed 0x5640f1806503d2 0xc0c309882300f2 0x3640ce87d50f26) (w 0x221c2768013057a 0x3c0a280311ada 0x196444800b111e 0x19444586131a41)))) (q (q (q (w 0x23d443440658016 0x1a0c2898bbb05fe 0x36615e82f301ee 0x6dc5f689cd12c9) (w 0x395c36f4253854e 0x21a417c8bbb1336 0x246c33c8651043e 0x259434b869d0d3e)) (q (w 0x95603c82f301ee 0x3645dd8c6b1859 0x246c3288d7d10d2 0x3dc34b869f11e6) (w 0x8542c9428b85e6 0xcec3be89e90dde 0xcd42ae8c2d0bbe 0x2eec35a873f18d6))) (q (q (w 0xaf417980f710d2 0x9541298a49085a 0x8560e9837906e6 0x10ec21f809d01c5) (w 0x246c5568287152e 0x1924327894311e6 0xbcc07b82150c96 0xde41b9825504a6)) (w 0x9d83a6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,32039854985043496312889349),(3,761166616981053492),(5,139104932913369),(6,163),(7,16711999512),(8,9187514495383337353363),(9,16711999542),(10,14631420108),(11,3984951636813498490885),(12,563005484933226564),(13,9798992004),(16,1720442132025958439),(17,56497869158019043824780075127055523860),(19,10957829906074121445417),(24,16711999540),(25,14765211781),(27,1613965),(29,1026913084620840985),(30,591806673962089733295883747493),(32,999917878962077875),(35,767548819398283230912360677397),(39,6896281736338326593700355950043156),(40,1121523316177871012),(42,138546787311701),(44,6308445951001454041079332463050788),(45,454910295165706260),(46,3984951627467112914969),(50,139104932913236),(53,16979255381),(56,1477236209624621061),(67,10939588632),(70,756695457309204614),(73,1135028615823655052),(78,2743285699109804005224400510466469101285220377),(79,74356907868082182910910549),(85,74357498236005668575559839),(92,1026908136081072228),(93,12987070831177568526416),(95,7674561691126296838279),(96,11946590260),(98,436896997912526856),(102,563003285574426679),(103,122408351412950271336898626),(104,124824616366432827151122451),(105,3984857030433857282065),(107,16980353230),(108,144293847798449069675703121449807792717828),(109,564568061395294630890575667253),(110,1134993974294749269),(111,3726481021159518445573),(112,274854728797776962301364633666),(116,40878122108445612063436550720383762470),(119,4612235513112969232461),(122,7896129805935575220366),(123,1491011),(125,8412471955131216601113),(128,10268876852),(138,1031448572636569773),(139,8449626720234194182292),(140,6936816843473419098913175859511300),(141,126457864577158),(142,25994340335139282386731012),(144,824242854582845526),(149,972895729294188679),(152,123615100264526885496700934),(154,118209782145156),(159,14020912673430744506413),(160,202322018680912),(161,563005484933226578),(163,17614319707697096441611274244231192582),(164,1182078346846541850575458190196417847210745865),(166,1657385143259996197),(172,30527406325830817501421593),(179,626473226191728011716364353695),(180,3579091739247529984008),(181,155037515333659),(184,871612550262721600382352654342),(185,2743307479841811695590117005474710476214681620),(186,9224227823600260079763),(190,11327819767662008913898938417230753946481736228884),(193,8523368657784919023751),(196,1540298698364862486),(209,421967749017621098016838501415330152333316),(210,37886405631723476788615392083250053145),(211,4612181473766536831056),(212,124826203002631686776643639),(213,623996137076612135549507199131),(215,26297272838395678129823769),(216,92365755293736),(217,4612172463818771497045),(220,309517049934616042905949962265),(223,15385147562958229372981),(226,10773348923201055662084),(227,30528513198035832360173588),(233,2515281263460723011610040672264217),(234,99517413400709),(236,17181393061),(238,810742502202318980),(239,8191151594932198842510),(240,1026919682631049348),(249,14646958014196714102790),(250,1044962118888399012),(251,250079908047615778067237208072),(253,99517480640660),(256,139104932913366),(259,65969227100266820102851095985805008900),(260,5111776356745770318782479742714024),(261,1878069770868981828),(262,563006585048932437),(263,1035923583082487942),(264,1035932929870848134),(267,32039855016569794759639046),(268,1126004372998119583),(269,1474612),(270,100616455315591),(273,1076474673976451212),(274,936845491127328910),(275,563003285574426694),(276,548888),(277,824251651212910740),(278,4990064567963310296417945223856297),(279,2150175606465360032561456377667590),(280,968374537145335967),(283,1400633229484130312),(288,11419163619995190346291624106210063443505585389572),(289,1806001728584532012),(291,1878100558805246037),(293,16577372313),(294,1022646678062650957788982468678),(296,193520556802135),(297,3136194219650207522841),(299,102266259734690),(301,5050894465307572598210773339791413),(303,911157118285149348113598971920),(305,15385147558008279416877),(306,9224173772157790470303),(308,9261373536966916104360),(309,1135032461026926677),(310,68726255525973),(311,1059714456618846549340437561399),(312,130306893258900),(316,128461577598983638876569647),(319,767560304968328317385492963350),(320,1012754948353597334298070089753),(321,108209781791927237838544937),(322,9298203974172413337733),(324,1720571877149884486),(325,3445609429015169395167702951852974718956224516),(328,118761685688473),(330,609138741206458775317889269929),(331,103065538303612107117674551),(332,1720511962894098491),(346,972895727683575941),(354,16912449623),(355,563003285574426644),(364,517249969381982002508687944186045084901422),(367,11363757328498919055401),(375,1603350193733673028),(378,11363649242107861958661),(379,1121496924475875478),(381,36876222449883555029352498),(384,68726255485013),(385,136904701575337),(388,3578974621465345032199),(390,104465886920854),(394,196271214993500),(395,67103315912816914985115793),(398,1396149423549374486),(399,9683585821450591509414400682405709428968696987654),(400,228705666981956),(401,563009333962194992),(402,1711436586065240109),(404,4990007617582793082260203461935129),(406,124807321968794),(411,74356907868100326463414369),(416,57732960156129128151580805),(418,102762605791365006471888902),(421,860288145685758111),(422,7181353014),(423,11437445230550093045801),(429,10330559516384881221654),(431,7895967656007152246870),(434,51509734982558371181429147004546760708),(435,224307217989731),(437,14499438108649850052614),(438,37782326446705681499455508),(439,761197403910627413),(445,563005485268770848),(448,11953940565911115702276),(449,8412152194057900466201),(450,13691822212),(451,124830151204845509595815961),(458,4828533303230471600638823159468897101288718342),(462,569519521387300352600518541447),(463,609136323133350497794323972231),(465,1657385142521823249),(466,126457663250566),(471,138550613057660),(476,2535563662182935433296210846433284),(478,15053020595190753755202),(480,30528586917451534510006291),(482,1121514516997619871),(483,1878056576125411364),(485,1044961022799282325),(487,1010265462141159845005101645856),(492,114860939934234693262360653),(494,12544276913065118244884),(497,12544348973407935283220),(500,29319845686869884097708052),(501,1121523316177870989),(503,121509793448084),(504,3579091732650393059360),(506,140754200354985),(510,27716673615),(512,4612122914324513988633),(513,128452427041132916653998094),(514,250093207781356223204140810257),(515,37782510923167361879416857),(522,932349587141902486),(526,193520556802127),(529,12986944728737727643665),(532,1657385142790660173),(533,1657385143260258321),(539,1712272),(540,1071984270166769830),(551,37783433282871452972195881),(560,51512574883901990418802218112551149618),(561,881516675039932465394288345092),(563,11437445226701668032534),(564,8377244302933689243461209767206937),(568,69521167678161807717236870),(571,999917878962077846),(574,3121521),(580,138550612819992),(581,1711436584253612092),(582,1585320401255948368),(584,1477234008789426183),(585,14056914439506230026321),(586,16979837015),(587,995397782834733202),(589,1004404982089474194),(601,168797668150216573936684183442075429158916),(613,262472306053458114634320543810),(616,131403452096657),(617,26296165957179615255666708),(620,8191322758108935544991),(621,932341889620869256),(628,222108194734179),(631,114852565098902885035974693),(637,15385147558008749203476),(640,1787965337627672585),(642,111233277801860082050605073),(647,1612345298024448007),(648,1612345296145489967),(649,2150098843603716459575852614696964),(650,4612109404625277739030),(659,123314344747336099095494722),(667,262470492037476332791513939984),(668,3800277004653611393031),(673,609136020532996765649718132870),(674,32946955232168386186657838),(675,9445872502353861918882),(684,1112516666678747300),(689,8449626711987857039533),(691,138554371768524),(692,202322891096161),(697,1612345298024521769),(700,1720442134777831503),(703,139103657705574),(704,16040706222),(706,1333206229941796889),(711,1914090322020401200),(745,1153058409308422313),(763,3800484190580992409622),(779,1751936540138848260),(780,10920936392636995239961),(781,1769950938648330244),(782,2069018730951779147328130038013958),(783,3449113),(784,1751958533056086060),(785,1823994134176776196),(786,1842008532686258180),(788,9076622338665963864214),(789,2951794321361308139528),(792,3547445),(793,1860016886029533206),(794,3137889),(796,3481873),(797,3514641),(798,1769972931565568044),(799,8191129076934062063766),(800,3726656681889508229128),(801,10920936384940078211079),(802,15089657353967874932752),(808,3514649),(809,3547417),(810,118209782390943),(811,3318043),(812,30527332484809677464608790),(815,3318049),(816,3350817),(817,7870337527507329603326250598998020),(818,3219749),(819,3252517),(824,1612345298024587311),(827,14647097636781151133702),(828,3481897),(830,3547433),(832,14352044320389790793794),(833,1783483730447679532),(834,14499618272979467206722),(835,1819512527466643500),(836,1842030525603495980),(841,3350833),(845,1711554783766814797),(849,2548009),(851,3449143),(854,3547447),(855,6912983127),(856,968374537346662550),(857,1044937379474096264),(860,3350845),(864,3187015),(866,3252549),(867,3252551),(870,170980971102246),(874,972870439318790277),(875,235850613440520),(877,197370525311070),(878,16913375373),(879,14610298737421724516418),(880,1878068121400131634),(881,120407194763404),(882,1927607717301207090),(883,99143871148965503038455812),(884,1121523316177797284),(886,37782953658532082238308398),(887,3481969),(889,1031429330310701218),(893,210015110357054),(895,6862963503626974257287),(896,70126110063686956488917124),(897,1026900988382969956),(901,6896289168210393001981406527668228),(902,62266690225089971408257168),(903,1134987379439861884),(909,963850593599782998),(911,1387137825576951828),(913,5050911796774265298680938992312417),(915,549498534475718697),(917,3481957),(920,33249260383959851418828825),(922,3449191),(923,3481959),(926,1040432130780553366),(928,307042076661112988414421516332),(929,7464233776522707238867563194990636),(930,80273342496864),(934,4058770138308480204832),(935,29319919473851127208026134),(938,12752068753),(939,1040435979809374353),(940,17181900983),(942,51177427936563469212387987540404125700),(943,136354073264332),(945,563005482785480745),(948,209464347951152),(954,3137877),(955,1860043277261529129),(963,227056064118822),(964,210014908588079),(966,8191327264458147291289),(975,1661872247662780441),(979,9187550532977523703905),(982,562164084249966782458080325710832329916441),(984,9076843046387410387110),(985,14648255077280829849604),(992,972861642219069575),(996,15436669071),(998,32040334654437557770166290),(1001,262472306053458114634186285122),(1011,11437373172956055117849),(1013,886432171481282684980134993958),(1014,74357129229051205103542439),(1015,571993285661066193087746924678),(1017,4612122915424159850521),(1018,59485103001838242485635442527357485100),(1022,13134545706773861802025),(1026,3984960646211910934569),(1030,17181941979),(1031,14942245541958624911366),(1035,226512146907233),(1036,29319919527894322736472084),(1037,12618009843415246102553),(1040,3984933591627522580497),(1047,1477224662806241285),(1050,886439425257565840973453123667),(1051,14966956190),(1052,540419908405385789073630399235132445892629),(1053,1531277205324841037),(1055,99143944944950097314693188),(1056,194070715285542),(1058,1040457422433755271),(1059,1531279404348096532),(1061,3800466176180469702681),(1062,4058720597062372016160),(1063,140749770604689),(1070,2150098843603716468584700197396484),(1074,12987070831176964505632),(1076,10330559516385485201430),(1078,12147925126),(1080,137451504312479),(1082,1117010915759415428),(1083,4501501006575768625199),(1088,136349240836228),(1090,32039670540121858879045636),(1096,123622995615119366364069913),(1103,1860078462707753061),(1109,2150158270771006118239077379776518),(1114,1387177408666705956),(1124,1531292598890307652),(1127,2892057),(1128,1010273924621897149609019056194),(1129,8191250689517163757703),(1130,968378385771700374),(1132,210015110283326),(1133,1540282755446382614),(1135,486445391383396400),(1136,210013029818430),(1137,3416421),(1139,11363577188362718978073),(1140,11363577188362450542617),(1141,3383639),(1145,3383607),(1147,1265545583842967574),(1148,18740379584583234373206036),(1150,3416445),(1151,37783433305411993446514748),(1152,37783433354953239219109968),(1153,4612172460519766794272),(1157,111532594378455659948875801),(1159,31133049971380634846961686),(1160,4575269946479180365861),(1162,1396149973036736534),(1163,69823657410009289765150852),(1164,136901479833684),(1165,3383679),(1166,3137917),(1168,84122774044758),(1169,4612235518062315143248),(1170,1914083172644364313),(1172,105014904504479),(1173,1481744757457207334),(1174,563010432869728304),(1175,3800484193329906098198),(1176,1585320401322582033),(1178,3800421139085556629524),(1179,1860053722890649650),(1181,3449141),(1182,1855536379099480096),(1183,6247705145133938837241673724141572),(1185,3416405),(1186,29319919527918515348176916),(1187,3514721),(1188,118209782366367),(1189,1878030185027371028),(1190,210015110414430),(1191,4501501006573151379494),(1192,3449173),(1194,14094852763866106617878),(1195,33249260505569135985737753),(1196,29319845709414273399390228),(1197,210015110414398),(1198,194071990427742),(1199,10330613552982870114321),(1200,102266461036706),(1201,120960037789850),(1202,11363577185613537116185),(1203,210563859578960),(1204,3023207),(1205,10330613552982870097937),(1206,999899734335545494),(1207,262470492037476332793191841836),(1209,1481734860644581396),(1210,1482899),(1211,9445872497404046229649),(1213,210013633888318),(1214,105015844151461),(1215,3416373),(1216,3579091711206292094993),(1217,9076843046387410649286),(1221,100617059377302),(1224,3514709),(1225,9297843613625530097688),(1228,3383655),(1229,210013231210558),(1234,197369720045648),(1235,495449291633442864),(1236,30527590802285351592599560),(1238,74357424408491479600349390),(1241,118207768879236),(1242,9076798002144060530711),(1243,29319919527918515347783700),(1244,12282405012),(1245,3121461),(1247,1391681012522254396),(1248,37783433282875301464145940),(1251,1433767),(1252,9187509973085032554550),(1253,3910993503941745344556),(1255,53198602825800088426741896),(1257,8117364618637360636044),(1258,623996137298067665865927999656),(1260,102770058275970783923052564),(1261,3449175),(1263,3449161),(1265,436899746087698440),(1266,1297059234885861385),(1267,15385147566807593812028),(1268,4501428926438655279142),(1271,30528992813381748808515604),(1272,963862685744357416),(1275,29319919527918515213860884),(1276,130881309792778158476623897),(1278,1661854653530554404),(1279,16040706239),(1280,7748434239112925577363),(1282,37783433305410893599178784),(1283,1387141674270367780),(1284,972895727683575944),(1286,139102919516319),(1287,12282364063),(1288,120958427021465),(1290,1396149973036736550),(1293,74357424381469331744276617),(1294,927838289993515144),(1295,10330415389651463372805),(1296,563006585048907817),(1297,1724931989905834064),(1300,6530877072654057218190),(1301,12282404997),(1302,208915598712924),(1303,13134568224770857803817),(1304,70126220933327874010955926),(1305,17180655670),(1306,1026920778988101686),(1308,193520556802080),(1309,17180557328),(1311,3514697),(1312,8191327264456335212694),(1313,1477224662940590105),(1314,180326417072136),(1316,454910295165706265),(1317,1531279404817883156),(1319,202316515500080),(1321,4706086072895540145821421006397460),(1322,114860497212360430753120276),(1325,1787965337157812228),(1326,4612100396326377136148),(1329,5839118344),(1330,2150190453584585897409895756611588),(1332,67102135280663800927477910),(1333,139104932503700),(1334,117658348167263),(1336,180326417088580),(1338,1026920776303419446),(1340,210014103363639),(1341,15827698275141298602004),(1342,16980574422),(1343,1477236208819634246),(1344,12282405028),(1345,1661854653530554376),(1346,1950085029682266120),(1347,463922442826866726),(1348,1589793210866278417),(1349,1040433780048076967),(1350,1026913082406707240),(1351,37783433354950489835978772),(1352,210014909079601),(1355,1477234008789426201),(1356,15200680126069894455316),(1358,12148047893),(1359,2531609),(1360,2924873),(1362,14056914439506230026281),(1363,716156463324733575),(1364,11363577184513824161817),(1365,125906229297286),(1366,3481929),(1367,1711436586065633340),(1368,1062946280693858449),(1370,6862963503626974273679),(1371,1657393387718156329),(1372,1261038133911388167),(1373,1878051627853185044),(1374,29319845686869884097691656),(1376,767611684168060962188527058950),(1377,999903583431549070),(1378,139104932790455),(1379,139104932782233),(1380,1261030437799796756),(1381,1265559329550417942),(1382,9298203974172413624452),(1383,2951794321361308123144),(1385,26297162157928486757777430),(1386,1878056575655247892),(1387,1139513522008613011),(1388,10330424401798990340103),(1391,927853684095934598),(1392,567659611894114294978831787170373013356594),(1393,1261030437799796758),(1396,1040450824827363480),(1397,1333091880732508185),(1398,302088503004570593076265033749),(1399,1612349146651058246),(1401,10330568524684251570196),(1402,1153060609539637429),(1403,1153060604975915181),(1404,210014909030494),(1405,3137895),(1407,187472101801992),(1408,1607853794636169276),(1409,99516809420933),(1410,69823657410009289765077124),(1414,8485934667303068442649),(1415,1031448570488528965),(1417,98967322140813),(1418,56494339993990114379708428226505752596),(1419,126035018141776923609833493),(1424,12147957907),(1425,33551491928950896100589612),(1426,16980582590),(1429,563006585048530982),(1430,31133234447846164322787348),(1431,2535563674877837207445473226784809),(1432,119860593524820),(1434,24025817155),(1435,202317388111920),(1437,549495783549231145),(1438,9297807599672186118169),(1439,13134568224771730079753),(1440,1396149423549374502),(1442,118757524684933),(1443,136904701681880),(1445,140748361293969),(1446,16845807764),(1448,120956950569100),(1449,343045504465246726609066753591041787756703),(1450,63777072713835864866758788),(1451,4501501003276764282912),(1453,12147826821),(1454,15435948116),(1455,26297272802364132197343252),(1457,11363433067675876753413),(1458,8191210148874180280455),(1459,8449469072804477657236),(1460,15235195044),(1461,180324470693905),(1463,563009333223882800),(1465,1860087258330939479),(1468,463918594066292761),(1470,202865264607240),(1471,463909247747497992),(1472,1612349146651205670),(1475,120957353230469),(1477,208915598712892),(1478,684626311486185496),(1479,1134986279256465449),(1480,1035907085977919529),(1481,79170474745897),(1484,54500497985454437489163651991176626182),(1485,1121500773102297223),(1486,4058747620860099018790),(1490,563010432869408785),(1491,4612122915425703338009),(1492,1130533264211607716),(1493,1135032458745126981),(1494,125355601207437),(1496,12148162713),(1497,3023159),(1500,102266460979345),(1501,14647012062339038109700),(1503,1612345298225913897),(1504,15053020599039849799746),(1506,120960037585041),(1507,139104060407987),(1508,1130522268155822230),(1511,1612349146651205719),(1512,30527332525343723378384916),(1513,77380587363621010089959569),(1514,6493970066010503446663),(1517,3579091727149680435208),(1518,3023129),(1519,118209647992979),(1520,136351925542928),(1522,136352194052112),(1523,194072191680574),(1526,1333091880732491801),(1527,1117015317564457119),(1528,196819494412358),(1530,11437373169107428777991),(1532,792728651904958600),(1533,963839046244343894),(1534,1585320400853245984),(1535,4058720597062371901472),(1536,114852565035847539765919788),(1537,15385147562959034818596),(1539,17180385329),(1540,208915598762076),(1542,1711436584052031547),(1543,136347831246941),(1544,126457663250599),(1548,195720251220004),(1549,1720443784045273175),(1551,1612345298225864751),(1552,10330559509787811454981),(1553,6896281739058667973788143892611076),(1555,1157518020081016917),(1556,1603340847884836949),(1557,4612140935322240581664),(1559,14020088513049668231213),(1562,3456759802610970293228846808983953707041439748),(1563,1540287703248683030),(1565,1589788262325731348),(1566,972895723387936791),(1567,1720442134375030846),(1568,195720251220053),(1569,210014103388219),(1571,3579091732649654616072),(1572,1477224662806372377),(1573,139104865722574),(1574,9335115471767049961634),(1575,74961370777932934717628548),(1576,1153058410315161769),(1578,195719848419405),(1582,1657393389127729200),(1585,139104932913381),(1586,10335912029),(1588,14942340134597927993410),(1589,14610298741271156064322),(1590,227061969928302),(1591,14027423943),(1595,1585320401456799761),(1597,29319919473846178935898120),(1598,140749770522648),(1600,563009333962178640),(1601,67102983763327300746215558),(1602,9297978721614351212598),(1603,6198822165229935296552),(1604,2535563671855448907461402672087084),(1605,463918593596334088),(1607,193520556818524),(1608,4612122917624860639254),(1611,4612172463818771251236),(1612,118757524643973),(1613,139104933036248),(1614,16040706225),(1615,15385147574503235821645),(1616,972864940955279495),(1617,196819494387791),(1618,4058720595962860273696),(1619,118757524668551),(1621,1139548160047939757),(1622,1139548159443607725),(1623,4058747620308732477478),(1631,815243901531111464),(1633,563010433473847383),(1636,1121527164602982497),(1638,210013029818447),(1639,16980574295),(1641,8191286718314182787217),(1642,549498535080083536),(1644,104466088214673),(1645,304565289519188591122839879724),(1648,180324470562833),(1650,3137865),(1653,1603340847884836900),(1657,202315508604967),(1658,1387141674270367764),(1659,18135842874288826065534996),(1661,118758598451333),(1662,1035927981732978822),(1664,6912925780),(1666,70126183859670450447646854),(1669,7932955736241568268438),(1670,125906229469332),(1673,8191327264457945768071),(1674,1139548160047939789),(1676,9076798002144061571207),(1679,1121531562515169449),(1680,1153058409308528856),(1681,886464203846024866999950450725),(1682,262470492037476332793527459884),(1683,8191250689517163823239),(1684,68726389719107),(1685,1387141674538803220),(1686,1544801748974714930),(1688,1950087779065298964),(1690,139104932790487),(1695,74357461301979076927676551),(1696,15089733919008555704326),(1697,9076770979996205637767),(1699,4058770140507771895876),(1702,49183504813245866964854251157456994308),(1703,138553766576195),(1704,1117010365600940180),(1706,8560081976655523029127),(1707,74357129229057803783684231),(1708,96768567296159),(1709,7464233776522707283905759834374210),(1711,14315123807345938309124),(1712,15435694147),(1713,1121522215793647785),(1714,4706086072895540253909463344054357),(1715,8117283546146546958420),(1716,15906668685),(1717,999917878961578119),(1719,262472003526792244406432153644),(1720,1556529),(1721,139104932823202),(1722,3800484172986658922516),(1723,574473093641755076055350427813),(1724,1720443784515035223),(1725,761195758468890759),(1726,1396146124611772457),(1727,75264155684703894810968198),(1728,761192459732680839),(1731,51509734935509093791522631834990166022),(1732,1585320401323090000),(1733,140754468700322),(1734,1121515609998917656),(1735,136349710721158),(1736,1040432130780577942),(1737,252559716987521837668862312452),(1738,18135916674775919785852948),(1740,180326148710470),(1741,463926293265104934),(1742,262460819745340580137078677510),(1743,202317522280496),(1749,549495783079452719),(1750,11363649242107862130708),(1751,1044931881915957381),(1752,968389931113570457),(1753,262472305979671137239970709570),(1754,17181368479),(1755,8560329705974398263431),(1759,1711436585126060123),(1760,227060359159902),(1763,1391638675888308249),(1764,7527046285881733415044),(1768,10920927384338698674184),(1770,1400645875143065608),(1773,1711436585125765173),(1774,24696938576),(1775,140748831080607),(1776,968361341327933576),(1777,1472713363241877508),(1778,1711436585126027349),(1780,968378385771577497),(1781,16577372324),(1784,210015110357086),(1785,2535571103424878000936832075292727),(1786,202317522141229),(1788,4427119889657407211445616782257457991342301188),(1789,262474118076930293647676858374),(1790,1720577375983206447),(1791,1612356293946564646),(1792,1044961022799651022),(1793,4575269945379467411500),(1794,1333088032106160145),(1795,1612345298024652847),(1796,1878100557194559573),(1797,1612349146650828807),(1798,10330568516986596392967),(1800,6913007703),(1801,10330361342607443001351),(1803,14094452012776959098974),(1807,24696938593),(1809,12544240880419607060505),(1810,1026941673467609241),(1812,14094924861596077187166),(1814,227056332455986),(1815,115460385735011465050636398),(1819,210013029638203),(1821,1783483730447704105),(1822,119688268305299409180672066),(1823,1035923583082487951),(1825,229255355867172),(1826,13208364209364596613161),(1828,15237573608719084118071),(1830,1540278906819895303),(1836,855776848805879963),(1837,105015642783906),(1838,981897982156013608),(1839,8560320671284534255752),(1840,140749770662050),(1843,32040297805993102333558828),(1844,810731502253547541),(1845,13023815693936053395461),(1846,1603338098971279396),(1852,8117351107838478549137),(1853,125906363785385),(1855,15089819494548301324294),(1856,1657381293090275375),(1858,609133602681357510002217107588),(1860,139102583701558),(1861,7464194160325460987491691713216556),(1864,1531274456545263635),(1865,516145),(1870,563006582968270886),(1872,1139547607204700322),(1873,136349105725449),(1874,1116980129031184516),(1876,1116971878934913049),(1880,77682671366166519336960136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2652660 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c328810b10d1 0x94c04e88e90d3e 0x22cc0e9837906e6 0x141c18181a51492) (w 0x17a400980310b72 0x318c00780650016 0x348407d409d8402 0x3c01883030c26)) (q (w 0x2e04e80650016 0x11a2032c29b0321 0x23a434b88f308c2 0x7da04ec2bd035e) (w 0x164a036c0ed00da 0x3492071ca2f07aa 0xc0c41940fb8aea 0x3c5a388b91492))) (q (q (w 0x646018800b112a 0x22e45d58a4902f9 0x231c00982bd0a0e 0x3c005889501e2) (w 0x27fc032417d8062 0x5b409983bf0b02 0x2114142870f159a 0x19629584eb0016)) (q (w 0x11b44ff81ab0329 0x2754574846b08de 0xbcc2dc806509d6 0xb5c00781450026) (w 0x1f94295800b0062 0x5f466481910016 0x5f661d886480cb 0x34920c8ce010445)))) (q (q (q (w 0x1e40fb41a586e6 0xee40a380e70357 0xca40a3c15903d2 0x27c44788230ec6) (w 0x4c01882bd085a 0x359a0e9c5b9001e 0x30ac5e884a101ca 0x153c0de80d30f26)) (q (w 0x1d8c19b8147085a 0x16e404f888f1046 0x1940098031057a 0x34e00e8009001e) (w 0xb7c1f1832f06c9 0x25fc4a188f311d2 0xaf4434864b0c92 0xcf44f4414781e2))) (q (q (w 0x165c21d84790976 0x4c01882bd0b72 0x7dc227868283ef 0x165c200832f0772) (w 0x3c0098031057a 0x43c5dd831f0956 0x12ac0a381090216 0x222c459882901e2)) (q (w 0x3dc283801d01a6 0xc4032801305e6 0x67440c40d3801e 0x1f6c25d80db0f32) (w 0x3c44038109160a 0x36e2558031001e 0x51c32583791575 0x3c425580db10d2))))) (q (q (q (q (w 0x4c44588b31052 0x36e00780650062 0x240459884a11789 0x175c08384bb099e) (w 0x1f542248447122e 0x5c41081d30f26 0xb5c0a2854f085a 0xc452487fb037a)) (q (w 0x19406980db001e 0x51c04f8822828f 0x1942dc80d301b6 0x30240d240d38606) (w 0x3c4255826308b6 0x250c15e82f301ee 0x39640cb40db91fa 0x12fc06d81478faa))) (q (q (w 0x1e04305894d0672 0x36e2eb86a50d5a 0x65e3ea8e590335 0x2a3c198853d0d05) (w 0x65c07884ab0802 0x112400d801d1776 0xcf419d847f0876 0xbfc50a81090672)) (q (w 0x105c29281e301b6 0x8b41f98ae90826 0x51417980f71b6e 0x342eb82bd05ae) (w 0x13bc22d419b8ada 0x250c47e893f12ca 0x10c0a8864b12fe 0x1a0c6fd86670002)))) (q (q (q (w 0xc04459400181e2 0x12ac20083310002 0xcf419d81470bae 0x42417e82ff0672) (w 0x104c20b8a3101b6 0x84c15e850707e6 0x7d2000c56d001a 0x327412280439aee)) (q (w 0x145c28c80010b02 0x3c00985b90336 0x34c032803105ae 0xab402140018a5e) (w 0x13ca021c24503fa 0x153c21683b31542 0x107410b40db9116 0x54422d8c09021e))) (q (q (w 0x26444a38773087e 0x1a7c31889370ca2 0x3c42558aa90d2e 0xadc11a81b501b6) (w 0x6c03180890192 0xaf416b81450e02 0x9ac0cb40898bae 0xadc1a880ad0332)) (q (w 0x11b41d080891b5e 0x3421c838908de 0x9c2021c2d70086 0x9cc016856707da) (w 0x2260e58099047a 0x27a409984bb1905 0x22438180b902da 0x99415883530672)))))) (q (q (q (q (q (w 0x16cc2d5800d0fb6 0x2662eb82bd04da 0x6c19c813301d1 0x994158808906a6) (w 0x146c10180990faa 0x175c15e804303c6 0x16c42d985ab001a 0xac139404389ca)) (q (w 0x6c6ac81cb047a 0x34267847f0266 0x1f52044c2030b62 0x61c20c409984d6) (w 0xd444b08437065a 0x133c044847f056e 0xefc57485670872 0x43d385b10086))) (q (q (w 0x3406981450b72 0x4c01880990a5e 0xfd4005800f00ca 0x25ac46789308003) (w 0x1074246896e8087 0x1c7422a869b1afa 0x194c4a188fd11e6 0xbcc07b864b0c92)) (q (w 0x2912044c42d0956 0x12fc3788217155a 0x10b420e84dd068a 0x1c7435683948133) (w 0x21a4085810f0132 0x22cc41480790112 0xaf417980f704da 0xcbc19884ab01e2)))) (q (q (q (w 0x2eec0d540898802 0x1646be86831072 0xcbc3c98b4b0b92 0x1d8c00b882100ba) (w 0x208c2a781bd085a 0x34044888f1116 0xec15e82f301ee 0x400780310026)) (q (w 0x13fa000c0d300ca 0x13ac01882d7007a 0xe6c0c840178a56 0xbcc2dc89d50dba) (w 0x14ac275800b0026 0x242c2c5403b802e 0x1e4c217800f1726 0x15b400b854d0076))) (q (q (w 0xee00082131992 0x17c40da8d310ee5 0x5c2eb854d14a6 0x14ac2758013057a) (w 0xc400780f11992 0x84c01d80178956 0xd4a01dc00100ca 0x2b341df89ff193a)) (q (w 0x1940058017050a 0x4664852b09d6 0x88c2368c82802f 0x4cc0b68e011306) (w 0x2b343ea83bf07d6 0x211418182850036 0x2c2dc80171046 0x4664852b09d6))))) (q (q (q (q (w 0x37e436f40018076 0x1a9419081c10386 0x6fc0e384af094e 0xbcc07b854f0602) (w 0x2c4578013057a 0x22a4007803101e2 0x18fa00bc8a506ee 0x11bc23687d902da)) (q (w 0xefc0288983039a 0xc0c1428745159a 0x2c2dc8845001a 0xee00b852b09d6) (w 0x294c01b8adf18c9 0x3c07886e900a2 0xf629584eb0062 0x2fb43cb829f018d))) (q (q (w 0xb8c34e86791c0a 0xf40da8b13011a 0xe841cd8e010fb2 0xbcc2dc89d50bae) (w 0x4c15e82d7028a 0xc4078800b115e 0x209c29584eb001e 0x444480170076)) (q (w 0x51424283028003 0x2d4c00bc001001e 0x4c17985b90fae 0x332429584eb0016) (w 0x221a01dc001112e 0x226400588a304da 0x600088970076 0xee2f989bb19e9)))) (q (q (q (w 0x18ac324804b0c65 0xf6087806702a6 0x162c2c9827b0d0d 0x23f4377813f1bb6) (w 0x153c35286a912fe 0x37c0a4824080b3 0x1960898c91057a 0x226000853f034d)) (q (w 0xdd451c820b0e25 0x224032408d895a 0x401880130a0e 0x3c046842d0a9e) (w 0x144c22f8e2c80cb 0xf04315832f0c92 0x17432c8ae30e9e 0x10b403280790ec6))) (q (q (w 0x153c08982f301ee 0x4c15e800101be 0x192a02ec00f0062 0xcc419785131c86) (w 0x1d8c32c83c102a6 0xbcc07b8079037a 0x19615e80df0226 0x1a9402c83ab13cd)) (q (w 0xdac311866b1582 0x3dc0a9814f00ce 0xaf406f854f05e6 0x165c2ec87ac811b) (w 0x279c09f8aaf06ea 0x192c324897f11fa 0x2662a782f301ee 0x2640a780e70119))))))) (q (q (q (q (q (q (w 0x37ea046c0650226 0x192447982ff04fa 0x1407388f9029e 0x107c16c4005857a) (w 0x393401e818918aa 0x9f46df8d930722 0x23ac3f382ff08c6 0x192447188fd11e6)) (q (w 0x44c17980f70c96 0x19415e80df0a9e 0x1644718b3e807b 0x188c3358ac10d4a) (w 0x53c03382dd06d6 0xcbc002803d02a6 0x194454808d0662 0x3dc28380df00ba))) (q (q (w 0x408982bd05e6 0x153c0188013001e 0xe1c261893c807b 0x400780130a5e) (w 0xc421684071046 0x16600780010026 0x14ac41180f102e5 0xaf42dc882909d6)) (q (w 0x3c00081130062 0xcc431e405d8026 0x25fc48d8cf50532 0xdac0a7864b0c92) (w 0x148401f8ac10cd6 0xbfc0f1827d1afe 0x3dc2dc85070fce 0x117401882bd05e6)))) (q (q (q (w 0x4c00780010226 0x1f62032c4eb0a5e 0x8f41a981cd1252 0x342978797056e) (w 0x19440a9806300ea 0x4c08980650d56 0x16402e800f0002 0x16445488a5007a)) (q (w 0x5ac0684059807a 0x6ec0d187b3088a 0x1a1c41c865709a6 0x23ac17980f70d06) (w 0x44c47982ff03ca 0x10f4447405d857a 0x401882bd1c5a 0x6a425840658026))) (q (q (w 0x189438484e9079e 0x15540738a5b0c46 0x376c6ca81bb0bea 0xcbc45a85db11ce) (w 0xb7c5fa806500ba 0x25fc47e88f30e3a 0x54c32586490ca6 0x141c01e805900f2)) (q (w 0x44c15e82f301ee 0xc4009800f0002 0x29141c58db2807b 0x39241c086e70886) (w 0x188c30b84e90d86 0x6ec2fa855501ce 0x176c4738ddb19ea 0x2fd402e832f116a))))) (q (q (q (q (w 0x23f44798aad05be 0x192c324864f12fe 0x1e415e82f301ee 0x23cc19d87e680b3) (w 0x29143408d5e80cb 0x34b2046c0c5094a 0x122c311846509d2 0x1b9c25883910886)) (q (w 0x2662fa86c30e0e 0x7a452185890441 0x23404c86170722 0x1b3c6ed85f50aaa) (w 0x176c03287670ce6 0xaf417980f7065e 0x39c089886900f2 0x19602c8af301da))) (q (q (w 0x1b1452d83910dcd 0x19cc36782211c76 0xbcc07b805d0a26 0x371c16f405d80f2) (w 0x172046c2a7036e 0x2bcc076886901ce 0x44c046805900ca 0x6d42694059857a)) (q (w 0x824447805101e2 0x84c02c88b30a56 0x4c17985b90a0e 0x422e800b001e) (w 0x105c56140518062 0xce439184d11516 0x1fcc15b80ab052a 0x67466487df0f3a)))) (q (q (q (w 0x20b4275852b1152 0x3c00985b91166 0x206a02cc00108ba 0xc94252896f13b6) (w 0x13741ec833b0ef6 0xcf46bc87670e22 0x175c1c384c30fe6 0x15b421682f301ee)) (q (w 0x14402c852b1992 0xf400080130062 0xce43aa405d801e 0x17441487990fe6) (w 0x401e8013033a 0x1764528051001e 0xcc4197833d1ccd 0x29ec04e8b5f0dca))) (q (q (w 0xaf428380f1087a 0x208a032c5d70226 0xc42dc8065002e 0x13ac00780010026) (w 0x14402c805d0a56 0x22412d4017807a 0x153c0008031085a 0x121461385d280a3)) (q (w 0x11740a288a91112 0x1eb202cc00f0002 0x1bac25784a70662 0x10f44238143013a) (w 0x17617980f701e2 0x16600b805100b1 0x4c2dc805d1045 0x5c0008031001e)))))) (q (q (q (q (q (w 0x1cb202cc059105a 0x208c27880f114f6 0x3c00081130362 0x5c2a780310026) (w 0x366202ec05909ca 0xcf46fd896f0722 0xbfc09f8ddb145a 0xff451f876f0fce)) (q (w 0x1cac22186ad0c62 0xbec39787250e5a 0xaf417980f709e2 0x1962eb854f0226) (w 0x35bc37787811bf9 0x1f9c28a86a90d5a 0x99415883530672 0xbcc07b8331065e))) (q (q (w 0x175c454800d0226 0x70469240898fb2 0x24dc3f38a070886 0x1d9c356863107fa) (w 0xdd40448b8b0ee6 0x3dc28385d700ca 0xc400982bd05e6 0x16ac2a7800f0002)) (q (w 0x22a402c84e50b66 0x14600b805d00a2 0xec02cc0f11045 0x1baa02ec54f0bae) (w 0x211c07784a70f5a 0x6c44118019087a 0x175c02e833100b2 0x4c01882f301ee)))) (q (q (q (w 0x20b400b800f0002 0x302200cc0510a5e 0x1d243b78e1f0962 0xeec60c88e30e56) (w 0x296c2898709076e 0x6ac19781e901ce 0x1d8c0ac808d00da 0x5c00c8a49037a)) (q (w 0x44c15e82f301ee 0xc4009800f0002 0xb14000400f807a 0x2e2a000c00b001e) (w 0x2c8a005cdf1123a 0x3e2c6859307ae 0x12ac21e8aed058d 0x382c0b840138bae))) (q (q (w 0x1d444a18999128e 0x10b42c587490e8e 0x5e415882d0ade 0xd1200cca231be1) (w 0x1444199839301e2 0x367c49882ab047e 0x1cd437789470bea 0x1df43bf894311fa)) (q (w 0x175c2b787790ef6 0x642628c810aae 0x83a018c42d0956 0xc3426c805f138e) (w 0x20744a4813b0b6a 0xc437d83391a4a 0x12fc63486910d6e 0x155400c84bb098a))))) (q (q (q (q (w 0x1eac2558c810aae 0x20943e584811046 0x20b440f8e11085a 0xc641380011056) (w 0x182c19c8b251065 0xf6000882b0ade 0x39400b40518062 0x13e454082f1103a)) (q (w 0x17342fe85350a9a 0x384441285bb0c26 0x166000882b104e 0x14341308cf31c05) (w 0x266437782e305c2 0x1bd437586f10c62 0x16410d80f108aa 0x17542ca85970bbe))) (q (q (w 0x15bc41680510b32 0x208c21680311066 0x384441284810f56 0x146000882b104e) (w 0xf1432988911039 0x1f2c29384d70ea6 0x15342bc8af90b16 0x17fc30185af0baa)) (q (w 0x20b440f80510942 0xc441986130ade 0x12043d58823085a 0x20ac4138e11104a) (w 0x128430140518002 0x24c45a5878a80b3 0x162c2a687cb00b2 0x1df43bf86ef128e)))) (q (q (q (w 0x209424087ab00a2 0x15bc3f48e11085a 0x184c41380011056 0xba2018c0311066) (w 0x19a449f405183ae 0x42c318862300bb 0x14e40be871d1cd6 0x3c4216886506f6)) (q (w 0x163a032c4ab057a 0x17c421f876f1782 0xf8a036c4ab151e 0x1de45e08943087e) (w 0x15546348df10032 0x18f434782ab00da 0x175c6d586890d0e 0x20ac416881f0ade))) (q (q (w 0xcc407884ab0002 0x1b64138401065e 0xd1c66c82690431 0x1fa4036881d0b7a) (w 0x9ca036c78b0002 0x30042a68a8d03ae 0x2543bc81ef11fa 0x24a437d894f04b2)) (q (w 0x12ac66c8bb90672 0x20ac2b787e9104e 0x22610d85d70002 0x32fc05081391451) (w 0xb2c1a182eb06a6 0x209432a881d0112 0x1e2c036821b0026 0x20ac3f4819d0f96)))))))) (q (q (q (q (q (q (q (w 0x2072036c8270002 0x4a40938825019a 0xc44138b450f96 0x57c07282c68113) (w 0xc44138089190e 0x2512046c06d0f56 0x11ec25d80998876 0x23441285bb1ad6)) (q (w 0x6c02980e50956 0x321c0b1815f01f2 0x1b43d580310112 0x1f2c413842d104e) (w 0x2040088e8480db 0x46508a090252 0x1940dc40818b76 0x207414f8a0e80cb))) (q (q (w 0x1eac2168065194a 0x12ec4f887cb0102 0x207c2b785d716ae 0x441587e9105a) (w 0x1b441384ab0062 0x1bec19c856880cb 0x246c000882b0ade 0x138c38b86ef0e22)) (q (w 0x1b4032878b0866 0x2ff2032c8270956 0x12fc4b7826f128e 0x175c5ab8dab098a) (w 0x208a036c4ab0ade 0x70c4f7406580ca 0x429a408186fe 0x184c01885bb0b96)))) (q (q (q (w 0xd12044c0651066 0x1dec4a187351c16 0x17f42ea803d0ef2 0x20b425080170a9a) (w 0x20ac2b7882301e2 0x209c562881d0002 0xc43098af50436 0x1944198ac70f56)) (q (w 0x42c10b401787e6 0x115c13f84a3011b 0x20d44b288e9068a 0x1cd449d86a71c16) (w 0x27607882bd12a2 0x15342fd85d50079 0x2743a5877b0b16 0x20b41f984cf002e))) (q (q (w 0x1f2c41185bb085a 0x2074000882b0ade 0x86c56387ab158a 0x194419861315ea) (w 0x356a00bc8270062 0x1d2c20e84dd097e 0xd1201ec42d0e2a 0x1154705859b1946)) (q (w 0x16401e89510e6a 0x20b440f83d30abe 0x15bc41180f109da 0x2b1440e80011056) (w 0x2bd410d88270112 0x2b1c3d580310c26 0x397201ec0651066 0x26b200bc03d002e))))) (q (q (q (q (w 0x5c1e48447099a 0xc400085bb0f96 0x4708882a802f 0x5e00b8825104e) (w 0x57a018c59716ad 0x2a7410d403d8252 0x154c0a684f280b3 0x2f4029811a80cb)) (q (w 0x2263e48095044a 0x290423b805f08e1 0x86a04ec12f0f1a 0x28ac10d40ab859a) (w 0x15dc3c48590815b 0x1bd43b98a548173 0x3160e4821a817b 0x86a064cbb10435))) (q (q (w 0xbb410d40d185d2 0x36e178821a81a7 0x86a074c2d7020d 0x3f410d40ef820a) (w 0x40e081821a81fb 0x86a082c1cf0435 0xb2c10d41078592 0x4ce0e8821a8237)) (q (w 0x86a09fc1d70435 0xb5c0ee414383b6 0x52616b81e0828f 0x86a0a6ca810435) (w 0x2bdc10d414f96b6 0x5ae5b4821a82b3 0x86a0b8cbdf0435 0x235410d417397a6)))) (q (q (q (w 0x6264dc821a830f 0x86a0c8c6550435 0x343410d41979736 0x68e535821a8337) (w 0x86a0d2ca110435 0x389410d41a79bd6 0x6ae16b8e688353 0x86a0d8ce7b0435)) (q (w 0x25d410d41b98ab2 0x73e0fd821a8393 0x86a0e8c24b0435 0x2d3410d41d395ea) (w 0x76e379821a83af 0x86a0eec5630435 0x2aac10d41e190da 0x7d6358821a83cb))) (q (q (w 0x86a0fbc3af0435 0x122410d41fb9606 0x8265b3821a8403 0x86a0eac1d50435) (w 0x382410d420b9642 0x866148821a842b 0x86a111c2470435 0x21c410d405180a2)) (q (w 0x224c000888c8437 0x8fe0878e12845b 0x175c30580e111b1 0x9060db82e681c3) (w 0xaf417f8d7d10b9 0x11542cd850c848f 0x8de11b82fe8497 0x91a129c0ed16c5)))))) (q (q (q (q (q (w 0x6ec0db8a150676 0x1bb4256892284ab 0x1314344896f1782 0x36ac366833b097e) (w 0x175c2b78255129e 0x227430988a3112e 0x226c0db81eb10ce 0x19e42c2425b8002)) (q (w 0x219c44e82550d52 0x96c000889b03d6 0x285419c8b2484b7 0x7ac30c867311e6) (w 0x98612d80011136 0x1a0c33c864314b5 0x175c1238dab0d52 0x226c0f58867113a))) (q (q (w 0x94c17180e70002 0x98445182df116a 0x1862123c2bd04b6 0x23cc33c825b84aa) (w 0x91c130c6970d3a 0x226c433889d03d6 0x377c3eb42478002 0x34a132c7ff04c7)) (q (w 0x375417f42698236 0x9be3bb871084d7 0x215c430831505dd 0x156035805484e3) (w 0xa9c4a78c9f1a49 0x391459781eb0e66 0x131c264856f0bae 0xa1e25081a8850b)))) (q (q (q (w 0x2fe2145c1bd078d 0x92612487a117c2 0xa464bf894313b1 0x1aa44a787371bfd) (w 0x22641068d8c852b 0x444d8c510b9e 0x6ce2a781b28533 0x29b42b78787102d)) (q (w 0x226c44b81e30616 0x221a14dc8a10002 0x226445182af841a 0x1acc1aa85310c26) (w 0xd0418782cf12c2 0x1ffc09080850536 0x228444b80011136 0xd7c0ae41218456))) (q (q (w 0x3ac214dc31305a2 0x1c6c1aa81610396 0xac4168830506be 0x73427f416183fe) (w 0x2e7444c84e50a62 0x58418883391b36 0x1e1c3a3858b0a9a 0x29b42b7829b03c6)) (q (w 0x8ac090898b0c52 0x226c44b842d0ffe 0x39b2090c8a10002 0xac472f41618e56) (w 0x9b44c586291132 0x36340ad81570b92 0x48475088a30532 0x22840a288970ffe))))) (q (q (q (q (w 0x55e15788988243 0x3a8445181211ac6 0x225c000889b0ffe 0xabc44d41219142) (w 0x226445088970002 0x8ae4508d1f0397 0xd1437d8afb1c15 0x12fc26282971a4a)) (q (w 0x320400c85570aaa 0x3634255842d0ade 0x219c44e80e50456 0x225c000889b028a) (w 0x8ae09088531142 0x382c1a280470335 0x1e043bd86ad0e6a 0x131414b8d250df6))) (q (q (w 0x642ab8555097e 0x10b4255856f1902 0x219c44e8d1f1b1a 0x4844298897028a) (w 0x8ac45080011136 0x225c000889b02ae 0x184c13141219142 0x22843ff81211146)) (q (w 0x57c07c835e8243 0x228413285c702c6 0x1b5468240f98242 0x47c490812506be) (w 0x171c2de800101f2 0x48445082650b8a 0x2fec44b40f98fae 0x228408081a2823f)))) (q (q (q (w 0x7ac14a834e8243 0x1d4c03b8a8482af 0x1f5c5a58d9f0f2a 0x7ac44b87ff0ade) (w 0x2284000889b104a 0x57e1ae829f01f2 0x514057819f00d9 0x12ac22786870cbe)) (q (w 0xaf444b8867110e 0x20942b781570676 0x184c45185d71b56 0x57c07c80011136) (w 0x2dba036c89d1142 0xaa4219892d019e 0x113c343806d0f2a 0x36ac19d88870956))) (q (q (w 0x228c2b785d702ae 0x227415e815f0c26 0x3e4412889710ce 0x1b645080011136) (w 0xc344b68e3f0331 0x29b4057c347024e 0x226c21680190976 0x12ac45080f90002)) (q (w 0x269a067c887112e 0xd5c14f8a6d0672 0x228c309835d1b6a 0x226c44b856f019e) (w 0x2d92067c8a10002 0x1f5c49084bb0412 0x4fc12b842d0032 0x83444c81e50286))))))) (q (q (q (q (q (q (w 0x225c000889b0ffe 0x221c45080c90236 0x228c08f810101b6 0x33c429806d0242) (w 0x33e4428e2280db 0x6ec2ce85730eb9 0x3e617382e1036e 0x1f1208fc2a31d01)) (q (w 0x4d40c34121967a 0x130c2b78954824f 0x18920afc8eb1236 0x5c4184187808a) (w 0x66e0258d9c802f 0x68e04880ef0309 0x162a05dc42d0175 0x4b40ae422b883e))) (q (q (w 0x3c4023426380f6 0xdcc21283ac808f 0x1e2413b8dfe852b 0xa6670387f484ef) (w 0x24a14dc03f0689 0x378a049c03707ce 0x20fc220804501e6 0x20ec14a845b148a)) (q (w 0xd1214ac42d06e6 0x250c01142af8cee 0x178c10d40238ca6 0xb0e12a89648437) (w 0x36a162cc411165 0x157c00a42c9820a 0xb3636d8bf08597 0x292c1bb81610de1)))) (q (q (q (w 0xb466b4818082c3 0x23cc48d80211429 0x33402a4021867a 0x6c60d8801685ab) (w 0x6ec07c8a650a1d 0xb9c2ce82bf0582 0x7c0c340f985c2 0xe8a00fc3b5075a)) (q (w 0x185a0c3c783171a 0x21420ddc10b021e 0x18c433142c1990a 0x138c0be871d0376) (w 0x5f607882f301ee 0x1e5216bc4150e19 0x214a035c79300d6 0x121456281d3048e))) (q (q (w 0x184c00b806d0f6e 0xc601889b683a7 0x25ba123c9670c15 0x3c467b42e78852) (w 0x184c13281d285d3 0x8f611e801683a7 0x1e5c00b84bb1749 0x58c03d807f1ad6)) (q (w 0x120410c407b825a 0x9962d980c08433 0x22b2099c133002d 0x1f52175c06d0432) (w 0x21c40542ed8956 0xbbe08080da810f 0x7ea178c26303c9 0x4b46c041fb8286))))) (q (q (q (q (w 0xbee10582c90036 0xbea17ecb5d1b3d 0x1fc00d42fb8202 0x16ec68f42ff968a) (w 0xbec03643038902 0x20dc24d8dc885f7 0x16d408d805308fe 0x324178815d027e)) (q (w 0x4b408082ef03a2 0x7460fd820b1102 0x133c5f78c4b1a29 0x37840eb804d0332) (w 0x4b40e881010412 0x7ec40a820b1102 0x25f2096c06d116e 0x3241ae83570236))) (q (q (w 0x4b430a80c985de 0x53c6f087e2825b 0x1012081c10300da 0xbbc0da81d186ee) (w 0x13b44498287002e 0x1e8417582fb025a 0x22040808262825b 0x1b4081812d0416)) (q (w 0x333c081c06d0432 0x11747528d50825b 0x18541ab42198206 0x36c0d681d51252) (w 0x6a2096c219025a 0x5a0bdc17b092e 0x17246aa41a99a3e 0x258400d89c7194e)))) (q (q (q (w 0x36c0d682c9039e 0x30408d820b0192 0x36c5d6817a839f 0x5dc1f781a482f7) (w 0x329c2e48acd0786 0x73c0bd81fb0036 0x1854060820b0236 0x40c24a80c904ca)) (q (w 0x258405581748193 0x35ec4948d590036 0x6b40eb80c50592 0x6a0bac0c901b6) (w 0xbe6538165005e 0x59645282d510ad 0x153c6018ceb114d 0x236c37c816511c6))) (q (q (w 0x5ee708822c82ef 0x17dc45341a59112 0x4240b281770986 0x6d40fd814f02ba) (w 0x76430981f7020e 0x3040d280010236 0x40c06d80c9025a 0x1e5c1548c8a829f)) (q (w 0x3d45664177914e 0x19040b240f58412 0x5dc21684ab01ea 0x2a9c0ae8063009a) (w 0x6940a7801b024a 0x184c0fb802f0b92 0x2ac0ec812d0002 0x5c060811b020e)))))) (q (q (q (q (q (w 0x40c22e80c902ea 0xbe06d81ad04ca 0x1365ae8cc30459 0x5a017c101005d) (w 0x1dc5bf40ab80fe 0xa7c03b8c8a8183 0x213c1ae80170f2e 0x21c45388551cc2)) (q (w 0x3532064c1450002 0x3ac079867d05ba 0x1dc38e88ff0722 0x9442618227058e) (w 0x5c708879b0bae 0xbc1148e61109e 0x12ac0a28001010e 0x384442c40f5885a))) (q (q (w 0x326064800101ea 0x362438888eb0231 0x3ac0798227085a 0x10f40a284c3058e) (w 0x1f6207ac02f0956 0x1abc61384bb015e 0x21544548001114e 0x334057c0c901ea)) (q (w 0x4043836e8193 0x1aba066c0c9028a 0x229c454838f050a 0x3240a280010452) (w 0x2be05780cd002e 0x6a064c4bb1259 0x4bc0958011168a 0x6a066c4810002)))) (q (q (q (w 0x40088b450f82 0x266414140f58902 0x9e3fe80270e4a 0x410985350ba1) (w 0x2bc03685bb0902 0x1fc2a1410189da 0x1fe67d892102c6 0x282403f801116a9)) (q (w 0x21c06e8cfb0252 0x12042f481450002 0x5c057806d0b76 0x4417f407f8202) (w 0x120400081291412 0x40918010810f 0x1fc3ec40118902 0x1b40808017010e))) (q (q (w 0x39404c407f815e 0x4a4504803d1436 0x120400080190fba 0x12ac057806d0b76) (w 0x35ac0454099885a 0x302045ca09168a 0x22c3ee87850552 0x120400084770712)) (q (w 0x1dc13540c1802e 0x1e1415e81eb0552 0x42409487cf0fba 0xbc00b809d0182) (w 0x1f6a04ec4810002 0x26ca06ec303010e 0x37404e80f51932 0x1b424080990976))))) (q (q (q (q (w 0x229a03fc07f015e 0xad400d40998002 0x2642b7807b0fb2 0x1b4240801100fe) (w 0x1ddc3a34011815e 0x3045c784bb0b22 0x21c07a8861002e 0x15bc457842d019a)) (q (w 0x1f9409480011182 0x154036807b958e 0x370418640118022 0x3844036407f8e8e) (w 0x44444822d00f6 0xc0c680806c80f7 0x22a04cc011045a 0x3d42168b930192))) (q (q (w 0x38440368d8d0252 0x514444856f0faa 0x8b404c801700f6 0x301c4a7408b8022) (w 0x1b404387d48133 0x201400b8001009a 0xbc48c88510a9e 0x2224116808b1116)) (q (w 0x5a008c07b0022 0x3bc069404d8472 0xc9414c86fa80f7 0x23f44cc891b1bb6) (w 0x12b425287490e8e 0x153c2738c810b16 0x21e2b7842d0bae 0x22e2aa84ad1901)))) (q (q (q (w 0x2760b680fd02fd 0x30a2057cba90c01 0xb4c56b40c18e16 0x3762678d12819b) (w 0x15207ac5a90fd9 0x15ec43b40fd974e 0x40e1b1861c8203 0x9da040c0f30101)) (q (w 0x14f4385411984f6 0x496054839c8247 0x2c5a071c55101c5 0x139c4978c290bd6) (w 0x2ab46918017000e 0x13b416286fd0e6e 0x1be44718e6d126a 0xddc02a843d186e))) (q (q (w 0x4ae1588016800f 0x5a096c2b3002d 0xab400b40c5818a 0x53e15b8016825f) (w 0x5a0aec531002d 0x21400b41638a5a 0x20e0418016810b 0x5a03ec07d002d)) (q (w 0x7e400b4105820a 0x5d60fe801682cb 0x5a0bbc203002d 0x7fc00b41a5839a) (w 0x73611a8016835b 0x5a0e7c233002d 0x84c10740178476 0x51e109814683ab))))))))) (q (q (q (q (q (q (q (q (w 0x14d20ebc2130571 0x42c00241d98426 0x203c7488622800b 0x135405c896e83ef) (w 0x2e62eb84ad098a 0x7e600080110f79 0x74625081d11125 0x7a4065800314b5)) (q (w 0x2d0418e899b18d6 0x15d4701831b1c6e 0x367c0718d7d0aa6 0x23c05a8c5d0b26) (w 0x36b407281d1030a 0x23cc48d863b0ea6 0x19ec33e897f11c6 0x37444d486750ce6))) (q (q (w 0xaf443f88c30552 0xe0de842f00ee 0x2d63bf87390511 0x51a065c5710455) (w 0x123c49b4035806a 0x36741fc86ed057a 0x1434285827d0096 0x26642b786fb15f2)) (q (w 0x14f419783311236 0x940e240e38bda 0xcbc15f88b505c2 0x542012c6650c7a) (w 0x3912022c0450092 0x21ac4cc87770fa6 0x1b32024c56f1152 0x17bc12a858b07ee)))) (q (q (q (w 0xc944748aa91912 0x1243b386970e8e 0x22a443584af094e 0x175c6d582bd03d6) (w 0x1262b781570676 0x38bc25d81e30fd5 0x15bc4cc891b1c52 0x7a62678cd283a3)) (q (w 0x7ee23b87c90331 0x7f63c386730441 0x7fe11e8cfd0099 0x5b40b786ff0035) (w 0x95a101c1950332 0x44456420b825e 0x84e1978d2a841f 0x155445a81310779))) (q (q (w 0x1f45ea41318dda 0x22940ae84fe8433 0x445384e509ce 0xe5c5658e0c844f) (w 0x70427941118222 0xcc42ad8b010ab6 0x8ce09582568457 0x69404a812d04e5)) (q (w 0x15840d284fe846b 0x2ac042801a8473 0x6b409e81f4810b 0x3ac228801e827b) (w 0x5c0998532803f 0x4ac10541ad839e 0x12b42f78e8a839f 0x158411a420b894a))))) (q (q (q (q (w 0x129c2f7800e846b 0x13402f81fe801f 0x7fe0a7835280bf 0x136c13983e50869) (w 0x1ee2063c095018e 0x27c3dd423b841e 0x6fe1bb81be84a3 0x36a08dc11b01a1)) (q (w 0x13ac0b181330796 0x98e1c9849084ab 0x752132cb230e85 0x42c1dc426b8526) (w 0x38ea13bc86915d6 0x3dc43482771776 0x2c3c6f2427785e6 0x9ee47e89431192))) (q (q (w 0x3be0778b8701a5 0x9f600d84871a31 0x792141c16b0795 0x158455841e583c2) (w 0x15c1354285827e 0x75602b81d484d7 0x85a143c02f0f5d 0xaf416f406980d2)) (q (w 0xa4e01787ba8513 0x355a14cc32f1819 0x20c00d42ad8272 0x14c0d642b180fa) (w 0xe92029c3a51822 0x20fa0d6c7c911a6 0x82c07c42b38d8e 0x82e109842d156e)))) (q (q (q (w 0x26c15ac56504e5 0x21215bc00d1ab2 0x5fe6f0817f02da 0x291215ccd710b21) (w 0x97c69280b306e6 0xcec19e8df50b22 0xce430382b88167 0xb160a78a0e8573)) (q (w 0x1ec412b816f05ad 0x3564494814f025e 0x8e600684eb0472 0x283400a84cf062d) (w 0x150a164c55f0ac2 0x3416442d39a86 0xa5425f85368593 0x141c20e84e309ba))) (q (q (w 0xd1c3ab4295885a 0xd4c2d78cac85af 0x341a38d911292 0x45c01a80ae85bb) (w 0x18040c285ab006e 0xeb403483b2806b 0xb8c0db833480d3 0x336c570411785c2)) (q (w 0x8840db82db0542 0x196c025819f043e 0x115434082170752 0x11fc21d883b08a6) (w 0x250c27180690712 0x12fc25d828b083a 0x133c0cc404b885e 0x28c0948bc5002a)))))) (q (q (q (q (q (w 0x1a60068a0d1cf2 0x4a403481e901ad 0x15dc1518d9e80d3 0xb8448882e2842f) (w 0xa8626283f0843f 0x385a132cdf504c9 0x1d34388854d1236 0x15bc262842109c2)) (q (w 0xd6c17a8bba85b7 0x3c415e86530c62 0xbae09487e285bf 0xc42177c15d0b99) (w 0x341a58257059e 0x4c6073813085e3 0xbd639987791c51 0xac400d8039018d))) (q (q (w 0x39e40c0821902da 0x3404a812d048a 0x24b420f86ec8073 0x293a096c56f0646) (w 0x132c20f83f90f3e 0x7ac13042fb825a 0x2d451f8a9684c3 0x55c19e821e85ff)) (q (w 0x2242181c2bd04c2 0x149c182cd5b17ba 0x128c2f484a105b6 0xb6e216856f0952) (w 0x35ca183c6d70169 0x11bc20c430b801a 0xa3c21b84cf0332 0xd644bb8015051a)))) (q (q (q (w 0x151c30183490abe 0x1732146c00d101a 0x184c2dd800103b2 0xa3e0068d8a83b3) (w 0x91a187c6130942 0x27f459b42478ade 0x55c69282a7036e 0x29c2189c56f03d6)) (q (w 0x1eea05ac0b5147e 0x1ef43df87c5010e 0xbb617687e4862b 0xc5e46084ab1119) (w 0x96e0f58e1f04b5 0x12b4376888f0625 0x55c19e833b0956 0x4ec03f43138ade))) (q (q (w 0xe343f28d5b068e 0x12a42168079060e 0x15bc44a88830946 0x85c098820a80ff) (w 0x1bbc66a838d0726 0x1e418386310e6a 0x1e043bd877d085a 0x175c69484a51be2)) (q (w 0x1174179834d00fe 0x25b40ea819880ff 0xbb41a3813b061a 0x13b403f41318976) (w 0x1fe0008131062e 0xbdc17a82bb1295 0x3c40de87e50276 0x222a0eac8951172))))) (q (q (q (q (w 0x1fc0ea84ab1442 0x1fe00083170262 0x225446380f1043d 0x94c4478c348263) (w 0x42c09884ab0512 0x1ddc366869708ce 0xcf419d81eb057a 0x356a0eac56f02ae)) (q (w 0x3c434e86ef1aea 0xc4c44a81310952 0x75425f84d5098a 0xb0415e8157067a) (w 0xc5c2b7807f01ee 0x264c3da407f8002 0x53c0908bfe8263 0x10b43f28a0f053e))) (q (q (w 0xb143f241d58ade 0x75418b420b8242 0x283c3ea41d58002 0x1bbc00082fd053e) (w 0x7542558df10efa 0x29a20eac001062e 0x4ec507896d0256 0x340ea84bb05da)) (q (w 0xcf4318821e83ab 0xaf4270884d0e3a 0x8f403e82108513 0x25940da81ff039a) (w 0x29e4132407d829e 0x266448d86ef04f2 0x15bc34b869d11e6 0x73403e8120839b)))) (q (q (q (w 0x13b40ae842d0512 0xaf407b856f0002 0x25ea108c0f1118e 0x70469281230eea) (w 0x71c6a3838d0726 0x15bc2168377016a 0xaf404080f101ee 0x12a410888b909ce)) (q (w 0xc5c44a88c70946 0x2d609882c10002 0x1a3c63b82ab05f9 0x223c00084ed004a) (w 0x1df437787810c62 0x23f4192877f128e 0x962eb8df10ef2 0x223c01280871115))) (q (q (w 0x2d42eb84ab1b56 0xb0407b8001062e 0x13b418240258262 0x19c453c8e02816b) (w 0x1d4c3c082e900ca 0xb7c5dd872f0e76 0x2d445c84e70102 0x231c254852718d6)) (q (w 0x418b856f112a 0x135c26a84bf057a 0xcc44b74065898a 0x2e2040ccf50426) (w 0x246c3778a791bea 0x350404086970d3a 0x135415e856f0a72 0xef42eb8dab09ae))))))) (q (q (q (q (q (q (w 0x20626284bf095a 0x9403284ab111e 0x1fc0ea80f70582 0x9600083170262) (w 0x17bc065872705b1 0x1cd4377832501f2 0x1dec3be863111fa 0x22a46f887810ef2)) (q (w 0x445385d710d6 0x1fe198824080cb 0xcfc0708ce50765 0x25bc35d841f071a) (w 0x3c07c40b58486 0x19cc33e89990ea6 0x2d415181e715d6 0x12bc253821300fe))) (q (q (w 0x304407a407f80f2 0x2c54188830d07e6 0x256c43483390212 0x1a7c48d86511322) (w 0x22a42dd807f0d2e 0x12442a856f10d6 0x12ec22e8001114e 0x12625384af00ca)) (q (w 0x100c15580b10765 0x25bc346841f071a 0x1df42b7812d0c42 0x1966f8877b13be) (w 0xac40c080d50309 0x396c0d280c7012a 0x1fe006814f03fe 0x1e5c21882a51259)))) (q (q (q (w 0xe4c0f9407f80fe 0x328c285850d1c7a 0xb942a681b5044e 0x19415f832f1bb6) (w 0x21ac45484a100fe 0xbcc25784a70ade 0x1dec39a87810c62 0x37c43bc88fd064a)) (q (w 0x1fe2eb8001114e 0xcbc0078c1f0335 0x229400582cd1702 0x1cd4377832500fe) (w 0x1de43bd877d11fa 0x15bc43588a91be2 0xbcc2eb8001114e 0xc9438f8768801f))) (q (q (w 0x3d4186407f8aae 0xd1c09d82f7035a 0x12ec00083f30fb2 0x21ac454845d0996) (w 0x12425784a7001e 0x1fc1098064801f 0x15bc6f887810c62 0x1d45be40658bae)) (q (w 0x1f42f787970196 0xe3420f885511d2 0x1d412f40b1914e 0x2ab43778a790766) (w 0x2c434b869d1236 0x194265841f071a 0x21ac454845d02ba 0x12425784a70ade))))) (q (q (q (q (w 0x215400088a71b56 0x36ac03240b18bae 0x26945f840b58bae 0x25bc05a83f907ee) (w 0x153c115803b065e 0x36ac05888a509ce 0x12bc024800f10aa 0x6ac2b785d7094e)) (q (w 0x1ee44538889115e 0xc3c01288a910d6 0xe4c455400f8002 0x2fbc1014025871a) (w 0xa41c0403b9252 0x59465582568053 0x252418685af059e 0x12600683470276))) (q (q (w 0x744488a9f127d 0x31a448b85270cd2 0x3425484bb098a 0x1c744fc8526803b) (w 0x7414484e10aea 0x21fc46182db117e 0x1f8c27680f10bd2 0x53c6ac401d885a)) (q (w 0x740ce87a1046a 0x224c3e187e3090e 0x76006800f115a 0x7442f80490fc5) (w 0x20fa00ec00f0942 0xddc53f80cf0726 0x12645b88c301be 0x178c0b782d10c01)))) (q (q (q (w 0x1b6437a80488163 0x131463586c705be 0x230c22e84d509ae 0xaf445b84a910fe) (w 0x1c7416f86de8093 0x3c414484e10aea 0x1a4c15589a6816b 0x12a425185271a4a)) (q (w 0x287403183068173 0x15bc05c83f3071a 0x25c5a84063829e 0x15f450e875f0562) (w 0x18c45f8175053a 0x70412b82750146 0xddc49481c70162 0x21fc46184a10072))) (q (q (w 0x22b421682bd116e 0x67400687a1029e 0x2834024842d016a 0x17a443f88c30fc6) (w 0x22b407884a90946 0x25b41194049916e 0x1f8c09d8a0f0162 0x33a031c00d0976)) (q (w 0x250c48d8847199a 0x1c4c388806f00ce 0x3c421684e118f6 0x19e45b88931186) (w 0x6743f182c50f41 0x12442f806300ce 0x22b444984a90942 0x283c05881ce8093)))))) (q (q (q (q (q (w 0x740244063801a 0x9fa00ec00f0f86 0x23a44b282531776 0x192c324897f11e6) (w 0x131463585270502 0x12615e84a909ae 0x274c73c809101d1 0x33641a9824f019a)) (q (w 0xb41244067801a 0x6040b6818b01d2 0xd244948e79012a 0x1244c087a100ce) (w 0x21fc46184a10fc6 0x224c3e180f10bd2 0xe244924049801a 0x121c56484770c9e))) (q (q (w 0x1f8c09d87c3115a 0x1f0c07884bb09ae 0x74024885f1126 0xb4a033c00f115a) (w 0x8c42d6848705ae 0x4ec1648bc70c02 0x26043d085c30fc6 0x22b43e1889301e2)) (q (w 0x1bc02d88b680df 0x74024885f00ce 0x224c3e180f10942 0x236200ec00f115a) (w 0x246c192894d01f6 0x175c389871111fa 0x7460788ca8093 0x1e82007c00f115a)))) (q (q (q (w 0x2eec0a9401d9696 0x1e847518bda80cf 0x2c62df8d3e80df 0xb8a05acd2709b1) (w 0xa61c0802901da 0x11fa05cc667127d 0x20ba066c1930f92 0x26ec10940cf86f2)) (q (w 0xa9c2c4896f05b2 0x8e206ac5d70546 0x37e0b185bf0252 0x80a070c00f0fc6) (w 0x5415b812b06a2 0x345068129024a 0x4ac0978c4c81d3 0x3d6006855f056e))) (q (q (w 0x64c0ef81790431 0x1d7c074840b086e 0x4a46c580f517de 0x346c780ff141a) (w 0x3d62af8bee81d3 0x24a40978203189a 0x3fc07481a51ab2 0x3c250812902fe)) (q (w 0x232c07087e3001a 0x5c133814881c3 0x11fc1568c1100be 0x30200bc5ad0b46) (w 0x250c4718ad50386 0xb3470b838d0ef2 0x18042ea80170976 0x351c2a6803f0ade))))) (q (q (q (q (w 0x3fc6c7815b0ade 0x4a4031817f01ca 0xddc456842d1186 0x3c29984a11126) (w 0x1f8c45b88bf09ce 0x60200bc0e11196 0x18040588d69031a 0x160429485ab0b62)) (q (w 0xe8403080a9014e 0x5fc6c7815b02ee 0x16fc00784a10252 0x232c07080170fc6) (w 0xf40558d8e802f 0x5c01ec7e31412 0xe341174017801e 0x87c14f8caf0726))) (q (q (w 0x73419c833d06a6 0x128c15e81eb02ae 0x17e216856f0952 0x37a42d789c702cd) (w 0x17c42f83471292 0x3c46181450452 0x232c00b889309da 0x17e00688ad0942)) (q (w 0x51c10180f5015d 0x2a12030c00d022a 0x2dac29486d903c6 0xefc3d08c9d00ee) (w 0xdc1c283e1017e 0xd4c14f806106e2 0x13ac2df81290942 0x3c6c783a101fe)))) (q (q (q (w 0x2fbc0c7896280c3 0x24a465585ad0162 0x3c2508d8f00c2 0x158401d4061801a) (w 0x61401a802b0abe 0x3c09484a11bc2 0x60a015c061001a 0xac45f40358b5a)) (q (w 0x1f8c465801700be 0x221400f88468057 0x98c53f838d0a4e 0x1cb451f899100e2) (w 0x514114842d0ffa 0x7e461800f0952 0x39403483491cf1 0xaf400181c70f42))) (q (q (w 0x3c1bb81bd0942 0xb7442f403b801a 0x3c25081290076 0x232c3f1801f117e) (w 0x5c449802b116e 0x444568c0f115a 0x37d4173400f801e 0x246c377867114f2)) (q (w 0x15bc34b869d1332 0x1314046401789ce 0x14e44ac83e9097e 0x7e15e80f10512) (w 0xae048808309b5 0x53c052819910ea 0x21d401689ce8077 0x25c23b81850302)))))))) (q (q (q (q (q (w 0x53c01d875f035a 0x13742cb895c805b 0x24a401684bb128a 0x7c0ce87a10072) (w 0x3c2b787e3141a 0x224c07885e91186 0x34456842d117e 0x198a00fc7c3090e)) (q (w 0x6ec31889431846 0x1c4c73584c5021e 0x138c14483e90e3a 0x121c627402d81e2) (w 0x924112808318de 0x53c052803b1252 0x133c016819d0f42 0x3c2b787e3085a))) (q (q (w 0x224c2f4887f1186 0x312c45f87c3115a 0x7e006801f096e 0x1c4c2ba83730045) (w 0x28e401689590e3a 0x5bc55a402381e2 0xec0198083143a 0x34494814f122e)) (q (w 0x246c10f88e0805b 0x1c7438880210c62 0xaf44a284dd0b2e 0x1e8401c802c8067) (w 0x21fc2438023033a 0x10b401984bb003e 0x1f0c44980f10fc6 0x3c46188ad0bd2)))) (q (q (q (w 0x1e840a7802a805b 0x8c48b8c4b033a 0xcc25d8487005a 0x230c00787e3085a) (w 0x3c445685e910fe 0x3400f87c31126 0x4ac09782f0803f 0xae2e18a0f0276)) (q (w 0x7c016c85f0fc6 0x1bec48e8298803f 0x1314692803992de 0x320400c8557097e) (w 0x230c007842d0116 0x22fc2eb8dab10fe 0x140450f80668077 0x194c01080050d06))) (q (q (w 0x1c74388832f0662 0x175c2168a39140a 0x23f4516817c800b 0x17e43287131cd6) (w 0x1643f88c30009 0x141c002819d0039 0x3c30a87e30076 0x1f0c456801f1196)) (q (w 0x10fc3e64005801a 0x14016401f8882 0xb64df8cf4800b 0xee19783310d05) (w 0x137200ec01d0fc5 0x1c4c4348a97187a 0x186216864b0da2 0x11d4281839b0595))))) (q (q (q (w 0x91c45f85bf09d6 0x12ec35c81170636 0x107426e8741077a 0x17a443f88c3001e) (w 0xd12031c8b7085a 0x85c022821f187e 0x246c4ef86ef152e 0x1c4438a87170ca6)) (q (w 0x6d40db80630e3a 0x10fc1b883731552 0x116c2cf85970876 0x25fc4a1829108aa) (w 0x28342438a4900c2 0x3c446185e90fc6 0x14456800f1126 0x10c00e40458f86))) (q (w 0x224c002800f01e2 0x185400688ad0f86 0x345a54005808a 0xec1bc80b8803b) (w 0x25fc4a1802108b6 0x3c4016864b0c92 0x458bae 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,74957127495289302143016977),(2,136353871495221),(3,463926292795531286),(5,563006585048907836),(6,163),(7,14429167669),(8,2039961),(9,4612149942521160179737),(10,14631420108),(11,51343581527656539716781810379662049335),(12,4612149942521629999184),(13,9798992004),(14,17181171857),(15,3911173661122858901573),(16,1860053720004730927),(17,1382790498151228753733351546500297401364119577),(18,2150190460838805019495259122638869),(19,3800484189479467655209),(20,6572263312873585897289868238012441),(21,118209782210600),(22,37783433282875301598502932),(23,1253428),(24,33249039131141550169653268),(25,20605184110272963879782424474057875476),(26,9261305975277803004039),(27,1613965),(28,1393940871747415074521602609242898330498220076),(29,14610384314609596538926),(30,1117011469273341992),(32,999917878962077875),(33,3579082704007037354001),(34,46691668915619141363123946177750695961),(35,93694924242954495960981525),(36,7160000107138863617761387345272885),(37,94318631800948539581228465380818952362579947086628915799593937472376046501905),(38,1044926384022028328),(39,6896281736338326593700355950043156),(40,125906028175412),(41,74961887246231851682398248),(42,8322211925),(44,11006279701),(45,454910295165706260),(46,8194856081165756330109406619574276),(47,20771155055677524580056668564432879641),(48,8438017250199408067655329269489689),(50,170158797820734330974146128012756572766228),(52,76472491046348341051031697),(53,139102583390224),(54,14362550358),(55,74958713915301082781974553),(61,97867541815348),(62,51179983926254737840340937248361218073),(63,93091900345844505076146196),(64,20771337624602265640401160169958318105),(66,84122438541352),(67,37782843036627081600974901),(68,1035937327514755217),(69,563006584780357709),(73,138553297772692),(76,77375753956342839862763558),(78,120956950569012),(79,74356907868082182910910549),(86,12282011700),(87,9335115476717939490980),(89,275400254509589969507562483903536523255708972449333281),(90,549710364954001423876549165191),(93,1585335794821480533),(94,15938549880221713530900),(98,95118829191208),(99,792728653180051592),(100,1004371443762987056),(101,202317388111951),(102,609136020754357694534232785046),(103,1477227412390617093),(104,11946721332),(105,97867541938228),(106,170158797557030816058875533770407606034452),(107,16980353230),(108,144293847798449069675703121449807792717828),(109,11007066164),(110,972895730904850567),(111,76473081517829871952404520),(113,8376944684264990285325820200656936),(116,344406966057380309293724939847649763434536),(119,120958225522740),(123,1491011),(124,59489200056007330630532099528118837268),(126,436896998315434009),(128,549495786166476847),(129,252565763055637102942576877574),(130,90718635196456),(131,12282388532),(136,31133049957863237821300743),(140,1720571877149515823),(141,12550701108),(142,25994340335139282386731012),(143,1657381293090267177),(144,9297843639466133823521),(146,69521425950598187573305479),(147,968378385771298868),(149,11879686184),(151,11879702568),(152,1134990675491397656),(153,125905154768936),(154,118209782145156),(158,968374534258720808),(159,125905692565556),(160,202322018680912),(161,125905155432500),(166,12282265652),(167,11879456808),(171,4058747601066272399401),(172,1153060604707446836),(174,136904835899432),(175,1860043277463117846),(176,3800484193329771479060),(180,3579091739247529984008),(181,15235055668),(184,118208171499572),(185,77380587363610564528054324),(187,127004801294376),(189,6510272596),(191,8117535753773530644520),(193,8523368657784919023751),(195,111226783863323117767434264),(196,12282134580),(200,118209782210612),(203,1121500773101920308),(209,120956010930228),(210,125905692565544),(211,16577232948),(212,1121531562515169320),(213,684599925623136277),(215,26297272838395678129823769),(216,125906362728488),(217,563006585048891477),(220,1112516666678607924),(223,1878069770868924469),(226,10773348923201055662084),(228,1204276),(229,125358687887446),(230,51343946611029102957095082544855441458),(232,15237983500613383798887),(233,139104932773974),(235,797232803100098601),(236,1139547610224975913),(237,1031429330310545460),(238,8449626711987856973876),(239,8191151594932198842510),(240,10000318516),(242,15369027636),(244,7933032301282249064593),(250,968374536339898420),(251,1002834193910409017964586123268),(252,16710942744),(253,69521425955105634350522518),(254,3800452643940171300872),(255,12751872040),(256,138546787024920),(257,67102393526068135846920324),(259,65969227100266820102851095985805008900),(260,8449469062358915776564),(261,76169078828667935293505569),(262,563006585048932437),(263,1253472),(265,1387177408666705940),(266,1878056576125411380),(267,202316649455657),(269,139100771573812),(270,100616455315591),(271,762608544811195802385639653396),(273,1878069770868924468),(276,548888),(278,835668),(283,16624574865259053319356424),(285,786456),(287,10330424401798520537095),(291,549498535079968830),(293,886467830881747137868582928404),(294,1022646678062650957788982468678),(296,4990037328446152101453917705642008),(297,11363433067675876794373),(298,127008961364008),(299,102266259734690),(301,61150776085974898847172365977511075865),(303,911157118285149348113598971920),(304,765078984612911344560489439257),(305,1477237309136248839),(308,102815344263220),(309,126455045546025),(310,68726255525973),(311,1589827299619299369),(312,76170739170731012766859318),(315,3300891426404821256051907812433014306187190276),(316,128461577598983638876569647),(317,126038966321514534566322261),(318,614092616614777674150058279044),(321,1044961018638409780),(322,9335083922380335226932),(323,100059182432280),(325,15385039471619370033193),(326,77380587539282839725596831),(327,17181941980),(328,15384998935372755279892),(329,125351036878872),(330,32156827594452463415240287064807661704375915708432),(331,103065538303612107117674551),(332,1711436584052023349),(333,102763675765575525170003988),(336,436893149622157344),(343,8052958443916356020440079561826310),(344,80274080735272),(345,119997989120278745416581188),(346,9334975835989278490764),(348,202316515508287),(352,1135007168165814326),(353,51513832081292395226898473336812388377),(355,563003285574426644),(362,53332153114679),(364,517249969381982002508687944186045084901422),(366,76473081477297476916732054),(373,136353871503511),(375,1153058410315161640),(379,1121496924475875478),(381,11419163621355488904498668073482823094222656446489),(383,3800466180029767032857),(384,68726255485013),(385,20605265262197018317329283460825817108),(388,3578974621465345032199),(389,16980582620),(390,104465886920854),(394,623991301446859397812363632664),(395,1135033556780458077),(400,228705666981956),(401,563009333962194992),(402,1711436586065240109),(404,4990007617582793082260203461935129),(418,102762605791365006471888902),(422,7181353014),(435,224307217989731),(438,37782326446705681499455508),(449,8412152194057900466201),(463,609136323133350497794323972231),(478,15053020595190753755202),(482,1121514516997619871),(494,12544276913065118244884),(515,37782510923167361879416857),(526,193520556802127),(529,12986944728737727643665),(532,1657385142790660173),(533,1657385143260258321),(539,1712272),(551,37783433282871452972195881),(571,999917878962077846),(574,3121521),(585,14056914439506230026321),(601,168797668150216573936684183442075429158916),(613,262472306053458114634320543810),(620,8191322758108935544991),(621,932341889620869256),(637,15385147558008749203476),(642,111233277801860082050605073),(674,32946955232168386186657838),(700,1720442134777831503),(703,139103657705574),(781,1769950938648330244),(783,3449113),(792,3547445),(794,3137889),(796,3481873),(798,1769972931565568044),(802,15089657353967874932752),(809,3547417),(815,3318049),(816,3350817),(819,3252517),(824,1612345298024587311),(827,14647097636781151133702),(828,3481897),(830,3547433),(834,14499618272979467206722),(835,1819512527466643500),(836,1842030525603495980),(845,1711554783766814797),(849,2548009),(854,3547447),(855,6912983127),(864,3187015),(866,3252549),(879,14610298737421724516418),(880,1878068121400131634),(881,120407194763404),(886,37782953658532082238308398),(887,3481969),(893,210015110357054),(920,33249260383959851418828825),(922,3449191),(923,3481959),(926,1040432130780553366),(928,307042076661112988414421516332),(940,17181900983),(943,136354073264332),(955,1860043277261529129),(996,15436669071),(1015,571993285661066193087746924678),(1055,99143944944950097314693188),(1056,194070715285542),(1061,3800466176180469702681),(1063,140749770604689),(1076,10330559516385485201430),(1082,1117010915759415428),(1103,1860078462707753061),(1128,1010273924621897149609019056194),(1135,486445391383396400),(1145,3383607),(1147,1265545583842967574),(1150,3416445),(1152,37783433354953239219109968),(1153,4612172460519766794272),(1159,31133049971380634846961686),(1162,1396149973036736534),(1163,69823657410009289765150852),(1165,3383679),(1169,4612235518062315143248),(1172,105014904504479),(1173,1481744757457207334),(1183,6247705145133938837241673724141572),(1185,3416405),(1186,29319919527918515348176916),(1187,3514721),(1188,118209782366367),(1191,4501501006573151379494),(1195,33249260505569135985737753),(1196,29319845709414273399390228),(1199,10330613552982870114321),(1202,11363577185613537116185),(1204,3023207),(1205,10330613552982870097937),(1207,262470492037476332793191841836),(1209,1481734860644581396),(1215,3416373),(1224,3514709),(1228,3383655),(1229,210013231210558),(1242,9076798002144060530711),(1248,37783433282875301464145940),(1252,9187509973085032554550),(1253,3910993503941745344556),(1257,8117364618637360636044),(1263,3449161),(1265,436899746087698440),(1266,1297059234885861385),(1275,29319919527918515213860884),(1280,7748434239112925577363),(1286,139102919516319),(1290,1396149973036736550),(1296,563006585048907817),(1300,6530877072654057218190),(1302,208915598712924),(1305,17180655670),(1306,1026920778988101686),(1308,193520556802080),(1309,17180557328),(1311,3514697),(1313,1477224662940590105),(1316,454910295165706265),(1317,1531279404817883156),(1326,4612100396326377136148),(1329,5839118344),(1330,2150190453584585897409895756611588),(1338,1026920776303419446),(1340,210014103363639),(1341,15827698275141298602004),(1342,16980574422),(1345,1661854653530554376),(1347,463922442826866726),(1348,1589793210866278417),(1352,210014909079601),(1355,1477234008789426201),(1356,15200680126069894455316),(1362,14056914439506230026281),(1364,11363577184513824161817),(1366,3481929),(1371,1657393387718156329),(1372,1261038133911388167),(1374,29319845686869884097691656),(1378,139104932790455),(1383,2951794321361308123144),(1385,26297162157928486757777430),(1388,10330424401798990340103),(1393,1261030437799796758),(1399,1612349146651058246),(1407,187472101801992),(1414,8485934667303068442649),(1418,56494339993990114379708428226505752596),(1425,33551491928950896100589612),(1426,16980582590),(1429,563006585048530982),(1430,31133234447846164322787348),(1434,24025817155),(1437,549495783549231145),(1454,15435948116),(1463,563009333223882800),(1465,1860087258330939479),(1468,463918594066292761),(1472,1612349146651205670),(1477,208915598712892),(1480,1035907085977919529),(1484,54500497985454437489163651991176626182),(1493,1135032458745126981),(1497,3023159),(1500,102266460979345),(1501,14647012062339038109700),(1503,1612345298225913897),(1508,1130522268155822230),(1511,1612349146651205719),(1520,136351925542928),(1522,136352194052112),(1523,194072191680574),(1527,1117015317564457119),(1537,15385147562959034818596),(1540,208915598762076),(1549,1720443784045273175),(1552,10330559509787811454981),(1559,14020088513049668231213),(1569,210014103388219),(1571,3579091732649654616072),(1572,1477224662806372377),(1573,139104865722574),(1574,9335115471767049961634),(1588,14942340134597927993410),(1589,14610298741271156064322),(1590,227061969928302),(1591,14027423943),(1595,1585320401456799761),(1597,29319919473846178935898120),(1598,140749770522648),(1600,563009333962178640),(1607,193520556818524),(1611,4612172463818771251236),(1613,139104933036248),(1618,4058720595962860273696),(1633,563010433473847383),(1642,549498535080083536),(1644,104466088214673),(1648,180324470562833),(1669,7932955736241568268438),(1674,1139548160047939789),(1676,9076798002144061571207),(1682,262470492037476332793527459884),(1690,139104932790487),(1699,4058770140507771895876),(1703,138553766576195),(1708,96768567296159),(1709,7464233776522707283905759834374210),(1712,15435694147),(1714,4706086072895540253909463344054357),(1726,1396146124611772457),(1731,51509734935509093791522631834990166022),(1734,1121515609998917656),(1735,136349710721158),(1743,202317522280496),(1749,549495783079452719),(1752,968389931113570457),(1754,17181368479),(1774,24696938576),(1776,968361341327933576),(1784,210015110357086),(1785,2535571103424878000936832075292727),(1786,202317522141229),(1793,4575269945379467411500),(1800,6913007703),(1807,24696938593),(1821,1783483730447704105),(1837,105015642783906),(1855,15089819494548301324294),(1860,139102583701558),(1865,516145),(1870,563006582968270886),(1876,1116971878934913049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2652660 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x18e1bc8973019d 0x1a1c22d837903ed 0x1a5c34f80211322 0x166c071406781e2) (w 0x250c47e84550be2 0x2f42eb864b0c92 0x69413940718ca6 0x110406c4083812a)) (q (w 0x250c010825308aa 0x3c4325864912fe 0x1a8c13b4021857a 0x19c4b282531b0e) (w 0x844348ab90216 0x2974198832f057a 0x342a010c5d701e2 0x1f2426c85b504d6))) (q (q (w 0x66405a87ee811b 0x2ae0068256814f 0x5ca058c00d1251 0x345dc40b5801a) (w 0x2f60068cd88173 0x356205fc00d1899 0x3472d40c1801a 0x366006884e819f)) (q (w 0x76a070c00d122d 0x344e940e3801a 0x3ee0068a2881eb 0x77a07fc00d0411) (w 0x34101410b801a 0x7ac5418d9e801b 0x9bc26e410f8ade 0x35f45d98216822b)))) (q (q (q (w 0x2360468198822f 0x48e25d884109b9 0x162a096c2eb0009 0x1d240e6899107ba) (w 0xb8414884bf0d3e 0x4ee15e856f0066 0x4a4224816d0199 0x3ec0bc84da819b)) (q (w 0x49405484370326 0x2146f080a99b1e 0x1409484cf019a 0x2fc09780c0819b) (w 0x5fc074855f034a 0x28340028c4b0ebe 0x37845008084817f 0x3a62d485a70252))) (q (q (w 0x334074815b0151 0x2a60028129099e 0x6d4375889f0099 0x3940ad81611496) (w 0x2fc0bf88b70a66 0x15bc00780a91896 0x1360028893117e 0xd7409580b106ad)) (q (w 0x13405fc6150153 0xf6002803d0fc6 0x13603b82a9021d 0x12ec0ca816f17ca) (w 0x217c0ab81150672 0x4b42b7842d001e 0x78c0914077915a 0x1dc1a3830d011a))))) (q (q (q (q (w 0xf4096842d001e 0xf63f188ad117e 0x230c072829b1b1d 0x15e431a841c80ef) (w 0x363c0bb839e819b 0x16c422480851bc2 0x2fbc3af839b08fe 0x216002803d0b7e)) (q (w 0x13146358aad0565 0x39452589f70de2 0x2141e984b702fe 0x283406f88b706ee) (w 0x230c43f800f08ba 0x224c216803d0a0e 0x1f8c45680bf000a 0x2852042c00505d6))) (q (q (w 0x1ab44a18047009e 0xa84271871d0e26 0x1314019404f885a 0x1de46180e500ee) (w 0x1a143608373107d 0x266c0cf865d0cb6 0x1d243bc8505083a 0x10b433a86d10e26)) (q (w 0x157c1cd875e817f 0xdc421d850308fe 0x116c22a84bb036a 0x230c007803305c6) (w 0x17a415e88930b7e 0xa5206fc03d09d6 0x2ab437789470a0a 0x11c35486ab0cf2)))) (q (q (q (w 0x2fc4bf894301be 0xf4283814510fe 0x14449804f085a 0x37e22e800f1186) (w 0xa2c02d86a5008d 0x3c22e80df116e 0x277c02540479126 0x1d4c3a3874b0cfa)) (q (w 0x10b426e86071b3e 0x1bbc282404b8552 0x1c5438b867d13be 0x1a43d0804b0e3a) (w 0x250c10f807701d6 0x230c43f800f12fe 0xf42df8507028a 0xaf40028893085a))) (q (q (w 0x11c19c85e9022e 0xae426e404b941a 0x3c02587130e92 0x12e5068047085a) (w 0x16c3d080e500d1 0xce402588b70006 0x144498a0d008e 0x11e5f380ba8007)) (q (w 0x23f414c869b12dd 0x12fc05f804b9286 0x11740278047098a 0xaf42eb844f022e) (w 0x31a402480ba808f 0x23f4370869b087e 0x1262eb82bd1286 0x2ec41f837318d1)))))) (q (q (q (q (q (w 0x1243688713083a 0x1a1c34486c906ce 0x22dc023833b0c7a 0x232c2eb826d089e) (w 0x117415e81170006 0x514461887f001e 0x224c216803d0a0e 0x12dc5f74003800a)) (q (w 0x91416e80bd014e 0x1cf46d88615059e 0x217c6da83471292 0x14456803d0006) (w 0xe00287e30252 0x212002c32f0dd9 0x5041ae40038006 0x292c2b786f10dde))) (q (q (w 0x1e9421680f10fba 0x2a43ea87db0152 0x16ec000861305de 0x31a40e6805c807b) (w 0x97a023c4bf057a 0x246c377827914f2 0x1bac37886ad1332 0x11c1b9845b0dea)) (q (w 0xaf40118033033a 0x3c421680630ade 0x184c05487d88047 0x53c1ae403d807a) (w 0xc007803c808f 0x34946d58038807b 0x12fc3ea802b10a2 0x320400c80cd0aae)))) (q (q (q (w 0x225421685d70116 0xe64468863111e 0x37746fa804b1ab5 0x266448d86ef0232) (w 0x131425f837706e6 0x329438987110e2e 0x10b451c803112b2 0xac3ee40318ade)) (q (w 0x126216805f10b2 0x1f4197833100cd 0x2164022802d1572 0x6743ee879b0056) (w 0x175c458815d0092 0x445d88c104da 0x5c03e404581e2 0x8c2e484c5097e))) (q (q (w 0x1e8c430801d0066 0x446387e50416 0x67402280f1085a 0x24fc55c8066802f) (w 0x20c058402381e2 0x28d43c7814f03fe 0x33a024c02b0a9a 0x1e140a781ff0106)) (q (w 0x8c02487db0f9e 0x19a40e2836d065e 0x14f42a6855718d2 0x640458c8100e2) (w 0x67400b81b30bae 0x3c4022803100c6 0x7c474e4017885a 0xa5c69282af0726))))) (q (q (q (q (w 0x155c3d2802b0f5e 0x320406684bf18d6 0x15bc2eb80190116 0x5c3df87bd0f8a) (w 0x401c842d1ac2 0x5e01e8003001e 0x12642a802b0fb1 0x13e07885d7005a)) (q (w 0x8c6d586670075 0x124011c32f0bae 0x1c40318c810aae 0x22a40d9886b01e2) (w 0xe9c577403b809e 0x250c39a845b08aa 0xce437d87790ef6 0xec218879703fe))) (q (q (w 0x229c45780f10ade 0x3c00b87b91112 0x5e01e80030002 0x1e4c01dc6130039) (w 0x126021803d8faa 0x1bbc571825b0239 0xe4c35686530cfa 0x28e44f1871d0e2e)) (q (w 0x13e07680e700f2 0x124027819d0079 0xf60008863111a 0x47c15181e71505) (w 0x277c0148c488093 0xafc3b9876d0c62 0x1b1402486ed0532 0x320406684bf18d6)))) (q (q (q (w 0x175c04380190116 0x1e4216803d112a 0x1ed44468863111e 0x87c0ab40298002) (w 0x1e6a01ec2bd04c2 0xee00087dd0076 0x162c1b984bf0e81 0x312420e84dd1bea)) (q (w 0x10b436887130e92 0x143417c834c809f 0x194c4cc821f10d2 0x1d043a98747048e) (w 0x2aa40668d5b036e 0x167c2cb859b087e 0x250c22d845506e6 0x15bc024804f12fe))) (q (q (w 0x10b46b085e90076 0x1e402180011492 0xee22e802901e2 0xd1c1e282cf0179) (w 0x1e6c010885900bb 0x445d88c10fba 0xf402e886080bf 0x15bc46387e50f46)) (q (w 0x3c4021805f0092 0x1202ec079085a 0x320452e80cd097e 0x12402e85d70032) (w 0x1e4021803b00be 0x358422e802901e2 0x1eba01dc001085a 0x1bbc6fa406798fa))))))) (q (q (q (q (q (q (w 0xcec10f8e030d3a 0xaf409d8157022e 0x19c02d856f085a 0x1ef42f487bf0c26) (w 0x10b46b080290002 0x310c71d405b8002 0x98c1ac86770672 0x1c5414f891b13be)) (q (w 0x10b42718ca50e22 0x42a034c56f0f7e 0xa341ac80d7014a 0x1e0c19c84bb0f76) (w 0x55c08a80270f4a 0x19c2b7842d009a 0xec00087bd0c26 0x3292013c45d0052))) (q (q (w 0x25bc151804913ca 0x19742168a5d065e 0x15bc3df8d610d0a 0x12fc2eb80cd0116) (w 0x10b400c8c810aae 0x7b449540678f7a 0x19c33b839304c6 0x19e00c808b18d6)) (q (w 0x1ef42b780270f8a 0x10b46b0803b0f7e 0x9e22e80290002 0x28ca01dcaff08b5) (w 0x3c44548613007a 0x1e42f480490ade 0x21ac4448001114e 0xc0c06c8854807b)))) (q (q (q (w 0x3c4454886b0c26 0x17a444488a70ade 0x1ee401e84310f2e 0x31b201ec0270002) (w 0x132c04686eb0bba 0x1de22e84bb162a 0x2ab422a801f1485 0xec325864f1286)) (q (w 0x7ac161401f80f2 0x1cc203ec6310d5a 0x116c1a283a703da 0x3240464083883e) (w 0x1f640d083470552 0x21a40aa865f0212 0x1e4024801f0d0e 0x8442a88a70ade))) (q (q (w 0xcc419788a910d6 0x352042c0f114ba 0x3c422a8083087e 0x20e20f84270ade) (w 0x37c408480770fb1 0x1bac329891b10d2 0x109c20f80830dea 0x22bc0108855010a)) (q (w 0x229c078856f007a 0x1ee443588a91112 0x3c00b8001004e 0x42443440178006) (w 0x16ec64d80388043 0x21cc02240278002 0x9c2dd8c9b0002 0xe60078003002e))))) (q (q (q (q (w 0x2452018c0f10061 0x1ab455686ef0166 0x52c26284bf10c2 0x27dc01586f50de2) (w 0x2eac2b7845b0076 0x10b46a780f1118e 0x155c011802c807b 0x320403885d710ae)) (q (w 0xf404f88b30056 0x10b46a780f100c6 0x1f9404f87da8047 0x10b46a780310046) (w 0x326c00780270072 0xc2dd80170352 0x8c11483148047 0x16ec0008c9b0352))) (q (q (w 0x8fa011c0170006 0x87c1a28bbb11ee 0x25fc4a183730dbe 0x18c01d84c5097e) (w 0x45c15e803300c2 0x1e445d8859111a 0x255a013c0f7085a 0x42423b83890ade)) (q (w 0x1e415e81eb046e 0x21a44da84548057 0x2144030801f1286 0x10b422e802b069a) (w 0x1ddc4a28850803f 0x4241c4847b0876 0x194c4ef8151152e 0x137438e87110e2a)))) (q (q (q (w 0x1e4013801f0976 0x16ec0008ac5085a 0x117401480f10bd2 0x2c8c1c68956803f) (w 0x3024109804b14ca 0x6dc220843f11fa 0x250c22a859f05c6 0x12402e80f112fe)) (q (w 0x10c1b0837300be 0x18407880630076 0x7c03c845d0052 0x6dc184401f885a) (w 0x18f430d8373053e 0x197433083bd06b2 0x131425f83390676 0x45c08a8157033e))) (q (q (w 0x184c3d78069009a 0x16c07580f3158a 0x1efc114845d0ade 0x1ed421680010f7a) (w 0x15bc0334027803e 0x10b43de87bf0452 0x7c3da80270f8a 0xc000800f0046)) (q (w 0x5c69a401f802e 0x16ec0d440238006 0x28b42498c80804f 0x2294014c56f0a9e) (w 0x22bc0138001114e 0x7c00b8003001e 0xc0444640238046 0x18c407c40279162)))))) (q (q (q (q (q (w 0x1ccc3b981b7166a 0x175c27d85f51382 0x1bd439d824a8057 0x742018c07d03d6) (w 0x1bd437586530042 0x2b1445780850106 0x15bc0d5803110aa 0x21ac45488a71112)) (q (w 0x7c00b800f0002 0x7c3dc80030046 0x932001c0030022 0x3e1c7856f1332) (w 0x18c4109807f12dd 0x351a00bc2d90ee6 0x7e1ef83db07ae 0x863d0819d00dd))) (q (q (w 0x232a011c40700a9 0x1f8a018c00314fa 0x17a4019c6150152 0xf609580aa8073) (w 0x116192847d156d 0x224a025c6150eb1 0xc450805b85aa 0x17e058800c80bb)) (q (w 0x217c01885e90095 0x28407d403180ba 0xc601888ac8097 0x1ed202ec0110f7d) (w 0x1b43db40618022 0x1a62de81a880cf 0x7bc3a880cb12dd 0x129c2f7832f0662)))) (q (q (q (w 0x6bc5698a7b095e 0x10f415e8113165a 0x74c451406f871e 0x184c05487d480e3) (w 0xc40388055112a 0x31dc03540778006 0x3a245b980d90e22 0x15fc309884b0986)) (q (w 0x225444480610002 0xc4038805500ee 0x14016406b8006 0x12fc2628081002e) (w 0x36ac216808b0ade 0x129403240058bae 0x10b404580050032 0x2a5a002c5d71b56))) (q (q (w 0xac3b6802513be 0x13144b7832f0532 0x1e402484d7097e 0x10b42eb80450116) (w 0x9670881f8802f 0x214a008c0110f49 0x83444c8069000a 0x227444d888701e2)) (q (w 0xc4000889710ce 0xc0a2848500d6 0x8c0348858800b 0x4453888d1162) (w 0x1a403788548047 0x22a444488a501e2 0xc40118e1110d6 0xc0a2848500d6))))) (q (q (q (q (w 0xc5c0134023800a 0x1cca013c5e9114e 0x38445e78889037e 0x8c27680270ade) (w 0x1ac0188001000a 0x8ec0128066800b 0xc400180050047 0x2af400b8018800b)) (q (w 0x10b425580f100f2 0x219c44e889b110e 0x1ac0188001112e 0x223200bc003000a) (w 0x9600088a701fa 0x44408686cf1731 0x10f448780f1001e 0x222442a8a63098e))) (q (q (w 0x1e4357886b1152 0x15bc661838f16f2 0x1ac0188017004a 0xc40018023000a) (w 0x1616a80668007 0x3e1558c690d21 0x10aa00bc12f0079 0x2da011c96f0a8a)) (q (w 0x1cc0ce82a90866 0x9e001802e804b 0xae001802f0f85 0x43c2b786150131) (w 0x7ac03c85e90bae 0x12cc6358422805b 0x2b644af896b1776 0x2f2468a8014805f)))) (q (q (q (w 0xa14058848703d2 0x283409c83a101f6 0x2740d1801b0142 0xc10d40318006) (w 0x674610802e807b 0x3592017c4a90946 0x11600180db02d6 0x9f2032ce7f0689)) (q (w 0x16942d985b100f6 0xba033c00302e2 0x18dc31c861f0e2e 0x12840c2808f004a) (w 0x21d40258358804b 0x4fc0a180b10036 0x3d2017c00302e2 0xe240298021012e))) (q (q (w 0x11ec25d8bef1896 0x79409c8d1901ba 0x1544508145090e 0x16d412a81a71126) (w 0xc09988cb01a2 0x21d2010c02b0fc6 0xe24020847701de 0xc63d8acf0976)) (q (w 0xa9c1c68d2480a7 0x7ac08782ff150e 0x135c3d08031117e 0x128c2548053033a) (w 0x230c44981450942 0x14e21687e300f2 0x21d428185f90345 0x19e001819900ce)))))))) (q (q (q (q (q (q (q (w 0x2fbc2af84b7015d 0xa14060406780ce 0x14c02187a117c2 0x14e00187e3007a) (w 0x21d40588bef03f5 0x24404a80970062 0x128401281850f42 0x14c07287e31186)) (q (w 0x232c44980551142 0x102012c145090e 0x30c25d84b718de 0xdc401b8169030a) (w 0x2ac05a80a300ce 0x1e845f082850162 0x16a42da8329033a 0x1e40a2848701a6))) (q (q (w 0x22fa018c003007a 0x157c08a8601006a 0x3462580150976 0x2c400d887501ba) (w 0x94018813f0286 0x5c4506805301ca 0x232c3f18145090e 0x10b444980551142)) (q (w 0xac07b80210006 0x81c635402190be 0x240447982a70c0e 0x153454c8b6f1246) (w 0x22fc01784eb0a06 0x17a42eb802d0c2a 0x1e8403187e31186 0xec1b983710086)))) (q (q (q (w 0x224c21680790956 0x77405840258072 0xd6437184b90126 0x1e845f080910346) (w 0xca40c1819d0036 0x121c13480d30b6a 0x16fc2758171028a 0x2a2463b40318006)) (q (w 0xbc07087a10976 0x22fc01881b50286 0x514243802d0c2a 0xc3f185e9085a) (w 0x9601c802501ca 0x224c01282d51141 0x3dc015885f0042 0x96001811a8043))) (q (q (w 0x11ea015c28301b5 0x16d409c80b10112 0x3440f080bd0172 0x9600180db004a) (w 0x6c1a981390095 0x72409f81430162 0x1724012402d8006 0x82012c02d008a)) (q (w 0xc015402d80c2 0xae001813302ba 0xd740ac80b10021 0xc1008613164a) (w 0x4fc02c8344805f 0x12ec25f805f052e 0x175c2b78019019a 0xfc00484ab085a))))) (q (q (q (q (w 0x4409c800303ca 0x7e4017805d03ca 0x8401680050006 0x28ea002c003050e) (w 0xac1168613009a 0x43c749894e8023 0x1e40f58b5d0bae 0x8b40158011112a)) (q (w 0xac01040118002 0x25bc2ef894e805b 0xa9c25184a91a4a 0x255c024810f071a) (w 0x15bc0f5842d00f2 0x387c4b4850c805f 0x15bc01780318a82 0x3fc3f2402f83d6))) (q (q (w 0xd741a980e50c26 0xe344a1829f068a 0x1e44ab804f021e 0x13b40f2803f005e) (w 0x442b781eb0062 0x12fc6f9402f8006 0x33400c808b1246 0x253c2eb856f085a)) (q (w 0xc401784ab0bae 0xbe00881eb0ade 0x2c941ae81590161 0x10a018c0030c26) (w 0xd5c3cd80ff01ca 0x278a01ac003003a 0x1e40ce80430206 0x16ec0008024806f)))) (q (q (q (w 0xdc2ba8ca4804b 0x943cd8b91033a 0x230418b85d7006a 0xfc44d87dd0062) (w 0xbc0f2842d05aa 0xb400180010022 0x46002802101ee 0xb04012c0310f9d)) (q (w 0x2182016c0110042 0x2a446cf4025804a 0x1bac378891b0dde 0x33425f83bd00ca) (w 0x175c04580191902 0x79401f802d004a 0x21644e4885b01ee 0x84428842d0002))) (q (q (w 0x1600180050022 0x41a008c00301b5 0xc09f40218006 0xb6001814c804b) (w 0x5c2017c0030159 0xc0c440358006 0xe60018382806f 0x6e201dc003032d)) (q (w 0xc0e440418006 0x11600189ca8087 0x7d2024c00301c5 0xc100404b8006) (w 0x13e0018214809b 0x642028c00300a1 0xc0f040538006 0x186001822280b3)))))) (q (q (q (q (q (w 0x4ca031c003024d 0xc08240678006 0x1ae00180c480d3 0x4f2037c0030361) (w 0xc14940738006 0xe00181e480ef 0x1f6203dc0050475 0x1445788ad0062)) (q (w 0x1401588ac8063 0xbec272827a8057 0x3434d850d004a 0x12ec4a188fd1332) (w 0x8840fe86750ce6 0xd4c0048139053e 0x22a444480f70006 0x4453856f08ba))) (q (q (w 0x1445680790fb2 0x253c19c833b067a 0x445381eb0ade 0xc42eb802b115a) (w 0x6a2006c00500f6 0x57403384850082 0x34002820f115a 0x22b40008b0c804b)) (q (w 0x3444b823b004a 0xa8c343400d800a 0x3442a4025854e 0x360378005800a) (w 0x81402b80fb03ad 0xc1a9821d026e 0x840288049001a 0xa006c7e3000a)))) (q (q (q (w 0x1400680490076 0x10c017801a8007 0x6c0348010800b 0x160398004801b) (w 0xca006c0590019 0x9c3e188ad0072 0x1ac15a40118006 0x5c00a80c10136)) (q (w 0x1f8c01e8a0d01ba 0x10c0068027090e 0x1f0c01c80111142 0x460018027115a) (w 0x1ef200ac0030fb5 0x46c687bb041a 0x29d413840178006 0xac403580c68037))) (q (q (w 0xae0a780350182 0x4e44b7825900bd 0xcec25284bb098a 0x320466a808b0faa) (w 0x223c0048101048e 0xc445854f0bae 0x3dc44a8851045a 0x13400b82508013)) (q (w 0x19200bc0030b76 0x33425f83bd052e 0x175c255808b0032 0x15bc21688b31172) (w 0x310c01140198006 0x246c3a88d250ce2 0x28fc25f84c51332 0x1d46708c470d9e))))) (q (q (q (q (w 0x15442a981210f46 0x231c3f28d470056 0x64273826d06ee 0x662b78027085a) (w 0x3dc00c82c10035 0xc0446040198006 0x5c00c83171162 0x3401f842d0012)) (q (w 0x9c00080050086 0x2152004c0030022 0x1bec2498c2f1a4a 0xc846a388df000a) (w 0x1841bb84a70ef2 0x175c014801f1112 0x22bc273854f0ade 0x229443588a9114e))) (q (q (w 0xc00880010012 0x367c08c800e8013 0x15442a98ce1191e 0x1ccc3a487790a7a) (w 0x13c6a386d10e26 0x5427387d506ee 0x15bc3d2830b0942 0x1f7421680f7004e)) (q (w 0x184c054400d8002 0x33840238796801f 0xa3c250804f0da2 0x22941bb80270f72) (w 0x3c00688890006 0x440048613000a 0x140e58070800b 0x92002c0030022)))) (q (q (q (w 0x1345108b2b18d2 0x61c53c801d0c26 0x1d1c3be87a50852 0x15bc0f589990e6e) (w 0x1dc0fc805d177e 0x9c179803901ee 0x14c3ed40098006 0x44002800910ae)) (q (w 0xc0ec400d8006 0x21841068850801f 0x1ccc60187e4802b 0x6d402581e31702) (w 0x15bc017802d026a 0x5402987d500a6 0x140078009001a 0x14c3ee400d8022))) (q (q (w 0x4004800d10b2 0x112004c0050022 0x7ac59d8b2b054e 0x153c5528b8b0bae) (w 0xce464b400d8ade 0xbc0168063036a 0x22bc2a7800d10aa 0x229445488a7001e)) (q (w 0x1400880010012 0xe43db40098006 0x2444b800500da 0xc45b40058006) (w 0x234412e86448013 0x335419187670866 0x2e005810102be 0x36002805502f5))))))) (q (q (q (w 0x246c3e18c1b03f1 0x1dc0988a2d0ece 0x3e00185e9004e 0x217c48180d91d51) (w 0x16c004854f1126 0x3c2f484c30c2a 0x22c2004c005001a 0x46001888b0026)) (q (w 0x223c4468a210015 0xbcc08980f705aa 0x442a785d70986 0x4670880048017) (w 0x216416380e5006d 0x40058011045a 0x14006800f0012 0x42417b87d88013))) (q (q (w 0x1c453400b8042 0x8ec08988ad0002 0x140048889114a 0x2c003400d8006) (w 0x21544568001114e 0x22244528005001a 0x30012 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h14 h15 h28 h36 h44 h52 h56 h58 h59 h63 h64 h78 h80 h92 h94 h96 h100 h106 h112 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2652660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3999 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,Z971,(R u37 Z1974 37),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z178,(R Z4098 u60 60),Z178,Z178⟩,(R u21 Z1142 21),Z2259,Z3519⟩,⟨(R u78 Z497 78),(R (R Z1366 u28 28) u59 59),(R Z2591 u122 122),Z3724⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z1737,(R (R Z2856 u120 120) u127 127),Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4021,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1014 u28 28) u52 52),(R u56 Z2019 56),Z3323⟩,⟨⟨Z331,(R Z4130 u60 60),Z331,Z331⟩,Z1188,Z2329,Z3570⟩,⟨Z541,Z1470,Z2642,Z3773⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1811,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4042,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1057 21),(R u57 Z2074 57),Z3415⟩,⟨⟨Z402,Z4152,Z402,Z402⟩,(R u57 Z1245 57),Z2387,Z3620⟩,⟨Z560,(R u96 Z1580 96),(R u37 (R u21 Z2719 21) 37),Z3816⟩,⟨Z901,(R u101 Z1890 101),(R u121 Z3040 121),Z3935⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,(R u21 Z1081 21),Z2188,Z3475⟩,⟨(R u65 Z450 65),(R (R Z1311 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3666⟩,⟨(R Z615 u92 92),(R u37 (R u1 Z1666 1) 37),Z2797,Z3861⟩,⟨Z934,(R u101 Z1932 101),(R u121 Z3137 121),(R Z3976 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u101 Z1987 101),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z189 u100 100),(R (R Z4115 u106 106) u112 112),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1156 85),Z2276,Z3525⟩,⟨Z512,Z1381,Z2607,Z3745⟩,⟨Z762,Z1765,(R u56 Z2875 56),Z3899⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1019,(R u56 Z2025 56),Z3331⟩,⟨⟨Z344,(R Z4135 u112 112),Z344,Z344⟩,(R u56 Z1201 56),Z2340,Z3577⟩,⟨Z545,(R u85 Z1490 85),Z2646,Z3778⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1822 36),(R u121 Z2938 121),Z3921⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4047 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u121 Z2106 121),Z3432⟩,⟨⟨Z406,Z4159,Z406,Z406⟩,(R u121 Z1265 121),(R u63 Z2399 63),Z3644⟩,⟨Z567,(R u96 Z1587 96),(R u101 (R u85 Z2745 85) 101),Z3827⟩,⟨Z920,(R u101 Z1895 101),Z3095,(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4084,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1105 85),(R (R Z2195 u44 44) u59 59),Z3495⟩,⟨Z463,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2511,Z3684⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1692 65) 101),(R Z2802 u120 120),Z3874⟩,⟨Z944,(R u101 Z1937 101),Z3158,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,(R u101 Z1997 101),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u78 Z284 78),(R Z4119 u106 106),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1166 85),(R u37 Z2291 37),Z3550⟩,⟨Z521,(R Z1390 u92 92),(R (R Z2619 u52 52) u59 59),Z3758⟩,⟨(R Z771 u80 80),(R u36 Z1774 36),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4031 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1034,(R u56 (R u36 Z2030 36) 56),Z3339⟩,⟨⟨Z359,Z4141,Z359,Z359⟩,(R u96 Z1219 96),(R Z2351 u14 14),Z3596⟩,⟨Z550,Z1518,Z2688,Z3784⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2942 121),Z3926⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4054 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),Z2135,Z3437⟩,⟨Z429,(R u121 Z1277 121),(R (R Z2429 u112 112) u127 127),Z3653⟩,⟨(R (R Z589 u28 28) u44 44),(R u96 Z1641 96),(R u56 Z2765 56),Z3831⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),(R (R Z3102 u92 92) u122 122),(R Z3967 u15 15)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4088,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1112 85),Z2211,Z3506⟩,⟨Z475,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2562 u52 52) u58 58),Z3712⟩,⟨(R u78 Z648 78),Z1712,(R u56 Z2812 56),Z3878⟩,⟨Z956,(R u101 Z1941 101),(R (R Z3179 u58 58) u64 64),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1010 u28 28),Z2009,Z3318⟩,⟨⟨(R u78 Z290 78),Z4125,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1170 85),(R u101 Z2313 101),Z3564⟩,⟨(R Z533 u15 15),Z1447,Z2633,Z3762⟩,⟨(R Z775 u80 80),Z1791,(R u57 Z2925 57),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1039 u92 92),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3395⟩,⟨⟨Z382,Z4146,Z382,Z382⟩,(R Z1231 u120 120),(R (R Z2376 u106 106) u112 112),Z3604⟩,⟨Z556,Z1553,(R (R Z2699 u100 100) u120 120),Z3791⟩,⟨Z896,(R u37 Z1880 37),(R u121 Z3027 121),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R Z2142 u58 58),Z3449⟩,⟨(R u65 Z441 65),Z1294,Z2444,Z3660⟩,⟨Z600,(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2770,Z3837⟩,⟨Z928,(R u37 Z1908 37),(R u57 Z3111 57),(R (R Z3972 u15 15) u112 112)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4092,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1131 21),Z2219,Z3512⟩,⟨(R u78 Z486 78),Z1358,Z2580,Z3718⟩,⟨(R u78 Z702 78),(R u36 Z1727 36),(R u63 Z2823 63),Z3882⟩,⟨Z967,(R u37 Z1969 37),Z3198,(R Z3995 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4000 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,Z972,Z1983,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z179,Z4099,Z179,Z179⟩,(R u21 Z1143 21),(R (R (R Z2270 u100 100) u106 106) u112 112),Z3521⟩,⟨Z499,(R Z1367 u59 59),(R Z2592 u122 122),Z3735⟩,⟨(R (R u78 Z722 78) u94 94),Z1757,(R u56 Z2862 56),Z3895⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4023 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1015 u28 28) u52 52),Z2020,Z3325⟩,⟨⟨Z334,Z4131,Z334,Z334⟩,(R u56 Z1189 56),Z2330,Z3572⟩,⟨Z542,(R u85 Z1484 85),Z2643,Z3774⟩,⟨Z830,(R Z1813 u100 100),(R u121 Z2935 121),Z3916⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z3417⟩,⟨⟨(R Z403 u80 80),(R Z4156 u60 60),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u57 Z1248 57),(R u63 Z2388 63),Z3632⟩,⟨Z562,(R u96 Z1582 96),(R u37 (R u21 Z2720 21) 37),Z3817⟩,⟨Z903,(R u101 Z1891 101),(R u121 Z3041 121),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z141,(R Z4081 u106 106),Z141,Z141⟩,(R u21 Z1083 21),(R (R Z2191 u44 44) u59 59),Z3488⟩,⟨Z455,(R (R Z1312 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3668⟩,⟨(R (R Z616 u80 80) u92 92),(R u37 (R u1 Z1672 1) 37),Z2798,Z3866⟩,⟨Z936,(R u101 Z1933 101),(R u121 Z3138 121),(R (R Z3978 u15 15) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u101 Z1988 101),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R Z190 u100 100),(R Z4116 u106 106),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1157 85),(R u37 Z2278 37),Z3540⟩,⟨Z515,Z1384,(R (R Z2615 u52 52) u59 59),Z3746⟩,⟨Z764,(R u36 Z1770 36),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1021,(R u56 Z2027 56),Z3333⟩,⟨⟨Z346,(R Z4136 u112 112),Z346,Z346⟩,(R Z1203 u32 32),Z2341,Z3578⟩,⟨Z546,(R u85 Z1493 85),Z2675,Z3780⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1831 36),(R u121 Z2939 121),Z3922⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4048,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R Z2112 u106 106),Z3433⟩,⟨⟨(R u1 Z408 1),(R Z4165 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),(R Z2404 u15 15),Z3645⟩,⟨Z570,Z1591,(R u101 (R u85 Z2746 85) 101),Z3828⟩,⟨Z921,(R u101 Z1896 101),(R Z3099 u122 122),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4085 u112 112),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1106 85),Z2198,Z3500⟩,⟨Z469,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z2516 121),Z3707⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),(R Z2803 u120 120),Z3875⟩,⟨Z945,(R u101 Z1938 101),Z3166,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4011 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u101 Z1998 101),(R u96 Z3303 96)⟩,⟨⟨Z285,(R (R Z4121 u60 60) u106 106),Z285,Z285⟩,(R u85 Z1167 85),Z2299,Z3551⟩,⟨Z522,(R Z1391 u92 92),(R Z2620 u59 59),Z3759⟩,⟨(R Z772 u80 80),(R u36 Z1775 36),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4032,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1036 u92 92),(R u56 Z2031 56),Z3341⟩,⟨⟨Z370,Z4142,Z370,Z370⟩,Z1220,(R Z2354 u14 14),Z3598⟩,⟨Z551,(R (R Z1521 u14 14) u32 32),(R (R Z2694 u100 100) u120 120),Z3786⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2943 121),Z3927⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1069 85),(R (R Z2138 u44 44) u58 58),Z3439⟩,⟨(R u65 Z434 65),(R u121 Z1280 121),(R (R Z2432 u112 112) u127 127),Z3654⟩,⟨(R (R Z590 u28 28) u44 44),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R u56 Z2766 56),Z3832⟩,⟨Z925,Z1905,(R (R Z3104 u92 92) u122 122),(R Z3968 u15 15)⟩⟩,⟨⟨⟨Z158,Z4089,Z158,Z158⟩,(R Z1128 u94 94),Z2214,Z3508⟩,⟨Z479,Z1341,(R (R Z2563 u52 52) u58 58),Z3713⟩,⟨(R u78 Z651 78),(R u36 Z1723 36),(R u56 Z2813 56),Z3879⟩,⟨Z957,Z1958,(R (R Z3180 u58 58) u64 64),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1011 u28 28) u52 52),Z2011,Z3319⟩,⟨⟨(R u78 Z293 78),Z4126,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1171 85),(R u101 Z2317 101),Z3566⟩,⟨(R Z534 u15 15),(R u21 Z1449 21),Z2636,Z3763⟩,⟨Z776,Z1808,(R u57 Z2926 57),Z3911⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4039 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1040 u92 92),Z2064,Z3397⟩,⟨⟨Z385,Z4148,Z385,Z385⟩,Z1235,Z2382,Z3610⟩,⟨Z557,(R u63 Z1566 63),Z2700,Z3792⟩,⟨Z897,(R u37 Z1885 37),(R u121 Z3028 121),Z3932⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),(R (R Z2143 u44 44) u58 58),Z3469⟩,⟨(R u65 Z443 65),Z1296,Z2450,Z3661⟩,⟨Z606,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2771,Z3839⟩,⟨Z929,(R u37 Z1910 37),(R u57 Z3112 57),(R Z3973 u15 15)⟩⟩,⟨⟨⟨Z172,Z4093,Z172,Z172⟩,(R u21 Z1133 21),Z2220,Z3514⟩,⟨Z488,(R (R Z1363 u28 28) u59 59),Z2586,Z3719⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u36 Z1728 36),(R u63 Z2824 63),Z3883⟩,⟨Z968,(R u37 Z1970 37),(R Z3205 u122 122),(R Z3996 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4001,(R u1 Z9 1),(R u1 Z9 1)⟩,Z979,(R u101 Z1985 101),(R u63 Z3227 63)⟩,⟨⟨Z181,Z4100,Z181,Z181⟩,(R u21 Z1144 21),(R (R (R Z2271 u100 100) u106 106) u112 112),Z3522⟩,⟨(R u78 Z502 78),Z1378,(R Z2593 u122 122),Z3737⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R (R Z1760 u100 100) u106 106),(R u56 Z2863 56),(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,(R u36 Z2022 36),Z3327⟩,⟨⟨Z335,(R Z4133 u112 112),Z335,Z335⟩,(R u56 Z1192 56),Z2332,Z3574⟩,⟨Z543,(R u85 Z1487 85),Z2644,Z3775⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),(R u121 Z2936 121),(R Z3919 u15 15)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),(R u57 Z2080 57),Z3424⟩,⟨⟨(R Z404 u80 80),(R Z4157 u60 60),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 Z1251 57),(R u63 Z2390 63),Z3635⟩,⟨Z565,(R u96 Z1584 96),(R u101 (R u85 Z2736 85) 101),Z3823⟩,⟨Z906,(R u101 Z1892 101),Z3083,Z3938⟩⟩,⟨⟨⟨Z149,(R Z4082 u106 106),Z149,Z149⟩,(R u21 Z1085 21),(R (R Z2193 u44 44) u59 59),Z3489⟩,⟨Z459,(R Z1313 u58 58),Z2488,Z3670⟩,⟨(R (R Z617 u80 80) u92 92),(R u37 (R u1 Z1677 1) 37),Z2799,Z3868⟩,⟨Z941,(R u101 Z1934 101),(R u121 Z3150 121),(R Z3979 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R u101 Z1995 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z191 u100 100),(R Z4117 u106 106),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1158 85),(R u37 Z2281 37),Z3545⟩,⟨Z516,(R Z1388 u92 92),(R (R Z2616 u52 52) u59 59),Z3752⟩,⟨Z765,(R u36 Z1771 36),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3901⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1025,(R u56 (R u36 Z2028 36) 56),Z3335⟩,⟨⟨(R Z349 u69 69),(R (R Z4138 u60 60) u112 112),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1213 96),Z2343,Z3579⟩,⟨Z547,(R Z1496 u94 94),Z2677,Z3782⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2940 121),Z3923⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1065 85),Z2124,Z3434⟩,⟨(R u1 Z411 1),(R u121 Z1271 121),Z2421,Z3651⟩,⟨Z576,Z1596,Z2753,Z3829⟩,⟨Z922,(R u101 Z1898 101),(R (R Z3100 u92 92) u122 122),(R Z3964 u15 15)⟩⟩,⟨⟨⟨Z155,(R Z4086 u112 112),Z155,Z155⟩,(R u85 Z1108 85),Z2201,Z3501⟩,⟨Z473,(R (R Z1338 u92 92) u122 122),Z2541,Z3708⟩,⟨(R u78 Z645 78),(R u101 (R u65 Z1703 65) 101),Z2806,Z3876⟩,⟨Z946,(R u101 Z1939 101),Z3167,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4012 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,(R u101 Z1999 101),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩,⟨⟨(R u78 Z287 78),(R Z4122 u106 106),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1168 85),(R u101 Z2304 101),Z3559⟩,⟨Z528,(R Z1392 u92 92),Z2630,Z3760⟩,⟨(R Z773 u80 80),Z1782,(R u57 Z2923 57),Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1037 u92 92),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3384⟩,⟨⟨Z376,Z4143,Z376,Z376⟩,(R u96 Z1222 96),(R u78 Z2365 78),Z3601⟩,⟨Z554,(R (R Z1524 u14 14) u32 32),(R (R Z2696 u100 100) u120 120),Z3787⟩,⟨Z883,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2944 121),(R Z3929 u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4056 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1073 85),(R (R Z2140 u44 44) u58 58),Z3446⟩,⟨(R u65 Z437 65),Z1282,Z2437,Z3656⟩,⟨(R (R Z591 u28 28) u44 44),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u56 Z2767 56),Z3833⟩,⟨Z926,(R u37 Z1906 37),Z3105,(R (R Z3970 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4090,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1129,Z2217,Z3509⟩,⟨(R Z480 u14 14),Z1353,(R (R Z2565 u52 52) u58 58),Z3715⟩,⟨Z656,(R u36 Z1724 36),(R u63 (R u56 Z2814 56) 63),Z3880⟩,⟨Z959,(R u37 Z1959 37),(R (R Z3181 u58 58) u64 64),Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,Z4018,Z35,Z35⟩,(R Z1012 u52 52),(R u36 Z2016 36),Z3321⟩,⟨⟨(R Z296 u69 69),Z4127,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,(R u101 Z2320 101),Z3568⟩,⟨(R Z538 u15 15),(R u21 Z1452 21),Z2639,Z3764⟩,⟨Z795,Z1809,(R u57 Z2927 57),Z3912⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1041 u92 92),(R u57 Z2067 57),Z3401⟩,⟨⟨(R Z400 u80 80),Z4149,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1239 57),Z2383,Z3612⟩,⟨Z558,(R u63 Z1571 63),(R u37 (R u21 Z2710 21) 37),Z3810⟩,⟨Z898,(R u37 (R Z1888 u5 5) 37),(R u121 Z3029 121),Z3933⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),Z2170,Z3470⟩,⟨(R u65 Z446 65),Z1305,(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨(R (R Z612 u80 80) u92 92),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z2778,Z3840⟩,⟨Z930,(R u37 Z1911 37),(R u63 (R u57 Z3117 57) 63),(R Z3974 u15 15)⟩⟩,⟨⟨⟨Z173,Z4094,Z173,Z173⟩,(R u21 Z1140 21),Z2221,Z3515⟩,⟨(R u78 Z491 78),(R (R Z1364 u28 28) u59 59),(R Z2588 u122 122),Z3721⟩,⟨(R (R u78 Z719 78) u80 80),Z1729,Z2851,Z3884⟩,⟨Z969,(R u37 Z1971 37),(R (R Z3206 u94 94) u122 122),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R u101 Z1986 101),(R u63 Z3231 63)⟩,⟨⟨Z184,(R Z4114 u106 106),Z184,Z184⟩,Z1154,(R (R (R Z2275 u100 100) u106 106) u112 112),Z3524⟩,⟨(R Z509 u106 106),Z1379,Z2594,Z3742⟩,⟨Z761,(R (R Z1762 u100 100) u106 106),(R u56 Z2869 56),Z3898⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4025 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1018,(R u56 (R u36 Z2023 36) 56),Z3328⟩,⟨⟨Z343,(R Z4134 u112 112),Z343,Z343⟩,(R u56 Z1195 56),Z2335,Z3575⟩,⟨Z544,(R u85 Z1488 85),Z2645,Z3776⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1819 36),(R u121 Z2937 121),Z3920⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4045,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1061 85),(R u121 Z2102 121),Z3427⟩,⟨⟨(R Z405 u80 80),Z4158,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1256,(R u63 Z2394 63),Z3642⟩,⟨Z566,(R u96 Z1585 96),(R u101 (R u85 Z2742 85) 101),Z3826⟩,⟨Z908,(R u101 Z1894 101),Z3084,(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4083,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),Z3491⟩,⟨Z462,(R (R Z1314 u28 28) u58 58),(R u57 Z2490 57),Z3680⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 (R u1 Z1678 1) 37),(R Z2800 u120 120),Z3873⟩,⟨Z943,(R u101 Z1936 101),(R Z3155 u127 127),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u101 Z1996 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z247,(R Z4118 u106 106),Z247,Z247⟩,(R u85 Z1159 85),(R u37 Z2287 37),Z3546⟩,⟨Z520,(R Z1389 u92 92),(R (R Z2618 u52 52) u59 59),Z3756⟩,⟨Z766,(R u36 Z1773 36),(R (R u56 Z2883 56) u64 64),Z3902⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4029,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1027,(R u36 Z2029 36),Z3337⟩,⟨⟨Z353,(R Z4139 u112 112),Z353,Z353⟩,(R u96 Z1216 96),Z2346,Z3591⟩,⟨Z548,Z1507,Z2682,Z3783⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u36 Z1840 36) u44 44),(R u121 Z2941 121),Z3924⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4052,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),Z2126,Z3436⟩,⟨(R u1 Z417 1),(R u121 Z1274 121),Z2426,Z3652⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1605 u127 127),(R u56 Z2764 56),Z3830⟩,⟨Z923,(R u101 Z1901 101),(R (R Z3101 u92 92) u122 122),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4087,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1109 85),Z2205,Z3505⟩,⟨Z474,(R (R Z1339 u94 94) u122 122),Z2560,Z3710⟩,⟨(R u78 Z647 78),(R u101 (R u65 Z1704 65) 101),(R u63 (R u56 Z2811 56) 63),Z3877⟩,⟨Z954,(R u101 Z1940 101),Z3178,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,(R u101 Z2000 101),Z3317⟩,⟨⟨(R u78 Z288 78),(R Z4124 u112 112),(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1169 85),(R u101 Z2311 101),Z3563⟩,⟨Z532,Z1393,Z2632,Z3761⟩,⟨(R Z774 u80 80),Z1785,(R u57 Z2924 57),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3394⟩,⟨⟨Z379,(R Z4145 u60 60),Z379,Z379⟩,(R u96 Z1225 96),(R u78 Z2375 78),Z3603⟩,⟨Z555,(R (R Z1526 u14 14) u32 32),(R (R Z2698 u100 100) u120 120),Z3789⟩,⟨Z894,(R u37 Z1876 37),(R (R u121 Z2945 121) u122 122),Z3930⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2141 u44 44) u58 58),Z3447⟩,⟨(R u65 Z440 65),Z1288,Z2439,Z3658⟩,⟨Z595,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R u56 Z2768 56),Z3835⟩,⟨Z927,(R u37 Z1907 37),(R u63 (R u57 Z3106 57) 63),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4091,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1130 21),Z2218,Z3510⟩,⟨(R Z484 u14 14),Z1355,(R (R Z2567 u52 52) u58 58),Z3716⟩,⟨(R Z670 u69 69),(R u36 Z1726 36),(R u63 (R u56 Z2815 56) 63),Z3881⟩,⟨Z962,(R u37 Z1960 37),(R (R Z3184 u58 58) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4020,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1013 u28 28) u52 52),(R u56 (R u36 Z2017 36) 56),Z3322⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4128,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1182,Z2325,Z3569⟩,⟨Z539,(R u21 Z1456 21),Z2641,Z3769⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1810,(R u57 Z2928 57),Z3913⟩⟩,⟨⟨⟨Z88,(R Z4041 u112 112),Z88,Z88⟩,(R u21 Z1050 21),(R u57 Z2070 57),Z3412⟩,⟨⟨(R Z401 u80 80),(R Z4151 u60 60),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1242 57),(R u63 Z2385 63),Z3613⟩,⟨Z559,(R (R Z1574 u15 15) u32 32),(R u37 (R u21 Z2716 21) 37),Z3813⟩,⟨Z899,(R u101 Z1889 101),(R u121 Z3039 121),Z3934⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4062 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),Z2181,Z3473⟩,⟨(R u65 Z449 65),(R (R Z1310 u28 28) u58 58),(R (R Z2458 u44 44) u64 64),Z3665⟩,⟨(R (R Z614 u80 80) u92 92),Z1659,Z2796,Z3854⟩,⟨Z932,(R u37 Z1913 37),(R u63 (R u57 Z3118 57) 63),(R Z3975 u15 15)⟩⟩,⟨⟨⟨Z175,(R Z4097 u60 60),Z175,Z175⟩,(R u21 Z1141 21),Z2222,Z3517⟩,⟨(R u78 Z496 78),(R (R Z1365 u28 28) u59 59),(R Z2589 u122 122),Z3722⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z1732,(R (R Z2854 u120 120) u127 127),Z3885⟩,⟨Z970,(R u37 Z1972 37),(R (R Z3207 u94 94) u122 122),Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
