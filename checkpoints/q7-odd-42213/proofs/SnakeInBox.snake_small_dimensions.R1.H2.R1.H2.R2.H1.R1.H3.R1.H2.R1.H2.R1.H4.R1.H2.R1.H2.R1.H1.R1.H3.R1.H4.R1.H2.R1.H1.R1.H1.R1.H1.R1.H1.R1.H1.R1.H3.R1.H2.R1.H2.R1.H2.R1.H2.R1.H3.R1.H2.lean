import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2694588 : Store4 := (node (node (node (node (node (lf 57349) (lf 10994736881380318609442) (lf 132506252353741) (lf 140754468946108)) (node (lf 112709673787525) (lf 132503030833297) (lf 6376087639) (lf 3293515)) (node (lf 963870385950048390) (lf 12685107379) (lf 136904835915945) (lf 11275624488)) (node (lf 125906229469349) (lf 127007486173319) (lf 62129789829168) (lf 16913031292))) (node (node (lf 2483101701) (lf 7315234853) (lf 14564352197) (lf 141304157569248)) (node (lf 113811198828687) (lf 1482805) (lf 140752589668568) (lf 3342687)) (node (lf 10403094669) (lf 12685107381) (lf 1925347) (lf 1335403)) (node (lf 88858040197222780681601030) (lf 1679555) (lf 9445818464106941382832) (lf 126459138850916))) (node (node (lf 1543577607) (lf 7449485359) (lf 51682885550102) (lf 3293463)) (node (lf 10134659219) (lf 828761849185206420) (lf 486444291670442020) (lf 1294480)) (node (lf 855771350710796430) (lf 105015911309471) (lf 132507057823949) (lf 131952670539816)) (node (lf 8486322024707362447522) (lf 15906480325) (lf 2039929) (lf 16913358972))) (node (node (lf 13356032135) (lf 16040452239) (lf 6376104027) (lf 3244331)) (node (lf 3691175955) (lf 855785096552530070) (lf 56631426072614) (lf 1294371)) (node (lf 29140078370853) (lf 1459221259950268420) (lf 7584210991) (lf 15033876534)) (node (lf 101716705222821) (lf 16040730831) (lf 16980598971) (lf 101716705222821)))) (node (node (node (lf 1106053) (lf 1925293) (lf 1080987069898670284) (lf 8255168575)) (node (lf 13758472325) (lf 1466419) (lf 123710025195679) (lf 3244369)) (node (lf 172041) (lf 16845889723) (lf 136905372803241) (lf 12215148598)) (node (lf 125906229436549) (lf 1035941177349128326) (lf 132507192107217) (lf 14362173526))) (node (node (lf 4630814725) (lf 11879686285) (lf 14497235140) (lf 3195139)) (node (lf 927837191354310790) (lf 32988906012708) (lf 1859683) (lf 3178861)) (node (lf 103364428988556) (lf 139100905971885) (lf 62129722662989) (lf 16644333688)) (node (lf 88859811120685952352403462) (lf 1925327) (lf 1007667) (lf 136354743648356))) (node (node (lf 4764917767) (lf 4228243471) (lf 122609976533143) (lf 3293467)) (node (lf 1220629) (lf 34088551858214) (lf 128108474179749) (lf 12080775220)) (node (lf 999903581552427150) (lf 516157) (lf 139104127590605) (lf 13087703092)) (node (lf 22542605918217) (lf 1695823) (lf 140754200363224) (lf 22542605918217))) (node (node (lf 73735) (lf 62125695688745) (lf 8255168603) (lf 3211569)) (node (lf 5838921751) (lf 101717107974313) (lf 128108608413863) (lf 12215107638)) (node (lf 55528894308389) (lf 15369543813) (lf 132507192058063) (lf 15772074038)) (node (lf 128105521160357) (lf 13893165199) (lf 68727732019293) (lf 128105521160357)))) (node (node (node (lf 1204359) (lf 1532067) (lf 5839151123) (lf 8188051518)) (node (lf 148439304617999) (lf 3959873587) (lf 122610245099679) (lf 3178845)) (node (lf 155037179535378) (lf 1548349) (lf 1117024664621449384) (lf 14362632278)) (node (lf 1368103) (lf 5369282568) (lf 132507057856721) (lf 138552827412566))) (node (node (lf 13221568645) (lf 15906218149) (lf 14497120404) (lf 3293443)) (node (lf 7674638247921714299016) (lf 103916265447603) (lf 8634112179769926238370) (lf 3211631)) (node (lf 12617678988) (lf 1564735) (lf 62129722466349) (lf 100066832859176)) (node (lf 100616656707719) (lf 5436448837) (lf 67076786634802) (lf 131956831289446))) (node (node (lf 10134560903) (lf 12819243183) (lf 999917878962077846) (lf 3326245)) (node (lf 12147925139) (lf 105015777091763) (lf 1044961022799544484) (lf 1835152)) (node (lf 319523) (lf 1614019) (lf 8855504637150434525356) (lf 126455917625396)) (node (lf 26391030841352) (lf 6375989319) (lf 1153058409375531192) (lf 26391030841352))) (node (node (lf 335881) (lf 7583703085) (lf 16846151899) (lf 3178821)) (node (lf 100615985488019) (lf 101717040857256) (lf 1044962122311188646) (lf 15302115428)) (node (lf 55528357404677) (lf 6912860231) (lf 1080995317913796814) (lf 14362894422)) (node (lf 6789194545579406164104) (lf 8781650092566125265038) (lf 563017030879117372) (lf 6789194545579406164104)))) (node (node (node (lf 1597587) (lf 3288703013) (lf 1728659) (lf 141304224686305)) (node (lf 113810124972175) (lf 12550840499) (lf 141302345490641) (lf 3211615)) (node (lf 14698143899) (lf 4094074925) (lf 876643) (lf 15302156388)) (node (lf 56628540153895) (lf 745551) (lf 132506789224625) (lf 1925344))) (node (node (lf 13221666949) (lf 8707709976289488437388) (lf 52232641372183) (lf 3244303)) (node (lf 1204243) (lf 101716973625493) (lf 59380406698052) (lf 3342703)) (node (lf 105014032031887) (lf 516151) (lf 110016382146554406048989228) (lf 125355600674856)) (node (lf 127005875364007) (lf 7315497029) (lf 1859795) (lf 16108052592))) (node (node (lf 11208351879) (lf 11745419407) (lf 136904298930391) (lf 3309863)) (node (lf 1220741) (lf 105015777091735) (lf 56631493189671) (lf 1925264)) (node (lf 1368227) (lf 1613893) (lf 7584211047) (lf 136351522422836)) (node (lf 101716705222823) (lf 7449731087) (lf 8389615675) (lf 101716705222823))) (node (node (lf 92368641532038) (lf 132503030849705) (lf 1567320846287716428) (lf 3162443)) (node (lf 118208171532423) (lf 4228358203) (lf 136904835916005) (lf 16107421808)) (node (lf 99517413531813) (lf 56630687948871) (lf 62129856946257) (lf 1597547)) (node (lf 8560118009301034123400) (lf 1513271052884099148) (lf 139105067180221) (lf 8560118009301034123400))))) (node (node (node (node (lf 155653) (lf 1433773) (lf 123709085556881) (lf 139105000063164)) (node (lf 11611021453) (lf 132503030800529) (lf 6376054863) (lf 3342667)) (node (lf 188437) (lf 12685107355) (lf 136905372803301) (lf 12080021539)) (node (lf 125905424130181) (lf 127008023044231) (lf 62129789599792) (lf 15034138710))) (node (node (lf 4630585349) (lf 7315365933) (lf 14564352149) (lf 141303889133792)) (node (lf 927828394321764486) (lf 33538661834789) (lf 140752589668560) (lf 3195235)) (node (lf 12684845205) (lf 139100906021045) (lf 2056427) (lf 1925283)) (node (lf 88859811120685952419553314) (lf 1794253) (lf 9445818463007429755056) (lf 15301697636))) (node (node (lf 2617319431) (lf 4228243495) (lf 122610110881991) (lf 3195163)) (node (lf 12013707411) (lf 846776247694688404) (lf 59380406452260) (lf 1179683)) (node (lf 999886538786652302) (lf 105015642808479) (lf 132507057823917) (lf 136350717116456)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 141303956185273) (lf 136355548954736))) (node (node (lf 7305658333200028598407) (lf 8781505959783715618958) (lf 6241869907) (lf 3260715)) (node (lf 5838659603) (lf 828762948696850582) (lf 60480052314150) (lf 1335454)) (node (lf 24741763391493) (lf 15369609413) (lf 7449927759) (lf 125356540198966)) (node (lf 97318121808009) (lf 14027448463) (lf 16846119099) (lf 97318121808009)))) (node (node (node (lf 1204357) (lf 1433763) (lf 1080978823360118928) (lf 7449862207)) (node (lf 13758734477) (lf 3691421747) (lf 123710025162959) (lf 3293521)) (node (lf 1476558856) (lf 12550824091) (lf 1080992019110461608) (lf 1597475)) (node (lf 6641602578041397330052) (lf 5436399625) (lf 132507192107185) (lf 15772336214))) (node (node (lf 9463472261) (lf 15906250925) (lf 14497235092) (lf 3227907)) (node (lf 97316510998665) (lf 32988906012692) (lf 6913040483) (lf 3244397)) (node (lf 10335977612) (lf 16980091061) (lf 62129722662957) (lf 16912449571)) (node (lf 100617059377319) (lf 1794243) (lf 811091) (lf 138553766936676))) (node (node (lf 4765048839) (lf 7449600047) (lf 999917878962176198) (lf 3178789)) (node (lf 3556941843) (lf 34088551858198) (lf 130307497435301) (lf 12214992950)) (node (lf 8191210140077751713934) (lf 516145) (lf 139104127590573) (lf 117659824472116)) (node (lf 26940786663433) (lf 5436465223) (lf 140754200363192) (lf 26940786663433))) (node (node (lf 2751537159) (lf 7583703087) (lf 6376087579) (lf 3195187)) (node (lf 47832446984211) (lf 136901614297269) (lf 131407143297191) (lf 1597598)) (node (lf 55528088969221) (lf 1026932878448541828) (lf 132507192058031) (lf 131953610063926)) (node (lf 101716705222793) (lf 16040845519) (lf 68727664902236) (lf 101716705222793)))) (node (node (node (lf 1335431) (lf 1925307) (lf 1522266157846519826) (lf 7382745150)) (node (lf 87420906365063) (lf 3691405331) (lf 122609976598687) (lf 3277149)) (node (lf 155037179789339) (lf 4094124085) (lf 1925227) (lf 1835043)) (node (lf 30239724216359) (lf 5369266184) (lf 132507057660081) (lf 15302656100))) (node (node (lf 11074117765) (lf 12684992653) (lf 1761367) (lf 3318163)) (node (lf 936845489248256140) (lf 101716973740181) (lf 1876069) (lf 3244399)) (node (lf 87421577519247) (lf 4228341815) (lf 68726792429645) (lf 13087604776)) (node (lf 127005875314855) (lf 6241787981) (lf 2056419) (lf 136354877866086))) (node (node (lf 11208302727) (lf 11879702671) (lf 999917328870719638) (lf 3162407)) (node (lf 1220755) (lf 101717107957927) (lf 1062975421309026468) (lf 15302000740)) (node (lf 417827) (lf 1630403) (lf 9298240007368015970476) (lf 12080472116)) (node (lf 26391030824968) (lf 7449731143) (lf 2056315) (lf 26391030824968))) (node (node (lf 92918464454791) (lf 7583703081) (lf 14967070875) (lf 3227973)) (node (lf 118208171532435) (lf 136351858475188) (lf 1071984270166769830) (lf 15436333158)) (node (lf 55528894275589) (lf 6912925767) (lf 1080995317913600174) (lf 1835203)) (node (lf 8560118009301034123428) (lf 1712209) (lf 68726725247036) (lf 8560118009301034123428)))) (node (node (node (lf 873787397950718084) (lf 4094042157) (lf 14698602707) (lf 141303956250849)) (node (lf 113811198713999) (lf 12148170899) (lf 141302345441489) (lf 3244383)) (node (lf 14698111123) (lf 8389107765) (lf 1007723) (lf 15435874339)) (node (lf 56627600613383) (lf 876635) (lf 9445818464107210014896) (lf 16107962480))) (node (node (lf 13221798021) (lf 1433647) (lf 51682885648454) (lf 3326223)) (node (lf 1543675923) (lf 103915996881045) (lf 59380406698020) (lf 3252619)) (node (lf 122606218076303) (lf 516143) (lf 110016824881924623630434348) (lf 126455112319016)) (node (lf 127005338427527) (lf 7315628109) (lf 1859763) (lf 16643981419))) (node (node (lf 13355835527) (lf 16040452263) (lf 16711950553) (lf 3326247)) (node (lf 1482901) (lf 101717107859607) (lf 61029808136231) (lf 16107307120)) (node (lf 1466531) (lf 6778626117) (lf 62129856897103) (lf 138550545711156)) (node (lf 97318121824393) (lf 4058707078566841466894) (lf 1007707) (lf 97318121824393))) (node (node (lf 92368641532036) (lf 132503030849681) (lf 191321265094732) (lf 3195211)) (node (lf 118209782210711) (lf 4094124083) (lf 128108608659625) (lf 16644292728)) (node (lf 95119098552453) (lf 56630687883271) (lf 62129856946225) (lf 1925315)) (node (lf 8560118009301034107016) (lf 132506252353743) (lf 141304224653501) (lf 8560118009301034107016))))) (node (node (node (node (lf 155655) (lf 1417379) (lf 132505178579089) (lf 140754468831420)) (node (lf 13758505101) (lf 1080961229026328744) (lf 1576312102422495310) (lf 3178833)) (node (lf 1543675913) (lf 16845873339) (lf 132506789388457) (lf 12080930868)) (node (lf 99517413499013) (lf 1035945575865442498) (lf 62129655382064) (lf 125358687682646))) (node (node (lf 2483200005) (lf 11879686309) (lf 14161584277) (lf 3162371)) (node (lf 927837190414786694) (lf 29140480991253) (lf 1153045214564909264) (lf 3309923)) (node (lf 12684845197) (lf 16980091067) (lf 1941613) (lf 16107044899)) (node (lf 88859811084653856798556166) (lf 1695939) (lf 1007715) (lf 15772450916))) (node (node (lf 4764803079) (lf 3154436111) (lf 119311441649815) (lf 3244315)) (node (lf 10403111059) (lf 846777897163456660) (lf 130307766132933) (lf 1335440)) (node (lf 999903581552459926) (lf 105015844192430) (lf 139104396091597) (lf 138549740404776)) (node (lf 1384489) (lf 15906480269) (lf 141303956054201) (lf 138554572243056))) (node (node (lf 1122313) (lf 1450033) (lf 8255152219) (lf 3309867)) (node (lf 3691175943) (lf 855785096552431766) (lf 128108608643271) (lf 11275583528)) (node (lf 55528357437477) (lf 13758931077) (lf 7449927727) (lf 126456051843126)) (node (lf 128104984289445) (lf 14966972615) (lf 1135045110511911098) (lf 128104984289445)))) (node (node (node (lf 1335429) (lf 1532079) (lf 1728595) (lf 8188182622)) (node (lf 918828891648401540) (lf 3959857203) (lf 123710025162911) (lf 3227987)) (node (lf 1269787) (lf 16845856923) (lf 1117020816129425576) (lf 1597603)) (node (lf 8412490009117514285188) (lf 5369282628) (lf 141303419363505) (lf 131955757547606))) (node (node (lf 10000343173) (lf 12684992677) (lf 118761350267028) (lf 3252619)) (node (lf 792713258540826760) (lf 29140413874196) (lf 13060772241828668530722) (lf 3309933)) (node (lf 12617728148) (lf 16980091053) (lf 68727060930637) (lf 16912769148)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 811059) (lf 15435915366))) (node (node (lf 2582715319200744800263) (lf 4058562945784431820814) (lf 999917878962176150) (lf 3227941)) (node (lf 3556941829) (lf 30239925518358) (lf 1062977070778040516) (lf 1597584)) (node (lf 1335331) (lf 499761) (lf 130307497500845) (lf 15033860148)) (node (lf 26391030841380) (lf 6376005711) (lf 140754200232120) (lf 26391030841380))) (node (node (lf 2751537157) (lf 3288703017) (lf 4501428942933745877018) (lf 3227955)) (node (lf 47832446984199) (lf 136901614297257) (lf 1071984270166999238) (lf 14362591318)) (node (lf 29140078338053) (lf 1630279) (lf 132507191861423) (lf 136351656640566)) (node (lf 128105521225897) (lf 14966972559) (lf 68727664902204) (lf 128105521225897)))) (node (node (node (lf 1597575) (lf 1053944579064430754) (lf 1761491) (lf 141304224751857)) (node (lf 96216999387271) (lf 92484965266054652776169490) (lf 1008928926708973774) (lf 3293533)) (node (lf 10671579283) (lf 8389107771) (lf 893035) (lf 1835171)) (node (lf 56628003282983) (lf 745549) (lf 141303419314385) (lf 15436873830))) (node (node (lf 13221601413) (lf 15906349229) (lf 52232641470535) (lf 3326211)) (node (lf 936845489248256136) (lf 103916265447589) (lf 59930162520133) (lf 3285391)) (node (lf 105014032031895) (lf 516155) (lf 68726792429613) (lf 117659019165736)) (node (lf 127004935774343) (lf 7315529805) (lf 2056403) (lf 138553901154406))) (node (node (lf 13355786375) (lf 16040468655) (lf 15101272279) (lf 3211559)) (node (lf 12147925139) (lf 101717107957911) (lf 1062977070777794724) (lf 15436218470)) (node (lf 811043) (lf 1728707) (lf 9298226494919463764140) (lf 15772057652)) (node (lf 97318121824421) (lf 5302181903) (lf 1024123) (lf 97318121824421))) (node (node (lf 92918464454789) (lf 11216124826914795126824) (lf 16846119067) (lf 3293509)) (node (lf 118209782145171) (lf 136351858475176) (lf 1071983720075411622) (lf 1294443)) (node (lf 88253503491431971867082756) (lf 5839052807) (lf 1076488969238724782) (lf 15302418532)) (node (lf 8560081976655523119240) (lf 7583965263) (lf 141304224768237) (lf 8560081976655523119240)))) (node (node (node (lf 1089541) (lf 7315267629) (lf 14430134419) (lf 141304157634800)) (node (lf 96217938911367) (lf 12550856883) (lf 1153045214564909264) (lf 3293535)) (node (lf 102815008776339) (lf 8389107757) (lf 1941739) (lf 15436374118)) (node (lf 56628540203047) (lf 1486246157188972620) (lf 8892402629997261095088) (lf 16644833400))) (node (node (lf 7231862348606289805445) (lf 3288719399) (lf 51682885648406) (lf 3277077)) (node (lf 3422724115) (lf 846777897163571364) (lf 486444291670442020) (lf 3187075)) (node (lf 122608365592731) (lf 4228341815) (lf 110016824868412175078228012) (lf 11275165736)) (node (lf 127005875298439) (lf 14027432133) (lf 1728691) (lf 16644923512))) (node (node (lf 11208417415) (lf 12819226767) (lf 136354476007638) (lf 3162411)) (node (lf 12147925125) (lf 105015642742935) (lf 60480052543558) (lf 16644178040)) (node (lf 1859747) (lf 5167947781) (lf 62129856897071) (lf 13087719478)) (node (lf 128104984289447) (lf 14027448519) (lf 1007675) (lf 128104984289447))) (node (node (lf 9731940485) (lf 97318390276241) (lf 191323345494092) (lf 3244363)) (node (lf 118209782145159) (lf 4501284810151336230938) (lf 136905372803303) (lf 16912728188)) (node (lf 125905692598437) (lf 127008023109831) (lf 62129856716849) (lf 16107724912)) (node (lf 385069) (lf 123709085573265) (lf 140754468946156) (lf 385069))))) (node (node (node (node (lf 1161947396767268868) (lf 1532077) (lf 132506252353681) (lf 8255299679)) (node (lf 11610988677) (lf 1080961229026328720) (lf 123710025195735) (lf 3211601)) (node (lf 188425) (lf 12819325083) (lf 136904835899561) (lf 12214255651)) (node (lf 125906229502117) (lf 963883583311200390) (lf 141303419363565) (lf 126458199326806))) (node (node (lf 4630683653) (lf 12685025453) (lf 14564237461) (lf 3187075)) (node (lf 927837191354318991) (lf 33538661720085) (lf 140752589619408) (lf 3342691)) (node (lf 12684796045) (lf 12685058221) (lf 68727060930661) (lf 16107462768)) (node (lf 88859811120682653817520134) (lf 1794255) (lf 1007699) (lf 131956697071716))) (node (node (lf 2617434119) (lf 7449468967) (lf 122609976631495) (lf 3277083)) (node (lf 7748434236364146507923) (lf 1499191) (lf 130307766132901) (lf 11275468840)) (node (lf 999903581552459918) (lf 105015844126878) (lf 139104396091565) (lf 100067638165556)) (node (lf 26940786663461) (lf 1062963875027648652) (lf 136904835801273) (lf 138555109113976))) (node (node (lf 2751537159) (lf 3288719401) (lf 6376087635) (lf 3326251)) (node (lf 5838659591) (lf 855784546461073558) (lf 131407277777095) (lf 12080889908)) (node (lf 29139809902597) (lf 125907840311429) (lf 110620845065368920025317422) (lf 12214689846)) (node (lf 101716168319113) (lf 16040714439) (lf 2072701) (lf 101716168319113)))) (node (node (node (lf 1597573) (lf 1925295) (lf 6107619411) (lf 8188182590)) (node (lf 148439304364038) (lf 3557187603) (lf 123710025097375) (lf 3277139)) (node (lf 155035032051730) (lf 9224227824150620029082) (lf 1117024664621465768) (lf 14362001443)) (node (lf 8412526040113556504708) (lf 4698177544) (lf 132507191877809) (lf 136353804124246))) (node (node (lf 11074084997) (lf 11611185293) (lf 14094467220) (lf 3260675)) (node (lf 936828446616682632) (lf 32988905898004) (lf 15504023779) (lf 3342701)) (node (lf 12617728140) (lf 1135011022429913260) (lf 68727060930605) (lf 98967321215016)) (node (lf 127005338443943) (lf 1679437) (lf 679987) (lf 15772467302))) (node (node (lf 9597689991) (lf 11879702695) (lf 972895731106496662) (lf 3309861)) (node (lf 1243022085866012676) (lf 34088551759894) (lf 1062977070778040484) (lf 14362476630)) (node (lf 303139) (lf 4161241136) (lf 139104127393965) (lf 125356405981236)) (node (lf 22542538801160) (lf 7449747535) (lf 136904768684216) (lf 22542538801160))) (node (node (lf 73733) (lf 62125695672361) (lf 14967070931) (lf 3350935)) (node (lf 10256777044238822162438) (lf 136901614280873) (lf 1071984270166999206) (lf 1835166)) (node (lf 55528894341157) (lf 5839118407) (lf 131407143362735) (lf 138550679928886)) (node (lf 128105521160329) (lf 16040714383) (lf 68727664771132) (lf 128105521160329)))) (node (node (node (lf 1335443) (lf 1417261) (lf 1794259) (lf 141304224751841)) (node (lf 96217938927759) (lf 12282405043) (lf 141302345490649) (lf 3342685)) (node (lf 12550660251) (lf 68723570860085) (lf 909419) (lf 15301640227)) (node (lf 30239321546759) (lf 876621) (lf 141303419314353) (lf 1835115))) (node (node (lf 11074183301) (lf 15906218125) (lf 52232641470487) (lf 3350935)) (node (lf 936845489248239752) (lf 103916265447573) (lf 59930162274341) (lf 3309935)) (node (lf 122606218076311) (lf 4228309039) (lf 59930162339885) (lf 15033761832)) (node (lf 100617059360903) (lf 6241755205) (lf 2056371) (lf 16107044971))) (node (node (lf 10134610055) (lf 12819226791) (lf 16711885015) (lf 3227943)) (node (lf 12147925125) (lf 105015777091751) (lf 1892455) (lf 1179755)) (node (lf 1351843) (lf 1859779) (lf 1957999) (lf 131953475846196)) (node (lf 101716168335525) (lf 7449862223) (lf 8389615707) (lf 101716168335525))) (node (node (lf 92368171745412) (lf 97318524493969) (lf 1126021967331868826) (lf 3342661)) (node (lf 100615985488007) (lf 136351858458792) (lf 132506789404901) (lf 1925278)) (node (lf 88255274378863047984037892) (lf 6912794631) (lf 1974385) (lf 15436636262)) (node (lf 8560118005452542083208) (lf 7583965261) (lf 141304224768189) (lf 8560118005452542083208)))) (node (node (node (lf 1409359877) (lf 4094009381) (lf 14698569875) (lf 141304157634784)) (node (lf 113810124955783) (lf 12282388627) (lf 123709958062288) (lf 3318163)) (node (lf 981886983952621714) (lf 68723570810925) (lf 1958123) (lf 1925155)) (node (lf 56628540137479) (lf 1695949) (lf 9445818464107209818288) (lf 16913268860))) (node (node (lf 1105927) (lf 4228259887) (lf 47834259308566) (lf 3326229)) (node (lf 3025491222364862709779) (lf 846777897163571348) (lf 55531914428452) (lf 3219847)) (node (lf 122608365592719) (lf 4228309039) (lf 139104396091621) (lf 15771959336)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 137454121795762) (lf 16912449643))) (node (node (lf 13355901063) (lf 16040583343) (lf 1794139) (lf 3195179)) (node (lf 1237015) (lf 855785096552530086) (lf 60480052543526) (lf 16912613500)) (node (lf 1351717) (lf 6778560517) (lf 7584211023) (lf 117659958689846)) (node (lf 101716168335497) (lf 14966989007) (lf 16980599003) (lf 101716168335497))) (node (node (lf 95117487743109) (lf 132503030833321) (lf 1826911) (lf 3260747)) (node (lf 963857191810515078) (lf 12819341499) (lf 132506789404841) (lf 11274616867)) (node (lf 99517145063557) (lf 118211393151111) (lf 62129789829200) (lf 16644595832)) (node (lf 483373) (lf 132505178595473) (lf 1153060609606910140) (lf 483373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb123e4c3730875 0x61606b8185064e 0xb123e5c29705c1 0x18423e6c0d702fe) (w 0x169c30847cf8baa 0x52402f83f08fa3 0x94412a811f091e 0xf0c04647d3841a)) (q (w 0xcfc0c982c8811b 0x192c33081770402 0x189431586270c5a 0x16ec277464b800e) (w 0x1f5e2ac860e8fab 0x10ac29f803906d5 0x105c2ef85fd0852 0x4c4181811e8fb3))) (q (q (w 0x16a416547db8256 0xeb23efc6110fbb 0x10f23f0c48f0912 0x16d421547e38b5e) (w 0xa2c16547e58bfa 0x1fa625584dc8fcf 0x18323f5c6bf0cf5 0x7c15647ed8baa)) (q (w 0x1fc6246844c8fdf 0x10ec3f9c5a70c19 0x1fde2ea860e8feb 0x17543fcc3390c21) (w 0x190e35f86428ff7 0x5e410a47fd8d32 0x200614582ac8fff 0x91612482450591)))) (q (q (q (w 0x1902124c53f0c09 0x1a7c34046338c66 0x1906100839d0cca 0xafa401c1b105c5) (w 0x1fd2402c0d50536 0x18021eac3d507b2 0x18dc33343d98622 0x105421546678402)) (q (w 0x20262d684be900f 0x852405c32b0c01 0x1564309480d8bc2 0x20461128214901f) (w 0x1dfe394877f0035 0x6a409c5450c09 0x6cc2794815822a 0x206619582be902f))) (q (q (w 0x206240dc1ab05c9 0x172a40cc0db052e 0x1494302481d85de 0x20862de82e2903f) (w 0x11da411c5a90c21 0xa2417148258bbe 0x19963328200904f 0x11da414c3e70ae9)) (q (w 0x10f208dc41f0236 0x1bac00d441f8fa2 0xb8c38446eb8dc6 0x17ba415c15902b6) (w 0x17542f6482d8baa 0xb22418c525105f 0x5a415448338672 0x11ce2398494906b))))) (q (q (q (q (w 0x12560a4814107ca 0x1ac241bc5e30b7d 0x159c41cc39d0fd6 0x198435d862a9077) (w 0x8c42a9483d800e 0xb0241fc4cd09a2 0xa2c15447ff8ffe 0x210e2d284ba9083)) (q (w 0x11da422c2970581 0xa2c16444778232 0xc941968214908f 0x212e0b484be9093) (w 0x5240a183070689 0x18d631b8634909b 0x85231bc29b018d 0xb0415f8341045a))) (q (q (w 0x16fa427c2970f96 0xa7410a4851853a 0x21562ea85ea90a7 0x16fa42bc339108d) (w 0x5a426148598bbe 0x1d8c293876a90b7 0x217e07482ce90bb 0x742430c4570b91)) (q (w 0x14bc2f6486384e6 0x17b2433c31b10cb 0x1c41c848698af6 0x18b4315800690d7) (w 0x18b61f985a08c57 0x20da436c1170289 0x1c41c748378836 0x21c633386b890df)))) (q (q (q (w 0xb82439c3b90bd5 0x214e0ac81b910a6 0x16fa43ac2970579 0x854429829d0612) (w 0x85243bc1b902b2 0xcc43074879835e 0x20f641e820090f7 0x80243ec2eb1089)) (q (w 0x19f41ce46618cc2 0xc9c19082148cfb 0x16dc18287fe90ff 0x16dc16147ff8a46) (w 0xdc15f48819016 0x221601780769107 0xaf2443c22d057d 0x21d2444c2890622))) (q (q (w 0x1c4363488b85d6 0x223e17587ca911b 0x20ca448c54b099d 0x189400348939046) (w 0x1c40e746258c4e 0x225606f84408c4f 0xe1a44bc1190759 0x226e430889986a6)) (q (w 0x92c2b3833510e1 0xb32438c60d0c22 0x324215489d8516 0x22861b484d0913f) (w 0x4b2451c169039d 0x20c05948a5822a 0x4b403e8814914f 0xb8240ac4270262)))))) (q (q (q (q (q (w 0xa0405948a98512 0x22b61b484309157 0x16fa457c0711145 0x31a458c419053e) (w 0xa7c459c0d3022a 0x17542f848b58832 0x22de2d482aa8be3 0xe1a45cc1190259)) (q (w 0x1054226438787ca 0xc3418585be9177 0xd4c22483868617 0xe743f58698861b) (w 0xc0e181832e870f 0x10fa224c2590149 0xfa444b469981be 0xd4c3f08149028a))) (q (q (w 0x225e1e084ce8fd7 0xd6421848bd89a2 0x3c408e814a917f 0x16b425d411d8682) (w 0x173a460c2ad0297 0x1c40e848c388ae 0x10fc2d584dc918b 0x232622d85cc918f)) (q (w 0x1832465c0970169 0x81c1a348cd8ab2 0x12bc27848cf8406 0x3fa469c4f911a3) (w 0x222a46ac00b0012 0x112a441c2971106 0x113a46bc41b090e 0x17aa46cc0f5083a)))) (q (q (q (w 0x134a46dc4b90b4a 0x12ac26f48dd86b2 0x17c03082e291bf 0x238e1f3857291c3) (w 0x1902472c22f0261 0x13ba473c5630aca 0x156446f48e9895e 0x23b62ac84de91d7)) (q (w 0x1602477c55909b9 0x169426e48f18ab2 0x1d543f086e691e7 0x122c25247e18e92) (w 0x121c25048f587f6 0x23e629385ec91ef 0xb8a47dc36d09e9 0x173a47ec44f09d2))) (q (q (w 0x25c13148ff89f2 0x240e1b684f09203 0x10fa482c1b905bd 0xdcc2204907881a) (w 0x242e08b830e9213 0xb1245dc4551175 0x4b2486c02d005e 0x14fc2ff490f822e)) (q (w 0x244e1b9878c9223 0x13c2408c2511021 0x16ec15e491580aa 0x24662dd82c0922f) (w 0x13c231ac635000d 0xb8a48dc4af09ee 0xdcc271491d837a 0x248604b8148923f))))) (q (q (q (q (w 0xb02491c2ff068d 0x96c16f49258312 0x1f2c12b82e2924f 0x1f2c4918257852e) (w 0x221e44382c09247 0x24a60c8833105c9 0x522495c2730db5 0x24b61a182e504b2)) (q (w 0x4c2497c407016d 0x12ac27049318066 0x248a49ac3731267 0xa5c15f8257109e) (w 0x248e23f84a0909f 0x17f249bc4af09d9 0x16cc2694939898a 0x8bc0c6493b8bfa))) (q (q (w 0xd4046493d8066 0x112602c8448811b 0x70249ec1571279 0x148c2f241c182b2) (w 0x15d628f85748bcb 0xe122b8c51f0ae1 0xd4c1c4438586a6 0x12c61ab84b08713)) (q (w 0x6fa1b5c35106d5 0x5640e141bf82b2 0x15ce28f85728387 0x154a2a8c51d0aa1) (w 0x14742aa45538a3a 0x6360ab818c8aab 0x63a0c5c1570315 0x147c414418f82ae)))) (q (q (q (w 0x20460ab88109053 0x14f2471c51f11c5 0x145429d453d8a2a 0x14e628a85388a77) (w 0x6820d3c151034d 0x5440d441a182a2 0x68e0a881a28353 0xa520d2c1510349)) (q (w 0x53c0ba429582a6 0x159e28b856682eb 0x5da256c5190959 0xbac4414177829e) (w 0x24fe30b88c89107 0xf523ecc3ab0fb1 0x145c47343d58906 0x94e12987d291cf))) (q (q (w 0x192a3e9c3511029 0x18c4003464b829e 0x18a631480068c63 0x802003c62f000d) (w 0x197c100462f8cba 0x80633182008cbb 0xa5232fc66d0529 0x19e41ce42958cd6)) (q (w 0x19ae33d839c8cc7 0xe72336c67f0739 0x1a0c1ce46798d02 0x19ee3468412873b) (w 0x12b2209c68f0825 0x1a8c256467f8d4e 0x12b635284ac8d03 0x18ba329c6bd0ca5))))))) (q (q (q (q (q (q (w 0x1af4331462f8d7a 0x18a635f86288cc7 0xa5232ec6bf0cb9 0x1afc33542958d7e) (w 0x1a0635f86808cd7 0x195a326c6bb0c99 0x1aec33946578d76 0x197e35d865e8ce7)) (q (w 0x1a33dc6bb0cf5 0x1ad410040078d6a 0x19b635a866c8403 0x19d2324c69f0c91) (w 0x1a7c34546758d3e 0x1a2e34f86948d07 0x18c2346c69f0d39 0x1a7c33c46318d3e))) (q (q (w 0x18ee337863a8cf3 0x196a328c66f0ca1 0x19bc31f465b8cde 0x19be3bd801a8c7f) (w 0x6a1d2c3a50035 0xd4400d435586aa 0x1a3e385801a86a3 0x6a34ac7790035)) (q (w 0xd5c00d435386a6 0xe861d0801a86af 0x6a1d5c3ab0035 0x1dd400d469d8e66) (w 0x1a8e3c0801a8d3f 0x6a352c77d0035 0x1d7400d46a78ee2 0x1aee3bb801a8d6b)))) (q (q (q (w 0x6a35ec7730035 0x1b3400d46bf8e92 0x6600c83ac8037 0xeb2366c70d0759) (w 0x541d6400f801e 0xeb639186cc802b 0x12c2337c7230cdd 0x53434744b182ba)) (q (w 0x1a5639086948d1f 0x19fa1abc15d06ad 0x554256467f82aa 0x1a060aa8680895b) (w 0x1a7a34ec7010d39 0x1cb4351469f8e32 0x1a9639386a48d47 0x1ad2353c7110d4d))) (q (q (w 0x1c7435d46b58e12 0x1af638a86bc8d77 0x6a35fc7050d7d 0x214c172401b8d8a) (w 0x1c2e1d187d88d9b 0x2302129c01104a5 0x1494269470d82d2 0x5a440482a88e67)) (q (w 0xa3c146883c8e93 0xabc15581670ebb 0x221c017818c8ee3 0x643bf47738582) (w 0x1dd63de800f002a 0x13c20a5c14b0551 0x8d430047778366 0xf042da87798aa2))))) (q (q (q (q (w 0x1dee3f2842b0862 0xaaa143c251050d 0xee4320477d8516 0x12ec25f8515043a) (w 0x1ef61b987508f03 0x110420883750c55 0x5fc16047d9887a 0x1de63bc85fc902b)) (q (w 0x13ba429c4290782 0xd6421748c18366 0x23e42d488349283 0x13d42ab860e9287) (w 0x2da4a2c5b30ba6 0x24f40984947846e 0x252e11885509293 0x1814300822b1019))) (q (q (w 0x253622b85cc901b 0x253e0ca819b1079 0x13d24a8c0e10c55 0x14a41ce49538ae6) (w 0x255e2db860292ab 0x16024acc5b5089d 0x7324adc5150a2e 0x11da4aec151029e)) (q (w 0x257e2ef84910836 0xa6c20e80f3018d 0x14f24b0c0d1022a 0xb2a4b1c6790d5a) (w 0x259607082938526 0x160a4b3c5af0595 0x178430049698aae 0x25b6049814892d7)))) (q (q (q (w 0x1132003c0070c79 0x1c40e9496f81f6 0x10aa4b9c15f12e3 0x374215497581b6) (w 0x23be25588ee92ef 0xb324bcc5a90591 0x20c056497b832e 0x145c2bf497d8126)) (q (w 0x12ec38b497f8a2a 0x25424c0c14f02aa 0x33c085495181ca 0x146c2f687be9307) (w 0x175447c49858a2a 0xf0c01a836a930f 0x36c098842f1313 0x263628d85ea9317))) (q (q (w 0x262a4c7c5d90bdd 0x4c449e82c30b7a 0x26462938854927b 0x264e11f82410c1d) (w 0xb14161829705e9 0x198c354853a932b 0x25e44c9453b8a2a 0x1a124bcc23f047a)) (q (w 0xd0c48046858cc6 0x265e28c84ba9203 0x26324ccc5ad09c1 0x53c0e7498d8a2a) (w 0xc544c7499b82a2 0x14cc1d888da933b 0x1e00380ce91b7 0x33e023804909c1)))))) (q (q (q (q (q (w 0x26524cfc4ab0971 0x145c30649a18656 0x1c44cd49a38a36 0xcd42ee86109337) (w 0x269e25580ce934b 0x265a4d4c415085d 0xec1a849978a2a 0x26b60dc82e69357)) (q (w 0x3c00c80150d3d 0x5ac03681d2935f 0x26ce0de82e69363 0x26d620a80db085d) (w 0x18424a4c9491329 0x55c4d549b78662 0x26e607d82e69357 0x183a359c6b30acd))) (q (q (w 0xffc05949bb8bba 0x155c43d49bd8132 0x19e4356853890f7 0x26fe35c85668d5b) (w 0x2706133826d0cc9 0x13ba4d0c0db1341 0x1a9a4e1c56b0372 0x1e2c00c800f002a)) (q (w 0x24f606d893c938b 0xe3a4e3c5e10c05 0x155c30649c986be 0x13b412d82149397) (w 0x151c2d985e109e2 0x2ca4e6c6050c02 0x35421549cf80fa 0x21d4441818c93a3)))) (q (q (q (w 0x15ac27949d385d6 0x275e007836a93ab 0x276620a84570855 0x276e255819909c1) (w 0x27760ad81570579 0x2ca4efc5b70581 0x5435249e184f6 0xd4a4f1c7b90032)) (q (w 0xce43ef49e581aa 0x13b412d81be8fbf 0x148425849e789e2 0x27a60cc88ea8963) (w 0x4c24f5c41d06a9 0x25c05949ed810a 0x24124f8c27b13df 0x21fc15f49f38686))) (q (q (w 0x24c05649f581b6 0x27e61f0857293ef 0xb0a328c65102e9 0x14cc25c49fb81b6) (w 0xf041b549fd86b6 0x28060af81f493ff 0x280e19b819d0591 0x2544502c19f0599)) (q (w 0x281e33286610c62 0x28261e783cb09b9 0x17b2505c5a70bdd 0x17c1864a0d8636) (w 0x47e062811e861b 0xb92507c3090bc9 0x15642bf4a1181be 0x50c12e80a49427))))) (q (q (q (q (w 0x185c2e640a5828a 0x285e2938580942b 0x17f250cc6190bf9 0x13143bc4a1b8a7e) (w 0x287e1ee8898943b 0x2452510c52509a9 0xdc426e491580a6 0x221c0c64a238ab6)) (q (w 0x152c3014a258582 0x28a620b842e944f 0x28ae2a18187099d 0x172a516c4af099d) (w 0x12bc2664a2f8a06 0x97c4934a3189f2 0x3c407b869c924f 0x28d620a844e9467))) (q (q (w 0x28ba51bc1bd11a5 0x1740e14a2f8c2a 0x28ee27c85ca9473 0x18d251ec55f0c19) (w 0xe743ec80e301ce 0xf541ed4a3f8cfa 0xf6e2af836f07ab 0x201a520c3590851)) (q (w 0x35c4924a4388aa 0x291e07e8a34948b 0x4aa524c4ab0975 0x3a421f4a4b826e) (w 0x293e25785be949b 0x250a528c3390595 0xe421549438636 0xa6c4d54a538852)))) (q (q (q (w 0x295621782c5057e 0x522434c8690c1d 0x101c2514a5784c2 0x2840a44a598c32) (w 0x29760ea84ee94b7 0x62a52fc3e30291 0x132c2174a618462 0x296e2478a5a94c7)) (q (w 0x1132532c3fd0949 0x11643f84a6788ae 0x29a627e85c88fe3 0x1132535c4f90b91) (w 0x115c536c44b00be 0xfac2b94a6f882a 0x29c627884ed0376 0x1722539c0f908a5))) (q (q (w 0x29de22c8a758c36 0x294253cc53f099d 0xad42674a7b8516 0x29fe23f849c94fb) (w 0x1722540c0e90599 0x2a0e3f28431098a 0x2a1629f854506d5 0x1fda543c5b514d9)) (q (w 0x10642154a898ab2 0x2a3611b85529517 0x2092547c4af09a1 0xce41a74825890e) (w 0x2a4e53683529523 0xefc21485b50bf9 0xc744324a95877a 0x2a5e0748a7a90cb)))))))) (q (q (q (q (q (q (q (w 0x173a54cc2350aa5 0x9cc2c14a9b8a02 0x2a7e18d82a8953b 0x2da550c4270581) (w 0x20ca551c405010a 0x15b42cd4aa58322 0x2aa61c4844a954f 0x1132555c19103a1)) (q (w 0x29842664aad8836 0x6cc0fb4a6189a2 0x180c2928584955f 0x2ace30c82489563) (w 0x172a55ac9b705c9 0x6cc1714ab78c2a 0xcc4132834e9573 0x2ade27e8ab69577))) (q (q (w 0xafa55ec22f0315 0x6044224abf85d2 0x109c268484585d2 0x11341c189ea9583) (w 0x21409549eb88a2 0x2b1612a85729587 0x21242b582790b35 0x9e40fc4ac78c0a)) (q (w 0x11841ce4ac9835e 0x116c2e44acb8776 0x2b3e01d818a959b 0x133c568c4cd045a) (w 0x14fc12485fd0b66 0x91c0d04ad38c2a 0x1dda56ac4dd09c2 0x149c25c4ad7895e)))) (q (q (q (w 0x2b6e06d82c095b3 0x271a56ec29705d6 0x18da4e3c2151092 0x14f256fc41901aa) (w 0x209229ec1690636 0x1f8c16548258836 0x852571c0e915c3 0x18042fe823505fe)) (q (w 0x1ee4393884895cb 0x1ee400789e295cf 0x15c09980a293c7 0x1d763ae82aa8147) (w 0x1d40bd827d03e9 0x2bae2a684d295d3 0x17ca56bc4fb15ad 0x2bb618f82a90442))) (q (q (w 0x2a7a577c37309c1 0x1b82578c14f02a6 0x1a3a579c68f01ee 0x9cc4624af581ae) (w 0x2be622d88fe95ef 0x2bee38f814d10fd 0x2bbe0aa815115dd 0x1c6a4aec27312b9)) (q (w 0x13ec282872511da 0x5540a8899b0dfe 0x205606e881495fb 0x35412b87ff057d) (w 0x1ffe174829701ea 0x1a3c401c0fd1005 0x1c3c2df88150ffe 0x13fc38d84b115de))))) (q (q (q (q (w 0x149c37f872505d2 0x1c5c4cd8981081a 0x54c2ea8afd0b62 0x12c614b8155029a) (w 0xba425888190e55 0x1c5e17488188963 0x12c43ffc99b0dfd 0x6c40688af48963)) (q (w 0x2066174829705c6 0x2bcc0bf802d03ed 0x30417484b105ba 0xb7c02e8af485bb) (w 0xa5c40c80c105ba 0x3dc34742dd85d2 0x6ac1a182e501e2 0xafc160817f15f6))) (q (q (w 0x1b8416e82e9052e 0x12c623f843c85bb 0x12ea40cc1b911d1 0x1fcc21e48e98a4a) (w 0xb7616e87fe8fe7 0x1c1c0a981511065 0x16f416042dd85ba 0x26060c388908fff)) (q (w 0x2a024cdc3b90719 0x23b2540c15302a2 0x27520a8c15502a2 0xf9c44c48ed835e) (w 0x2bc438149d589de 0x27543bb4af185ba 0x1a661b6869895e7 0x173a0a8c1510e35)))) (q (q (q (w 0xc4440f4af585da 0xf1411b8550903f 0x53c0a982ac95f7 0x2b3257fc2dd0e06) (w 0x16d42174b018c2e 0x2c1606488be9607 0x129a583c2771195 0x1fac49b4b0987be)) (q (w 0x2bbc57e80f70e36 0xd41e1836b0d1e 0x183421783310aae 0x1c7c2d3840d0fa2) (w 0x54238dca810e0e 0x15444ae86ff15ae 0x18641e282370e4a 0x174c1b683d90c06))) (q (q (w 0x55438d85b10876 0x4540988a810e0e 0x324578872b025a 0x54c0a782a90622) (w 0x1b8416e870315fe 0x2541a1814882a3 0x20c347821501ee 0x54423f86c300fa)) (q (w 0x4c40968115022e 0xaa438383110e26 0x2bfc37080c91502 0x53c38f814d02a6) (w 0x242a04ac2dd0e06 0x10042d1414d853a 0x1154389414f8a8a 0x105421580950e1e)))))) (q (q (q (q (q (w 0x2bfc06480950e1e 0x5461e28a8c812b 0x2b220a9c41514cd 0x1454565415589fe) (w 0xf6627f88ec85bb 0x258a129c3a704a5 0x87c29e468f8a2a 0xf6e24183da8a7b)) (q (w 0x1ea361c4ff158d 0x274203cc0790012 0x140c569407b8832 0x1bfe1d988da8dc3) (w 0x20021edc3f507b5 0x12ac425470382d2 0x22042da8a628e0f 0x36c19586010c0a))) (q (q (w 0x10bc01d89fe8e1f 0x202c44086050b6a 0x4c2389c0db0656 0x1c7e302871b95f6) (w 0xbe405d80cf1079 0x73415682a9047e 0x6641458847059a 0x86c154423f812a)) (q (w 0x664145823f039a 0xab211fc28b0fde 0xbb42e5472582e6 0x1fbe1e086048e57) (w 0x18b2405c2eb0b99 0x38c21f462d8aae 0x212e1b9883d8822 0x1372440c5090e55)))) (q (q (q (w 0x23b625588db86e6 0xe344aec40d1281 0x3a408549638876 0x299e12a89f893a3) (w 0x18124d7c7a5135d 0x10f2540c5470652 0xdcc21f4a8d81c6 0xd6c29484b8958f)) (q (w 0x3744f24ac98b56 0x2b2e1b5842e93cb 0x9842b6838500c5 0x149c42188f88adb) (w 0x3c00c801a9087 0x1282569c6d9002a 0x10042514aef9612 0x8f4123858295e3))) (q (q (w 0x28f62d38a3c95f7 0x104a57ec4550851 0xa5c55f441388ce 0x2bfe18e85ee957f) (w 0x12ec1dc852b0c81 0x1832584c095097e 0x183a585c5db0902 0x120c3204b0d8fba)) (q (w 0x3a587c0950902 0x17f2588c40307fa 0x10ba589c7790a96 0x18542e44b158b72) (w 0x21c604a8870962f 0x1dc2473c09511cd 0x2544a74771812a 0x1e0604a8780929f))))) (q (q (q (q (w 0x18a2312c0950c49 0x25431a4629812a 0x18ae04a862a8c6b 0x1992318c0950c61) (w 0x2543334665812a 0x198604a86608ccf 0x1972317c0950c5d 0x254100465d812a)) (q (w 0x1f6604a87d88403 0x2702320c0950c81 0x25400349c1812a 0x254604a8950800f) (w 0x28fa503c095140d 0x2543ae4a3f812a 0x1d76069869c812b 0x220258cc50715e9))) (q (q (w 0x19640d248818c2a 0x19b43494b1b8c62 0x2c7631886648d27 0x2c7e31886590341) (w 0xb8a590c50115e9 0x13ec2774b238faa 0x193a592c4af0366 0x682327c1770c62)) (q (w 0x184a593c6610cae 0x116450a4b298906 0x3c00a86bc9657 0xe72596c7990032) (w 0x3d42264b2f8c6a 0x5a41564b31883a 0x7e401781f29667 0x2cde2db85fc966b)))) (q (q (q (w 0x2ce611b82350261 0x13cc43cc15910f1 0x198c348847a9677 0xaac012864e967b) (w 0xf342bf464f8552 0x10ea59fc55f0c1a 0x21d25a0c48306de 0xe0c2784b4385d2)) (q (w 0x9042b34b45836a 0x20561748814968f 0x23ea5a4c0dd085d 0x3a41654b4b8322) (w 0x6cc27a4b4d8516 0x147429185fe969f 0x2d460c884f48bff 0x147c4358b4b1189))) (q (q (w 0x15444c4b538a42 0x2d5e0b481d296ab 0x148428f81e514b9 0x13bc03084ec83cb) (w 0x2d66290851f14bb 0x147c0de88e109e9 0xe0c5394b5b8a42 0x2d7644c84f494e7)) (q (w 0x211a5afc5ff0f81 0x156450b4b618332 0x23760af88dc96c7 0x148428e81d30726) (w 0x2d9e07d86f696cb 0x2aa25b4c2df0ed1 0x19025b5ca6f082a 0x15642714b6d8a5e))))))) (q (q (q (q (q (q (w 0x2dc60cc81d096df 0xb825b9c16912e1 0xb9251cc2df1472 0xe325bac76916ce) (w 0x10542df4b7786e6 0x2dee1b684f296f3 0x6440d988c50e7d 0x2df6290851f09de)) (q (w 0x261a5bfc48d0ded 0xdb444a4b818622 0x231244ac4f505ce 0x23741c74b838322) (w 0x1474288807103a6 0x1f0246ec73f0a42 0x148c2fe4b858c06 0x2b3c2664b878a3a))) (q (q (w 0x14741048acf899e 0x10342df4b898a42 0x2df25c5c5210a46 0x83c5ac81bf04ca) (w 0x2df628f852109de 0x165c3cc8b7f0949 0x8241428b7d0b32 0x11543cc4b8d841e)) (q (w 0x38c5974b8d971a 0x10fc1e6835b0902 0x21ac437803f0876 0xdb444c82971716) (w 0x6440b484f50eaa 0x1c44d881d103a6 0x148428983a90a3e 0x2e343c5873f04ca)))) (q (q (q (w 0xa145be84f70f4a 0x2d7a5c6c20f0412 0x2a425afc3110636 0x2e3e5c6876904ca) (w 0x1f3c23f84a30f31 0xc442ff87c10672 0x16645c68769171e 0x8241428b7d0b2e)) (q (w 0x147c4604b7d841e 0xa2415e48c18a42 0x2a444448832971b 0x9940c881d903aa) (w 0x259c52641d996fa 0x13ba4b3c0e91113 0x766290851f03b2 0xc445c2c31b1709))) (q (q (w 0x14742918b8f869e 0xce40ec875504ca 0x14742918b8483b3 0x259c3c54b918622) (w 0x1f3406883530706 0x1d54162836d0e46 0x147c0f284f51722 0xc440f681dd0a42)) (q (w 0x9945be81d9069e 0x2e143aa41d98672 0x1c8e20a8afc83cb 0x294a3e6c38d06b2) (w 0x20842264afd882a 0x7645b38768889b 0x2e1422a844c970b 0x23040f681b30f32))))) (q (q (q (q (w 0x11365be81d90ed2 0xa5c1988b8f0ea9 0x17c5ad8b8585ca 0x13d40f6844d1132) (w 0x7643b481b31182 0x14741d4851f0a46 0x11365be82650a42 0x2ad6226847f1569)) (q (w 0x169c55a87f90ed1 0x11fc5be81ed0876 0x184226830d06da 0x18427783830f16) (w 0x197255ac5210a3e 0x6945848655043e 0x157c2b085a50bb6 0x269430987f9008e))) (q (q (w 0xce444987df1522 0x71426b82650a26 0x13ec3d2844d08fe 0x2c265be84ff0f72) (w 0x23040f68b8511f9 0x111c0ec87690366 0xc3455a88990886 0x99428e83a90a46)) (q (w 0x2d3a0ecc44d16fa 0x13ca186c5210a3e 0xc343b4851f1612 0x774276444396fa) (w 0x2df4290851f0886 0x280c32041d983b2 0x176c1da82231412 0x160c4dd85a90b4a)))) (q (q (q (w 0x144c2ac87d711e2 0xce40ec87af04ca 0x111e14186d88887 0x99454884430f72) (w 0x1f5c2d288da8887 0x1ee447ec559089b 0x7643d786d90506 0x2c261b988c6956b)) (q (w 0x7643d78b4f8ab2 0xa241458b6896b7 0x133c0af81e10552 0x148428e834f0662) (w 0x1da20f0cb9104ca 0x24c1c44b698672 0x5242de86d908a6 0x1bdc07d848d05ce))) (q (q (w 0xcc43cc8a910ed2 0x9941d48b91069e 0x14ac5934b7d83b2 0x156447880e711be) (w 0x1b6414187b916b6 0x144c19a83390676 0x7643d781c504ca 0x1e945be878b156a)) (q (w 0x5fc33741e183c2 0xba414b82de96fb 0x99455d8a910ed2 0xb3a55dc1e10eaa) (w 0x37c5634b858872 0x2aec1a48ab4971f 0x2df40fb4abb8f16 0x3d417482971006)))))) (q (q (q (q (q (w 0x1da4174829705c6 0x2aec0f087550886 0xa5c5b382e29007 0x19bc03986d896cf) (w 0xc4448682c501a2 0x2d9c3b48339069e 0x2aec40181eb03c6 0x78613281e10eaa)) (q (w 0x253a0f1c7d10f91 0x1e620f5c28d051e 0x12ac50448038c36 0x135434487a507f2) (w 0xa41ac83b10c56 0x74c1c7819b02be 0x1c4425886b03a2 0x1ebc1b982650a3a))) (q (q (w 0x11543c5468983b2 0x2aa2486c7990d12 0xea45bf841514da 0x1a243c54aa983b2) (w 0x15dc3cc890d1552 0x1cfc1078209050a 0x266441941e183c2 0xc7432046898332)) (q (w 0xbac5b98754921b 0x140c3d2873f04ca 0x7841078209050a 0x7644ed87ae9333) (w 0x276c4cc876893b7 0xdcc28187a50e7e 0x7841078209050a 0x165c46481d90f5e)))) (q (q (q (w 0x7841078209050a 0x9945ab49998f32 0x1cfc03885030f4a 0x7841078209050a) (w 0xbac5b8876893b7 0x1c44ed87550b9a 0x26643c5879908b2 0x82439f82850b2e)) (q (w 0x7643d78265041e 0x2cac3cc499983c2 0x7b41328b630f82 0x14243dc85070f4a) (w 0x7643d781e11332 0xcc419c8b7493b7 0x141c47687a49553 0x266428487b90ab2))) (q (q (w 0x26660ec87af03c2 0x26664cc89db0f15 0xc443aa815f1719 0x2a444198b61039a) (w 0x1cfc0cc833904ca 0x276e0ec87af0886 0xb1c4ed81ed05e9 0x2de24edc99903c2)) (q (w 0x1f0418d8755052e 0x1484291850d1222 0x165c4ed876903b2 0x7841078209050a) (w 0x2664132834f0622 0xb9c14b82f69223 0xcc455486f701f6 0x276c3b489991222))))) (q (q (q (q (w 0x148c14b81e49223 0xd1a0f2c3110a3a 0x79417182df01f6 0x24440f68aa9069e) (w 0x7841328213041e 0x1cfa0f2c9db0ed2 0xc4455a887512e6 0x9941728331069e)) (q (w 0x1432109c1e50f16 0x2d6c52287b90506 0x3dc078866f0db2 0x26640f081d90dee) (w 0x84c06f81e50f16 0x244623f84a28427 0x1e642ff87c10f9e 0xb9c198834f0622))) (q (q (w 0x1ebc1328b8b171e 0xa142cc859703b2 0x84c107820903da 0x84e0f081e50f16) (w 0xd3a2ccc1ed05ed 0x166416f833116be 0x2664109875504ca 0x2842109c1e10b2e)) (q (w 0x7b455a8b5b0662 0x82410987b9050a 0x7943c581e1041e 0x79455a878a8427) (w 0x1666104820f050a 0x84e10989db0ed1 0xce43448b851125 0x2ec48445ff8332)))) (q (q (q (w 0x1ac271862b0c16 0xd641b9838f0392 0xcec3d2866109a6 0x59c0b48161066a) (w 0xaa4155834f02be 0x1da414b875516be 0x1cfc14285970bfe 0x1474289820f0412)) (q (w 0x1ebc0f082650a42 0xa240f2878b03b2 0x72622380bb8426 0xce45ad8a110ed1) (w 0x7243dc85990662 0x2ec0f681e50f16 0x76c0e140bb83c2 0x18452341c980a6))) (q (q (w 0x133a0edc1c30382 0x148428e81dd03aa 0x21d43aa41d58176 0xc445c8815f05ae) (w 0xd3c0e680590292 0x182c39f81c30382 0x75437b80df08fe 0x1e942d58ac70876)) (q (w 0xdcc49a84e109c6 0x2ec0c88265041e 0x112a0e0c1d90f5e 0xea40d8838916fe) (w 0x2ec22a81db082a 0x1da20eac20f03b2 0x11540ed81d50886 0x1e2c0ec80bb041e))))))))) (q (q (q (q (q (q (q (q (w 0x181205dc7990382 0x157432041c18c32 0x148428e84ce83ab 0x13bc5ac81be83b3) (w 0x76e290820f0a3e 0x1e620eecacd0f31 0x7960ee81e18c2e 0x1962109c3391511)) (q (w 0xea656a82d78c62 0x110e2e7845b0f31 0x1cfc3d7827316c5 0x1f0417582ef03b6) (w 0x186c3dc844303ca 0x1eba223c1dd0f32 0xc6c47c455d8426 0x1f042ea84470eaa))) (q (q (w 0x1e6430d87b903ca 0x76c2ae444783ba 0x1f0417582ef0ed2 0x186c3dc844303ca) (w 0x15720edc1dd0f32 0xbb40eb876909de 0x1e940ec81db1712 0x1e6430d87b9088e)) (q (w 0x7740f287c10886 0xaba0ecc5210a3e 0xdcc47741db82be 0x23b44a6878a83bb) (w 0x1e9428487b90ab2 0x76428087af0a0e 0x2a220f0c73f03c2 0x237c3c581911552)))) (q (q (q (w 0x15640f087c111da 0x14243d787a50f72 0x76439f85010a0e 0x79620386d883c3) (w 0x147c221c59f0f32 0x111e05d851d0f72 0xc4418d89d30ea9 0x15760f081c50412)) (q (w 0x111e3dc8803088d 0x19022cbc5270b09 0x23e2295c52b0a52 0x15763d284470aba) (w 0x17542ae87fb0ed1 0x15763cc8a150f82 0x165c2ccc3f3093d 0x28543e0855d08fe))) (q (q (w 0x1e640f0844704e6 0x15763cc845b0f4a 0x64417280df118d 0x1ebc2ac837316de) (w 0x7642ae84f9088e 0x1a244b7878a8d13 0x11fc3b48a390b7a 0x1f5c46683310672)) (q (w 0x83c50a87c10baa 0x1bdc0f08447038a 0x157427c87af0f32 0x7863cc845b03b2) (w 0x7840ec85c3170d 0x1ebc1098768841f 0x7840ec850105da 0x157610787c1088e))))) (q (q (q (q (w 0x165c23f83f30949 0x9cc2e385c30ff6 0x1d5417587690f32 0x76427c87a51286) (w 0x83c3e0855d0e7e 0x12822aec1e1088e 0x248c4664597891a 0x170c3cc85d50b8e)) (q (w 0x83c3e0855d0f5e 0x7660ec81e1088e 0x62a0f0c05b0711 0xc44155420f806e) (w 0x15760668724888f 0x32c18b831f129d 0x73c15682a9003a 0x144c104815f0316))) (q (q (w 0xaa2344c7550e7e 0x19dc1b04803851a 0x7942ce48758c6a 0x248e05d851d0a3e) (w 0x25be2468455093d 0x1bc03481090129 0xdcc47683910aca 0x14d4289896f0f16)) (q (w 0xc6c37b85d50bda 0x118423187c89333 0x28244b78b3d0f16 0xc6c41686f71332) (w 0x12ac4fe87990a26 0x274e2408b2e9333 0x258c2b1806f00d2 0xdcc42588ed0722)))) (q (q (q (w 0x1bdc06d896f0f16 0x1d5425589fd0a26 0x103c240843a93b7 0x25bc3c58a1186e6) (w 0xfe437b86870cd6 0x27f44cc89db1412 0x14143d787a50956 0x144c491859509fe)) (q (w 0x1aa2343c7b90f32 0x9b44a749238c5e 0x73c0e9801d051a 0x134c0af818b0d12) (w 0xdcc425838f06b2 0x824150896f0f16 0x1c4290851d0a26 0x73a104c6f70e7e))) (q (q (w 0x134c3fb815f09b6 0xe4c5b283590696 0x1c4290851d10d6 0x266659e882c8d13) (w 0x2d0421d834d0902 0x10bc0af840d03a6 0xe3c1ac83b109a6 0x36c4b7878b06e6)) (q (w 0x1bdc10487550d12 0x148428984d70a1a 0x7942ce807103b2 0x1ee405d87990e7e) (w 0x74a104c51d0a3e 0x20b20b2c16504da 0x12044628b3d069a 0xdbc27a88710322)))))) (q (q (q (q (q (w 0xdb41ad896f0f16 0x1484289886b0726 0x1bdc03881650baa 0x16743d784f70f4a) (w 0x79428e851f0176 0xfe2344c7990f72 0x120434249db8d0a 0x1a16289887107f2)) (q (w 0x1a141e783cd0c19 0x1a2437f896f0f16 0x13dc3d281650dee 0x7942ce82090f5e) (w 0x1754343873f00e2 0x2ec28e851f0f32 0x3c445941e58f72 0x24ca104c419053e))) (q (q (w 0x110a342c19b06f6 0x2ec28e851f03ca 0x18643cc41e58f72 0x110c0f287c10f72) (w 0x1ee405d851d0a3e 0x110e19a89ba83cb 0x1a1e1e58a3d0875 0x2e24344c32b0c05)) (q (w 0x1a223dcc51d0a46 0x143a344c51d0a46 0x1e943dc88dd11f6 0x74c344875502d2) (w 0x147c46280710322 0x9cc0ec85770a42 0x2d4a3dcc1e50e7e 0x18341a485ed0af2)))) (q (q (q (w 0x79413985d50f9e 0x7941398b529167 0x28561f984a291bb 0x22ce459847f11ba) (w 0x23342c1847f1429 0x9cc45987af0ab2 0x18742ea81e50e7e 0x1e642bb87b90f82)) (q (w 0x189a39fc1d903ca 0x157c2c147b98332 0x1c41c948b3879a 0x28e6344875491bb) (w 0x18aa51ec24303a1 0x161255ac661032e 0x9cc1a74abb84e6 0x175c23085ea96a7))) (q (q (w 0x38c073863496b3 0x176418b85ec96b7 0xe3425b82a896bf 0x22541b687a50512) (w 0x23040d9830d09f6 0x16142c185590f5e 0x1cfc0f285210a3e 0x1ebc1b6830c8a43)) (q (w 0x103c46688c18876 0x2d8639f81e50bb6 0x28fc066816d055d 0x1a1c1fb85130c82) (w 0xd2434487550a42 0xcd419d833103ca 0x148619c876916c2 0x1f443b485591181))))) (q (q (q (q (w 0x1cfc0f28ae30c26 0x1f32290c7c10a42 0x15643d7830d06da 0x1f405b83f30b06) (w 0x454049866f00ea 0x2ec0a281490db2 0x123407d873f03ca 0xcc419c87690dee)) (q (w 0xd3c18886028d0f 0x19823e6c51d0a46 0x1a1c3e64b658ac2 0x1f043cc85210f16) (w 0x39c59384de8a43 0x156446687f30b4a 0xf6c56486408d0f 0x2c941b687a50876))) (q (q (w 0x2d8434387af061a 0x794289851f066a 0x1f36163873f038a 0x23025b0c3390ed2) (w 0x144c4d287d10d0e 0x2b8c3b481c503ca 0x9c41358b610e7e 0x123445d468783ca)) (q (w 0x1bdc5b0c0fb1183 0x12e25b3c3390ed2 0x190459287a506b6 0x15642af857b0f5e) (w 0x184c4d285a50bb6 0x1cfc289851f0c22 0x2dbe0f2826b04e2 0x224c3ee80470349)))) (q (q (q (w 0x197432a8b6f0ed2 0x184430989a50ab2 0x9c439f81c50a26 0x224e5b381e504d6) (w 0x1e2a5b3c21b0c81 0x1e6429086871126 0x1da443287cc8a43 0x7943fd85d50676)) (q (w 0x1a1e29087cf0a42 0x23323e6c05f1131 0x1f3c29048938baa 0xc6c174875496df) (w 0x2c943d288f91552 0x147c46687af0366 0x1e2c2ea81e50e7e 0x14843e785210d0e))) (q (q (w 0x4e4056452196d2 0x2aa6138834e8d0f 0x18aa290c52116dd 0x33421f8b6986ea) (w 0xabc2d7828f0206 0x19f432082210552 0x160434483b50eaa 0x794289834b0b06)) (q (w 0x148c28e86030622 0x120c305833b066a 0xbf25b7c5210902 0x2dd62ee828d0222) (w 0x144c33686410c8e 0xfdc1ba83908c8f 0x19145ba866096f3 0x32c3238b790c56))))))) (q (q (q (q (q (q (w 0x79428980cd0212 0xc4429084810906 0x1d54291851d0c06 0xd6c1c646458d12) (w 0xc34592836d0f4a 0x183c32387af0afa 0xaac2d4828f0fae 0x9ac34487550c8a)) (q (w 0xc445b7834f04e2 0x148c24184810c06 0x1cfc0f2851d0a3e 0x28e2186c7c10a42) (w 0xc343b48339169a 0x1cc4fb430d8f82 0x1b6409380d30cde 0x10ac39f80bb0dee))) (q (q (w 0x115420a860315fa 0x1474291830d0f16 0x210a05dc7990f82 0xb0418887a502be) (w 0xba414b8abf108a 0x49e0f280bb0e7e 0xa44186c65d0ca9 0x1584025851d834a)) (q (w 0x2a243fb82cf0596 0x175419c886512ce 0x2ec39f81c50a26 0x36c093451f83ca) (w 0x1da4074851e824f 0x49e3c58755024e 0x20b42f6852d1679 0x144c2ea84830902)))) (q (q (q (w 0xc6c0f2878b0a42 0x15fa093c1270176 0x144e29685eb0766 0x187428fc4550941) (w 0x179c290847f0aee 0x79405d81270f32 0xc340d240bb83b2 0xcec19a8664824f)) (q (w 0x79647987d683b3 0xb3a186c0d91159 0x169426f45218322 0x19162ac88cd0a47) (w 0x191e121824b09bd 0xd3c42381c70551 0x12ac11f81ce838f 0x63c0fa423f82d2))) (q (q (w 0x19c073810a8cdf 0x1b6631881d88d13 0x2d6c31a837b087d 0xe7424089a48def) (w 0x119623285b08e7f 0x10ec3aac3d30fd9 0xf443aa47698906 0x1e2e19589488eab)) (q (w 0x6a23ccc5350bd9 0x1e960e781d3047a 0x19c21f804b039d 0x17642f6406781ce) (w 0x1ebe038810a8bb3 0xb3a3e0c3390c1d 0x22b6586884389b6 0x23ce1ce83750c69))))) (q (q (q (q (w 0x252628a851b1419 0x28e618c816f055d 0x256a3ccc31d0f31 0x24a44074b6f84e6) (w 0x6f42784b758c8a 0x174c4db82e096f3 0x7c01281d296fb 0x146c28c85b0803f)) (q (w 0x2e1632a87a496ff 0x5845c3c319055d 0x2e2e2ed839c9713 0x184a5c6c21d03a5) (w 0x5843254b8f8ac2 0x18a325c1690516 0xbe43084b918126 0x19e42564b938bba))) (q (q (w 0x9bc1348660972b 0x200e18b880284df 0x92418881db1275 0xcc55e41db8a7e) (w 0x56c0ac82de957b 0x2e660208390972f 0x1ae1ba806b071d 0x2e6e3a686190ead)) (q (w 0x1daa5cec5b30999 0x13325cfc7610c32 0x3ac1494ba189ee 0xa4e2578ba081d7) (w 0x1b3210ac0bb0429 0x2ec43b46cd8176 0x212605d884890ef 0x20fa43fc0bb10fd)))) (q (q (q (w 0x2ec3f5483f8176 0x204605d88108fd7 0x3a427c0bb109d 0x2ec406400f8176) (w 0x5605d8014901b 0x273200cc0bb0031 0x2ec4eb49cd8176 0x27d605d89f493af)) (q (w 0x1b0a572c0bb15c9 0x2ec4e346c38176 0x2c4605d8b10938f 0x21e259dc0bb1675) (w 0xecc1c640bb8176 0x3b41ba843e90f3 0x2e8e00786be9743 0x19925d2c0f705c9))) (q (q (w 0x90c3fb4ba7866e 0x6435a4ba9848e 0x15ac4804bab801e 0x2ebe0dc827b175b) (w 0x1daa5d8c5470c45 0x1a8a5d9c6cb14b2 0x5435d4bb58032 0x2e8a5dbc00f0032)) (q (w 0x133a5d1c019002a 0x2ee6282817d0a86 0x2eee0ad81570581 0x2ef600780190d39) (w 0xf256ac0cf15a9 0xc6c2f9403d80fa 0x2a3e27d8a8e8be7 0x2ed600780151769)))))) (q (q (q (q (q (w 0xaa43278219069d 0xc4c18c8664977f 0x2f0e078869e9783 0x15425e2c4ab097d) (w 0x4c43018083010a 0x5c00686b4978f 0x85404386b49793 0x4c40968117022a)) (q (w 0x149c2614bc99792 0x2a3e0c08a8e8987 0x4cc42482770159 0x2f2e03e812b0262) (w 0x1ef25e6c0970159 0x8525e7c36d15ae 0x2f225e8c27904fe 0x8525e4c7091092))) (q (q (w 0x4b40418bd3822e 0x2d0a5eac8490262 0xd0410a4bd78302 0x2ce43014bd98686) (w 0x2f76116860497b7 0x2f7e18c816f0551 0x2eaa5dec0151779 0x243c10a4bab802a)) (q (w 0x6c45d2490f9092 0x12e629284b8974b 0x2f8607880f70d79 0x128a5f1c87f0585) (w 0x15843074be58c3a 0x10fc020838e97cf 0x5e45ec404186ea 0xd0c40d4be99686)))) (q (q (q (w 0x6d427d81f697d7 0x2fa61958be883ef 0x2c925f6c3b30725 0x2e8a5f7cad711c6) (w 0x2f225f8c489091e 0x13ca5e4c1af036a 0x8841544bf38b12 0x183c2bd834e97eb)) (q (w 0xc6c2f6886703b2 0x7643fb4bf78baa 0x183c5a3834e97f3 0x18641fd84a2968f) (w 0x2f64436821497f7 0x2ff64c9834e90db 0x2f6a5ffc5610b01 0xb9c1a18bd91092))) (q (q (w 0x295a5edc5b30b76 0x1ddc27788e30686 0x56c55c871c94af 0x141429f8b9c9803) (w 0x3c43bf4b9d9436 0x27542784c0381ee 0x13ba602c50113ab 0x39c3184c0791c6)) (q (w 0x302e60186fa9813 0x9fc606cb5503f1 0x97c47183e7042a 0xb9428087d50eee) (w 0x303e171829d0b76 0x2242608c5010b95 0x15ac2774c1382fa 0xff42018774982b))))) (q (q (q (q (w 0x306620384a6982f 0x123c3ba4c1b8c32 0x307e2478bfa983b 0x286a4bec07312f9) (w 0x14142674c218c32 0x152c10a4c238a7e 0x142430d85d0984b 0x30a62ab84ee984f)) (q (w 0x9dc0f94c2b8c1e 0x264c5ff4c2d835e 0x1bc2b08b1a985f 0x8ec10a4c318c1e) (w 0xa640bc82149867 0x18c261ac2bf058a 0x25f261bc6bd007e 0x4940a3497d84fa))) (q (q (w 0x2db62968b6c9873 0x63a61dc0d10d79 0xc841614c3d8012 0x310611d8b1a987f) (w 0x310e0f781ed0169 0x3052622c47f0ff5 0x2ff2623c2150176 0x9ac5ff4bfd8676)) (q (w 0x312e034810a9893 0x155c2794c4d81ce 0x31460d98c0e989f 0x3012510c3591441) (w 0x19e45fb4c538366 0x315e470835298ab 0x316607880f70d45 0x173a62dc1510261)))) (q (q (q (w 0x248c29c4c5d8a0e 0x317e1a182e69247 0x129a630c1b317de 0x141c3954c638802) (w 0x319e08c812a98cb 0x7ca608c2ed1821 0x1dda634c15702b2 0xdb46274c6b91c6)) (q (w 0x12042ed88cc989f 0x180c2a4877498db 0xab418c817698df 0x212438f41778556) (w 0xcce1998ba698e3 0x16ec14e8c150429 0x31425d3cbd905ce 0x21244e64c5185da))) (q (q (w 0xd342c249cd87b2 0x55c611872698e7 0x192e0b3864a98eb 0x28ee3ca8a3b0f25) (w 0x213263bc05b1131 0x31e62b783eb07de 0x2dd621e80df16e9 0x15cc44c825b11a5)) (q (w 0x74c32b826e98f7 0x12245d54c7d8f4a 0xabc40f870c98ff 0x242e4858214903f) (w 0x13c224ac2610929 0x301c2784c8180ba 0x321604c80ae9907 0x242e17381b91215)))))))) (q (q (q (q (q (q (q (w 0x1f5410a849509e1 0x242c24ac29d05a6 0x242e2578acf0bea 0x1c72643c5510c05) (w 0x151c10a4c8997de 0x17844e186051917 0x2122646c6010b66 0x9ec4654c8f8372)) (q (w 0x324607b88989197 0x6e460f84f3174e 0x53410a4c939092 0x96c12785a0829b) (w 0x325610a8bd905ce 0x325e5678225099d 0x313a64cc5df0c05 0xcd44734c4f8322))) (q (q (w 0x85264dc6110c1a 0x32762d985e11386 0x2124196856b1925 0x327e5ec81489927) (w 0x28b2650cc931919 0x2f644d64a2d89ee 0x329618882a89947 0x8542b980831909)) (q (w 0x2f643664c8593f2 0x2f642dd8494994f 0x18c45e04495994e 0x30962f08c249953) (w 0x180c2a58bd90299 0x32ae2a485fc829b 0x1de2347c3b50d1d 0x30943024cad877e)))) (q (q (q (w 0x17f2612c8490c02 0x1a3c54e4cad995a 0x8542a78604995f 0x6e462f4cb19092) (w 0x15bc07b8c7a98bf 0x6e41a1881905ce 0xd640354c7b89f2 0x13b40de88989967)) (q (w 0x224265ac57309de 0x134a5eec54b17ba 0x156c0ea4cb7845a 0x32e60b082a883ab) (w 0x2f7461284951945 0x26b44e34495895e 0x58433249ad97b2 0x2741308b5c9947))) (q (q (w 0x93c0e44cbb8142 0x205614b88148393 0x53a57ec45515f9 0x57463a414f8c32) (w 0x2dae22b8b6a98eb 0x2db24eec9dd1869 0x14542954b6d8a2a 0x75628b81d48a57)) (q (w 0x213a61ac2591975 0x15ac2b6484f9776 0x2df62db8b7c8adb 0x21c25ddc1b31791) (w 0x345e548719346 0x273627f89cc9793 0x27fa5e5c32b1009 0x10bc2658a550012))))) (q (q (q (q (w 0xafc2db86030b7a 0x295619580db058a 0x1c4a65dca5306d5 0x96c2b6470f8e1e) (w 0x536424814c8adb 0x2742389c15d17b5 0x1a3c2c14bdb80e2 0x32f65ec82de8d1f)) (q (w 0x180430285e11915 0x304c10a4c8b9092 0x32fe0a685b30bc2 0xb9a52bc1b314ad) (w 0x122460e4cc18b6e 0x1f361f387cc983b 0x21b2111c2230b01 0x2c3a490cbd91242))) (q (q (w 0xab2661ca9d07ee 0xff42514cc582ce 0x332660e84a2998f 0x29a2665c5230fad) (w 0xcac4ee4ccd8c2a 0x33462b78898999f 0x128245bc349116d 0x2b445164cd38912)) (q (w 0x14fc3614ad1895e 0x1b0e30c857718ea 0x25ae195896b0429 0x15ac0aa8b551675) (w 0x3c1ab4155841a 0x180259dc0150032 0x97c5f74cd58b66 0x7fc189864e99af)))) (q (q (q (w 0xb0c1448a5099b3 0x1b445d78c8a99b7 0x328437d4baf8dde 0x33762198baf159a) (w 0x337430a86190f39 0x207e0b4881e99bb 0x1d0c3d4879d0c32 0x337666e84fd0eb2)) (q (w 0x13f430a8acd0e29 0x2ada66eccdd0e52 0x337666e876d05e2 0x25266fc8e309e1) (w 0x338651c82af02e6 0x1e6a671c0e70879 0x2f02672c7c31602 0x2dca673c63117ce))) (q (q (w 0x2c043c94ce984e6 0x33a46724ceb8f52 0x2c0439b4ced99d6 0x2c043a64cef8e86) (w 0x33bc676875919e3 0x2a544f14ced99ba 0x1be466984a715de 0x278e3cd845b0c2e)) (q (w 0x278a679c27312e1 0x334c4d749e399d2 0x129c57786f1152a 0x1e4c22d861719eb) (w 0x2ef24f1c51113c6 0x2bbc3728a9519a6 0x1cdc22d8617094e 0x1afa4f1c9e30e86)))))) (q (q (q (q (q (w 0x2a545f84cf781e2 0x185c25384a10dce 0x1d643a68cf988b6 0x278e66e8ced13c6) (w 0x31ea66ec5df0ef1 0x172c612849505aa 0x242c3664c7b89f2 0x2284485cbd917c2)) (q (w 0xc444b8815f1122 0x1c5427c84af0866 0x17ec4854ced8dde 0x57c26788911142) (w 0x1bbc63d8ced055e 0x13e425787610e2a 0x3394580843304e6 0x22464f184f90dc2))) (q (q (w 0x13dc29f8ad11565 0x329c64884f09217 0x2f740dc88190ade 0x27ca568c4af184a) (w 0x10bc4878c918b7a 0x329c601836901b2 0xff424f4ced8e52 0x109c60e877519f7)) (q (w 0x3264269813106c6 0x33b42a5832d0106 0x1bec36e8cf302be 0x12bc3ce890b0f86) (w 0x278c44882f70eda 0x1d0c27c8cee9123 0x33c2448c9e31122 0x278c448875909f2)))) (q (q (q (w 0x278e0698a8a9123 0x10c2545c56b0b41 0xda44508c99806e 0x16dc5d8860299db) (w 0xbdc36682e1065a 0x151c3014bb18b82 0xb8a678cca71092 0x1e9a67ec15b02b2)) (q (w 0x10ba386c7570e1a 0xa341564c919922 0x6e410a4cff98fa 0x11fc66386c69a03) (w 0x153c2ef8b7d177a 0x1e4a681c6050c02 0x329c101881f184a 0x1c32682ccfd0dde))) (q (q (w 0x151c2a583f31576 0xb8c23f88770946 0x14942da85b716fa 0x1c363028cd50c02) (w 0xaac1448c8f05c5 0x33f4682870d0622 0x245243bc5c105ee 0x2b405985b30b2a)) (q (w 0x4e467882810d7a 0x4c4097862301b2 0x22d4041832d0406 0x1bbc3688ca71762) (w 0x16562e082f719fa 0xab40a681690f4d 0x6f417182890b6e 0x20c09880d90d4a))))) (q (q (q (q (w 0x33f465382030db6 0x31246544bb1916a 0x16dc1a786030a4a 0x64417282e30662) (w 0x2dbc0e981d102ce 0x6a25d8cbb104e6 0x1954467829d1866 0x64431482e505c6)) (q (w 0x9cc0e981d102ce 0x2ec2619ccfd0df2 0x18646198ca7065a 0xbdc67e84d70b2a) (w 0x59c3d245958b82 0x1a242ca88769763 0x224406f810701c6 0x144448a80ac8b2b))) (q (q (w 0x16ec301814d0456 0x24c17188778b6e 0x186406c86bf037a 0xcb4041870d0262) (w 0x329c3648203116a 0x33f42ca874d0dce 0x22442e082f701be 0x1c364f988488b2b)) (q (w 0x4c2619ccfd194d 0x1eba647c07d01b2 0x186443b45958b2a 0x6f40498d0305c6) (w 0x20c09880d90d3a 0x329c45a8203065a 0x2ba3d7c7010b82 0x4ac08c81331622)))) (q (q (q (w 0x42c03e80d900ca 0x1b1c3d780df1466 0xbdc2ca87370dca 0x1cc22cac8910b82) (w 0x59c31847af80e2 0x8ec67f87711782 0x1d8c4858c250ed6 0x1d9c38484d7103e)) (q (w 0x21de39887471712 0x312457d83b50a79 0x19540ec81a9069e 0x2d6c31486310d5e) (w 0x9cc67f81d102ce 0x42c0718877173e 0x1d843448b890f5e 0x165439887470ece))) (q (q (w 0x2640a4459589ae 0xf7c05a47af891e 0x134a43bc0990292 0x303a448c54906c6) (w 0x6cc26b82ed1802 0x314c02f877699e3 0x2b140fa4c538a02 0x33fe128821499fb)) (q (w 0x1c545f08ae917b1 0x16ec16f86d10dde 0x14041768c0f18a6 0x6cc219879d0e2a) (w 0x9ac6704c0f8b2a 0x303e60787609a07 0x238a608c6171821 0x16dc277877718be))))))) (q (q (q (q (q (q (w 0x34160d9860119aa 0x16cc25784030ef1 0x27ba683ca570946 0x100c424808504ee) (w 0x341436e8d07183a 0x27e41ee84f493df 0x2f642a787751992 0x16dc2ef8cc118be)) (q (w 0x1ca43008cd50c0a 0x310c2018c1c9a0f 0x10cc6504d099242 0x27ba685cc110e52) (w 0x2bca4f7cc110e52 0x3642174af38366 0x12bc3bc8d0d86ca 0x300c57985b30b72))) (q (q (w 0x10cc68589ef01ee 0x36438f49ef9822 0x341e37d8d071806 0x206a685c3f70afd) (w 0x25c1a187291a12 0x1f403a80ac9a13 0x9dc04b8d091806 0x341c36e8849065a)) (q (w 0x1bec4f784ff09f6 0x27be60887290366 0x2406c871315e5 0x2c1c65a47138366) (w 0xb9c3d784990b76 0x25f40398bd91242 0x6cc45a87130efe 0x1b7421986190e52)))) (q (q (q (w 0x226427947139822 0x126c1cf8b070ae6 0x12bc3018a530aa2 0x2ba403a85b30b72) (w 0x1c4c07b8c0315e6 0x18640d984330dba 0x317c4244cb59822 0x343e4fc84ee9a0f)) (q (w 0x294c24d8b071091 0x300c57980750b72 0x32d436e871301ee 0x1c4e60887290866) (w 0x329c49084991885 0x1dfc36e897d0126 0x21c5ec8cc0996b 0x36438d81310c06))) (q (q (w 0x1ca40d988b5196a 0x32d660884fb0c32 0x4c430180351605 0x300c688c0d90e36) (w 0x304427d8619196a 0x21241968d08996b 0x304465a86dd0e52 0x342606c8bc8996b)) (q (w 0x1b7465a8c0300ea 0x27bc37d8c110e26 0x140458047139822 0x165460787130eda) (w 0x33540098af28e27 0x1c545d749ef991a 0x155c1a4860e975f 0x180466a85d309de))))) (q (q (q (q (w 0x1a646824c0f8366 0x16bc3778cd50eee 0x2f8234ccc0f0556 0x9dc62f81f500ea) (w 0x1c5437786d11092 0xaac157828902be 0x1d340d986990622 0x21ec2774699975e)) (q (w 0x180c2d985d31982 0x1b4243dcba70a8e 0x42c06c80651792 0x21ec607c0df17c2) (w 0x304637787150366 0x1b4442482831759 0x6cc60887150dde 0x12bc0c188a0975b))) (q (q (w 0x17045d686229823 0x1a662ca87130d32 0x238a5d6c2771201 0x13bc3bb825f13de) (w 0x6cc3008cd51982 0x4f42d98a5693df 0x33f265ac12f0c06 0xab43bb815f07ce)) (q (w 0x6cc14485bb0faa 0x1ddc02f8af299fb 0x27be21989ef19aa 0x30ac2d9815d15c9) (w 0x6cc1738c5f0662 0x13cc2c78a669a27 0x11fc1b681f50946 0x42c3f1843f00ca)))) (q (q (q (w 0x2c94378458f8b5e 0xd3c4c9825f19c2 0xcc417f86f5068e 0x37c07382e71a26) (w 0xa242d4815f0b1e 0x27bc18882ab055e 0xee4587458f8366 0x208c5f384bf0976)) (q (w 0x12fe2d485ad0546 0x31245948b0b12a9 0x2d6c31586610ac2 0x28e418984bf0e4a) (w 0xd3a4aac0e701c6 0x255607389551a06 0x25f429284bb0da5 0x295c2d983570c06))) (q (q (w 0x16b4151882308fe 0x1b6c36b895493df 0x16cc6874a678da6 0x8c41178603016e) (w 0x340e13e81b303ea 0x1cc57988b506ad 0x6cc2198ae91a06 0x1c9c4aa871895d3)) (q (w 0x2ba45ec8d0f8e42 0x31841988c5f14ce 0x32d2574c1b305ce 0xab265ac22b0452) (w 0x7d40af82af13de 0xcc445a8d11196a 0x31ac27749ef8366 0x27bc5ec815d18d7)))))) (q (q (q (q (q (w 0x3184574810b00ca 0x27be0d982e718be 0x16ec67e891515e5 0x42c687884895d3) (w 0x57c13281f500ca 0xcc418882af069e 0xb9c62f8c6113de 0x27be2198ae90366)) (q (w 0x32d61ab83530eed 0x3dc65a8c111a21 0x82c6354cfd81e2 0x2aba635c1b302ba) (w 0x32d416c8bd902f6 0x2122687c0f701e2 0x7d41b684f304aa 0xabc2d7815f087e))) (q (q (w 0x19467e83110556 0x6cc4f780df0216 0x335c59249ef98d6 0x15441e2812e99af) (w 0x9441a389c7060e 0x233c647818f03ea 0xabc1288a00860f 0x19418383111092)) (q (w 0x335c37889550216 0x6cc37a8c6b0662 0x15c05742518df2 0x31409083bf01fe) (w 0x1784187871b0aa2 0x31ac6818215138e 0x19ba090c1b305ce 0x484101830784ee)))) (q (q (q (w 0x4860d982e711aa 0xc3e56b87cd1649 0x48419683071091 0x23540858065061e) (w 0x1b0412882e701be 0x18645748c6b13de 0x4860d984330b1e 0x94638286191941)) (q (w 0x5041e08123085d 0x2cdc3bb82610fd6 0x317c2dd85bd0faa 0x6cc196884917b2) (w 0x1b22183c7051a0a 0x42c35f80651a12 0xc3e06f80f701e2 0x344435f897d0d91))) (q (q (w 0x6cc1738c6117b2 0x10a21a3c8b50e0a 0x295c24b8bf10782 0x16dc2dd85bd0c06) (w 0x48c2154347868e 0x295c13084970282 0x26b42dd85bd0faa 0x17ec196884917b2)) (q (w 0xc1c38281b3068e 0x4842198251061e 0x12fa090c1210dce 0x94615782ad051a) (w 0x322c14184071515 0x4842ca43078c32 0x32c41b541218d32 0x2b942da842914a6))))) (q (q (q (q (w 0xc3e1738c5f0682 0x16dc2de8853166d 0xd1c38a830e868f 0x6cc60785c10c46) (w 0x1704219845d0dde 0x20c343812e861f 0x2f640f681ef1092 0x6cc17382e318be)) (q (w 0x25141c08014868f 0x21243008cb10bbe 0x4e42728062897f 0x8dc211812f0b7e) (w 0x52211c6030e36 0x251411c83810116 0x2fa272c5df0bea 0x4341518631081a))) (q (q (w 0x4bc6708bc10852 0x153c11b8c4906d6 0x139430184230a4a 0x9440858021097e) (w 0x6c36b8a67007e 0xd1c68886db0da6 0x317c27d88b51092 0x7bc0f681e90682)) (q (w 0xcc45ec821705c6 0x43627f81b305ce 0x9320f4cbc119c1 0x23c0f4826b0ac2) (w 0x18ac32c8639034e 0x2cc533408f8c62 0x10a409c810b0936 0x7c41b5812f00ca)))) (q (q (q (w 0x2f64115854f046e 0x69e2de833105a2 0x125c24d89471241 0x16c61a895283e3) (w 0x7c40a4801b013e 0x69c17281ed03de 0x16ec27f81b30866 0x27fc2148497053e)) (q (w 0x180468885bd09f6 0xab4188815f0c06 0x43414485b70556 0x13d2086c4fb09fe) (w 0xdb41c5834d12d2 0x1044147843f0556 0x42c0b98069011e 0x28e4198895504a2))) (q (q (w 0x1c9c38c82e707b6 0x4340ad815d0e42 0x13fc0d981c509ae 0x2514558410d89f6) (w 0xaac1b6838b069a 0x23c208828f087e 0x33820d3c3db09ae 0x111a0f8c33b0692)) (q (w 0x8de04781a7051e 0xf6c037806903e2 0x1a40f889448847 0x1a5434f83530b7e) (w 0x3382223c35706aa 0x1b4c36b823b00d2 0x34445e483111092 0x3dc0d9844701b2)))))))))) (q (q (q (w 0x1c62223c06501e2 0x135c39087270846 0x1a40d344238216 0x344435286950d3e) (w 0xab418883490042 0x108c22382890556 0x37c07b80f10216 0x13ec27f81c5021a)) (q (w 0x8da086c5950366 0x944085802100d2 0xf6c51c84d712aa 0x69e1a482aa8043) (w 0x37c085806903e1 0xcc40d3828905ce 0x1bd437c86f10042 0x13fc0d981c5021a))) (q (q (w 0x2482086c59509f6 0x27fc4be8429092e 0x344430186010d7e 0x2b20d3c8b50e0a) (w 0x25c0a081ef024a 0x21241a1881b04ee 0xd1c2db85bd034e 0x69e38284fb09fe)) (q (w 0x42c35f80651a11 0x69c06f80f701e2 0x165408686e70d92 0x165427d84ff061e) (w 0x11b2086c7130242 0x342a090c40f0bb6 0x69e585839d0a52 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,234198726703366148),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80274013601924),(15,26391030702085),(16,2821358716104931861840542436597796582552043540),(30,7231862348606625349765),(32,47834259292167),(51,391858250309730311),(53,47833319546887),(60,11275468937),(61,14496997523),(70,108313439240333),(71,10323037391997012772211173152235229632038891995140),(74,262461424171356899302904479748),(81,927826745524093071),(82,67102983763327300746215558),(93,1040433780048076967),(103,56631425687559),(117,47832917008403),(134,76473081310645042807226388),(141,137453853434003),(142,8191196642473344655502),(143,981886983952621719),(144,423388948615323674),(147,262474118076930293647676858374),(165,486444289120182308),(166,76473782494087081736028319),(167,9335137996365679403184),(168,138554573168781),(169,136904097587350),(170,4888635188481643205669913334481065),(178,55528357437448),(186,10773132750418941878276),(187,88255274419400942389723140),(194,101167217877125),(197,810742502202318980),(198,1026915284316102788),(199,1026919682631049348),(208,10846928735012546469894),(209,10847144912193109426215),(210,10847144907794660253702),(211,123314603060307074084429902),(212,10847144912193109417990),(223,819750800968704134),(224,1139543212715417788),(225,1035923583082487942),(227,2287666511357753573417),(228,126455716831369),(234,34156250045217882449068076),(236,222108462866476),(237,77380587593330981645754388),(238,62129320009815),(240,126457663250575),(241,56631157776446),(242,508967237945180222),(244,122105418945713875579994118),(245,262474420123940274566078980100),(248,3911164641826962571270),(251,69823915520285844989608071),(256,1806001728584532012),(260,12282224787),(263,810742502202318997),(265,68727060881463),(266,102266259734690),(273,508967235126427693),(287,32040334703960659788636198),(290,30239925592079),(292,1153060609002873020),(297,68009752131199995640766599),(299,828762948898250902),(311,14610330271413866733609),(323,1080968925809049744),(329,1085497268072390852),(330,14499402080404399087634),(363,162179173105668),(366,1837528577726980174),(385,1135011022027194523),(387,626470506219363905928288288913),(389,124258908332187),(390,15369699461),(409,1819512527802261548),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(437,125358017388676),(450,126458200178887),(451,1580821749363753036),(452,126457663250566),(462,1837526928123871308),(464,923326993851793540),(466,932334193106534532),(468,255045269358156281734655688708),(469,986377388634980484),(470,119860593524899),(490,4058707082415199346758),(492,1085494517078286505),(493,7584014415),(521,1801492083522560018),(527,51682885484566),(545,901179),(548,113260906021007),(550,508967237945319486),(562,441403896880578610),(569,1008928926440472731),(571,1126021967331868831),(586,348491185268498710115581843104656283394198),(598,222108194734179),(600,122601385639958),(604,130298906689604),(609,563012082606833700),(649,563017031214809165),(654,2150187974379703077300932383662086),(655,140752589668567),(656,91813382119446),(657,67627347927078),(661,34156176249234388490338350),(668,13429734148748914294828),(669,37480832969667857997201452),(670,110016271317446433922424869),(681,1135039063399170220),(682,1135037413527748780),(686,55528894382085),(691,13503521126143398363182),(694,72846599139315178533879943),(696,131957436235982),(697,131957436039342),(698,131407076245678),(714,76473081297127646855348244),(715,1153045214162247839),(716,123709958062161),(748,68726724984891),(754,138555311210682),(760,68726725247036),(761,68726725247029),(767,56630687752233),(786,213856219611140),(787,2751774756),(788,216055242866692),(789,218254266122244),(790,9445818460804647608401),(791,1751958533056086060),(792,222652312633348),(793,3318039),(794,224851335888900),(795,7748447747163028619411),(797,3350799),(799,3350805),(800,32039854985043497118449708),(801,3219739),(802,62129319952422),(803,56631426015279),(804,3318043),(805,262460819782265591832420433926),(806,3252517),(807,247606143699950350403966746630),(808,15089670863666976956420),(809,3186983),(811,3252519),(813,3350823),(814,1769972931565568044),(815,14646976032994075500562),(816,1783483730447679532),(817,1751958535203831884),(818,1819512527466643500),(819,1842030525603495980),(821,1769972933713313868),(822,1806001730732277836),(825,3252549),(826,3318085),(828,1824016129241759820),(829,1787978535861379090),(830,1783483732595425356),(831,224307217989731),(832,216060880781411),(833,3318097),(834,463926292795170823),(836,47831507435527),(837,3318109),(838,3318111),(839,2515298598551167508531403343396908),(841,1571814550109012044),(842,80273342496875),(846,756685010740740136),(847,1026900988382969956),(849,1134987379439861884),(850,1080944183911415920),(851,963850593599782998),(854,277331515939669833294834925612),(857,14610325770565971460142),(858,819735405523927094),(861,1035908187637710950),(862,123155101302916),(863,810728206269186100),(865,9335137995816192188585),(870,8523251547150365327510),(876,3910993494593413103620),(880,9335174030110768922792),(885,86871217586308),(891,15089900570890291265540),(895,68726255394893),(897,454893802491289620),(899,463926291520200745),(901,1153060609002791128),(902,626467482318183186744703467679),(903,17181941941),(905,76473081297101258576281620),(907,139100503318697),(909,1080994217999171732),(911,9445872508401712857236),(913,15101255876),(914,454892702778163205),(917,1153058409375260841),(921,1031448572636463213),(927,15053020593541486313531),(932,454900949786730537),(938,8389255239),(942,756686660008181800),(948,68725315878991),(952,262461424171356899304313880582),(953,68915560935102388437680265),(954,1117012568181407864),(955,8560329705973257527465),(956,9445872513900076630220),(957,9445872508401713086612),(958,32989040254996),(959,1116972980930379896),(960,250093509938992619872183500836),(965,9335169519361094647956),(972,68727664844845),(978,88859811120683203371794438),(983,8301967182756440096913),(988,56628540153892),(990,1035926876180766772),(992,8188182583),(996,56631157776466),(997,855785096552554646),(999,8389378110),(1000,6308913214),(1001,65591494578024475350147206),(1002,1071984270166614182),(1003,67077793439806),(1004,1787980734951243780),(1005,981871590118670476),(1006,67624126308374),(1007,6308683798),(1008,1013432525396541492),(1009,51682885394454),(1010,1153060608667222164),(1011,34088551882774),(1012,60480052568134),(1013,8301953676907440758934),(1014,8389509214),(1015,1153060606586691772),(1016,9187491976835109216406),(1017,60479448473622),(1018,60479448473670),(1019,8389509182),(1020,8188051511),(1021,8389378103),(1022,2875675),(1023,950360688592978068),(1024,30240126828564),(1025,68723436593188),(1026,103366442524819),(1027,14497276052),(1028,55529901023268),(1029,1153058408301519029),(1030,9445872479810987868322),(1031,62129319952446),(1032,105015844151461),(1033,1153060609002676412),(1034,100617462030469),(1035,8781695141206178586793),(1036,8781695141208258961583),(1037,7010591510958125162646),(1038,1153058409375244457),(1039,9445872431973909471252),(1040,950360688727212182),(1041,6308741171),(1042,1139534415481462938),(1043,828762947891413043),(1044,131407076188334),(1045,101166009729078),(1046,8389361724),(1047,8389492796),(1048,15905824828),(1049,3691397158),(1050,454896551270432809),(1051,1017933926738911410),(1052,1652879343401680972),(1053,277332120402588647808677019694),(1054,5839044627),(1055,76171182117838041390874820),(1056,32989040255012),(1057,4095641094161963606038),(1058,1031424932129874068),(1059,34088551882790),(1060,139100905914530),(1061,6912925715),(1062,8191174119527405502606),(1063,828762948898046100),(1064,1126024165750956215),(1066,8389492828),(1067,3691421734),(1068,1139534965237235890),(1069,486444289657053225),(1070,8855464076159572877366),(1071,47832917008422),(1072,140754200363223),(1073,62125158744072),(1074,68727664943149),(1075,563017031214342189),(1076,4612235519708495314993),(1077,5369282601),(1078,67102135280663800927477910),(1079,4698177577),(1080,4501510013224797978668),(1081,563017029805252677),(1082,3689691126247949647876),(1083,62568921720526025079791752),(1084,51132458647620),(1085,42041724001886445164454283673897001110),(1086,1121496924677243028),(1087,103915996954786),(1088,1139547611097129129),(1089,1121499673590669445),(1090,92370050818182),(1091,828761849185280148),(1092,391851654649405462),(1093,1121499673590669476),(1094,11275468809),(1095,1121500773102297238),(1096,1139536614974398628),(1097,68727060881502),(1098,4827785482278566801817606686490711),(1099,8560320698774472663204),(1100,117661570228358),(1101,9445854489603680559238),(1102,30240126844950),(1103,14497234965),(1104,1044961022799282309),(1105,454892702174330888),(1106,103364764532883),(1107,936845491127328910),(1108,855785096552300595),(1109,8892267487367984693388),(1110,463909798443147286),(1111,55528894308390),(1112,137454121574547),(1113,62128782958640),(1114,100615985479827),(1115,67624193400852),(1116,120409141010580),(1117,123709958054038),(1118,1044961022799618212),(1119,14496727109),(1120,123709487833238),(1121,136904768676024),(1122,3221561382),(1123,495452589698629654),(1124,140754200305848),(1125,8892267488468435869832),(1126,67077793439838),(1127,12819210398),(1128,1044962122512515238),(1129,1121523316177813670),(1130,117658348609669),(1131,1013430327178879174),(1132,972895730301067411),(1133,60480052543575),(1134,5369266217),(1135,60480052568102),(1136,896317493198864519),(1137,131957435981998),(1138,103365704196244),(1139,4095641104608263618604),(1140,130298906689572),(1141,62129320009766),(1142,60480052568151),(1143,62129320009798),(1144,62129655570480),(1145,262470492369526738817648836612),(1146,9445818456959042117839),(1147,1153045214363582679),(1148,563017031214735420),(1149,1071983720075149383),(1150,62129319895102),(1151,1121523316177961144),(1152,71937838568131166416920721),(1153,1044962122310926407),(1154,8523251547150365376687),(1155,116004315774998),(1156,56631157776406),(1157,76473450461726246408978600),(1158,309517049676330112222100930606),(1159,9334836222201068511380),(1160,140752589553759),(1161,1080981565830127687),(1162,1044962122310688903),(1163,1022420481855627428),(1164,1022418282630906004),(1165,1085494519158849702),(1166,8523224525002509566087),(1167,60480052453414),(1168,67102135271651103913197713),(1169,277331515939669825596911108140),(1170,8449437547608159715461),(1171,1076461478293684399),(1172,828762946816958503),(1173,131951059410985),(1174,8191183131675536384150),(1175,8892344050210917417096),(1176,103365167186053),(1177,56631627399206),(1178,56631627538470),(1179,1071984270167023814),(1180,9445872513899606876357),(1181,9445872506202756776100),(1182,125356943515816),(1183,139104932864184),(1184,14094073925),(1185,563012082606710825),(1188,8389484597),(1189,1080994217999302821),(1190,140754200223928),(1191,262474420308376188456381071364),(1192,218256749289476),(1194,279806489139349879945659867156),(1195,139104060145843),(1196,1130522268155822230),(1197,7584178224),(1198,9932791877),(1199,139102919516319),(1200,118209647992979),(1201,666584427736465478),(1202,4161200147),(1203,47833453936695),(1205,9445872475962495828130),(1206,8191210140077483237511),(1207,123709488234655),(1208,3221561380),(1209,11073355817),(1210,14497235125),(1211,118761350144133),(1212,3691388975),(1213,247725470047715335),(1214,779215654939140231),(1215,7584178256),(1216,9335097462319832539309),(1217,10182836927964131688452),(1218,16912310332),(1219,68727060865084),(1220,15302434957),(1221,125358419968181),(1222,8389484636),(1223,68725651243067),(1224,68727060865116),(1225,8187682863),(1226,9150431836806961201300),(1227,7181475876),(1228,4612163449471147540540),(1229,59928753053766),(1230,8389361723),(1231,59380540940356),(1232,1139547057314660516),(1233,876638),(1234,770107),(1235,56631627014151),(1236,14430011540),(1237,108312969494662),(1238,5132034007244633709559522042044566),(1239,1026940575633997924),(1240,55528558764037),(1241,8523251546600273789063),(1242,14430011573),(1243,12818792542),(1244,7932955736241568268447),(1245,7382483003),(1246,8892262985418564313228),(1247,15053047628335000698926),(1248,1819512527466668073),(1249,8892375605650314944687),(1250,981902380337037398),(1252,55530034888709),(1253,16040018014),(1254,77380587593332081292550306),(1255,936845489248256133),(1256,47832446959624),(1257,262472003526801257100560351236),(1258,8560329705974331129990),(1259,1026940575633998021),(1260,16711868564),(1261,4132548103554900541516),(1262,6936804533563708219540),(1263,1130504673687797908),(1264,8892267488467496321164),(1265,1769619),(1266,896315842521899142),(1267,70126220951332925597876358),(1268,508963389520142377),(1269,69823657410009289765077124),(1270,112712559526033),(1272,8892267488468435869836),(1273,8523224525002509770911),(1274,828761849185288354),(1275,6493970066010503446663),(1276,131957436063918),(1277,103366241173668),(1278,68726255534157),(1279,130307430326404),(1281,56628540227631),(1282,463901001544548359),(1283,2150190451166623604740542028726276),(1284,56631426162767),(1285,68725651431484),(1286,68727664902197),(1287,138555311210687),(1288,6912958551),(1289,62129655570512),(1290,140752589668433),(1291,563012083211083824),(1292,1139548160853377249),(1293,1153060609606951141),(1294,633901773896658357116762423493),(1295,117661771554950),(1296,1044961018638082117),(1297,62129319985231),(1298,68915560935102388437680260),(1299,1139548160047677613),(1300,14698446996),(1301,8892375604550803300525),(1302,1085497268072390820),(1303,1139547611097505976),(1304,1121526065091354820),(1305,6752265023136403062824),(1306,118761685827734),(1307,9187519006128649724039),(1308,55528894341140),(1309,9445854485204156858468),(1310,283753167957860360),(1311,32040002613045330979684356),(1312,14497235013),(1313,15101255828),(1314,1031425481885761669),(1315,972895730301067399),(1316,59380540940324),(1317,1004390138212679820),(1318,47834259308599),(1319,1126026915805282482),(1320,3691397142),(1321,14497235077),(1322,16980050101),(1323,4868352778878434329160778991788182),(1324,1139543211977195665),(1325,8301967182757513912470),(1326,1071984270166999175),(1327,8191295734861366812822),(1328,70126147164355531113824388),(1329,1067479019862401172),(1330,9445746397715736682641),(1332,1153058409979633880),(1333,1153058409308528856),(1334,999917878962176135),(1335,136904097587335),(1336,72544109506583725417742471),(1337,8523395679382683246727),(1338,1121528813937500376),(1339,1121528813937500375),(1340,9335137996365948010660),(1341,3691421718),(1342,71335183677961894706487477),(1343,1153045214162190431),(1344,1153060609002479789),(1345,9445872513349582520468),(1346,1139543212782297220),(1347,1130525566757953671),(1348,68727060881470),(1350,51682885648403),(1351,1040457421158785193),(1352,4026982448),(1353,549710667370013849059780083844),(1354,1153060607324987597),(1355,5838921781),(1356,1135039063399170237),(1357,1121523315305283753),(1358,62129789599785),(1359,68723033915428),(1360,8006774238283755307172),(1361,1085480221950484616),(1362,11207630898),(1363,77380144848956864486310063),(1364,62126568210477),(1365,91812442480648),(1366,999919528296767638),(1367,70126220762173494038659208),(1369,1139543212245655740),(1370,2150079035656061487387155575750660),(1371,1139547611097522360),(1372,8523224525002509721750),(1373,62129655382057),(1374,98967322140813),(1375,846777347407683732),(1376,8560320698775277699221),(1377,112710277824657),(1378,131957436039345),(1379,56630687973398),(1380,62129185644621),(1381,1026936177452810372),(1382,140754200363233),(1383,71335183677961894102401192),(1384,42540427889221033949610934218163241119),(1385,119860593524880),(1386,88859848212345678522023959),(1387,1040457421293019305),(1388,563012082607079492),(1389,101167217918116),(1390,136901480063140),(1391,99516138307731),(1392,423386197889835030),(1393,51682885484599),(1395,1139542659805069424),(1397,8449626711987856973988),(1398,563000534513369133),(1399,140752589619407),(1400,1153054010859307213),(1401,70126220951341721758015622),(1402,1121523865061089449),(1403,7583637542),(1404,1121523316178034872),(1405,62127776063527),(1406,15101255813),(1407,68727664771117),(1408,139104932921569),(1409,16845930644),(1410,14496079893),(1411,7674633757517367353480),(1412,60480052453398),(1413,7382720599),(1414,60477300727830),(1415,32040039493016630860300332),(1416,1013429776952729733),(1417,9445872513900076433581),(1418,15235317908),(1419,1139547611097530584),(1420,1121522215793647785),(1421,30829305680793252013326340),(1422,32038674249289996760563716),(1423,16322195845417701916852228),(1424,1121523315305275561),(1425,71939646596753318401589398),(1426,1071983720276615337),(1427,262460819745340580137078677510),(1428,60478978646078),(1429,1139547610023649464),(1430,123159933731020),(1431,32039854985043494433767428),(1432,999917878961954963),(1433,454892702778335252),(1434,8560118009301034123397),(1435,140754468831411),(1436,15906218132),(1437,124809201172684),(1438,477432693832400972),(1439,67077793480783),(1440,5839142991),(1441,846777347407683748),(1442,8560329705974398263431),(1443,110621214004751793209720892),(1444,115461875736709),(1445,1071983720074371111),(1446,47832917008437),(1447,62129319895062),(1448,1071983720075411495),(1449,62126568210473),(1450,117661570228361),(1451,454892702644117512),(1452,68726725271643),(1453,224855966539780),(1454,71939609680763667063554182),(1455,68726724976693),(1456,123709488029855),(1457,563012082741321776),(1458,14610330274165867102252),(1459,262470492037476330044412796974),(1460,1787976885586771972),(1461,1121522765952377038),(1462,37783101318059662709833774),(1463,7584178217),(1464,463901001410486280),(1465,55528894365737),(1466,55617339719567308783018066),(1467,56630687957060),(1468,8560329705973257527431),(1469,1071984270166507591),(1470,1130504673821900894),(1471,7181320242),(1472,103912238358629),(1473,11207573545),(1474,118478493701241618152095750),(1475,29140078329876),(1476,29140078370836),(1477,1837536275046449228),(1478,490917101146767368),(1479,62128715710511),(1480,59847953106111429574983815),(1481,6308732987),(1482,32040297805993104481304652),(1483,104465954168995),(1484,43985162919943),(1485,1157564204535644212),(1486,9445872508951535845545),(1487,1157564204669861942),(1488,47834259185671),(1489,981897982156111924),(1490,7010591510957722427527),(1491,4888635188480499354405059534512278),(1492,8388993063),(1493,981897982156128310),(1494,71937838563624268254666897),(1495,9445872508951670292663),(1496,727939572700690847966047551493),(1497,9335065933271196893238),(1498,1135026966690889852),(1499,1035947774888738918),(1500,1085493419445690537),(1501,76473081247587506031067190),(1502,981897982156013608),(1503,247606748421128088847904817158),(1504,1819512527668027438),(1505,68915523942520203527618660),(1506,56631627382820),(1507,76473782543651417588138129),(1508,626448742861025877538550907013),(1509,139100570427539),(1510,6494042131301458346120),(1511,69217755492009345446109236),(1512,1085469776657326242),(1513,783720904035393691),(1514,9334836216703308955793),(1515,1031427681043259561),(1516,860288145685758111),(1517,47832447131668),(1518,9445872504003733766317),(1519,55528894382125),(1520,1008906932516479108),(1521,6678523091085048430740),(1522,9298276037813698543824),(1523,67077793103919),(1524,76471605571119701302722719),(1525,6789226074075533926550),(1526,51132458631176),(1527,8855477612800871088297),(1528,8302039248048468779060),(1529,72846525433434467273851046),(1530,490925348289396781),(1531,1819522976518586421),(1532,1819522976317259820),(1533,1139543211977195727),(1534,8187772975),(1535,62129655119919),(1536,6789226070776596316262),(1537,9150409306713055330424),(1538,75264155684703894810968198),(1539,72544109506583723806933158),(1540,1824005679384510468),(1541,1116993323036344440),(1542,574468863360720706075104714918),(1544,1044962122512277637),(1545,9335097462319832473769),(1546,8892375605650314879142),(1547,9150598490336890331256),(1548,1153054010859258001),(1549,1139543211977146513),(1550,9150598493085333971064),(1551,1139543211977072799),(1552,1139548160853319905),(1553,9335137994716478775460),(1554,1153060608197116066),(1555,9187564039927108141225),(1556,1044962122310926447),(1557,8560329705971109543998),(1558,70126220762169095992148113),(1559,67077793480751),(1560,2474733776924278264267302577971206),(1561,8523224525002106986646),(1563,14942871586294475145220),(1564,8191210156570761609357),(1565,1008905832333623428),(1566,1026919682631049351),(1567,842272648067317908),(1568,52894267924096489921495044),(1569,8597119588787312271502),(1570,14966300727),(1571,596757225156504618829234905250),(1572,7584186415),(1573,1476558855),(1574,5838635015),(1575,1044962114592628775),(1576,75264155630643656852258966),(1577,75264155684703895750516887),(1578,37783101304548863827869749),(1579,60150848751903525773131908),(1580,9297983259302731743356),(1581,1135039063399039124),(1582,1121522215793655977),(1583,8523220018653901873302),(1585,1153054010859258061),(1586,1153058409173934249),(1587,120407194763404),(1588,1044936280432255139),(1590,62129319927895),(1591,626473226892744838157574832248),(1592,77380587588826830787068052),(1593,62129655382077),(1594,1139536611148849264),(1595,117661570228367),(1596,8818584112558756847766),(1597,348491185613321956903014799457799535607967),(1598,2292174759330715724226834555011078),(1599,68010305529033451176714294),(1600,8560329705973257265287),(1601,8855482117502895767718),(1602,594283459037677016870997336200),(1603,76473782543651418662207660),(1604,72543998609917910120161382),(1605,1153060609002422434),(1606,633901773564580931691416576162),(1607,12617654405),(1608,69822698035184677478981780),(1609,42041724001886446529652969362645336223),(1610,348489191426448074502500003894478792548502),(1611,71335183677961894102442152),(1612,118760410488965),(1613,4501469476429836681260),(1614,626473528865958842727098843298),(1615,67102135271651103913197710),(1616,42540427911504256962039215207054852255),(1617,122105418752059091603234853),(1618,103907406004260),(1619,69822255308817260636004502),(1620,32038784961280735921094660),(1621,1153060609606852813),(1622,9445872513900076630225),(1623,2515298598551167508531403343364137),(1625,108307734142983),(1626,574474000446768720772995268740),(1627,8707894651363545030829),(1628,270245118056177705),(1629,1026939476390805701),(1630,55617340012339222545711263),(1631,626467786025373107750727598239),(1632,1130507972356915350),(1633,2292184664061321034573251652976681),(1634,238718270792957957),(1635,1153045214564835473),(1636,77380403053821106177958008),(1637,508967237945114662),(1638,1139547611097522392),(1639,9334881263145949929620),(1640,8818584116408188526726),(1641,1153045214363582623),(1642,140754468757692),(1643,8855477612801408032937),(1644,30225322444884697820577798),(1645,6936791013417231507478),(1646,9445872508401713111244),(1647,72544367765507105959035046),(1648,32040260732335680246677510),(1649,51682885648391),(1650,1139542662690308208),(1651,2474733778133204178465220508827652),(1652,62129185398825),(1653,1139538264375361636),(1654,1044961022799708293),(1655,1139538260348829736),(1656,9187518997881305768086),(1657,7583637540),(1658,9445872501804441993316),(1659,55314997791391183054864436),(1660,1139547610023362612),(1661,1013431976446255249),(1663,860289795288826018),(1664,8523233532201361793186),(1667,626467482318178680395223261334),(1670,14094540933),(1671,4706091014078297540169694620868744),(1672,1139542662422429829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2694588,get4 s2694588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2694588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5cc392835f1011 0x2542b081a6846f 0xabc147816f0c6a 0x2b2433e41a78556) (w 0x94621e87d9081e 0x1ad2187c3bd06d5 0x6d45dd80b901b2 0x1a40f88021011e)) (q (w 0x1d9c0e284d70216 0x13ec1ed8763046e 0xd1e27f876b0dd2 0x38c07386d912a9) (w 0x13fc3b58767068e 0x13ec3b18a39046e 0x2e468886b4868f 0x840478311036a))) (q (q (w 0x1a41ed81f1034e 0x1d9c0e284d700de 0xc1c3b1876b0216 0x861a387090d96) (w 0xd242d4828f19cd 0x243a047c2af055a 0x30b40fb835101a6 0x3044047815f09a2)) (q (w 0x1a401084af1826 0x1b2c183876b00de 0x1d9c384810b00ca 0x2eaa010c6e9068e) (w 0x307c1418489029e 0x7644aa876b1766 0x1d9c11b86cb0c62 0x28e407380e30dd2)))) (q (q (q (w 0x2b14606408f8ec6 0x2e627784f118f2 0x2c3c23e810f0241 0xfdc324868b0cf2) (w 0x149462485851782 0xc64189834d0c06 0x1ad2087c5e70622 0x10cc05c412181a6)) (q (w 0x4845dd40b98dd2 0x37c37480b9036a 0x840478c11095e 0x8404786c3068e) (w 0xbcc3b08747068e 0x1654389810d0b82 0x23e0398b908043 0xb7a05cc28d0555))) (q (q (w 0x155c19884f50b76 0x11043f987d106da 0x23ec21d410d887a 0x3ac61889d08243) (w 0x1f744b38375059e 0x2dec4b341f781d2 0xd1e0748b0d0aae 0x13fc38283070d91)) (q (w 0x3a42908346860f 0x1d5c183874c868f 0x135c54b833903ee 0x1afa0fbc021038a) (w 0x2f6c397430781a6 0x8601081f7152e 0x234a0fbc0d31149 0xc643be4423980e))))) (q (q (q (q (w 0x11b628082f0888f 0xdaa23ecc790ae5 0xef41ee840b1622 0x1de41df84a2897f) (w 0x6bc64544e58bfa 0x174c615452182b2 0x2d5427945298b66 0x2fec2c9858903ea)) (q (w 0x53a2a7c4ff0946 0x22644eb801317a2 0x13bc278842f0ad2 0x16cc2da85e10bbe) (w 0xf8427a455189fe 0xef425f80bb13ae 0x12fe38f84a3065a 0x177c21784b308fe))) (q (q (w 0x3242d985b50bc2 0x163e259847f09ca 0x2fec2a78c3d1131 0x153e27f84a317e6) (w 0x154430085fd046a 0x324219858f0a42 0x10ba2c7c4b308fe 0x16cc2da85df097e)) (q (w 0x128c38f8cad064a 0x164e00a8898897f 0x2ec1b184f107ba 0x16d42f085df085e) (w 0x295a2cac4fb095e 0x12bc56b8af300be 0x1dac37c85fb89f6 0x18e4614857e8c73)))) (q (q (q (w 0x17f429283250176 0x128c1f985950c02 0x165627d84af17ba 0x13c427783e70b25) (w 0x177c21780bb06c6 0x13ec25785b50bc2 0x16562ca84be8b27 0x1d8c38c8ca10de1)) (q (w 0x165427f86c30c73 0x11fc01080c90866 0x1dea2c7c0210b1e 0x287a32cc43308ba) (w 0x15ac5d385a101ee 0x2734645832d04f2 0x19be0d984ff191a 0x13ec6088be10929))) (q (q (w 0x1c54377866f0cb2 0x324219858f0ec2 0x272c44a44958042 0x26dc2d985b70ba6) (w 0x103c090458f8ba6 0xebc3068a3f0aae 0x1dac2478bab07b6 0x177c2c787670dd2)) (q (w 0x10f2090c5b30ba6 0x1a1e217840d0206 0x4842fe87790782 0x1c7c19683250176) (w 0x48606480cd097e 0x2c941b685570fe9 0x123c63f469995ae 0x164c65586990dd2)))))) (q (q (q (q (q (w 0x13ec2578bdd0b2a 0x10cc01080c90242 0x16841f989628243 0x27345e8856b06da) (w 0xc9427f86e31092 0xeb43378baa864b 0xcb460f854f0912 0x15442fe85450c02)) (q (w 0x10cc2a88601064a 0x32409085210d86 0x1a6432c41218042 0x1d8438a86ef0cde) (w 0x8406484330242 0x1c343724121892a 0xc443a487310e02 0x27cc63843258e3e))) (q (q (w 0xc943b187190de2 0x16d42db842f06b2 0x27cc612449589ca 0x2374272c7010e62) (w 0x148446e86e48a43 0x10bc1ac84a307e6 0x2b9a2a7c5b50b6e 0x181c330857f0476)) (q (w 0xa940b085b10bba 0x12b41b087a5072e 0x18c431586710caa 0x1c41ba86250c52) (w 0x1034272852110d6 0x32c06684d70b7a 0x2b4439842a58966 0x131429088dd02b6)))) (q (q (q (w 0x10cc152842f06b2 0x153c2fe85250c02 0x11fc25183f30192 0xd3c3058580854b) (w 0xa9437286f904e6 0x18042fe83110a4a 0x125423f80c90a9e 0x10ba152c47f0192)) (q (w 0x12b62da85df13ae 0x13963808c930e61 0x18e427281690295 0x17f418885250b22) (w 0x307c25184ad0c02 0x296448586c115e2 0x10cc23f82a50297 0xa9617b80210192))) (q (q (w 0x30cc0dc80df0219 0xcb438087311092 0x1d8c38c89ac89cb 0xd641e183251496) (w 0x16dc25685f9085e 0x123c38f832d0b6a 0x26940b48c7c864b 0x1dac3b180e7020a)) (q (w 0x292c2068c33087a 0x1de41e083c5085e 0x135c27283250bfa 0x32438f832d1346) (w 0x1be467486f0864b 0x32424a83250dca 0x12561398b56864b 0x32446e83590d0d))))) (q (q (q (q (w 0x148627284a307e6 0x1b9437c8a151575 0x18042fe85250a42 0xd42290c0c90a9e) (w 0xd8c1d680150032 0x37c653454f86d2 0x2c4c21e83ad1756 0x10bc2da840d1956)) (q (w 0x154624784890a9e 0x30940dc81030219 0x14842a886e90dc6 0x204a192c3250192) (w 0x292a272cbbd09ca 0x12b45be842f0786 0xd5421744ad8b6a 0x3c4eb80190a43))) (q (q (w 0x1d222a8c3ad002a 0x12b4217876306b2 0x204c2fe83110b6a 0x122427285510a8a) (w 0x302408644ad891e 0x322c0e981b91382 0x1b8c0b48071134a 0x12b437286f10dd2)) (q (w 0x33406484330296 0x268c48580210196 0x12b60dc8c8a8297 0x307c2dd80f716b9) (w 0x6e410189f31866 0x52c19244e58ad6 0x52e01082f7054a 0xc340c88be11041)))) (q (q (q (w 0x1174462842b0ef6 0x1cdc064879b04e6 0x52c3b086ef175e 0x84219812105ee) (w 0x37c1968c328243 0x52e2c7810d0c02 0x2c52152c1590959 0x22642b984f51312)) (q (w 0x310c05b80990126 0xc960f681ef0366 0xfcc24d88bf0725 0xdb458a8776895b) (w 0x16461c9839106b2 0x2bcc1c783591629 0xe7431a803f06ea 0x1646219859107ee))) (q (q (w 0xe4c1c8835b11e5 0x10fc4ae838e8b2b 0xfdc1ce863506ea 0xdac58145f98b2a) (w 0x4c404586030c0f 0x21244878d110e36 0x68c1ba804c8c73 0x18ec32d86350122)) (q (w 0x1b4c2ca83f7073a 0x1360e2823b160e 0x13419286c50c71 0x135c219859103de) (w 0x256c1a5860e8123 0x2420d1c51b0a2e 0x12040d18091895a 0x11fc21985fb0906))))))) (q (q (q (q (q (q (w 0x1cc0788cb4864b 0x2c1c49089cf1886 0x18e4101809704ee 0x12b419287270db6) (w 0x33406481030212 0x10cc23f85fb0196 0x3c45e486a4864b 0x19436d892101ee)) (q (w 0x240436d463b8e4e 0x7b40ae80910c72 0x155c56b84f309ea 0x1fcc207836d07a6) (w 0x40c084843d0882 0x3240d980cb019a 0xf4c35940919346 0xf4e22087f30fb2))) (q (q (w 0xd42048c3250121 0x16f414f842f0062 0xd0c4f9804d174a 0x241a192c4d70c72) (w 0x17dc31a85bf06ea 0x4d41fb812d073a 0x300438c8b970b2a 0x12b4192815b02ba)) (q (w 0x135c08181090346 0x120c24080cb019a 0x324219847f0bf6 0xc458386da8347) (w 0xa7c25686a5085e 0x27cc31d8ba50b7a 0x1c9c31c82030686 0x10cc23f85fb0346)))) (q (q (q (w 0x18e20d1c0910192 0xb94600820319ae 0x68c08680df1866 0x6cc06484d70122) (w 0xdd4483842e8123 0x1f4042863506d6 0x7b41fb80b7073a 0x12b42ca86c103de)) (q (w 0x32437881090b22 0x1bd408180cb019a 0x13ec08485908347 0x32c06680c90346) (w 0x4242fc41a38dea 0x32c06680c90de2 0xb920f6c6f50206 0x2b5c66b8af300be))) (q (q (w 0x68c0f684af09f6 0x10cc24084830df2 0x94437841a38366 0x1be408183db0d32) (w 0x2440d189a3019a 0x21420c8aca8123 0x1cc03a80b30d6a 0x1b2c026809704ee)) (q (w 0x32431c8109095a 0x40c38480cb019a 0x120c24086e90ece 0xdb41f8404d8ed6) (w 0x51c00c843f04be 0xaa408a811b0b5e 0x2cc0af86b5010a 0x2c1c13b8c2d00e6))))) (q (q (q (q (w 0x43c25686cb012e 0x1d9c06580c90212 0x243c241847f0dd2 0x13ec6088c130b26) (w 0x135c219804d095e 0x1dac08187090192 0x13ec279404d8dd2 0x9441b685570ec6)) (q (w 0x1341ed84410fe6 0x1dac08186e91776 0x324048876705e6 0x840908623019a) (w 0xcd43058cc2809b 0xa9c0b0834f0676 0x246139810903a6 0x1f5407b8cd109e1))) (q (q (w 0x6e44f9892d0b76 0x6f407b80628237 0xd4403c8381013e 0x10bc04380830a9e) (w 0x16d42ef813103ee 0x18e0a68849121e 0x3dc217836906a1 0x27cc49685bd053e)) (q (w 0xa9c1a7406380c6 0x9cc084833103a6 0x18e203cc701172e 0x18e03185110236) (w 0x24203cc0790e4d 0x18c37286f90dea 0x11fc064843300f2 0x23140c8810c810f)))) (q (q (q (w 0x18e2048c2730206 0x10c42de854f13e6 0x125c24784890856 0x24437c410d80c6) (w 0x10cc03c810d0dca 0x8431180870192 0xee42c0407985ee 0x1f64035860b161e)) (q (w 0xcd40ec86610c62 0xa9c0b0834f0676 0x40c139810903a6 0x1e43b3876b0e62) (w 0x48401080cb019a 0x3dc43d404d809a 0x16e460a8af31092 0x6cc27f845d0856))) (q (q (w 0x1e9203cc7150866 0x53432a879302d2 0x103402089f30c52 0x10ac1ac85b50b7a) (w 0x10cc22e80710862 0xbdc39b871509ae 0x18645cf86ef00f2 0x334064804d0aee)) (q (w 0x13609080210196 0xd8203cc6291709 0x17ec25f40878ce2 0x292c2de8c5e8123) (w 0x17f41e083c5085e 0x2fc434c858f0c72 0x10cc0d9809108fe 0x2e0c0a540918e0a)))))) (q (q (q (q (q (w 0x1cbc031827308fe 0x10cc3ab809105ee 0x1d1c38280210192 0x1392031c04d0dce) (w 0x18c645866f05ee 0x1b9c3a387050866 0x18e026874d009a 0x24844e7807319ed)) (q (w 0x1b2413b8097160e 0x1c140648109095a 0x1c142fd86390406 0x292c4d640918192) (w 0xf0c1e085bd0406 0x1a64218842b0c72 0x24423f849717e2 0x1b9c38280c90866))) (q (q (w 0x24417b810c8123 0x8406484330c46 0x13437387470e0a 0x15dc5cd409180c6) (w 0x13602680630122 0x1fcc21e824b0fa1 0x105c23b406387a6 0x12f2086c5df0123)) (q (w 0x1d3c2958027004a 0x13ec2d682911636 0xb3c0758be70902 0xd1c1ed83750596) (w 0x1f7426b89670fbe 0x4860e280e90672 0x3ac00f8197000d 0x4843978273059e)))) (q (q (q (w 0x48619c80e90eae 0xce40a5c4ff068d 0x1ac40b2865c8347 0x64c3a7856700e2) (w 0x2c3424184f70522 0x1f7c1a382cb059e 0x4842bb81a30e5e 0x135c54b87530672)) (q (w 0x13602680e90042 0x2c5416f80311a1d 0x2f8407b8c050b76 0x33c417681b30dde) (w 0x2c0421987610e2a 0x13401080c90a02 0x116c535877a8243 0x2dcc3c941a38c2e))) (q (q (w 0x33aa0f6c27309f2 0x1c542e08c7b16ae 0xc963cd807104e6 0x10342dc8903087d) (w 0x6e408d85c50856 0x10cc19286d117aa 0x11fc06481a30e2a 0x3240d1879b03da)) (q (w 0x33ac1a488348237 0x155c1b684ed095e 0x10f43f984410fa2 0x1bbc0f6811b0fc6) (w 0x3240d1879b0b82 0x46c08180208237 0x3240d187610e6e 0x46e090804d0042))))) (q (q (q (q (w 0x2c542fe83590971 0x80c4e18c9d0952 0x1c543708c8b19d6 0x185427e845b05e2) (w 0x32408d8ccd156e 0x484010804d0b82 0x323c0fb8c368237 0x4863cb83111782)) (q (w 0x68a08dca970235 0x1d340d1c45b199a 0x46c02680210192 0x2f1c04286068043) (w 0x1ba2026c131191e 0xc4057411b81d2 0x14ac2c041ed806a 0xcec19a834b0c16))) (q (q (w 0x1204207843c864b 0x160c2988b6487a7 0x19f413783f70b0a 0xcfc0c9884684df) (w 0x103c3ec826e892f 0x233c14344bd887a 0x12fe04980ae850f 0x13961de83e10029)) (q (w 0x25022c7c0ed12f5 0x207c3a485918192 0x17e60b484ba8bef 0x17ee3a48b05055d) (w 0x10a2303c667137d 0xa2c41a463b86d6 0x196e20b842a8cb3 0xb32337c4170851)))) (q (q (q (w 0x10ea343c28b0332 0x3a434346998b56 0x50423981488d67 0x24d2239c09710ee) (w 0x1802361c2df0322 0xb9c6608289194a 0x2e742ef854e8d8b 0x16bc166470d9436)) (q (w 0xd6442d4713949a 0x18142da8525085e 0x25238fc3110c02 0x10045de4725989a) (w 0x1c2e2538aef0e16 0x16d42d688e91431 0x1c7c0b485f7106a 0x21aa38fc81f0192))) (q (q (w 0x1d443de88ed0c5a 0x18b63a7872f0a1a 0x1c623bcc5b50851 0x3240ed47a58e3e) (w 0xfac2cf41db885e 0x10ba3e6c3fb17f6 0x1f46269820f841e 0x8523eec1991269)) (q (w 0x17846098bd1154e 0x1fce282853f0b66 0xabc0b782370e49 0x1fd6244810c8e4b) (w 0x1c3231dca530c75 0x3a4389470d8fe6 0x1c4a3f9c1990e27 0x1c4e21981991226)))))))) (q (q (q (q (q (q (q (w 0x15bc0dd838109e9 0x16d418885f69013 0x1b842d98a7c8bef 0x14fc50d8a2f0492) (w 0x16d431d42498a06 0x18044ff87788dc3 0x204e15b80dd0c0a 0x1c2e22d871f0e15)) (q (w 0x33d2429c92b12e1 0x2a54370485b88b6 0x140c5804877995a 0x225622d8a8290f7) (w 0x22962ef89390cdd 0x181430084c50ef1 0x22fe1d68354898b 0xc342da8cab002a))) (q (q (w 0x23a62a7842913c6 0x131622d84c51601 0x25aa479c0c90215 0x66411f48fb9502) (w 0x240e5ef8b26847f 0x1594483c9a70b5e 0x24d447689090f92 0x1d32485c9a51346)) (q (w 0xaec21749138e1e 0x9ec10a42bb9276 0x24e61b9886e925b 0x25060ed893b86b2) (w 0xce43b08be105cd 0x32415749458662 0xa161138284928f 0x254e46685a716e9)))) (q (q (q (w 0x257646685a70f91 0x1cea3bcc7790c01 0x1c6c301496992ba 0x156c1bc87e88e37) (w 0x25ee5b787b692d7 0x159a3c5c0db0f15 0x19c24c4c60d0496 0x29041c749ad8c4a)) (q (w 0x26de3e48373081a 0xdcc2d58ad50881 0x72417349bf8f92 0x11ce13d84729383) (w 0x24224e3c01506a9 0x23b43d649cb81be 0x8c1b049cd8a2e 0x18d24ebc391071a))) (q (q (w 0x13724f7c0cd0196 0x2e924ffc5ab086a 0xef42664a0197b2 0x2e945e14a1f877e) (w 0x2a0447d8bd91036 0x8fc3a648fb85d2 0x1e5439b87610f26 0x1f743a7423f8f2e)) (q (w 0x1f7639787470ea2 0x1d8a517ca970e61 0x28bc38f87a10d66 0x8fe11f86190fba) (w 0x1e5439b85ff0ec1 0x1f7630c870e8d67 0x2e8a11fc23f0d66 0x128c2a7840103b6))))) (q (q (q (q (w 0x1fe4132847f0f9a 0x186430283111522 0x28642da85df0ba6 0x25043a34a2f8a7e) (w 0x186451787310eca 0x8fc29f8a190b6a 0x9943e649418d66 0x1d923e6c6191522)) (q (w 0x153c3e687311272 0x177c4a082bb06b2 0x181450c83110b6a 0x8fc29f86b30c32) (w 0xaee1d889da847f 0x1204359c38f0722 0x1c44db87cd8906 0x1704219837308ba))) (q (q (w 0x1e5439b87970aee 0x2bc45fd85509283 0x1b94064847f021a 0x186418887251216) (w 0x24d4123872f0e7a 0x1b92485c73911da 0x151c2db82df17b2 0x64448586050c02)) (q (w 0x1c0439d8739126a 0x170417b8619058e 0x1aca485c941047e 0x1f242d5840f1412) (w 0xdcc038886b0f9a 0x15dc38f87a30d67 0xcd44a74a2f8c32 0x21bc132835f069e)))) (q (q (q (w 0x1c4425893302ca 0x1d4c3de874f0c5a 0x242c30c85c1145e 0x1e82517c3111282) (w 0x290630c87510e3e 0xfec64a87cd1395 0x26bc378837300e2 0x15dc38f87a50f46)) (q (w 0x93c65e47a58c32 0x1c1431686e7042a 0x16dc2f085df0f4a 0x181430085450a8e) (w 0x14344858a41145e 0x8fc2e082f70c32 0x307c2a7423f9282 0x186439786e503b6))) (q (q (w 0x76e61085df0b6a 0x1bca286ccb70fa1 0x14342a7893b183e 0x16cc2da85df03b6) (w 0x8fc29f8ab31842 0x18d439f41db9282 0x5941af8a09129e 0x12ac3428935139a)) (q (w 0x1c3c0ed423f8762 0x1ce20edc9410c32 0x2572316c74103ba 0x18b239fc4a108fe) (w 0x8fc3d3462d83b6 0x19dc0ee8360847f 0x74c0cd80290c6a 0xec411f827303a2)))))) (q (q (q (q (q (w 0x1c4425893910d6 0x8fe0ed862d06e6 0x19aa316c22112e1 0x19544788583076a) (w 0xce459381a104e2 0x11c3eb83350676 0x231c2718b0b0b4a 0x1d041ed855911b6)) (q (w 0x21d23d2c3730e7a 0x74c1fb819b0052 0x1c449c886b118a 0x1aca3e6c3731096) (w 0x1f32359c7a512f6 0x12cc3d286b304e6 0x1d4211fc1db047e 0x1c40e981690f16))) (q (q (w 0x1ec413985c10f42 0x1ace0ed823f0e76 0x1e9655d8a2111b9 0xb9458780df0979) (w 0xf6c19883350676 0xe742408b7c897b 0x37c0718b5b021e 0x12f41a782a70216)) (q (w 0x59c0b08a970eca 0xf6c3d682f70ea2 0x43e39d807104e6 0x153c5db854909a9) (w 0x43a25ec48f0912 0x57c3d283f71342 0x1c446281d30322 0x1cec3d882730d66)))) (q (q (q (w 0x76c2e0850f047e 0x76e07b82e6821f 0x8fe476860b1211 0x16c432a828f0c51) (w 0x135632386090342 0x267c1c683b50a75 0xdcc56a823e8a1f 0x864478453b8956)) (q (w 0x14ac13888f08c13 0x237c585837b164e 0xcd42ac88ef12d6 0x22b44b346b38676) (w 0x1f3607483390f4b 0x19544db806f0c51 0x8fc29d860b134e 0x10cc22e884b11da))) (q (q (w 0x16a448147d18b82 0x237c3f4860d06f6 0x10ea43ac33b066a 0x22b626d8441120e) (w 0x135459380cd1471 0x237c3f489ff06f6 0xcec19a84ab0c16 0x206c06a8cce9207)) (q (w 0x20545d28be10d7a 0x1f343e8490785d2 0xb5c56a47d1838a 0x294c2068ac7134e) (w 0x242e1b984ab003a 0xb9c287821717b1 0x10ac21885bd06b2 0x8dc09086d08a1f))))) (q (q (q (q (w 0x2f8428780c90e4a 0x158c24081911216 0x23b40f189350aca 0x10cc22e83731096) (w 0x1bbc38a87970b82 0x2c72090c7cd0ec2 0x15945ef89a701c6 0x184c4d28823083e)) (q (w 0x48220fc8230aba 0x1f442bb81c50bce 0x1c545f489068243 0x143c090874c8a1f) (w 0x1e4c37787cd0ec2 0x10445ef86d88243 0x7a22aec43d0fc6 0x38c3e8c6310206))) (q (q (w 0x22b4270837b0aba 0x12ac3e689a310ea 0x23b22aec33b066a 0x3340f847e38c16) (w 0x268c0f8c55d0002 0x268c20f455d8fc6 0x1f8e52c86c0883f 0x1f8c200810d15a5)) (q (w 0x11fc52c8bfb0946 0x15762ae8619083e 0x8fc29d89a705ad 0x1bc4e4423f9096) (w 0x7141b9823f05af 0x11fc52c86c8847f 0x8fc30c870f03c6 0x4843e681c50aba)))) (q (q (q (w 0x334155423f821e 0x195432e86290632 0x1f244df80e70b5e 0x1b4a29dc84b1212) (w 0x1f3429d847f14b2 0x157619d83350f46 0x1f8e38c881511f5 0x2bc40868c1f135d)) (q (w 0x1d3c2ae81e308fe 0x8fc37887630fc6 0x71409086190f9a 0xdec58f4121821e) (w 0x110211fc8df0fd2 0x2a322aec0e706f6 0x212c1d447e38822 0x155c11f43a986e6))) (q (q (w 0x9dc06580cd1202 0xc444248ce10356 0x240c0f84875838a 0x13520f8c7cd0f6e) (w 0x268c1bd8173086a 0x1acc47788df132e 0x12ac3e681f10ab2 0x1edc43a86da83e3)) (q (w 0x2fa26ac76b0e4e 0x44c318841101c6 0x192418981730546 0x14940f48ce10976) (w 0x135438d86030192 0x7a637c87b70956 0x1c6c36d8bad1091 0x644021810b0192))))))) (q (q (q (q (q (q (w 0xdec11f89330aae 0x7a4002800101ce 0x1be43b58727038a 0x8fe2b288ec83d3) (w 0x33045ec897d0db5 0x7dc35281b101ee 0x1dac39384d51a22 0x18e2151c6f903d2)) (q (w 0x42c06486db175a 0xdec49981910086 0x183c2ab82a301ce 0x1be411f81e90ba6) (w 0x12043e687270ed6 0x7740e281f1083e 0x1dac38b87568087 0x1f3402181dd03d3))) (q (q (w 0x2cc1f58c388087 0x240404b83f30ae2 0xd2c369858304ee 0x1bc438c88490356) (w 0x1e9c2ac87cd0ec6 0xd2c47841f18662 0x3dc66086030a4a 0x34440fb869f0362)) (q (w 0x1f343b187a703e2 0x43c09080430de2 0xdec46341f18662 0x7c4226423f81ce) (w 0x43c02187a70ab2 0x1c3461040438242 0x48630c857718ea 0x9c4335853111e1)))) (q (q (q (w 0x11c0d08b270caa 0xdcc1ed88c709c6 0xcec19a85591616 0x6862ac88db0a32) (w 0x236c0f384a91845 0x206c13185570ada 0x32fc13c8343013a 0x7c60d884330a0a)) (q (w 0x1e6c0d0c1a111f9 0xc3435e8be103e2 0x1704219845d13c6 0x1bbc3b08715038a) (w 0x143c3b041f18f9a 0x182c22042a38dde 0x107e1468cd886f7 0x183423f89210db5))) (q (q (w 0x231c46d80df0b4a 0x80c3b5872706e6 0x2efc18c8b26889b 0x16441c744d5883e) (w 0x138426a80690216 0x16bc20685ab0aca 0x242456388c70c16 0x13564258373152e)) (q (w 0x2a5c0f1833b0a75 0x183c1988cc083c7 0x11342d28191029a 0x1c9c1b988db09c6) (w 0x5b45c3444d8ed6 0x13841d48b27019a 0x1bc1c7416d86e6 0x2f04473863106ba))))) (q (q (q (q (w 0x5b42d68bbf0632 0x120422685650c16 0x37c073841f03c6 0x6843db86f909aa) (w 0x2a5c25983731096 0xc645fa88f082db 0x1a3c62441e384e2 0x5b20fec1fd04d6)) (q (w 0x10c0f88121038a 0x6840f4416d821e 0x4840e2816d0f9a 0x10e087804303e2) (w 0x11fc0868af10aa1 0x15dc06480cd00c6 0x2c1a0b6cc1f0c32 0x42c36a8065080e))) (q (q (w 0x186438e8c8b02da 0x15143fa8bb682db 0x5b406f8cc11432 0x322c60f81ab0686) (w 0x2c3a0b6c71d0c32 0x15f41fb82711376 0x12041928595069e 0x18e412881090476)) (q (w 0x1c7406480cb019a 0x1eb40b687b107b6 0x1e543798a970eca 0x7a602187a1021e) (w 0x8dc0858069034d 0x5b43d883db03d2 0x1bcc54b87650f5a 0x10c3d0810f0f2a)))) (q (q (q (w 0x32402686d4834f 0x1bcc54b876502da 0x136021810f0f2a 0x9444be847f1241) (w 0x3dc02682370daa 0xc4468881f70d76 0x1ec41ed871d034e 0x2a5c3b287ad02da)) (q (w 0x1e8408787950de6 0x8dc36c404d8086 0x38c08189551472 0x5b43d8804d01ce) (w 0x1bcc54b87650f5a 0x10c08787950f42 0x1c6c2da898a809b 0x1f7419580db02db))) (q (q (w 0x5e450086ba834f 0xcac6678b4301aa 0x1d9440a82e917d6 0x7a638e80df01d2) (w 0x1e5402681a70ea1 0x123c251404d8086 0x9dc131857107c2 0x30940d58343012e)) (q (w 0x3c43d741a78242 0x98c03985710d76 0x2c1c4e781ab0686 0x12b45ea809704ee) (w 0x32408486d5034e 0x15c20d3c1210e3a 0x9dc583826307fa 0x7c60d58343012e)))))) (q (q (q (q (q (w 0x323c10a897d0d75 0x21242f081f704a3 0x1b5403281f1029a 0x48438e81a70216) (w 0x7bc0f384bc834f 0x80c0f88beb1242 0x9420f3c1210e3a 0x79c0a688490bc2)) (q (w 0x69c06f88b50daa 0x43c54b87650e3a 0x10c379804d0f2a 0x36c66d8764829b) (w 0x6040f487170656 0x134379814d0ea2 0x84021c043021e 0x17043c58020809b))) (q (q (w 0x52c311410f8086 0x1c5c38787610672 0x43c02185c1009a 0x52e19c8346821f) (w 0x536301894b0585 0x43e02687dd021d 0x69e3728a3318bd 0x2dc059804f1109)) (q (w 0x5341e0860283cf 0x76e0de81da829b 0x1c220f4c1571341 0x7be009815d15e6) (w 0x43c026832b02d9 0x180a087c04d01b6 0x5b62db85bd14c6 0x180c0f8c4cb0585)))) (q (q (q (w 0x180c265843084a3 0x10ac2da832b1342 0x43c2e0843308ba 0xc9602680db009a) (w 0x13ec026814b0545 0xa8e021810f064a 0x5b64ca816d057d 0x942192c36909a5)) (q (w 0xcac02642518656 0xb1c17a816d089b 0x5b6087804d0b82 0x69a192c1890649) (w 0xd52256c731052e 0x214451988b11366 0x85437285e10682 0x12bc39884ad052e))) (q (q (w 0x1a92256c043021e 0x2f6417381f701ee 0x6443b586f9052e 0x1c40e981cf04e6) (w 0x57c0c38189095a 0x5b42268ab3132a 0x43c151804d0b82 0x17040f4804d01b6)) (q (w 0x9540fa416d809a 0x2ec10a89150faa 0x2ee14d829906a2 0x2ec219859304a1) (w 0x304c0268181151e 0x12bc0b684fb1822 0x13406d8043021e 0x1340a581ee809b))))) (q (q (q (q (w 0x43c0b684fb0866 0x25743a040438086 0x1e542ff8736809b 0x17dc2c485fc8177) (w 0x9ec6478263139e 0x1b145f086d1012e 0x5a438a8c8b0686 0x3392087c9350322)) (q (w 0x43c0b6c50b03ba 0x1e4c39b87610dde 0x2ee05d80430f2a 0x1e4c3ce861502d9) (w 0x1d3402180bb0f2a 0x1d0c38587388177 0x216a087c6190086 0x1ea20b6c6190e3e))) (q (q (w 0x1864087816d0e3e 0x1f0a087c0bb0086 0x1c402187a9092a 0x5b60218cef159a) (w 0x1ea40f4c1dd0f85 0x43c285816d0c2e 0x142a087c0bb0086 0x1e8430b8b010e16)) (q (w 0x2ec021810f0f66 0x43c67c8758821f 0x1c3c05dc0430176 0x43c30a879c821f) (w 0x188c087416d8086 0xbac52a416d82da 0x5b439b87f30ec2 0x2ee3ca80bb06e6)))) (q (q (q (w 0x18643d481e90f65 0x10c05d810f0c2e 0x43e38780210177 0x1e720b6c2a10041) (w 0x185408741e98086 0xce439841ef83d2 0x16d42de814c84a3 0xcac2e289750862)) (q (w 0x840a6c0db14aa 0x7a408781ef0176 0x68c4098020821f 0x2ec30b845b127e) (w 0x843c5810f821e 0xc4c15440bb8176 0x2c6c32a81730cba 0xb2c0768bdf034a))) (q (q (w 0x3b6145884701d6 0x1e8a0d1c2e903e5 0x115422541a58bf2 0x145c26f41e9882a) (w 0x37c08541ef8a32 0xa8e07d86f484ab 0x22ea226c569126d 0xa8e3b387890546)) (q (w 0x1e24151848d0de9 0x146428b84dc8547 0x12b628b87e8892b 0x2ad2151c2a30f2d) (w 0x186c3e244bd8326 0x123c67d44d58f3e 0x123c52f849e8a1f 0x28241e686988a63))))))))) (q (q (q (q (q (q (q (q (w 0x111447088988a77 0x13bc27882e30ad2 0x12f44a882cc8ae3 0x15f614580cb019a) (w 0x13bc2768061037d 0x162616d84ee837f 0x10c22a810d0dd9 0x5742df45918942)) (q (w 0x184173459382b6 0x17e602187108bef 0x1c4451823d03a5 0x2cc4549463982d2) (w 0x2bf4474848b03d2 0x2b3a335c41508aa 0x340234cc4cf045e 0x1ace25784f502b2))) (q (q (w 0xeb4362c3510e45 0x100c58880150032 0x1c2e2458a648db3 0x2c3a0b8c1710975) (w 0x29a25dc31d062a 0x1eda053c13f07da 0x188c302413f92b6 0x12bc27c84ec87db)) (q (w 0x1c5e2a784288e1b 0x1dc238fc31f1971 0x22823c5cb8917fa 0x290a3d6c1891232) (w 0xd5422547dd81b6 0x120c59e47f386a6 0x186c53447f58902 0x164624485909037)))) (q (q (q (w 0x2c8a42dc4f909a1 0x80c0dc86cd04be 0x21d618d834e8d9b 0x22161768501155d) (w 0x228e59a827f17b1 0x13c2456c459184d 0x1d2a45ac15902ba 0x140c53048df8086)) (q (w 0x108e27c842291c3 0x127a47dc53f1459 0x4c4ea49038806 0x21e2483c15d02b2) (w 0xeec59e4879876e 0xe1e1c384849217 0x133a499c3391619 0xe3249bc15d02ae))) (q (q (w 0x134a49dca0906e2 0x14fc26949418a92 0x19024a5c15d02ae 0x55c45e495187a2) (w 0x2556267855302ba 0x256e0ab815b15b5 0xce435a89b90dc5 0x4c006815b002e)) (q (w 0x25524b5c33102b2 0x8160ae8157040a 0x17924aac9fb0e09 0x8445b58593074e) (w 0xcf44dd497b882a 0x25ec24385e492fb 0x164e20a85930422 0x5740ac85771905))))) (q (q (q (q (w 0xc444fd497b8416 0x175447c815702b6 0x129a4cbc9430e0a 0x26ce30b89a190ee) (w 0x140434e89970e5a 0x1164211869f12f6 0x5640ae820b0e2a 0x4c00680170aee)) (q (w 0x1a741398a1692f7 0x82c211869f0aae 0x5c2bb815902ba 0x337a4cbc013001a) (w 0x57410589970a02 0x43a4cbc57702b2 0x108c4cb872d180a 0x5740ac80130aee))) (q (q (w 0x265e4bd87110416 0x1c124dbc45b0e29 0x170c25249bf92b6 0x1cb44a189b7137e) (w 0x1a7c087869d07ca 0x13e4280889907ba 0x1c444cb84ef09ea 0x1c540ae815912f6)) (q (w 0x43e009800d002e 0xbac34e89e90d69 0x43c35d89bf05de 0xa84009800d002e) (w 0x25ee18d8986894b 0x5c39684a50d7e 0x2552252c013001a 0x55c0ad83110636)))) (q (q (q (w 0x265e2e184a092ab 0xcc435a847f172e 0x1c44544821312ba 0x1c64102845b0b26) (w 0x1c542bb872d094a 0x3400b810f0d76 0x2bbc47442058026 0x2c0428584a5914a)) (q (w 0x1c422c9c45b0c2e 0x1aec28388610e7e 0x4c0068017021e 0x1c54102845b0c2e) (w 0x43c2bb89a10b26 0x1c5422d82050c2e 0x8163508484821f 0x13d22c9c7dd0e29))) (q (q (w 0x2b1c1b6871d08fa 0x82c0ae8159149a 0x1c4435a80e90202 0x40600b8013001a) (w 0xccc296868b08f5 0x282c16588650bda 0x4042d785a7081e 0x1c8435a80e90dc6)) (q (w 0x15dc06d82c30622 0x10c396815702b6 0x43c3bf85930e22 0x406009800d002e) (w 0x10442178cb3000d 0x27e45f24007881a 0x11fc38e836d09ea 0x1c21e8ac7087e)))))) (q (q (q (q (q (w 0x37c038810b003e 0x9cc1a7833105ce 0x56408082e90d3a 0x256c150820b02ba) (w 0x15dc06d82c30622 0x1c44021815702b6 0x5c087877f0b26 0x40638a8013001a)) (q (w 0x175419c88691521 0x4c54b86b48667 0x338a23ec00d002e 0x11ec318840f0902) (w 0x164e34580cd0196 0x1e2c38081a11911 0x55c26983590082 0x11f4163820b02ba))) (q (q (w 0x149447c87190aee 0x14b42c982ab0b5e 0x1c845fb85d50bda 0x10c396831b105a) (w 0x43c3bf81010d7e 0x1060098017001a 0x1aea0aec4551341 0x25ac17b8cd71512)) (q (w 0x1ad407d882b05ce 0x23e419987190dc6 0x5640ad85d50636 0x1afc2bb80410d4e) (w 0x5c006810f0202 0x3ec45d410f8026 0xeb4201896e82b7 0x37c00d895f0f5e)))) (q (q (q (w 0x82c35a834514f6 0x10435387150422 0x43c39681010d7e 0x56c0098017001a) (w 0x1043538715091a 0x1bac0098017001a 0x1060098017001a 0x112a080c0fb1241)) (q (w 0x104362410f88b2 0xe841d283ab165a 0x341c302415b8082 0xfd41c341a1966e) (w 0x96c2b9420b87ee 0x10b2108c4f109da 0x1ccc4d7425b88ae 0x134c11688e4868b))) (q (q (w 0x116c214442d9672 0x1041aa835108fb 0xeac1d083a5165a 0x16a42f746a18082) (w 0xd1450646c58556 0xabc2d4815f11f2 0x236a1a2c31b0556 0xd1435f47198ab2)) (q (w 0xd5c21780c901b6 0x10c351835506a2 0xe841d2815b138a 0x1a843bf80410756) (w 0x103c5ac843a868b 0x1c762438a6c8d43 0x622d3c5a7087d 0x12bc1be85bf08ea))))) (q (q (q (q (w 0x134427b8a988e67 0xda40c48325132a 0x31ba3c5c4af108a 0xad421785b5082e) (w 0xc2a415c0210572 0x20aa422cadf0832 0x854359856f0a9e 0x20ae39485e10bbe)) (q (w 0x6f427884c70c05 0x12bc41588b10efe 0xbd415a81870312 0x157c3f6482b8302) (w 0x22543bd48699166 0x28742e4477b88b6 0x10c43f285b50782 0x1a41d447e58856))) (q (q (w 0xdf422643a980de 0x239601d8c989177 0xf8e05b83e30159 0x140c4adc5410999) (w 0x26de2488aac92d7 0x292243ac27310e9 0x105412d49c98a4e 0xec01b825a9397)) (q (w 0xfac228425b882a 0x32044f349cd87ce 0x304062812893ab 0x27a61458a9e818b) (w 0xc0e09583030261 0x129a4ffc3b106c1 0x1054391863b077a 0x282e2438aac9403)))) (q (q (q (w 0x153a42dc4af10b5 0x8641574a198922 0xd8c2184a1d8436 0x100c1fe8ba29443) (w 0x2a613080a8945f 0x2c8a130c9bd0ae9 0x15d622286cd11c6 0x27ac07c80f30fe5)) (q (w 0x1b3619c874681e7 0x1fce1fd84011745 0x2ec22d8a010e95 0x1d6c3a68617038a) (w 0x185c0ae49eb8966 0x116430b859682bb 0x165e3a6875b0dce 0x1d5c43b8a7f12b9))) (q (q (w 0x1d2c22d8b010a12 0x12cc4f5872f0b2e 0x165e3a6875b0c2e 0x116c43d873f0ead) (w 0x1d343ad86170e96 0xbc239fc5970e9e 0x172428388f70cd6 0x1d3c39f84591656)) (q (w 0x1d6c3a686170b2e 0x29ac0ae45978e0a 0x843a58459199a 0x1d3430b85970ea2) (w 0x121c51745978eb6 0x17aa335c4a1094e 0x78239fcb6d08f6 0xe0c52341e187d2))))))) (q (q (q (q (q (q (w 0x21ee28185c890ef 0x1fb24f5c119028d 0x45c0944a018aae 0x153c2a082929483) (w 0x13442a1820e94af 0x83e27b84af0526 0x2a252fc0fb08a5 0x1a431540a987de)) (q (w 0x105422543ef80de 0x149c55d4a6188ae 0x299633989d694c7 0x7542c1826b0cc2) (w 0x117c1f98753133a 0x756293852d0a5e 0x9ae1d3848716d5 0x19e4533c55917f1))) (q (q (w 0x14bc29681d506e2 0xfcc509845f0ea6 0xe8c1d3840883ab 0xe32534c5771427) (w 0xfcc135874b0f7a 0x116c337835909ae 0x9c4328426b94d2 0x298c2c28029073a)) (q (w 0x29244cf89fd1446 0x1d4c3a784ab0a4e 0x19aa328c45f07e6 0x2ddc3a584550c3a) (w 0x102c2f383f306b2 0x9ac1d18577074e 0x8c03489ac84d7 0x2ddc43c839113ae)))) (q (q (q (w 0x11543a587bd1096 0x1944259826b0852 0x75426b841707e6 0x15dc1d183a70812) (w 0x7962ac81e483ab 0x48c30185250afd 0x284c22a88250856 0x15dc20b83f30ab2)) (q (w 0x165c3ac88df0bbe 0x323a091c1d50eb6 0x33c50241d58622 0x12442498ba284d7) (w 0x19ae04483c68ca3 0x1842412c4f71175 0xe0c22748bb9312 0xc1e06c8306889f))) (q (q (w 0x29bc0a980c106a5 0x2e4c486415394c2 0x175430887ed0496 0x28bc4b786e6921b) (w 0x26261d1874d0d92 0x2a1c1bf84771745 0x1b9c32880f908a2 0x26244038415060e)) (q (w 0x13fc0d981f486ff 0x1afc1c4803308a3 0x2dc05a80930132 0x11543a646518506) (w 0xda44d4437f86fe 0x294c0a989d8900f 0x15ca0a9c41508ae 0xf2c29d498984be))))) (q (q (q (q (w 0xbfc1138cfe8797 0x18a40b189708a77 0x22ec43886b104da 0x1c41c7806b06de) (w 0x7442ab8b5082c7 0x42a4d6c273153a 0x1a8459e488d911a 0x16ac56a49d790aa)) (q (w 0x2ed2502c4410876 0x2041e34a138912 0xb6c31b408186ca 0xb9a31bc297057e) (w 0x6e440c8a4984be 0x298607a88989033 0x13c427782e707ce 0x10642df83090022))) (q (q (w 0x18da531c4af052e 0xc2c1828a6301aa 0xa5c25784190b7e 0x298e06882c28c6f) (w 0x8540c384cf046a 0x5c14b84af0372 0x150c4c44a698c6e 0xb8c10a82b9099e)) (q (w 0xa5c060881905ce 0x13c41f38637002e 0x29be2578a6909de 0x61c26782350585) (w 0x854530881894fb 0x13bc1f38a6f14fa 0x5c31b8a6909e2 0x18de14b84af0022)))) (q (q (q (w 0x105c2a7895b0029 0x17c17383090b7e 0x85414b84eb1132 0x241c25789c31456) (w 0x189c34e43098ad2 0x6f40c8815f0312 0x1344450835089d7 0x256c56b84ea92b7)) (q (w 0x18dc18484f1037a 0x256a184c907095e 0x13b40de83530312 0x241c31b84af09de) (w 0x29861a286a489d7 0x238a534c95b0312 0x6f4278805f1032 0x18dc14b84af14d2))) (q (q (w 0x13ac18484eb120e 0x13ae0c886268613 0x62434e83531236 0x256c534815f0302) (w 0x1a72313c4af0c6e 0xdb41ac886f0346 0x22d426884ef0b16 0x5640208727126e)) (q (w 0x18dc313800d02ae 0xe0c5bc41a3895e 0x12bc18481a30b17 0x10602087268347) (w 0x2502184c41b10b1 0x189e0c4800f06ce 0x10fa31bca9909a5 0x19dc3318b5b081e)))))) (q (q (q (q (q (w 0x27fc1fb83f50ce2 0x21bc4b8886b0052 0xcac31b472784e6 0x12240a14637856a) (w 0x21bc39a48598232 0x17c0788352916b 0x6240c38bd905ce 0x37c2d34941852e)) (q (w 0xc4443f85ed18be 0x250426982c30a4a 0xa5c25786f901b6 0x10c3e2838f06b2) (w 0x104274807106da 0x13e43e184fb0e82 0x13dc3c681a309ee 0x9cc372495b8346))) (q (q (w 0x29be1988343069e 0x12cc09f87270dc9 0x256c27b836d09f6 0xda431b413f8346) (w 0x99409f80f106a6 0x22641cf83e904c6 0x29bc16f82e700be 0x139c27d8297095e)) (q (w 0x68c27b804109d2 0x10443f831112b6 0x27ea09fc1a309ee 0x98e14b86e51282) (w 0x10427484fb04e6 0x4fc4ad81a309ee 0xb0c264842e89cf 0x10fc4f2840d0c6f)))) (q (q (q (w 0xdb414b80df00be 0x68c27b8041027e 0x132415c842e9283 0xb8c09f840d13f6) (w 0x68c27482971282 0x57c08381d28993 0x132421f80db0586 0xdb427d829704c6)) (q (w 0x68c27b804109d2 0x260a09fc4e7027e 0x91c0d48005008e 0x1494329863f0b02) (w 0x27fc26986710cee 0x25c4435815f0052 0x9cc0388359118a 0xb1c09f8735116a))) (q (q (w 0xa8425784d70966 0x256c0d1836d09f6 0x98e1b1842e827f 0xd4c07a8adf0e66) (w 0xe0c20a89e5100e 0x13dc0208297027e 0x1054131413f8346 0xcb42a583ec84c7)) (q (w 0x641f586b30bca 0x114c23a845504c6 0x3d456f884511b2 0x4fc0d184f909ee) (w 0x12bc14b84150b7e 0x56e0ad86a484c7 0x13d417383eb1311 0xe0e07e81bd08a6))))) (q (q (q (q (w 0x98a229c0dd100d 0xe0c229815b01aa 0x13dc14b84af082a 0xb0a0adc13f0346) (w 0x2922131c1870652 0xa5c10a86b30372 0x4fc0d184f70082 0xca413185e48653)) (q (w 0xa5c56f884508ea 0xe0e25788b101aa 0xc1410a89270d65 0x10414b8805110e) (w 0x35409f81a309ee 0x2372229c4af1162 0xd6422e84a307e6 0x1874238842f00f6))) (q (q (w 0xc1406a84190bca 0x177c448801888eb 0xa5c23a81a68993 0x10418282150016) (w 0x10410a856f0992 0xe0c09f82db09ea 0x13dc27c84fb02b6 0x12bc45883050346)) (q (w 0x2c223ac453056a 0x80c113823313f2 0x2a4005807708ea 0x12bc22982db09ea) (w 0x3c43608011027e 0x68c27b84fb0706 0x68c20c82970c6e 0xe9c2b9401181aa)))) (q (q (q (w 0xc9c16140a98bca 0x69a06ac297030e 0x128c1f9839300e2 0x10ac3c5835908ba) (w 0x17941d18471085e 0x56c02084fb042a 0x187425782970b7e 0x69e0d184f909ee)) (q (w 0x68c0d383050c6d 0x35425782970b7e 0x15bc2a7842e81ab 0x178413186b3042a) (w 0x13dc02080d50bbe 0xa5c2df813f0346 0x292c25140d5895e 0x47c56186c0834f))) (q (q (w 0xefc218845d034e 0x47e30e8a9902a2 0x47c3138891138d 0x153c02082b509a6) (w 0x33cc37c411f882e 0x6241aa80f70dca 0x15bc08f82c302be 0x1acc1948215124e)) (q (w 0x13ec27c8297095e 0x4fc0d184f70082 0x47e06a801102b6 0x9cc0e9815f17c5) (w 0x10437286f900e2 0x13ec27b8297034f 0x89e08f820d0346 0xad639a88630f19)))))))) (q (q (q (q (q (q (w 0x76c1aa8189187d 0x10406a8011052e 0x15ca06ac1a309ee 0x61c5754383841a) (w 0x89c5ec80d488a7 0x68c27b8041023e 0x356257836308a6 0xefc1e280b10d81)) (q (w 0x15c49382b909a6 0x85456280f700a2 0x6f427a83830652 0xa5c06a80dd0742) (w 0x4fc0d184f70082 0xd8c229839f0022 0x128c3cf4057895e 0xad206ac7f70c3a))) (q (q (w 0x1c40fe86570352 0x10c39a878d04de 0x183c28d85db01aa 0x27ea06ac7f70886) (w 0xa5c52a882b0656 0x13e40ad878f027e 0x128c3ce41a98346 0xf8406a81a90c3a)) (q (w 0xcc44c483c907d6 0x13ec26b84b3058e 0x13d42ab803f09ee 0x56c09f84af037a) (w 0x23ca06ac1a309f2 0x4fe37281a700e2 0x80c10680db023d 0x68c27d84f7027e)))) (q (q (q (w 0x35417380df03b6 0x47a06ac297037a 0x1e2c161854b0646 0x298406e8189064a) (w 0xa5c257805701aa 0x440d184f909ee 0x34406b8a608023 0x1c449581d080af)) (q (w 0x2641fe80b081ab 0x1cdc54e879a8163 0x4fe2a784cc823f 0x20ea0adc5bd0851) (w 0x9042bd83d708c2 0x26141a786110c1e 0x175450683bb0bce 0x20420d1c31b105a))) (q (q (w 0x72c28e41a7853a 0x10e402282cf0596 0xecc1db839310f2 0x2d1c1dd88388353) (w 0x11842ea882d0bda 0x1f3c1eb85d50bde 0x16bc5d041cb8fee 0x22cc1fb838683fb)) (q (w 0x21540d48584844f 0xc5425d8b6d07ee 0xce42b088650666 0x17543fc83d70902) (w 0x181c123885e8353 0x6a40e58315063a 0x1fe41eb83390ea6 0x1d6c3a587470baa))))) (q (q (q (q (w 0x8742f641a991be 0xe3215ac31d069e 0xf6c1e7853906be 0x266a192c5170cf2) (w 0xca643c8855076a 0xc941e78b990c55 0x10ec20784110c82 0x2c3c35787ed0882)) (q (w 0xc9633286670cc2 0xe0e3e7824b0fd9 0x102053c25d014d 0x13ec608425d9296) (w 0xc1e06d8306878b 0x13121f5c6171129 0x3743d644538c2e 0x113627b844c88e3))) (q (q (w 0x1dea20dc41b0e39 0xff436c44758c2e 0x132628b8606898b 0x3212211c4af0845) (w 0x80c0aa44e78082 0xea603883a882ab 0x1d7a274c9a31219 0x8b4098451d9522)) (q (w 0xc0a116cabd0606 0xc0a2b7c1511672 0x1224251408d811a 0xfc61fd83f08bc3) (w 0x454303c00f14c1 0x2e542d846278232 0x120445d463796fe 0x194e5c586b9073a)))) (q (q (q (w 0x198c34885d50e7d 0x175c23085ee8ce3 0x1a9630d8c188baf 0x129c5778403135d) (w 0x1ae619581308d67 0xbee17d82f90595 0x216c3c185ff0f29 0x6241b480dd1396)) (q (w 0x541c0844c8db3 0x29da38ec4af12d6 0xbbc54d47338a06 0x1dee20389e08e7f) (w 0x26823c5c8a511d1 0x2bbc566878b1836 0x13123c5c61708b6 0x1bca3d6c4a711ee))) (q (q (w 0x10c3c384c512de 0x20444af86f29023 0x185c3d980430f0e 0x1eca3d6c4550f5a) (w 0x1eb43c380430f16 0xd7433c478b8daa 0x10f403186b7081e 0xf343f6435d9176)) (q (w 0x2ee410a43cd879e 0x1d121e7c5bb053a 0x92c27146b78086 0x27fc1c742438486) (w 0x123437e47ad8722 0x1f1440787b49023 0x116c19c8c271536 0x1fc437e482b88fe)))))) (q (q (q (q (w 0x116c57a47f181be 0x1e443a280e90ede 0x1f140ee87aa9073 0x140428385090f6a) (w 0x20e63c887451072 0x1ed42ac8b090f21 0x116c61387c51536 0x1fa241cc8390e8a)) (q (w 0x1564415810f06da 0x43e20a88ad0f8a 0x43c3b78b610df9 0x141c3d58a9b0f6a) (w 0x1d1441c84590b9e 0x20443968152821f 0xbbc54b875a9023 0xbb43b788110f22))) (q (q (w 0x2b8a087c745021e 0x16662cc847f0672 0xd64415c0db0861 0x1666087859911ba) (w 0xce42cc8b4d0eb5 0x11fc0a9459988b6 0x1e4420a87f10fbe 0x28922ccc72d0b32)) (q (w 0xa5c43e87df91ca 0x16643b781c505d6 0x284a3f8c10f08b6 0x128457786fd0806) (w 0x20e622d86df094e 0x1bf2422cce9021d 0x142c351891d01ee 0x1ec3f885cf01ba)))) (w 0x21142cb82eb052e 0x1eac08781c50aee 0x1fc62cc876f08b6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,44733465433037464051818500),(7,119860593524869),(8,127008962437301),(10,119860593524871),(12,119860593524883),(13,80274013601924),(15,26391030702085),(16,139103724535895),(30,7231862348606625349765),(32,1966243),(33,16979533911),(38,8855193816749140795432),(43,131953543258246),(49,4132530091355816509444),(51,391858250309730311),(53,47833319546887),(60,252556090025577527100190015492),(61,14496997523),(64,1062963875027230853),(67,1747451636101980164),(70,9298046321243796439184),(71,59848063818106017361830023),(72,137453853434015),(74,262461424171356899302904479748),(81,927826745524093071),(82,67102983763327300746215558),(83,122608365469839),(84,9298289548613519884462),(88,68009715098090362155139208),(92,32989308690452),(93,139103523110999),(98,103364227653772),(103,56631425687559),(106,131951059345446),(117,47832917008403),(118,2150187988283678240506117204852776),(121,69823657410009289765150852),(128,67103315912816914985115793),(134,139103120875679),(135,1135044010395533352),(141,100066162040855),(142,8191196642473344655502),(143,1080987067146420304),(144,1139543212245655721),(145,8080615255570534686772),(147,262474118076930293647676858374),(159,8707908163813708087502),(165,127558851682359),(166,9482766001497739919541),(167,9335137996365679403184),(168,138554573168781),(169,136904097587362),(170,596757225156450586629628092585),(173,14497120435),(174,9335174029560946368727),(177,302091223272141173927318986770),(178,55528357437448),(182,139103723774005),(184,486444291670253573),(186,10773132750418941878276),(187,88255274419400942389723140),(194,101167217877125),(197,810742502202318980),(198,1026915284316102788),(199,1026919682631049348),(208,633901773380108960964669595798),(209,68726322348085),(210,8412201745201760739369),(211,860288146155643045),(212,64684246774939951953657908),(223,71939646596776408078729384),(224,1139543212715417788),(225,1035923583082487942),(227,2287666511357753573417),(228,126455716831369),(229,4612190479866615283772),(234,9731874877),(236,222108462866476),(237,8523251546600273862791),(238,62129320009815),(240,15436669071),(241,508963386298875949),(242,62129319755838),(243,7674638260567641563276),(244,123709958054086),(245,262474420123940274566078980100),(246,936857034120347781),(247,7181492262),(248,71637304308265030409142420),(251,12617769107),(254,47832447213575),(256,1806001728584532012),(258,1837520880809984078),(260,12282224787),(261,4169441594451702759505),(263,72846304058983238132465832),(264,8855482117502896029894),(265,68727060881463),(266,102266259734690),(273,508967235126427693),(275,34156065541748349005865008),(278,1135006073419505812),(283,55528894136325),(287,60480052453383),(289,56629546967087),(290,30239925592079),(292,9445872513350387933352),(296,100066832932904),(297,68009752131199995640766599),(298,10133602312),(299,828762948898250902),(301,136903627415685),(302,139103590449315),(304,596759340739570269703560634508),(305,9335083925129450070164),(309,463924641380319239),(311,119687825583439990414065705),(322,1080967826297438376),(323,1080968925808935056),(329,1085497268072390852),(330,14499402080404399087634),(337,7181353014),(338,9445872508951669956775),(346,68727664525357),(349,4132548103554900541509),(363,6778568709),(366,1837528577726980174),(381,33539064520726),(385,1135006073687801996),(387,10000318516),(388,1139534965237276850),(389,124258908332187),(390,15369699461),(391,125358352932996),(402,2535571103424767311461891491348524),(404,8389238854),(409,68727060529207),(418,80273342496881),(419,1044962112981942327),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(430,2474731302254601495868050902654998),(437,125358017388676),(445,499947392092069910),(447,14429880372),(449,8389378095),(450,126458200178887),(451,3911137635074820390988),(452,126457663250566),(462,1837526928123871308),(464,923326993851793540),(466,932334193106534532),(468,463924643527835657),(469,986377388634980484),(470,119860593524899),(482,127008962322565),(485,56630687965263),(486,8389271631),(487,72846230064824316528500898),(489,6107619350),(490,4058707082415199346758),(492,1085494517078286505),(493,7584014415),(497,932341889620869256),(501,1139547610292166804),(502,9335169525961855860924),(503,26642366473),(504,72846562295392469364818062),(521,1801492083522560018),(525,1013430327178879111),(527,3689614556259667820550),(529,9187559539626887987366),(534,1031448572636536980),(545,901179),(547,30240126902292),(548,113260906021007),(550,1085494519158923462),(551,8523368657784918950023),(552,72846303851798961763680392),(553,1139547610292166844),(562,441403896880578610),(566,9187528014426543669428),(568,1044961019980849285),(569,4888615376302194322882468875739272),(570,1139547611030364308),(571,1126021967331868831),(574,136904298873028),(586,7181492294),(587,30240126918697),(594,9445872504553489572056),(598,58830785126470),(600,122601385639958),(604,130298906689604),(605,37782843000590586591289390),(606,262460819782225059435908317188),(607,7674561686727914750087),(609,563012082606833700),(610,1013429777355907217),(612,33854018585804027250196524),(618,1157563659410440304),(626,1076480171736342663),(627,72544367558310182522069128),(628,4612109406275619094589),(629,11207516196),(646,584376917884746612275928268968),(647,1013428677306998929),(649,563017031214809165),(654,963870381587267632),(655,140752589668567),(656,7231853341407437701252),(657,67627347927078),(660,1130531065322324030),(661,34156176249234388490338350),(664,8302007724501015715990),(668,13429734148748914294828),(669,105016045478050),(670,110016271317446433922424869),(679,125908712800453),(680,1026940575633997972),(681,1135039063399170220),(682,1135037413527748780),(686,56631157776391),(691,13503521126143398363182),(694,72846599139315178533879943),(695,1135039063398973588),(696,4888635188482085977067278801715366),(697,131957436039342),(698,4868352778878102256251051928117414),(702,982956429866881765612858974229),(708,71939646596776408280129687),(709,8560329705974398378119),(711,391843407506776071),(712,9445872500154771431545),(713,14942281582303938781205),(714,2150185509079053746882772503429124),(715,136901278269492),(716,1135044010395533367),(723,67625804152854),(747,68725852823612),(748,68726724984891),(752,1153045214363517087),(754,138555311210682),(760,68726725247036),(761,68726725247029),(763,7342659925882862485639),(764,139102583545977),(765,7969448336393796657188),(767,56630687752233),(771,8855419053362740609158),(772,508966138433347621),(786,213856219611140),(787,8855365009064680710278),(788,216055242866692),(789,218254266122244),(790,59926605307945),(791,1751958533056086060),(792,222652312633348),(793,3318039),(794,224851335888900),(795,302088200883787143912926838834),(796,55528894357545),(797,125358822801612),(799,3350805),(800,32039854985043497118449708),(801,3219739),(802,62129319952422),(803,56631426015279),(804,3318043),(805,262460819782265591832420433926),(806,3252517),(807,247606143699950350403966746630),(808,328066765676327738180347082401749453045812),(809,123314566148802328192991308),(811,3252519),(812,454896551404675113),(813,14698610836),(814,1769972931565568044),(815,14646976032994075500562),(816,1783483730447679532),(817,1751958535203831884),(818,1819512527466643500),(819,1842030525603495980),(821,1062963875027648645),(822,1806001730732277836),(823,14698610884),(824,309519165886864292477909024814),(825,3252549),(826,3318085),(828,1824016129241759820),(829,1787978535861379090),(830,1783483732595425356),(831,224307217989731),(832,216060880781411),(833,3318097),(834,463926292795170823),(835,463901001746030614),(836,47831507435527),(837,3318109),(838,3318111),(839,2515298598551167508531403343396908),(841,1571814550109012044),(842,80273342496875),(844,71335183677961894102368397),(846,756685010740740136),(847,1026900988382969956),(848,563009333156831302),(849,1134987379439861884),(850,1121528813467664529),(851,963850593599782998),(854,277331515939669833294834925612),(857,77379665184063656159223908),(858,819735405523927094),(859,756672915240050728),(860,139100368830604),(861,1035908187637710950),(862,123155101302916),(863,810728206269186100),(865,57430765657770606170251351),(866,563000534983155732),(870,100067638239284),(876,75264081888702256359333929),(880,138004011876556),(885,86871217586308),(891,15089900570890291265540),(895,68726255394893),(897,454893802491289620),(899,463926291520200745),(901,9445746394417134690449),(902,1121527164602982598),(903,17181941941),(905,8854941615169538023465),(907,1031444175932506318),(908,62129319985239),(909,9335178533160573436052),(910,75264524642111616764641415),(911,562979093835259945),(913,15101255876),(914,32040260853936718946353172),(915,4169441597200280371241),(917,1153058409375260841),(921,1121528813736173783),(927,1121523315305259177),(932,454900949786730537),(938,8389255239),(942,756686660008181800),(948,68725315878991),(952,262461424171356899304313880582),(953,68915560935102388437680265),(954,1117012568181407864),(955,8560329705973257527465),(956,1153060607324881084),(957,8892344049661161619596),(958,32989040254996),(959,1116972980930379896),(960,250093509938992619872183500836),(965,139103657795686),(972,68727664844845),(978,463918594536169494),(982,1459221259547115524),(983,8301967182756440096913),(988,56628540153892),(990,1035926876180766772),(992,8188182583),(996,56631157776466),(997,855785096552554646),(998,6912925751),(999,8389378110),(1000,262473815661007937706938908676),(1001,65591494578024475350147206),(1002,1071984270166614182),(1003,67077793439806),(1004,1787980734951243780),(1005,981871590118670476),(1006,15101255861),(1007,564565946697609663854914347156),(1008,1013432525396541492),(1009,6308945939),(1010,9445872513350320717972),(1011,34088551882774),(1012,60480052568134),(1013,8301953676907440758934),(1014,8389509214),(1015,1153060606586691772),(1016,9298280534816255344753),(1017,8892344073304956895284),(1018,477433793545429068),(1019,8389509182),(1020,8188051511),(1021,8389378103),(1022,2875675),(1023,950360688592978068),(1024,30240126828564),(1025,68723436593188),(1026,103366442524819),(1027,125908510998661),(1028,1040455772629491847),(1029,1153058408301519029),(1030,9445872479810987868322),(1031,62129319952446),(1032,1135044010396278908),(1033,77380587534777038927208597),(1034,100617462030469),(1035,8781695141206178586793),(1036,70126220964835477874401430),(1037,1121528813870391512),(1038,1153058409375244457),(1039,9445872431973909471252),(1040,950360688727212182),(1041,6308741171),(1042,1085494519158989007),(1043,828762947891413043),(1044,131407076188334),(1045,14497120437),(1046,8389361724),(1047,8389492796),(1048,15905824828),(1049,3691397158),(1050,454896551270432809),(1051,1017933926738911410),(1052,1153060059783897212),(1053,277332120402588647808677019694),(1054,5839044627),(1055,76171182117838041390874820),(1056,32989040255012),(1057,4095641094161963606038),(1059,34088551882790),(1060,139100905914530),(1061,6912925715),(1062,8191174119527405502606),(1063,828762948898046100),(1064,1126024165750956215),(1065,131951059345444),(1066,8389492828),(1067,3691421734),(1068,1013430323353141390),(1069,1121523316177797284),(1070,8855464076159572877366),(1071,47832917008422),(1072,140754200363223),(1074,68727664943149),(1075,563017031214342189),(1076,68727060684848),(1077,5369282601),(1078,67102135280663800927477910),(1079,4698177577),(1080,4501510013224797978668),(1081,563017029805252677),(1082,563012079989465129),(1083,1040450275608289415),(1084,6241755206),(1085,1153058409979617496),(1087,103915996954786),(1088,1139547611097129129),(1089,1121499673590669445),(1090,9187518980837935972488),(1092,391851654649405462),(1093,1121499673590669476),(1094,92368640589844),(1095,1121500773102297238),(1097,68727060881502),(1099,8560320698774472663204),(1100,117661570228358),(1101,9445854489603680559238),(1102,30240126844950),(1103,14497234965),(1104,1044961022799282309),(1105,40047699364997350205752611991805223045),(1106,9445872504553489522904),(1107,936845491127328910),(1108,855785096552300595),(1109,8892267487367984693388),(1111,55528894308390),(1112,137454121574547),(1115,67624193400852),(1116,120409141010580),(1117,13503566162689428013134),(1118,1044961022799618212),(1119,65894242622850078675615876),(1120,123709487833238),(1121,136904768676024),(1122,3221561382),(1123,495452589698629654),(1124,140754200305848),(1125,8892267488468435869832),(1126,67077793439838),(1127,12819210398),(1128,1044962122512515238),(1129,1121523316177813670),(1130,117658348609669),(1131,1013430327178879174),(1133,60480052543575),(1134,5369266217),(1135,1139528365549494324),(1136,616566985794377865346520776836),(1137,131957435981998),(1138,14496866437),(1139,4095641104608263618604),(1141,62129320009766),(1142,60480052568151),(1143,62129320009798),(1144,62129655570480),(1146,9445818456959042117839),(1147,1153045214363582679),(1148,563017031214735420),(1149,1139543212379906212),(1150,62129319895102),(1151,1121523316177961144),(1152,71937838568131166416920721),(1153,1013431976446238865),(1154,8523251547150365376687),(1155,127558852722851),(1156,56631157776406),(1157,490950639741517902),(1159,9334836222201068511380),(1160,140752589553759),(1161,140754468732980),(1162,1044962122310688903),(1163,1022420481855627428),(1164,1022418282630906004),(1165,1085494519158849702),(1166,8523224525002509566087),(1167,60480052453414),(1168,67102135271651103913197713),(1169,277331515939669825596911108140),(1170,8449437547608159715461),(1172,828762946816958503),(1174,8892168410377017901201),(1175,8892344050210917417096),(1176,103365167186053),(1177,7382425622),(1178,56631627538470),(1179,129757943210147),(1180,56630687858729),(1181,56631426146372),(1182,125356943515816),(1183,139104932864184),(1185,563012082606710825),(1186,8264943077025687568447),(1187,81917643235364),(1188,8389484597),(1190,140754200223928),(1191,262474420308376188456381071364),(1192,262472003637472711597468532780),(1193,6789226039986243747927),(1194,10939768893),(1195,139104060145843),(1196,1130522268155822230),(1198,62129319952471),(1199,139102919516319),(1200,118209647992979),(1201,666584427736465478),(1202,4161200147),(1203,47833453936695),(1204,8486258940772507901992),(1206,8191210140077483237511),(1207,123709488234655),(1208,3221561380),(1209,11073355817),(1210,14497235125),(1211,118761350144133),(1212,3691388975),(1213,68727060865077),(1214,7382458423),(1215,7584178256),(1216,9335097462319832539309),(1217,10182836927964131688452),(1218,16912310332),(1219,68727060865084),(1220,131957436039359),(1221,125358419968181),(1222,8389484636),(1223,68725651243067),(1224,68727060865116),(1225,8187682863),(1226,9150431836806961201300),(1227,9187528011130492092601),(1228,4612163449471147540540),(1230,8389361723),(1231,59380540940356),(1232,9445872508401713160408),(1234,770107),(1235,56631627014151),(1236,14430011540),(1237,108312969494662),(1238,69823804902841005551984648),(1239,1026940575633997924),(1240,55528558764037),(1241,9335174029560946368728),(1242,14430011573),(1243,986407080079646870),(1244,7932955736241568268447),(1245,7382483003),(1246,8892262985418564313228),(1247,12349366324),(1248,69520245214845787398389897),(1249,8892375605650314944687),(1250,981902380337037398),(1252,563012082741321764),(1253,136903627669652),(1254,1076479072627450006),(1255,936845489248256133),(1256,47832446959624),(1257,262472003526801257100560351236),(1258,70126220951332925597876375),(1259,37782916837106477464911942),(1260,16711868564),(1261,4132548103554900541516),(1262,6936804533563708219540),(1263,1130504673687797908),(1265,1769619),(1267,70126220951332925597876358),(1268,68723168157732),(1269,999919526551478414),(1270,112712559526033),(1271,224853684822022),(1272,8892267488468435869836),(1273,8523224525002509770911),(1274,828761849185288354),(1275,6493970066010503446663),(1278,68726255534157),(1280,16040042590),(1281,56628540227631),(1282,88859848194340626935234600),(1283,2150190451166623604740542028726276),(1284,56631426162767),(1285,1013430327178879126),(1286,68727664902197),(1287,138555311210687),(1288,6912958551),(1290,140752589668433),(1291,563012083211083824),(1292,8449613206687204286623),(1293,1153060609606951141),(1294,29140346839060),(1295,1044961022799651021),(1296,125908578574484),(1297,62129319985231),(1298,68915560935102388437680260),(1299,1139548160047677613),(1300,14698446996),(1301,8892375604550803300525),(1302,1085497268072390820),(1303,8302016732799110881332),(1304,1121526065091354820),(1305,6752265023136403062824),(1306,118761685827734),(1307,9187519006128649724039),(1308,55528894341140),(1309,9445854485204156858468),(1310,283753167957860360),(1311,32040002613045330979684356),(1312,846779544954372236),(1313,15101255828),(1314,1031425481885761669),(1315,972895730301067399),(1317,1004390138212679820),(1318,47834259308599),(1319,1126026915805282482),(1320,3691397142),(1321,14497235077),(1322,16980050101),(1323,8892371100950639263949),(1324,1139543211977195665),(1325,8301967182757513912470),(1326,1071984270166999175),(1327,8191322758108935544991),(1328,131951194325124),(1329,846776247694688403),(1330,1787984033016807494),(1331,14905532223640260370476),(1332,594281345004146879235148103814),(1333,1153058409308528856),(1334,999917878962176135),(1336,72544109506583725417742471),(1337,8523395679382683246727),(1338,1121528813937500376),(1339,1121528813937500375),(1340,9335137996365948010660),(1341,3691421718),(1342,70126147164347284642439316),(1346,1139543212782297220),(1348,68727060881470),(1351,1040457421158785193),(1352,4026982448),(1355,5838921781),(1356,1135039063399170237),(1357,1121523315305283753),(1358,62129789599785),(1359,68723033915428),(1360,8006774238283755307172),(1361,1085480221950484616),(1362,11207630898),(1364,62126568210477),(1365,91812442480648),(1369,1139543212245655740),(1371,1139547611097522360),(1372,8523224525002509721750),(1373,62129655382057),(1374,98967322140813),(1375,846777347407683732),(1376,8560320698775277699221),(1377,112710277824657),(1379,56630687973398),(1382,140754200363233),(1383,71335183677961894102401192),(1385,119860593524880),(1387,1040457421293019305),(1388,563012082607079492),(1390,136901480063140),(1392,423386197889835030),(1398,563000534513369133),(1400,1153054010859307213),(1401,70126220951341721758015622),(1402,1121523865061089449),(1403,7583637542),(1404,1121523316178034872),(1405,62127776063527),(1406,15101255813),(1407,68727664771117),(1408,139104932921569),(1413,7382720599),(1414,60477300727830),(1415,32040039493016630860300332),(1416,1013429776952729733),(1418,15235317908),(1419,1139547611097530584),(1420,1121522215793647785),(1421,30829305680793252013326340),(1422,32038674249289996760563716),(1424,1121523315305275561),(1425,71939646596753318401589398),(1426,1071983720276615337),(1427,262460819745340580137078677510),(1428,60478978646078),(1430,123159933731020),(1431,32039854985043494433767428),(1433,454892702778335252),(1434,8560118009301034123397),(1435,140754468831411),(1436,15906218132),(1437,124809201172684),(1438,477432693832400972),(1439,67077793480783),(1440,5839142991),(1442,8560329705974398263431),(1444,115461875736709),(1445,1071983720074371111),(1447,62129319895062),(1449,62126568210473),(1451,454892702644117512),(1452,68726725271643),(1453,224855966539780),(1455,68726724976693),(1456,123709488029855),(1457,563012082741321776),(1459,262470492037476330044412796974),(1460,1787976885586771972),(1462,37783101318059662709833774),(1463,7584178217),(1464,463901001410486280),(1470,1130504673821900894),(1472,103912238358629),(1476,29140078370836),(1478,490917101146767368),(1479,62128715710511),(1480,59847953106111429574983815),(1483,104465954168995),(1489,981897982156111924),(1491,4888635188480499354405059534512278),(1492,8388993063),(1493,981897982156128310),(1496,727939572700690847966047551493),(1498,1135026966690889852),(1500,1085493419445690537),(1502,981897982156013608),(1503,247606748421128088847904817158),(1504,1819512527668027438),(1506,56631627382820),(1509,139100570427539),(1510,6494042131301458346120),(1511,69217755492009345446109236),(1513,783720904035393691),(1514,9334836216703308955793),(1515,1031427681043259561),(1516,860288145685758111),(1517,47832447131668),(1519,55528894382125),(1520,1008906932516479108),(1523,67077793103919),(1526,51132458631176),(1527,8855477612800871088297),(1530,490925348289396781),(1531,1819522976518586421),(1533,1139543211977195727),(1534,8187772975),(1535,62129655119919),(1537,9150409306713055330424),(1541,1116993323036344440),(1545,9335097462319832473769),(1546,8892375605650314879142),(1547,9150598490336890331256),(1548,1153054010859258001),(1549,1139543211977146513),(1550,9150598493085333971064),(1551,1139543211977072799),(1554,1153060608197116066),(1559,67077793480751),(1561,8523224525002106986646),(1565,1008905832333623428),(1568,52894267924096489921495044),(1570,14966300727),(1571,596757225156504618829234905250),(1572,7584186415),(1573,1476558855),(1575,1044962114592628775),(1576,75264155630643656852258966),(1577,75264155684703895750516887),(1578,37783101304548863827869749),(1579,60150848751903525773131908),(1580,9297983259302731743356),(1581,1135039063399039124),(1582,1121522215793655977),(1583,8523220018653901873302),(1585,1153054010859258061),(1586,1153058409173934249),(1587,120407194763404),(1588,1044936280432255139),(1590,62129319927895),(1593,62129655382077),(1595,117661570228367),(1601,8855482117502895767718),(1603,76473782543651418662207660),(1605,1153060609002422434),(1607,12617654405),(1608,69822698035184677478981780),(1611,71335183677961894102442152),(1613,4501469476429836681260),(1615,67102135271651103913197710),(1617,122105418752059091603234853),(1620,32038784961280735921094660),(1623,2515298598551167508531403343364137),(1626,574474000446768720772995268740),(1629,1026939476390805701),(1632,1130507972356915350),(1634,238718270792957957),(1635,1153045214564835473),(1636,77380403053821106177958008),(1637,508967237945114662),(1638,1139547611097522392),(1641,1153045214363582623),(1642,140754468757692),(1646,9445872508401713111244),(1648,32040260732335680246677510),(1654,1044961022799708293),(1656,9187518997881305768086),(1657,7583637540),(1670,14094540933),(1671,4706091014078297540169694620868744)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2694588 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc63f884d51071 0x1f2c41cc33111f9 0x20443c886fd18b2 0xa5c0088a450f6a) (w 0x16643b787f105d6 0x204641c82e08f97 0x211604988390291 0x11fc408829f0d46)) (q (w 0x23fc3da895d0dbe 0x1dbc62c845b0fe2 0x25b436f48118b32 0x154a431c95d08fe) (w 0x80c567818b117a 0x218c3da84f90846 0xa7c16882d30d46 0x43c2bb81c50b76))) (q (q (w 0x1fc44088c590f96 0x108a087c5990ede 0xb4627c8819037a 0xb443da883910c5) (w 0x15dc08782090d46 0x16643b78c590fe2 0x1bf422d87f1061a 0x122c2438bb4821f)) (q (w 0x1cb423e815306c6 0x1fc40878791082a 0xb46175884e821f 0x21ea2ccc8990421) (w 0x1fc408787c509aa 0x13e44f3410f88b6 0x6cc2b847cb8b72 0x1fc644c89e68ae3)))) (q (q (q (w 0x2662408c1670c69 0x1d4c194856309d2 0x103c21988df0eb6 0x13a62d5837309ba) (w 0x17621c4c38911ad 0x175443245d9862a 0x1d641bf88de9073 0x13ca431c75b0b2e)) (q (w 0x14441b6838b1556 0x19041bf874b0d42 0x2aec5ff85570dfe 0x20e42ec8b3f142e) (w 0x12cc3a985c10baa 0x1d442938577038a 0x1f52288c27310c6 0x76c0de82e50b86))) (q (q (w 0x4bc35f813d026e 0x1d1c4c3831103aa 0x2c3c3f087fb010a 0xecc36484a7093e) (w 0x278c3a88abb07e6 0x14443ac86e708b6 0x15842ab837f0e96 0x149c2ec88390ea6)) (q (w 0x218c1398a1710c6 0x264443141378e9a 0x218c5b18137826e 0x2d6c4c1413d84e6) (w 0x20f4329863f0767 0x1652288c7530652 0x18d432983950dfe 0xd6c37f83928bb3))))) (q (q (q (q (w 0x16c425a88548c7f 0x42c24080bd167a 0x17645ad87e30822 0x21ac46e837506be) (w 0x1c431f86530baa 0x4f457c874e817b 0x1d440e282f10eae 0x10463a3874d0bfe)) (q (w 0x12d627e861b1599 0x17fc3a8874d0822 0x234c1b544118e8e 0x19bc02f805d0ea2) (w 0x100c51788590246 0x24c004845b093e 0xc1c32d8a2e8247 0x48e22d8123093e))) (q (q (w 0x165a2ecc3650861 0x1b9a2cbc47f0f9e 0x165e2cb86c90246 0x18fe2838af50d99) (w 0x18fc3a787bd11dd 0x18fe3a8859708b6 0x18fc2cb8b210d99 0x1a640f3463f88b6)) (q (w 0x1b241f984cf192e 0x9cc2c085830a4a 0x79e397813d0e9e 0x2574364847f0245) (w 0x1faa091c7510dce 0x6f416d8899073e 0x79c2ab870d09de 0x4f43a784f9095e)))) (q (q (q (w 0x104419884330e5e 0x1d3c09186e711fe 0x116c31f872f027a 0xa0449641238b2e) (w 0x186c63187e0827b 0x128422d81230eae 0x48c3ab861b08b6 0x79e1bf874a8247)) (q (w 0x195450241238246 0x48e091874c8823 0xb9a2cbc86b0e5d 0x165c27f81b30faa) (w 0xcc42ab844101be 0x1f3c3f68755079a 0x165e24180210eb6 0x19e41d780911745))) (q (q (w 0x85c23f86e703b2 0x8543f68b0b0c1e 0x1f5460a85570ad2 0x1c142db85bb053a) (w 0x13fc2cb85d50ea6 0x18fe010875b0366 0x183c19881db15e5 0x13fc21984ef0aae)) (q (w 0xedc26046558366 0x14cc00e85eb02ea 0x2c3c07886bf0c9a 0xcec17381db0cc2) (w 0x1e643a98331066a 0x19428841758baa 0x135c00e817b08a2 0x9fc010875b0b2e)))))) (q (q (q (q (q (w 0xb5c59744518eae 0x1d6c3a9803f0652 0x13061b6874f0042 0x114404680310ca1) (w 0xc1c3f986bf085e 0x20f426084770412 0x183c2ab881706da 0x16cc2dc84a902ea)) (q (w 0x6cc27f81c50caa 0x120423f86e70c7e 0x165c3a7879910e2 0x1d6c2ea84d70eae) (w 0x12bc32a408d8042 0x1d6c2ea86e7011a 0x2363ab863f0042 0x105c3a78359041d))) (q (q (w 0xfcc3f980bd11ba 0x1d343ab84d70ea6 0x2f639780210eb6 0x85c1ae80df1865) (w 0x135c3f1887102c6 0x5d604188aa82c7 0x83e07b80931866 0xc1e416890b105d)) (q (w 0x1b2410786bf03aa 0x2f40b184810412 0x1d6c39785d50ea6 0x23437382f70042) (w 0x48c3a687570b2e 0xdb419489d6811b 0x323c35f80f7011e 0x149c18886c90412)))) (q (q (q (w 0x17541ed875311f2 0x2c2c2218640811f 0x2f3c2ab823b0652 0x23c3a78b2517de) (w 0x1d4c0d988650dce 0x1d6c1ed85770baa 0x1fb2047c08d0042 0x26b42ab83f31222)) (q (w 0x23141b6819109ea 0x1d4c13987270c3a 0x48c010875b0aee 0x4dc3a784af00e2) (w 0x1d34047872f09ae 0x2bfa046c1e7011a 0x1ef41948b0f167a 0x2c2c30784830676))) (q (q (w 0x1d2c3a984430fda 0xdfc46f875b0baa 0x23e04681230eb2 0x48c3ac84e90f91) (w 0x4de25d8998817b 0xca405e81638902 0x237c3ad87530f7a 0xdfc3a581230eb2)) (q (w 0x2343a885630aca 0xa40e9408d811e 0x210c4b340238046 0x3a43ad87f7011f) (w 0x48c3ac874b11be 0xce41bf808d0e8e 0x2f604687470ea2 0x17b20eac0e51895))))) (q (q (q (q (w 0x79e1fb852d18e6 0x135c3fb837f0351 0x1d1c4318339017a 0x2360918759011a) (w 0x9ba05ec3b710e5 0x13dc51541238c56 0x115447b41a9895e 0x7f60fe858e841f)) (q (w 0x9be48b8ac10589 0x25c0a3812513e1 0xdfe30c849c86bb 0xede10480f70d3d) (w 0x1146244848f135d 0x94e1fe82530169 0x12762028545078d 0x130620a84550c75))) (q (q (w 0x2982274c44f14c1 0x73a069c0d901a6 0x3943258801020a 0x211c343833d01c2) (w 0x122423b433d8332 0x9364bc824c88ef 0x2982288c0430f89 0xb9207ac0fd01ea)) (q (w 0xaba029c05300a2 0x3f618f882f0442 0x1e1a2c7cbe10ddd 0x10c3c145978086) (w 0x18ee02187848bd7 0x84424c81531131 0x77c36580b1016e 0x188421186e9036a)))) (q (q (q (w 0x5441018a6b0e12 0x5f4267822b1772 0x23fc27c84af1826 0x133c1b185528163) (w 0x8ae27c84af10b6 0x126620b89470855 0xbbc046831b02be 0x283231fc76f11fe)) (q (w 0x175431f813f0a4a 0xf9c177808d0ede 0x23fc0eb84ef11a6 0xd1231fc4af09f2) (w 0x843af8b4513c6 0xbbc27c84af0c7e 0x18fe1e2876b11fe 0x27641a280c30b7d))) (q (q (w 0x843af8b45082a 0x18fc267822b0bea 0x29ac27c84af078a 0x1dac05888ff05de) (w 0x2c430d87608163 0xbc447f40b194d6 0x275442640c38162 0xe04404809f091e)) (q (w 0x10ac35a84171756 0x36c510830d13c6 0x13e425787610dd2 0x1d8204fc0c30162) (w 0x15c204fc09f08b6 0x31942c68c69079e 0x12bc27c89c305da 0x13e42578cec8163))))))) (q (q (q (q (q (q (w 0xaac065864e8187 0x22c40618a60878b 0x314c67840c3895e 0x154e2a98ace879f) (w 0x2c6456b8575079d 0x13e425782ed0366 0xa7c20e8a4e8ae3 0x13e4257858b1356)) (q (w 0x2c60588b18853f 0x62c1cf80090b31 0x28c442d883f0462 0x62a20ec4f9095e) (w 0x28c442d823104b6 0x80c2a9425b8022 0xdf4007830911c6 0x23fc16a82db11a6))) (q (q (w 0x3d400884f9095e 0x15d622c86ee85ab 0x15d447f82d50b11 0x12bc07a80fb06ce) (w 0x188216ac25b09f2 0xb4c2a783091416 0xb5412d8a6b11fe 0x13e4276837d09de)) (q (w 0x2bdc3cd4309895e 0x64418484590e6e 0xc2627c84af09de 0xa7c10188e312b1) (w 0x13e425784cf159e 0x26dc377429f8022 0x80c4714367965a 0xd9c30b85530422)))) (q (q (q (w 0x29ac4e6829f0782 0x96c16a830908ae 0x27c00884f9095e 0x2a451b80c284b7) (w 0xa7e101820711c6 0x13e425786170aa6 0x188216aca6b0022 0xb52184c7830042)) (q (w 0xa7c56742d58782 0x12bc184861705aa 0xa7e00884f914d6 0x107216ac5a91419) (w 0x185c3c143678022 0x179406144598042 0xe7c1d38553040e 0x13bc27681bd1132))) (q (q (w 0x29ac22c8367053e 0x30e00884f9095e 0x154c52782070bc9 0x10741cf83a70842) (w 0xb4c27c84af1136 0x135c22d86211476 0x13b400880c30966 0x12bc27c84ef037a)) (q (w 0xd9e087879e853f 0x2b3c2a983c10839 0x13e425788e30406 0x2a421085be874f) (w 0xe7c41f8553040e 0x13c410881b905a6 0x116c3108a3b074e 0x12bc25984d7053e))))) (q (q (q (q (w 0x96c00880c309f2 0x116c3c140a9813e 0x2a4103c0210373 0x27c008825b0186) (w 0x30e30a82488153 0x8b6257822d099d 0xc2c0de80c706a1 0x270c10a8ba7053a)) (q (w 0x31c2a1822c818f 0x109c210836917c2 0x30c25786ef0e2a 0x31e22d801109f2) (w 0x150c55e80370605 0x31c518885b11c2 0x31e06184af0022 0x178c428846f1241))) (q (q (w 0x47467686bc845b 0x8b459683e507d2 0x13b40ed82db0da2 0x15042c3829d09de) (w 0x270c567821517b2 0x4760088715095e 0x28dc1c084990029 0xec1b189e30d7a)) (q (w 0x150c26684cf02be 0x1bbc53588ff023a 0x30c1b3831b095e 0x206c008808d09f2) (w 0x2a604f80a9018e 0x2a459280b10ae1 0x11141e7409f813e 0xb7c17285bb0eee)))) (q (q (q (w 0x140457a81b305da 0x140422b8af48153 0xaf41128c868163 0x14ec22d86210612) (w 0x16cc2dd80b10082 0x26241cf88e30eee 0xbb457a80a904be 0x2c6280809f0e56)) (q (w 0x8540c782ff13b9 0x32d407880c1119e 0x2cd40f981f900a2 0x2ae40d980410162) (w 0x97c47187770b76 0xbb4280809f0152 0x221405580c48163 0x233c0608abf031e))) (q (q (w 0x14ec46a80ff050e 0x4a2055c0a90082 0x343c62b802d0056 0x14ec05580f1026a) (w 0x2a402f84450082 0xae28082ed15ea 0xbb45e5845b0c41 0xd4c07888cf031e)) (q (w 0x1040158b3503e6 0x2a439581b305da 0x1f5402f850115ea 0x6cc05888171646) (w 0xae280809f05da 0x2ae28086211039 0x2c664781f70689 0x116c060c02b0ec1)))))) (q (q (q (q (q (w 0x2344bd876e818b 0x2a6c2e482ef0c2e 0x1dac04f87630a02 0xae060802b018a) (w 0x3063b18b811279 0x27c3b5802b05e2 0x1c8c15b87ee818b 0x1d8430b84750982)) (q (w 0xac05d82f10ebe 0x316062876f013e 0x113a063c403094d 0x30404640ff81f2) (w 0xac398876b1286 0x3143b0893f0ede 0x199a060c09f0ec6 0xb5415540c5863a))) (q (q (w 0x16ec2e18914823b 0x1b4c0ed82e5097e 0xedc253834f0662 0x116c4f18345037a) (w 0xdac1de83c30de2 0x116c139847d14a6 0x139c27741298636 0x317c1a085c3122a)) (q (w 0x6f407b81db1042 0x127a09ac5b90b7a 0x3642ec8b1108a2 0x278c35981350d3e) (w 0x1bc420b86d308b6 0x27c4bd87390252 0x1f7a094c0c10056 0xbac22d8add01b6)))) (q (q (q (w 0x27c094808d052e 0x1e12094c02b0182 0x2340ae8735103e 0x11d405d880b0192) (w 0x4a4087861708b6 0x4a601580c1013e 0x4d6010815d0f19 0xc6c0c7c1690bf5)) (q (w 0x4d4087845b044b 0x4d63a087a7011a 0x201453080f71239 0x8b64f9887f1106) (w 0xbac14b80410df2 0x1041164135826a 0x4d2116c29705d6 0x304015809f0252))) (q (q (w 0x294c07a84e88253 0x4d622b841513c6 0x1bba12dc1290f35 0x250c39b422d845a) (w 0xac060822d011a 0x4a404f879304b6 0x8409a87828057 0x304116802b0f3e)) (q (w 0x89426a40218252 0x115c58b857710c2 0x8427e809f0f26 0xa0404c88a68057) (w 0x1f40408303165a 0x2e9c11480b48183 0x6f40498915097e 0x1bbc06086bd17c2))))) (q (q (q (q (w 0x283420c84170a4a 0x16a40648b15085e 0x1d2441a82af06b2 0x1b440b482a10e2a) (w 0x2ec1b3831b09fa 0x1e0c01087610f26 0x3060e2809f0056 0xd6459680c91451)) (q (w 0x1d241ff8405055e 0x2ec1b3831b0182 0x8401587830da2 0x27c3c98169038a) (w 0xbb427e88c28057 0x1bbc4518be0813f 0x13f404f8c510152 0x1cdc17681b30e2a))) (q (q (w 0xae01087610056 0x1bba04fc58f0ec1 0x27c441887f13e6 0x23417582970e2a) (w 0x30ea04fc7610056 0xbac427891d01ae 0xac046809f052e 0x21fc098402b8ec2)) (q (w 0xac25a8020813f 0x21c41b783248043 0x15a41be84f28057 0x30630b85c88153) (w 0x1552094c1af1829 0xa6c5314135846a 0x105422b8428844b 0x8b62ec800e8453)))) (q (q (q (w 0x3b212dc18104dd 0x3641a240ed847a 0x184a12fc9d913c6 0xa1e19c844b08fe) (w 0x24fc535881305e1 0x84163861708ea 0x12fa14fc45b1036 0xa2c0e342bd87e6)) (q (w 0xb4e19c831b038f 0x216a16ac5870c41 0x26c425e42db912e 0xc260c984ba85ff) (w 0x13b2185c00f117d 0x10c42dc841709ca 0x21bc39b437d8856 0x37421883a786b2))) (q (q (w 0x1ec39f836d0d7a 0x1e6c4c38366876f 0x13f42e187e50f26 0xb0c3ff89e70622) (w 0x23942de85b90f96 0x84163897701ba 0x279a1e7c3b70e7e 0xf3c1ab8a6109fa)) (q (w 0x1cfc01082c7076e 0xdac41543b780f6 0xf3e27c83b70012 0x23143fd8309130d) (w 0x1e6c05d827306ce 0x1e5c39b87830f26 0xebc27c84fd0042 0x25d439f8415079e)))))))) (q (q (q (q (q (q (q (w 0x10ac2de8a248613 0x245425f43cf81b6 0xdf42dc836b0786 0x2406d842b0862) (w 0xc241db86ef0da2 0x133c2fa82d486fb 0x10ac15982b9149e 0xace25785cf0b92)) (q (w 0xb562b4854f0e39 0x7c62de842503e1 0xf0e21882b910b5 0x188419181f10c05) (w 0xf0c2128a7d042a 0x16d42de841705aa 0x1c3446981bb0566 0x173c2e4837d095e))) (q (q (w 0x6ee1db80130612 0x1cfc0dd836d074d 0xae411541bb9056 0x108c20b82030856) (w 0x29a41c080610a9e 0x206c020807b095e 0x13e406088ff0786 0x29c41f0849e83e3)) (q (w 0x29a40f882110e1a 0x10403d84af09f2 0x1f020f8c1bb1036 0x18427782b38aae) (w 0x129c01085c30422 0x16e41b5839f077a 0x206c06d842b0862 0xa7c1b385d503e2)))) (q (q (q (w 0x84600481bb0e7e 0xa7e462831505fd 0x13b2108c2110119 0xf741ef83e1132e) (w 0x127c24787da85ab 0x176401a830b05aa 0x3742dc84170862 0x1ec1088a6112ee)) (q (w 0x1ee04681bb1036 0x25dc06e88e50ffd 0x7c403d83cf01bb 0x181a03dc08d0e7e) (w 0x1c2c0ddc019002a 0x102a0f8c0c711ee 0x24313812b00fa 0x8462ed83868013))) (q (q (w 0x8216ac3d7070d 0x12bc16d42ff8f82 0x175417f42db89f2 0xa440c984c885ff) (w 0x135c16582cf02ca 0x232a184c07101d2 0x6fc3f8807707ba 0x12bc36c870d14ba)) (q (w 0xbfc2ab83090f26 0xce437784830da2 0x23416387370ff6 0x13f401084570f06) (w 0x6fe03d845b0f36 0x60462383011541 0x12bc0d4825b151e 0xc0643f808c84b7))))) (q (q (q (q (w 0xc2603d845b0e2a 0x4a418480db13b9 0x4a604684fd05de 0xe7c1ee81350b39) (w 0xf6413c856b02aa 0x16ec06d82bf0612 0x6fc177825b0252 0x115c38a808d0bce)) (q (w 0x1ec22d879b09fa 0xbbc12480ba8253 0x4a41b38ab70c2a 0x115c3c1808d0f36) (w 0x1c3a094c07b08b6 0x295403d808d0b8a 0x2ac0464135811a 0x4a42bb807b08b6))) (q (q (w 0x261c51d40ab826a 0xd9c2bb84d70c42 0x4a403d845b026a 0xc444b982c482ab) (w 0x1cdc13980db02aa 0x1ec22d808d0156 0x155c17f40ab8252 0x16ec462819109de)) (q (w 0xc44679815f0586 0x1cdc06d82730b8e 0xd9c09480ab05de 0x23403d845b026a) (w 0x2cb416d898a82ab 0x1f5427888b907ce 0x36c2dd85bd0562 0x8ac4c38792837f)))) (q (q (q (w 0x6440df82c3064e 0x15dc4b888c502be 0xbbc39b827306ce 0x171c377815501b6) (w 0x116c09481350156 0x23203dc07b011a 0x5418540ab81b6 0x1ec15082068253)) (q (w 0x11b42e6413588ae 0xa8401082c70b92 0x1bba0aac13500f6 0x1e6c20a825f01fe) (w 0xa840aa861708b2 0x3fe09a8ccd00f6 0x2764064831b0ef9 0x3fc1b3802100f6))) (q (q (w 0x1e344bd807a826b 0x3fc3c8845b1036 0x17541594155826a 0x13e418686a714ba) (w 0x278c0aa8785095e 0x4d43c8802108b6 0x3fe09a878301fe 0x64c330857d17b5)) (q (w 0x4d614580e9059a 0x1ea043c663010d 0x8607f8021152e 0x17b203dc47b1319) (w 0x4d207fc31f17ea 0x23209ac28b0e3e 0x12343c2415585de 0xa1409841bf8de2)))))) (q (q (q (q (q (w 0xc40f680b7012e 0x273a01cc07d0072 0xc142f241ed827a 0x8ae1d18cdc840f) (w 0x42a124c54f0451 0x264212dc06f019a 0xcfc338425f967a 0x1fdc4be85130906)) (q (w 0xa162ea8b0b0fda 0xac605a89cf00ed 0x201c1b28c670aa1 0x1d72159c07d1352) (w 0x1f7404642cd81b2 0xbbe18d80aa85b7 0x1cc217fc40106fd 0xb4606f80e905a2))) (q (q (w 0x232182c88f0119 0x24c313429b8536 0x1ebc0a281491206 0x27e06d809e8613) (w 0xca4220883d13a5 0x15844c9858281b7 0xa344c383c48617 0xc8e2ea8867062e)) (q (w 0xa3c0658113017d 0x18ac3248481086a 0xc8c33086650fb2 0x219c06d838b0616) (w 0x2fe1ed80690baa 0x23c206dc0430f7d 0xd241e241138442 0x2f41fb839286cb)))) (q (q (q (w 0xc9e193808c86fb 0x2320bcc1790119 0x61404642c18582 0xafe15f808c830b) (w 0x232175c2eb0119 0xb1404642c38586 0x35e06b808c858b 0x232068c0d10119)) (q (w 0xae404642b7856e 0x5fe0bf808c8573 0x232174c2e90119 0xa640464297852e) (w 0xc86190808c8533 0x2320c0c1810119 0x6240464187830e 0xbde15082f68313))) (q (q (w 0xbca178c2a105e1 0xa840c542f38542 0xcbe150832e8317 0x232195c32b0119) (w 0x213c046437f9116 0x95e12b808c8717 0x2321d3c9250119 0x25d404643b79232)) (q (w 0xf0e4b0808c877b 0x2321e2c7730119 0x262c04643cf932a 0xf764fa808c87b3) (w 0x2321efca450119 0x205404643e18e1e 0xfa65a4808c87cf 0x232205cbd70119))))) (q (q (q (q (w 0xa8464b441d94aa 0x108e4c0808c8843 0x232212c2a10a19 0x11c40464435927a) (w 0x5360a6808c888b 0x232181c2a10605 0x98c04640118022 0x15e02b808c84c7)) (q (w 0x232150c2a10add 0x277c046444b8d72 0x11464da808c889f 0x23222cc7ff0119) (w 0x894046426f84de 0x6a60d4808c844b 0x23206ec0dd0119 0x27c04642d185a2))) (q (q (w 0x183c16a87ce811b 0x1d541c8409f8baa 0x21a424242d5879a 0x7445a5839088db) (w 0x3dc07886a688df 0x57c4b8873488e3 0x12bc09f84d309f6 0x1e142bd878706c6)) (q (w 0x261c3f688930a4a 0x331223ec9c5105e 0x116c4d04499819a 0x1e442bb84b30f06) (w 0x67433244b58426 0x78c23484850d1a 0x288c3e0897d101e 0x15641458789108e)))) (q (q (q (w 0x13640f2419d8672 0x67619c819d108e 0x149c59f8b5904bd 0x264c5b341e38baa) (w 0x2cfc2c08b5905f2 0x144c3f687f7105e 0xc84161425f8baa 0x105438b43218532)) (q (w 0xedc26844bd88aa 0x31618a80c48983 0x24ca0b7c16f1391 0xb5c29c44d58ab2) (w 0x19945ac86a90c62 0xa4419488e70c5e 0xb3c16584db033e 0x1f3c4b287f70aca))) (q (q (w 0x20bc2eb890a833f 0x45453044d9905a 0x19ec34d848489cb 0x139e2d8861108ce) (w 0x70457e8a850e45 0x1e445b0876e8383 0x13b63cf84e98dfa 0x2e32279c4070561)) (q (w 0x16d41ec44f982c2 0x13f619580ab0e36 0x107c5df8319024d 0x14061dd8538883f) (w 0x92e123824b108d 0x200c5af81690a01 0x105c09441ff83fe 0x14417341298832))))))) (q (q (q (q (q (q (w 0x105e02f85f680a3 0xc0c56380110e75 0x10bc03e842d081a 0xda406c86c7162a) (w 0x2d8439a80df1466 0xeec39e8b3c8a03 0x158c2ea85ef105e 0x1974208450d8fda)) (q (w 0x45c10a823b0976 0x1f341b98329025a 0xc5437287010e7a 0xbbc1e78187063a) (w 0x1adc18d83110b82 0x52c39844118e72 0x1f0229dc01109ee 0x23e0748339011e))) (q (q (w 0x1cf4476841109b1 0x104635b87ed0906 0x143418e8b2709c1 0x157421d85ab081e) (w 0xcd4208860b06e6 0x1754047873d0676 0xca425d408f8d6e 0xdcc241856509b2)) (q (w 0x1cf404787cf0fee 0x14ec21a408f8d6e 0x1cec35b83110636 0x1cf426c8411811e) (w 0x2ef221dc4830d6e 0x29b416644bb98c6 0x1b942468455082a 0xb3622a84150856)))) (q (q (q (w 0xaa215ccd30975 0x10842ce44bb8baa 0x1ce427b8011095e 0x1fb42ab84bb0a6a) (w 0x10ec39d83bb0a4a 0x23c416882f066a 0x101c12885d517fa 0x1cd435b873d0d8e)) (q (w 0x1f3a210c577059a 0x1cd435b84210876 0xb3439a8411059a 0x8ec093885e8823) (w 0x85401f873104a2 0x8bc08b869d0022 0x7dc1e784350066 0xbbc18d8131025a))) (q (q (w 0x1c0439e8311062a 0x22a41b242518e76 0xc9419882f706ea 0x26943e785010022) (w 0x136439c87310776 0x261c199882d105e 0x1b9439d825117fa 0x17541ed808f10ca)) (q (w 0x1adc02185c10e7a 0x10443a082cd0e6a 0x9460c382c2811f 0x1cda1b2c08513e1) (w 0xb3439b408f811e 0xcec5b685ec859b 0x110c3078c6d0906 0x17541668735119a))))) (q (q (q (q (w 0x1d0c010873b0ab2 0x116c2504411811e 0x1d0404787430c36 0xb4456344118822) (w 0xbbc18d83bd081a 0x1cd4010873b0822 0x23c3a1845b059a 0x43c30b84a085a3)) (q (w 0x23c3a1845b05a2 0x844b442d18e6e 0xb4423f808f0e86 0x1d02177c2cd0e6a) (w 0x23c3a182ef0186 0x30e16687350176 0x1b943a0848f0855 0x11fc010873b1126))) (q (q (w 0x1cdc22d874505a2 0x30e04787430186 0x132177c45b10f5 0x11fc39b80c30c36) (w 0x1cec166873505a2 0x13604787430042 0x9c415482210b01 0x12c593408f8632)) (q (w 0x8540c3837e8187 0xaa617582570656 0x4c2166c33b171d 0x15fa168c07d01ae) (w 0x2bec291440d87ea 0x148a185c5590616 0x1f9a208c993047a 0x2f12210c847008e)))) (q (q (q (w 0xcac302442b82be 0x123c663443b8c32 0x1406234848489c3 0x13f2212c54f0849) (w 0x1e32286c3e10c32 0x1e1c2e48509096a 0x1e3c010861708b6 0x12d62868a970f0a)) (q (w 0x259427385dd140d 0x2f1449d81730672 0x280c255878917be 0x25943e841738516) (w 0xce4273c7890fce 0x9ac501817306be 0x18ec286828b0956 0x31243c64173896a))) (q (q (w 0x180c30085250c32 0x49c12587c10ba6 0xc4c19c88570842 0x1e241458bdf0622) (w 0x8f421084e684d7 0x33442b851d0672 0xb1c0b9826b0556 0x12d431d828b038a)) (q (w 0x5ce25a80430a1a 0x1de430087ef0dc1 0x24fc17883e0847b 0xb1c05d878f0c2e) (w 0x2d5c20e426b82e6 0x15142cf44b580e2 0xce430989c50aae 0x29642c88c1f08fe)))))) (q (q (q (q (q (w 0x1e343678619080e 0x1bb425a826504e6 0x170417a804d0c76 0x2ec163817304d6) (w 0x3a45a7417382e6 0x1d4039877e896b 0x36415944e7809a 0x19e44328a668567)) (q (w 0x254c28984810906 0x2c3a286c5590baa 0x224c28984430676 0x175443285591512) (w 0x19f44ed8a648a27 0x158c24183d48a77 0x156466543d5879a 0x102e205804c8aa3))) (q (q (w 0x1e322a9c3390345 0xce401087870aa2 0x116c60c86ce8aa3 0x15be3c186150aab) (w 0x11c22b8c61507c1 0x128c49089eb1622 0xd0c04b82030e22 0x72402880768aeb)) (q (w 0xf1c05780b30072 0x15240428403166e 0xd0c2ba84890376 0x843888c25012e) (w 0x1b3c37684e10ade 0x31a01cc7830c2e 0xe411581bb08b6 0x185c36786ed09c2)))) (q (q (q (w 0x154201cc56f0f06 0x13401c875f0332 0xe62b780210f0e 0x14601c81550839) (w 0xe43c182ed127d 0x1e1c028819d0ebe 0xe62b7878d0042 0x2962028c1730ebd)) (q (w 0x174c36787f908fe 0x18643af80511436 0xf84270842480a3 0x16d42ef86cf0dda) (w 0x18640908a1b0b66 0x132063cab30a7e 0x604026412183f6 0x67662e804c8303))) (q (q (w 0x72624183cd12c5 0x26ea076c0ed108d 0x124459641fb85f2 0xf5c264422b8926) (w 0x16a441187c105f3 0x109619d8be6879b 0x2e5c16f81ab0601 0x1bba248c2e9052e)) (q (w 0x107437e456f81f6 0x143427986f88aeb 0x17412c824f0de6 0x1bd416f89050922) (w 0x1b8c1ee85750d82 0x2ac1c58297057e 0x1f3a02ec2db0dda 0xeec02e83310fea))))) (q (q (q (q (w 0x1bb4188882d105e 0xa5c05582db057e 0x13202ec5750dea 0x57c24882df09d6) (w 0xf7416082bf0686 0x17414b80ab137e 0xa5c12b83dc80bb 0xf1405642578e2a)) (q (w 0xf741f38097049e 0x61403e8bd905be 0x95c5f080d7074e 0x1bbc3688715052e) (w 0x100c004405d80ba 0x1f44e7877b07fa 0x2322056c09701ae 0x21425f41858c36))) (q (q (w 0x24840298c1d04af 0x1ca4049817517b2 0xe54242438b880e 0x14cc05e899e872b) (w 0x15942b18162874f 0x58e2ea860f0f9e 0x19844d887e30c55 0xcec1a58335161e)) (q (w 0x1a143cc83a702c6 0x151c21d43c58baa 0x2ac13184fc87cf 0x180a131c29707ce) (w 0x6dc0dd8cc10a92 0x2ac45c890f14b6 0x13f45ec80f70656 0x4b401984e4836f)))) (q (q (q (w 0xcac02b844b079e 0x18641f04057836e 0xbac174826300ae 0x123452c405780ba) (w 0x1ca4021801b0e22 0x5c00680130082 0x15e02e82eb00ae 0xc9c1808bd914b5)) (q (w 0x2f6452d886c836f 0x454068812c84c7 0x10ee055812c87cf 0x112e07b87af0029) (w 0x21422583510a41 0x10ec08c80ab0262 0x4c21f3c3e705a2 0x2f64041843b8156))) (q (q (w 0xd542df43e787ce 0x5459d82070032 0x2b42478489010a 0x9ec1ae80970ef6) (w 0xa5c193830117b2 0xb640a140ad880e 0x2b41f34147828e 0x15a41f840ad80ae)) (q (w 0x10fc563836d0daa 0x223400d801d000e 0x13424780df01ee 0x61c21a42d985d2) (w 0xa5c13181b70586 0x4b20c3c48f0156 0xb6409980a10602 0x82405582e9030e))))))))) (q (q (q (q (q (q (q (q (w 0xd45148ad28143 0x28c00d812b0112 0xd610480ab01ee 0x294096809d0601) (w 0x28e09c82e68113 0x112405582970112 0x29c1734089806a 0xa5c22480350112)) (q (w 0x5041a18300806b 0x22c0464089825a 0xc92052c34317b2 0x74411084bb09b6) (w 0xd241a5882f12e2 0x18443f68383134a 0x1c4052814908fe 0x22408c8ad3075e))) (q (q (w 0x2ac36b82e9009a 0x15c36f805d0baa 0xc4400884348113 0x10f456384d90daa) (w 0x7444680070ed2 0x22406f80f70036 0x2ac10480a1006a 0x2b436786d70dbe)) (q (w 0x15c02e82e9009a 0x51a01ac2db0aee 0x49400f80070962 0x1c405782650216) (w 0x13406f80770562 0x2ac009800d05d2 0x21403b80ae800f 0xba40038859075a)))) (q (q (q (w 0x4aa003c013001a 0x722044c1590146 0x117c59e80a186de 0x22404280a3875a) (w 0x2b0c05140898e42 0xa5c00380890266 0xbac05583cf0e42 0x2ba003c15705d2)) (q (w 0x2640a38077024a 0x20bc1dd8007091e 0x2ac4aa83cf0bde 0x1c4400d85d5080e) (w 0x3400981570e5a 0xba416d8035002e 0x1e02b805d05d6 0x4ec059824f05cd))) (q (q (w 0x2b0c052808d1496 0x128c2f081bb010a 0x13840558041052e 0x17417580570c3a) (w 0x24c0a3401b800e 0x6ec53081190912 0x138400d84030012 0x1c30e80ab0412)) (q (w 0x6e02b805d05d6 0x12dc36a80110da5 0x237454e8abb09b6 0x15e4417403590d6) (w 0x11fc3e787ed0692 0x214c01a83f30946 0x15c36f861d01aa 0x1c36d82e9009a))))) (q (q (q (q (w 0x1e02e82eb0036 0x149c00dc3e10f3d 0x15643ca80110f26 0xcac1f640358f36) (w 0x175c58783868083 0x1fb4434833b0692 0x1043cf852f0fee 0xd4221811f076a)) (q (w 0x9cc31187970a4a 0x13400382eb0f36 0x1f3a01ac05d05d2 0x261c37f834903c6) (w 0x1e5400887930036 0x9cc01a858511e2 0xba402686230f36 0x17417580070f2e))) (q (q (w 0x2404500879e8037 0xc84180832b027a 0x23140af81910586 0x13414b80ab12e2) (w 0x1c368871505d2 0x10d201ac01b00ba 0x114430183cf0996 0x17ac30885d30156)) (q (w 0xd2c3e7879f0656 0x1c3ce82e9006a 0x2f5201ac05d05d6 0x20c14082390572) (w 0x17ac08082030a8e 0x1c54175879d0656 0x5420281748083 0x4bc35e81190126)))) (q (q (q (w 0x20c14089bd05a2 0x1c541e18101064e 0x1b4400d803508fe 0x232c5e94057800e) (w 0x2640328175028e 0x57c59681d307fe 0xd341e789ed1172 0x120c26c80ab0622)) (q (w 0x1043cf80570f06 0xba4026803508fe 0x1c3cb87150da2 0x1e00d805d05d6) (w 0x6e37a862d1245 0x1a2c329839908f5 0xf143cc81d90cce 0x20b441783bb0036))) (q (q (w 0xcec1a4834b066a 0xf3a00dc5d50dea 0xc441a6897102be 0x6c3e7848309b2) (w 0x13405582db0dda 0x1c37a86ef05d2 0x1bc200dc05d05d6 0x57c00882c31702)) (q (w 0x1bb428989710de6 0x1bbc14b80ab05b6 0x13413980070dea 0x6e02e801b05d2) (w 0x1bf402182db0dd9 0x1c37786fb0036 0x1d7a003c05d05d6 0x1bc05f401b8086)))))) (q (q (q (q (q (w 0x121c24583ac806b 0x14944aa882e8083 0x29e43518351126e 0x15e4d5835714c2) (w 0x104437836d03d1 0x1414026835906c6 0x106530835100ae 0xc3c1a8896f0dc5)) (q (w 0x220438440418082 0x10c05d826b0e52 0xc941b984ba80af 0x120c26c405d934a) (w 0x20bc5fe805d00df 0x1762ea89550f32 0x22635d89390099 0xebc34a834500b9))) (q (q (w 0xd8c02b86a30d3e 0x29841a880410d4e 0x141427b808880af 0xdaa02ec35914c2) (w 0x186c177405780ae 0x28e02b8a610113 0x255402e8831126d 0x1761a880430d46)) (q (w 0x1a9c02e80a30e51 0x1af402b83510082 0x15e39186bc8083 0x2ec353405d8082) (w 0x1a8c02e804104ba 0x1ad413586bc8147 0x1742fc87291102 0x10412e8a610146)))) (q (q (q (w 0x116c35e40a38d46 0x10c3ba8429014b 0xeac1d283550082 0x28e35180a30742) (w 0x1a9a053c0c9085d 0x15e02080a300ae 0x11c2051c45b0cdd 0x123411540ad81f6)) (q (w 0x2fe06c822c8177 0xf8206ac39f14ad 0x340f6411f829a 0x4ce28a8922824b) (w 0x1ab209cc5171075 0x26c129413b8a2a 0x4f612084108137 0x2ff208ec31b0239))) (q (q (w 0xde41ea41418baa 0x536284804c828f 0x1320acc27d0099 0x5ec026418784fe) (w 0x5e60bc804c82f7 0x1320dbc5070099 0x13ec02641c98a0a 0x78e27f804c83a7)) (q (w 0x1320f6c2ed0099 0x9e4026422b8506 0x93e13b804c845b 0x13203ac0750099) (w 0x5fc026407380e6 0x94e174804c82ff 0x1320d5c1ab0099 0x6bc02641ad835a))))) (q (q (q (q (w 0x6d60da804c835f 0x1320d9c1b30099 0x60c026417d82fa 0x77e0ef804c8307) (w 0x1320ebc1d70099 0x55402641b18362 0x7ce0f9804c82ab 0x1320fcc1f90099)) (q (w 0x7140e1404d83ea 0x6360e2818c8387 0xbd20c5c1c50315 0x71428541f5838a) (w 0x1de0e2807684bb 0xbc2131c1c505ed 0x13e441741c5838a 0x604268426b863e))) (q (q (w 0x1344118818a84ef 0x6cc2784231899a 0x75c05285d084f3 0x2963bf8a61029a) (w 0x1dfc052861b0d79 0x72413b40a594c2 0x1ad45b086ea83af 0x10421880c90efa)) (q (w 0x15c18d86bd08aa 0x9fe18d86c484fb 0x4cc670855d10e1 0xa340a08769161e) (w 0x8842f483bb0b5e 0x9fc08e82ab055e 0x15c1a286950636 0x68a141c27d0d4e)))) (q (q (q (w 0x20bc1dd81d902c6 0x13320b1c31b105a 0x87434f89710392 0x164c0b187990442) (w 0x20b441785250776 0x1a54141831b0baa 0x15c1ab804114c2 0x17420b1c27d0d4e)) (q (w 0x186c2ff814d02aa 0x58c53086bd08b6 0x29210ec0210d76 0xb7c106837f0386) (w 0x16fc50785e5040e 0xbac4df83550756 0xd5c10e86b5052e 0x1dfc01080570bce))) (q (q (w 0x2ac4e540a582c6 0x1dfc05286a70082 0x91c1e640a582c6 0x81e16582cf0522) (w 0xd4a10ec0ab0589 0x1741ab8279120e 0x1ad213eca6103c6 0x29840f1827d0296)) (q (w 0x222213ec05d0d4e 0x236c1b980e906f6 0x18f41d942838956 0x2824508866d073a) (w 0xb5c14183a90722 0x1a541b9884b13fa 0x9f435d84ab02c6 0x9f602e86a700ae))))))) (q (q (q (q (q (q (w 0xa0e0b180070d69 0xce43e08799040d 0x3a42ff82078baa 0x15c1a2827d0506) (w 0x9f634f805d0d4e 0x1482141c163000d 0x32427b84d102ae 0x1ad42ff8bdb0d76)) (q (w 0x1a9c13e81d70506 0x1041ab816300ba 0x8ac497404194c2 0x96c58d405d80fa) (w 0x2da0abc04b06e6 0x1fe03f815900ea 0x1d413ec2090d45 0xac605b80b30126))) (q (q (w 0x4aa005c00b00ed 0x2c02b802d022e 0x1cb404b82150126 0x4a411a80808017) (w 0x15e14b83e90586 0x253c033c06700f1 0x5a42d7828f051a 0xc443d58835115e)) (q (w 0x1e443df823909a6 0x2c5402b8b39042e 0x740178031005a 0x9f405b8065058e) (w 0x24c05b82b10016 0xa0a005c0b30132 0x7242ce401d8362 0x15e2b187e8805f)))) (q (q (q (w 0x8d60c3822d0429 0x1b7213ec4151a19 0x19dc3d64283810a 0xae614183c68563) (w 0x116c1b184010a82 0xb4660b86dc858b 0xe8c22d83630572 0xb5e2ad840c8573)) (q (w 0x1db423f80df1241 0x17cc188843a85b3 0x1eec16b8b3d0be2 0x1f2416c8ac685af) (w 0x103c1b98729149a 0x1f1c37d86dd05ae 0x14942a481510a9a 0x1e3c3d983af0572))) (q (q (w 0x1c8c22d82c50f86 0xc4410e42b986c6 0x2dc02780b2843b 0xdb41b0838e809f) (w 0x6d431a84f10cee 0x10bc20c8355007e 0x32408480cd0196 0x2ce394828b055a)) (q (w 0x15402d80af0db9 0x2cc3b682791132 0x15240a8815f0306 0x4fc50f827709a2) (w 0x12cc1d7839f03a6 0x12bc1d180d506c6 0x30cc06c8c0280b7 0x2141e3854d0542))))) (q (q (q (q (w 0x98c37d86dd0806 0x5b402d83a301aa 0x116c1b187230f1e 0xe8c16840af8572) (w 0x8bc019818a8167 0x2f6a0dac4d3078e 0x2cc0da82a10192 0x1e3c0b680af0eda)) (q (w 0x16c1d180d5095e 0x116c1b187230572 0x10bc0fa8458815f 0x1f6c25f86dc8167) (w 0x6242638041122a 0x2ac21780b30832 0xe8c06a854902a2 0x2bc00884af00b6))) (q (q (w 0xd8c391845b0572 0xf1c22d82828023 0xe8c16883630022 0x20bc3c8401188b6) (w 0x2be22c842e80b7 0xc8a016c02d00ed 0xc5c00080cd0ee2 0x10e403880348167)) (q (w 0x31542ea832906fa 0x10c37e86f50902 0x2cc320403587b6 0x2ce2ea8867147e) (w 0xf6c059852d1419 0xe4a059c3830baa 0x33415785790052 0xfbc315831b141a)))) (q (q (q (w 0x39c4d288670cc2 0xe0c3f180b307a6 0x1bd42ea80350fda 0x2aa201ac0430dfa) (w 0x11c03c40b38632 0x8dc085828f03d6 0x22bc03881691666 0x5a4679879a80f3)) (q (w 0x32c14782ac81cf 0x114024810a82a3 0x12bc0c188a0808b 0x2ec377404983a6) (w 0x6d612381268313 0x7ae51a836d11dd 0x17e02f82870ec1 0xb9417181a703f1))) (q (q (w 0x156434788f0834f 0xce419981ca83f3 0x280c0768bbe846f 0x71c210834f01d6) (w 0x2002076c3370516 0x2e2013c029004e 0x20441ce4283862e 0xa1e5b6852d1006)) (q (w 0x4035867306c1 0x149c29682870cfa 0xa1e1dd813280d7 0xab60d981d311a1) (w 0x20c15cc07313ed 0x82449080a502b2 0xcec2b287f6814b 0x140658094858b)))))) (q (q (q (q (q (w 0x25642583ee800b 0x1fa43f6864712a1 0x175425588e70c1e 0x78c0d78c1485a3) (w 0x12a425c859a85af 0x78c2b582d7045a 0xee01d818a85b3 0x1dba0c5c4070dbd)) (q (w 0x10216fc7b50bfe 0x3e00c8015001e 0x3a00ac41b0711 0x115447a820f18c6) (w 0x334c247800e8033 0x5f42a18a2c841f 0x20c0ac823885d3 0x5ec00e417d82fa))) (q (q (w 0x16b40bb401d834e 0x5ee4a487be82ef 0x1ed20d3c46308c9 0x26400742ed8f16) (w 0xbc6063817285df 0x10220bec54b02f9 0x2dc1f18239077e 0x56405b42398106)) (q (w 0xf0454c40b78106 0xbde23f8a3e85eb 0xb0a12cc2590385 0x94218fc0d71262) (w 0xa6441b4251864e 0x16602c82588533 0x7e036801f13a1 0x2982036c317131d)))) (q (q (q (w 0x58a12cc07300ea 0x1cc03a812b022a 0x58e1158aa3010a 0x3c02080850571) (w 0x72402642b38566 0x4c020404d8302 0x1bf2006c017001a 0x364403401392de)) (q (w 0x2a8c17780b4802f 0xbbc1ff800e85df 0xa8a18bc22b1546 0xc8e28d85170f82) (w 0xc9619f824b0c25 0xc9e30688b70c25 0x257c0dd84930201 0x6ee00685490a96))) (q (q (w 0x327a0d0c00d0341 0xffc04c81750926 0x297a0bac00d01f6 0x11fc1a181c300c2) (w 0x16dc5be82e105c6 0x108465440618b6a 0x71e24b8339038e 0x20d409943378646)) (q (w 0x5d415943458e3e 0x13220bac2090456 0x53443042418482 0x1cc0d88b9086a3) (w 0xd4e0e984ce8363 0x2f6410a829d05c1 0x124c50c429d801a 0x29e401d84cc86ab))))) (q (q (q (q (w 0x140c29f8a1b0b66 0x643c9403b8c2a 0x8a41ac870686af 0x322c101803b06ae) (w 0x1e521abc00d0c2a 0xd5c1a8435d8f16 0xd46010835d0c2a 0x71412483e5148d)) (q (w 0x21844a6825d114a 0x1bba124c4570042 0x185c1abc79306aa 0x8a44ec80d30492) (w 0x39a124c00d02a6 0x92612484b302ba 0x1bba1b7c15d0f25 0x115c0db83550182))) (q (q (w 0x7ac07a805e8183 0x5741b7879b0ab2 0x276452980d30182 0x10540a9822908ae) (w 0x924006802106ba 0x1ccc0df405f86a2 0x62060c43306ae 0x30438387950c36)) (q (w 0x840a9822906b2 0x1fec3b040c1801a 0x230c23f8a7703da 0x304006814d02a6) (w 0x1e54449879a8183 0x57623f83670042 0x11fc37c88930de5 0x840a9815d091a)))) (q (q (q (w 0xd9c060800d06ce 0xcb40be405f80be 0x10401b82388183 0x4bc15c811504b2) (w 0x564196820317aa 0x3a01bc00d0106 0x6208ac3fd0806 0x257c26240198c32)) (q (w 0x1b7437d812f92de 0x1dd20a9c05f0f3a 0x25bc20083fb002a 0x1e7422a84d70df6) (w 0x294c079401580be 0x543d986fb091a 0x17c3ce8455082a 0x7c436e4015801a))) (q (q (w 0x1e7422a80150c3a 0x3a00ac05f02a6 0x18642468af117f6 0x3ce039804080bf) (w 0xbfc47b88f5001d 0x206464141538c32 0x5761278bcc82b3 0x102014c02906c1)) (q (w 0x5f620a8a730092 0x6fe243848b0979 0x9320f5c3710909 0x8a619f824515f6) (w 0xacc12788491019 0x257c01b81010926 0x257c0ba4037801a 0x16f402c82e682eb)))))))) (q (q (q (q (q (q (w 0x85202cc1e114be 0x3442441e1801a 0x8e60068300842b 0xf72122c00d0fa5) (w 0x345ec4249801a 0xace006886c849b 0x322a15cc00d174d 0x3448742ff801a)) (q (w 0xcfe00689208603 0x4021a8c00d17a9 0x340464101801a 0xaa600682a8811b) (w 0x8d2052c00d0149 0x6fc0a9400d801a 0x1640a4415388aa 0x85452081e080b3))) (q (q (w 0x6ec0d0415d82ba 0x16607d80588343 0x6560ca813d03a1 0x1bca0dfc1b70b91) (w 0x8d63ca876516c2 0x1d821abc1ed0339 0xb4c3da4361830a 0x11dc2a7436f8eca)) (q (w 0x128450f8c1c86f3 0x1a4c23c437b894e 0x257443c84610906 0x1ecc3c787bb06e6) (w 0x543c787c702da 0x21e42308b3c86ff 0x1eec3d9837312ba 0x28321c1c0150f1e)))) (q (q (q (w 0x118459e83878776 0xe1a1c4c5d50f76 0x443ba43878baa 0x23443bf837b0702) (w 0x6cc257804903a6 0xdec4c387a886f7 0x8242f3861d0f86 0xdee37d87fb0eda)) (q (w 0x134c21680330605 0x34c53082a106d2 0xb9419888748067 0x12bc01981bd01ee) (w 0xdec13189430f52 0x2cf422f879d0412 0xe243fd876d070e 0xe0c18d86fb0f76))) (q (q (w 0x6f63e1837f0bce 0x6f42af84830fd9 0x543c787c306fe 0xda40c1803c837b) (w 0x96407b8c0301a6 0x30419f41838412 0x1db423f86dd0306 0x1f0c4ae86fb096a)) (q (w 0x1e3c3e3816d0f66 0x13e447840c1802a 0x120c038827303f2 0x1f1c0b687b312ba) (w 0x1f0c06080150f1e 0x1ecc2ac88ed0f52 0x543c787c702da 0x5b43d98c6d0f86))))) (q (q (q (q (w 0x543c787c30f8e 0xc6c0de882c8183 0x15341e340c18182 0x12bc1a9408b8116) (w 0x6cc0e984ee8307 0xfec66441bd895e 0x139c18b41f9873e 0x3074086877486a7)) (q (w 0x155c47687a886f7 0x53c200859f0392 0x7e4116837b0a8a 0x3043ce861905fe) (w 0x1e3c3e3816d0f66 0x1ea20a7c6fb002a 0x318c59b80110d86 0x7e41a1837b0a8a))) (q (q (w 0x1db417f86fb0c32 0x1ecc0a782630bfe 0x1e3c3e3816d0c32 0x463ce80150182) (w 0x22e42f18233065d 0xaca048c09118ce 0x53e05b88cb1806 0x324104809106a5)) (q (w 0x1fc052416d8182 0x42c06f807f867e 0x1e3c54b876d02da 0x11fc00885e7002a) (w 0x30436e879d080e 0x1db402e814e814b 0x101c0528a9700ca 0x30400a878f0dba)))) (q (q (q (w 0x29637d847f0f3a 0xc0c19f807d1815 0x1dd40408076829f 0x2ce417780990126) (w 0x2440a78281114e 0x101c23f85e70192 0xb4c3b6879d0dba 0x2060608011014a)) (q (w 0xc408c866b0ee9 0xb403b8b390256 0x229c0418099125e 0xcfc1c5802d8502) (w 0x1db4040810b01be 0x30436e840705a6 0x1c423f80110f3a 0xc637d80a504c6))) (q (q (w 0x3c460184e700b9 0x2a8c10484e680bb 0x8ac02e807f183a 0x1fec3b686dd080e) (w 0x1e7401880110182 0x101c01640778df6 0x30741b281c2805b 0x93419f8c3305ca)) (q (w 0x1fe203838b005a 0x45c08580c90255 0xb403e89f103c2 0x1fc06f80f71806) (w 0x1bec3b686dd080e 0x443ce80c10ff6 0xb603b82630062 0x2dc02e8489067d)))))) (q (q (q (q (q (w 0x1fec37d876d062e 0x1c403280310022 0x1e7401686dd080e 0x6cc15c40118182) (w 0xc61a18472805b 0x15646368caf11e1 0x31b4183405d84e6 0xe43c8406587b6)) (q (w 0x845a787948073 0x1de00880150072 0xcfc19688450161 0x1e544ae86d108fe) (w 0x1d8437783670042 0xe403b80df01d2 0x1de3cd8011002a 0x116c30b81bf1341))) (q (q (w 0x116c30b84a480ff 0x1fc0108b0104ba 0x1de0088077021e 0x19203fc0f70081) (w 0x843ca87970636 0x4403b80150f06 0x84c3c340818f36 0x1dc0088021002a)) (q (w 0xcd40614099952e 0x23bc54488eb0676 0x1d7c1ab878502de 0x8400a87890f0e) (w 0x261c3d040a58022 0x116c010876506ae 0xd5c3b340c18636 0xdcc47780650f46)))) (q (q (q (w 0x26418d80a50182 0x1dc008808108b6 0x2960ad82e680cb 0x1224322854f0322) (w 0x153c05240c188fe 0x52418481190892 0x2b429880c1028a 0xc3454486ed0662)) (q (w 0x1e1c3af89430f0a 0x84040845b002a 0x19403b80990022 0x9342e18052814b) (w 0x2140458231097e 0x3c2a785b9094e 0x24c42c8717022a 0x1bcc07b86d50a1e))) (q (q (w 0x1d943d0830d0082 0x84040845b13c6 0x1dc4a180990022 0xfcc54e405380ca) (w 0x15644ae847f093e 0x294029809988b6 0x14e00880650102 0x4540948cbb0145)) (q (w 0x19622d849f1206 0x2fc02080f70361 0x143c1c280650912 0x1dac1ab86f90db6) (w 0x8422d89e3152e 0x20402980150f1a 0x9344e040658022 0x56c045804f097e))))) (q (w 0x3c08a854f010a 0x1b6c287809310b2 0x17fc3b586f901ee 0x102027c7a70f62) (w 0x63c3d3804f061a 0xc6c010845b13c6 0x44040807700ca 0x13e00a80530f1a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,32038748067792590246928388),(3,1499188),(4,72543260843754245170823301),(5,5111697121327930010605014253404284),(6,132503634845736),(7,14631420108),(8,16643981365),(9,1135030815585599612),(10,14429388853),(11,15369691269),(12,139104395993303),(13,1139528365683712054),(14,4705974645296384122292125110960168),(15,391843407372558341),(16,2040039),(17,37936372719621),(19,37936842579973),(20,1459221259950268453),(21,1393962651314624350425892176858990524206792748),(22,596757225156310956347804008488),(23,72846562344935913623519272),(24,4888615376301936068465436942016648),(25,76171182104325587872038965),(26,711635269162033205),(27,42540427909025958441344233616799047720),(28,136903559970902),(29,76473745654667418477699113),(30,7231862348606625349765),(32,9798992004),(33,16979533911),(34,4764893191),(36,127008962027560),(38,72846230033291969760231464),(39,16107110453),(40,9335137992516650319958),(43,56631627472966),(44,69521425950588290358042665),(45,1135024761089998908),(46,307043285697658108430063599657),(47,9335137992516919025823),(48,621515420888817453819434811433),(49,4132530091355816509444),(51,2069021205924277774537687931355140),(53,170159961016954810958793672927032543354898),(54,68725651234869),(55,563008233913638972),(57,79723788034088),(58,79723788017704),(60,32040260705314082348408852),(61,1567321396983054412),(63,824246153117843588),(67,32040223973969267557703684),(68,136905372770529),(70,11678089268),(71,508967234589573165),(72,9298158932674085027893),(74,218259971039241),(76,9187491920752834961449),(77,68009715093584563504480391),(79,4612163449471684411454),(80,81372249776207),(83,14094467093),(84,8892375605649576943782),(85,1220660),(86,824246153117728854),(87,882806693041438772),(88,846764150851944561),(89,62126568153133),(91,936843839980765224),(92,32989308690452),(93,122609976574111),(94,68727664648261),(97,262464748901864310168371920935),(98,1842040974185308206),(99,9335137994716412035158),(103,56631425687559),(104,10000425012),(105,16107348102),(106,1085494519159013581),(107,10000310324),(109,68177841971287),(110,118759604920372),(115,1080987062649659433),(117,47832917008403),(118,3911101589783046430767),(121,657605269384101928),(122,1080982120351064196),(126,68723033874452),(127,563017027187785773),(128,8191322743263783542929),(134,139103120875679),(135,138555177050236),(137,508963385963290661),(138,123709689569425),(141,100066162040855),(142,68726724927508),(143,1139547611030388788),(144,8560118009300698333224),(145,2292174755704676153160292714463236),(146,8892267494514810273925),(147,262474118076930293647676858374),(151,1139534415212568721),(153,33853944789819433645621292),(154,37782842964545845244370985),(155,309517049860851602203179843630),(156,33854018585810625662386222),(157,33853944789827131569438764),(158,6912614447),(159,8707908163813708087502),(160,8389099567),(163,68726389661775),(165,127558851682359),(166,136905372803112),(168,3557064723),(169,1139543212245655767),(170,136901613223976),(171,215423027224516386889220145170),(172,4868352778878545027639620362616982),(174,626449649555377076061946839080),(177,72845344513005343035793448),(178,55528357437448),(184,486444291670253573),(185,1139536065151549495),(186,76473450389643359174139944),(187,88255274626568174516207620),(188,95118829191208),(189,16912310325),(190,69823915691447919261663272),(191,90718635196456),(192,125905154768936),(193,1062976521021718568),(194,136905372737720),(195,132503030833192),(196,123160269349068),(197,1135039612349718652),(198,1026915284114505769),(202,56628003282952),(206,1121522215793655848),(207,309518863655467926818268741654),(208,42540427909028074578181521664810074257),(209,68726322348085),(210,8412201745201760739369),(211,53882311630898),(212,1085494519158644788),(213,100617059360808),(214,96218475716648),(215,127005338427432),(216,59848580295409935699730472),(217,127005875298344),(218,274854729018971232707811794950),(219,136904835899432),(220,136903762034774),(221,626470204172367430312216748177),(222,1071983720276615208),(224,1139543211977138364),(226,101717039816745),(227,3910957470745740066820),(228,132506789388328),(229,4612190479866615283772),(233,128108608659496),(234,3691151367),(235,8892362092100639424552),(236,222108462866476),(237,8523251546600273862791),(238,62129320009815),(239,101716033871912),(240,12483674284),(241,132506789404712),(242,62129319755838),(243,68727664943181),(244,123709958054086),(245,12913184774591148113991),(246,136901614297128),(247,7181492262),(248,9445813953359414747281),(249,8560118009300832780328),(250,136351858475049),(251,12617769107),(253,7382474811),(254,47832447131655),(255,110016861775403971802210345),(256,1806001728584532012),(258,1837520880809984078),(259,4612190477667524861974),(260,12282224787),(261,4169441594451702759505),(263,9445746398265492471967),(264,4538376475925625290828),(265,68727060881463),(266,16980091054),(270,101166076108852),(273,508967235126427693),(274,103365100068916),(275,34156065541748349005865008),(276,4169459600601525927983),(277,132503030603816),(278,132503030849576),(282,126458266435638),(283,563008234383179831),(284,12685000756),(286,1153060608130351292),(287,60480052453383),(288,33854018585804027250221100),(289,56629546967087),(290,8006774240481301897350),(292,101167016558644),(293,61026586763311),(294,105015642783903),(295,97318524297256),(296,1031422182813761588),(297,101717106917416),(298,10133602312),(299,7674768860007690731655),(300,1080944184649654312),(301,3556950021),(303,563012083211141226),(304,596759340739570269703560634508),(305,136351857418281),(309,562979093499682824),(311,70126147123818736689381428),(315,8560320698773867495464),(316,8560329705973257527336),(318,14430085253),(319,68725651185684),(321,68723436593172),(322,4612194985665534550071),(323,33853944789828779494457388),(329,1085497268072390852),(330,14499402080404399087634),(331,12282388532),(332,1017933926738911284),(333,12013690932),(334,6789226073525979439254),(335,2535563674272414999382434989285394),(336,1135039063398711349),(337,7181353014),(338,9445872508951669956775),(340,76473745600600584188248116),(342,1040457421293019176),(344,1837523628246237188),(346,68727664525357),(347,103916265185332),(349,4132548103554900541509),(350,5866717714360547991633),(351,846777896961998900),(352,828760198978109492),(353,846774597487591476),(354,8389451823),(358,7584071727),(360,309517050156049048627566821420),(362,8389255176),(363,1085494518957334568),(364,77380144826407523153641512),(365,15101255732),(366,1837528577726980174),(367,9298194941127789568041),(372,1085494519158644776),(373,136901614297140),(374,126458937704550),(376,9335137992516649533495),(377,136351858475061),(378,1135039063399112893),(379,67401525558631003369078788),(380,33854018585813373099032620),(381,33539064520726),(383,140754468872366),(384,1139506374780379284),(385,1135001674030612533),(386,1121500773102043188),(387,563008233578020924),(389,62129319837743),(391,125358352932996),(395,8892312515667676954664),(399,103366039478324),(400,102815344263220),(401,876630),(402,51680737927215),(403,60479448195092),(404,8389238854),(405,16980090932),(409,68727060529207),(411,3173087707797358002180),(414,477438189041524777),(415,8191178622027521245329),(418,20771459333908819869865572055300554793),(419,1044962112981942327),(424,1139506373907873937),(426,1031446924644360351),(430,16980426854),(432,1121528810715922486),(435,16913473660),(437,125358017388676),(439,9298194941126312894505),(444,75566313348125461099094175),(446,563017031214538760),(458,1576312102153994317),(462,1837526928123871308),(467,563017030543646797),(475,1022418281489924148),(478,14497234996),(481,118208171499572),(485,56630687965263),(489,6107619350),(492,125358419968052),(493,7584014415),(495,1031425481684066356),(496,17181941812),(501,1139547610292166804),(503,26642366473),(517,1031427681042202664),(521,1801492083522560018),(523,896320791733747847),(526,16980049972),(527,144296673259818647136000778128684145065990),(528,34088551882759),(529,9335097462319832473652),(530,8188207151),(533,90716622331972),(545,901179),(546,1044961019980455988),(547,30240126902292),(550,1085494519158923462),(551,1130504672546816052),(552,14430011444),(553,1139547610292166844),(556,950360687451996212),(566,105785621411257470910382128),(567,71939609680689989180268552),(570,1139547611030364308),(574,539806542260396752967337427004),(586,7181492294),(588,29140413915141),(590,9335137981520325779596),(598,58830785126470),(602,62129319895095),(607,7674561686727914750087),(608,70126147029240944149037108),(609,563012082606833700),(612,33854018585804027250196524),(618,62129319632918),(620,563008233913565244),(624,1153045213557809297),(628,1135030809477693494),(630,138546787303478),(640,1576327495920828494),(648,1080932088410931287),(649,563012082942664791),(654,963870381587267632),(655,140752589668567),(657,67627347927078),(660,1130531065322324030),(661,34156176249234388490338350),(668,13429734148748914294828),(669,33853834109362689312129094),(670,110016271317446433922424869),(679,125908712800453),(680,9187559530271441608742),(681,68726322290741),(682,9445854494552758075478),(691,13503521126143398363182),(694,72846599139315178533879943),(695,123159732215959),(696,139104932995124),(697,131957436039342),(712,9445872500154771431545),(713,14942281582303938781205),(714,2150185509079053746882772503429124),(715,1139537163924217958),(723,67625804152854),(747,68725852823612),(752,1153045214363517087),(757,139103255052409),(767,56630687752233),(772,508966138433347621),(786,213856219611140),(788,216055242866692),(789,218254266122244),(792,222652312633348),(793,3318039),(795,302088200883787143912926838834),(796,55528894357545),(797,1139536064412590180),(800,32039854985043497118449708),(801,3219739),(806,3252517),(811,3252519),(812,454896551404675113),(813,14698610836),(814,1769972931565568044),(815,14646976032994075500562),(816,1783483730447679532),(818,1819512527466643500),(819,1842030525603495980),(824,309519165886864292477909024814),(826,3318085),(830,1783483732595425356),(831,224307217989731),(832,216060880781411),(833,3318097),(834,463926292795170823),(836,47831507435527),(837,3318109),(838,3318111),(850,1121528813467664529),(891,15089900570890291265540),(895,68726255394893),(897,454893802491289620),(905,8854941615169538023465),(908,62129319985239),(913,15101255876),(914,32040260853936718946353172),(952,262461424171356899304313880582),(958,32989040254996),(960,250093509938992619872183500836),(965,139103657795686),(972,68727664844845),(978,463918594536169494),(982,1459221259547115524),(988,56628540153892),(992,8188182583),(996,56631157776466),(998,6912925751),(999,8389378110),(1002,1071984270166614182),(1003,67077793439806),(1009,6308945939),(1011,34088551882774),(1012,60480052568134),(1013,8301953676907440758934),(1019,8389509182),(1021,8389378103),(1022,2875675),(1024,30240126828564),(1031,62129319952446),(1042,1085494519158989007),(1043,828762947891413043),(1044,131407076188334),(1046,8389361724),(1047,8389492796),(1049,3691397158),(1050,454896551270432809),(1056,32989040255012),(1057,4095641094161963606038),(1061,6912925715),(1066,8389492828),(1067,3691421734),(1068,1013430323353141390),(1070,8855464076159572877366),(1074,68727664943149),(1075,563017031214342189),(1076,68727060684848),(1077,5369282601),(1079,4698177577),(1080,4501510013224797978668),(1083,1040450275608289415),(1092,391851654649405462),(1097,68727060881502),(1100,117661570228358),(1102,30240126844950),(1103,14497234965),(1111,55528894308390),(1116,120409141010580),(1117,13503566162689428013134),(1120,123709487833238),(1122,3221561382),(1123,495452589698629654),(1126,67077793439838),(1134,5369266217),(1139,4095641104608263618604),(1143,62129320009798),(1144,62129655570480),(1148,563017031214735420),(1149,1139543212379906212),(1152,71937838568131166416920721),(1156,56631157776406),(1161,140754468732980),(1165,1085494519158849702),(1167,60480052453414),(1172,828762946816958503),(1177,7382425622),(1178,56631627538470),(1180,56630687858729),(1183,139104932864184),(1186,8264943077025687568447),(1188,8389484597),(1191,262474420308376188456381071364),(1195,139104060145843),(1199,139102919516319),(1202,4161200147),(1203,47833453936695),(1207,123709488234655),(1208,3221561380),(1209,11073355817),(1212,3691388975),(1214,7382458423),(1215,7584178256),(1218,16912310332),(1219,68727060865084),(1225,8187682863),(1230,8389361723),(1234,770107),(1235,56631627014151),(1240,55528558764037),(1241,9335174029560946368728),(1244,7932955736241568268447),(1261,4132548103554900541516),(1268,68723168157732),(1270,112712559526033),(1271,224853684822022),(1272,8892267488468435869836),(1280,16040042590),(1281,56628540227631),(1283,2150190451166623604740542028726276),(1286,68727664902197),(1288,6912958551),(1290,140752589668433),(1293,1153060609606951141),(1294,29140346839060),(1296,125908578574484),(1299,1139548160047677613),(1300,14698446996),(1306,118761685827734),(1308,55528894341140),(1310,283753167957860360),(1313,15101255828),(1320,3691397142),(1327,8191322758108935544991),(1338,1121528813937500376),(1340,9335137996365948010660),(1341,3691421718),(1348,68727060881470),(1352,4026982448),(1355,5838921781),(1356,1135039063399170237),(1358,62129789599785),(1359,68723033915428),(1362,11207630898),(1373,62129655382057),(1382,140754200363233),(1388,563012082607079492),(1392,423386197889835030),(1398,563000534513369133),(1405,62127776063527),(1406,15101255813),(1407,68727664771117),(1413,7382720599),(1414,60477300727830),(1415,32040039493016630860300332),(1421,30829305680793252013326340),(1422,32038674249289996760563716),(1427,262460819745340580137078677510),(1428,60478978646078),(1438,477432693832400972),(1439,67077793480783),(1440,5839142991),(1449,62126568210473),(1451,454892702644117512),(1452,68726725271643),(1460,1787976885586771972),(1462,37783101318059662709833774),(1463,7584178217),(1464,463901001410486280),(1476,29140078370836),(1492,8388993063),(1496,727939572700690847966047551493),(1504,1819512527668027438),(1517,47832447131668),(1520,1008906932516479108),(1523,67077793103919),(1526,51132458631176),(1531,1819522976518586421),(1549,1139543211977146513),(1551,1139543211977072799),(1559,67077793480751),(1561,8523224525002106986646),(1568,52894267924096489921495044),(1570,14966300727),(1575,1044962114592628775),(1580,9297983259302731743356),(1581,1135039063399039124),(1585,1153054010859258061),(1587,120407194763404),(1593,62129655382077),(1595,117661570228367),(1607,12617654405),(1608,69822698035184677478981780),(1613,4501469476429836681260),(1617,122105418752059091603234853),(1620,32038784961280735921094660),(1642,140754468757692),(1648,32040260732335680246677510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2694588 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1d403e8c67062d 0x196631820e80a7 0x443c1861b0aa9 0x172a03bc015009e) (w 0x7414e408183da 0x7611581210062 0x7600e807501e5 0x1282018c0530081)) (q (w 0x2a5c03b406580ca 0x286c2d98a788117 0x22e04587608147 0x13c052c14d1599) (w 0x534040808b0022 0x1d82040c011009e 0x13c040861b152e 0x14a045c01100ee))) (q (q (w 0x82400e8be101b2 0x22c0f686ef0da2 0x20430d8015029a 0x19200ac04f0022) (w 0xd741b7401d88b6 0x14e0088021002a 0x14c2ff8361009d 0x4403b8015038a)) (q (w 0x19600e86f280a7 0x13c01087950c36 0xcb401d40818022 0x14fc00886150c0a) (w 0x1fa200ac015009e 0xee13d89010aae 0x22e3c9801d0de1 0x1bbc368803b05fd)))) (q (q (q (w 0x7435286c08077 0x24d40c8803b08b6 0x13c30a80150116 0x2041b9801100a6) (w 0x9842cd401580ee 0x80c14085430106 0x1f242d782aa8077 0x1bc220831b0206)) (q (w 0x4400a83670636 0x5603b808106e6 0x1e5c25680890f45 0x440278373002a) (w 0x72008c08100ee 0x12c3d640158c36 0xa2c1258228803b 0x14e08182aa809f))) (q (q (w 0xc9457d8469044d 0xc4c093842512f2 0x215c21080b300a6 0x1e5c19c8a51152e) (w 0x1822037c28b0f36 0x940658a070442 0x9614588410556 0x180203bc21b0445)) (q (w 0x1f04311879f0ba6 0x25f401283110426 0x1e6c3cb85591406 0x44037828b0b82) (w 0x1a40228390804b 0xddc034839080df 0xde10480368103 0x17aa044c0fb0341))))) (q (q (q (q (w 0x22e0088037806e 0x21a40de82dd1401 0xcd41a587930cce 0x20bc4c3814110ce) (w 0xc6c41685d50346 0x1bbc368808b0f3e 0x1d842e087950c46 0x443cd8797004a)) (q (w 0x4401b879e8117 0x1a3423640378dde 0x224c5fb85d70696 0xdc18d8a890a26) (w 0x1e5c04586230da2 0x442e0879b0ec2 0x38419b4025804a 0x1e4c044876114f6))) (q (q (w 0x188c4b88b5702ce 0x1e5436886ef04e6 0x1e6c01280710b82 0x443cf85eb0086) (w 0x98c03085fc806f 0x442e081bb0c46 0x135c377801701ea 0x1e4c2f587610da2)) (q (w 0x443cb833d01ce 0x5e012879f006e 0x50446280470ee1 0x1c408582730636) (w 0x1e6c3cb85d510ce 0x68c49488c4806f 0x170407d826304e6 0x1e6c00885530ec2)))) (q (q (q (w 0x18c400e81ce80c3 0x17bc33282a70cea 0x184377401d80da 0x9a451e8be680c3) (w 0x741e98b3c8113 0xdc06680cb0206 0x39c030878307b6 0x2243cb837d10ce)) (q (w 0x76038879b0baa 0xf6c4258a1100d5 0x11fc37780590f06 0x224c3b0825f0662) (w 0x135c19e85591512 0x5c2ea8089003a 0x94038879b0f2e 0x762cb87b4802f))) (q (q (w 0xe4c1a481070fcd 0x1c8c06483590efa 0x1ba2012c0171486 0x7a451a848d01ea) (w 0x2bf41ac838d06da 0x5c22a80250e46 0xb344d28126804b 0x11fc0ea8833088e)) (q (w 0xa2c521849f0192 0x21dc069403788aa 0x290c4b786e900b3 0x941f98037046a) (w 0x290a012c01708aa 0x95c007403780b2 0x176c1054059822a 0x107c212804f064a)))))) (q (q (q (q (q (w 0x29ec259804712ca 0xa2c0b988330672 0x1f40ae40478f22 0xcfc07b80ad01a6) (w 0x9640868115016e 0x12fc069404f8412 0x45404280b702ba 0x13c2478489001e)) (q (w 0x11c3af820904b2 0x943c886ed0d9e 0xdb451a4025802e 0xd64085886f01be) (w 0x115452187230192 0x3840e3404780e2 0x16dc513406194f6 0x1ae61982e3065a))) (q (q (w 0x34c1b48c910429 0x1ac07b80ad0162 0x1bb436780610ebe 0x6443c580470c76) (w 0x25c44628b5702ce 0x1c42e0827304c6 0x4400b8323004a 0x59c03084ec80d7)) (q (w 0x94035827312e2 0x123436040258646 0x187422a81f10942 0x1ae2f380110b82) (w 0x117c2eb84e108f9 0x1bb4367868b08f6 0x2fdc0f3861d105a 0x170403585d50636)))) (q (q (q (w 0x5c01285e70022 0x9601285e702f6 0xfd41fb8211101d 0x1ae185833b084a) (w 0x22650e8113055d 0x224045c0c91485 0x7aa059c55900ee 0xce43e081e50bb6)) (q (w 0x30c26f40b78ab2 0xd243eb40bf89ba 0x2fc2d685a50556 0xc9c332868d016e) (w 0x1ac05bc5590886 0x1eb2045c0b30116 0x424318837711de 0x19d405b80cd0196))) (q (q (w 0x2ce2ac84430cca 0x16a4466847f009d 0x1dc04782710a3a 0x1e4437686cf0166) (w 0x156400b806b0116 0x1dc044404f804a 0x219c16280b280ef 0x13e012804f0baa)) (q (w 0x2261bb819b09c5 0x14f203bc55900ed 0x9cc54e88f107ee 0x18cc35780ef02a2) (w 0x1dc40fd86650cce 0xcf4038810b00ee 0x22e03585590112 0x9cc2218ca312e1))))) (q (q (q (q (w 0x22c06680cb0c62 0x942ac808900d6 0x25bc37a4025809e 0x943c4897f07e6) (w 0x31640ac4025802e 0x1eac02484af03a6 0xa242d484250e4a 0xd40d980db0556)) (q (w 0x216402c404f8022 0x323c0588c590126 0x138412c804f0622 0x1dbc30e86df0412) (w 0x7400b85c1152e 0x9402180350866 0x2ec4315404f8022 0x15415e40598cae))) (q (q (w 0x15cc019846f09ea 0x6441018083095e 0x23142708c330f56 0x9cc30e826300f2) (w 0x37c36f82091712 0x1c45ed810b0ede 0x10c00e8035009e 0x36c21980170b82)) (q (w 0x2c9a019c011004a 0xaac21281fb00ba 0x247c11f85ad0b4a 0x7741ed871900ee) (w 0x36c01987cd0ab2 0xe4a019c011004a 0x11ec58583ef0af2 0x19d434586610052)))) (q (q (q (w 0x252418d8bf70282 0xa3c29685270a5e 0x47413f82ab055e 0x1ea014c2830636) (w 0xca027c3970736 0x2162014c0250052 0xab462c813f18ee 0xce02484af03a6)) (q (w 0xfcc1fb82f70945 0x2aea02ec59500ab 0x1eac04380330772 0xf4c02a805d0726) (w 0x1b7c27081090206 0x2a5c30e82a10ede 0x10cc2e08043003a 0xa406580cd0192))) (q (q (w 0x5c01a83db01b6 0xac2019c011004a 0x8fc46389ef020a 0xcc1b9855903ba) (w 0xce01480cd004a 0x21c33e8b69071d 0x79c2c9882c80ab 0x1762ea831b17ee)) (q (w 0x1b5c058803f0c49 0x261402783110d22 0x32c066803500ba 0xa401980110bce) (w 0x60c3b14025804a 0x37c46040298eca 0x9400b8a7b0df2 0x1dac22a80368067))))))) (q (q (q (q (q (q (w 0x9400b87b10066 0x1e9c0a087248067 0xabc292815f0306 0xc6c3db87b1023a) (w 0xd600880430f8a 0x28343d384b7071d 0xa842d380690306 0x3b40af81571636)) (q (w 0x1ec407489e9113a 0x1edc02187c50636 0xd406580cd0192 0x94019878d0022) (w 0xab40ed8898806f 0x1b6c3d3828909c2 0x164c0ec853501fe 0x187437c83310776))) (q (q (w 0x17540d1882d105e 0x1f1418d87b10b82 0x443c687b70086 0x5c01a80370ed6) (w 0xd601280330f1a 0x27bc03686af03fd 0xde5ed81fd026a 0x14e407180590d55)) (q (w 0x47408580790776 0x1c4344827f1712 0xeec2c94037806e 0x20b4135882f03b2) (w 0x1c401b831b0346 0x1e3402187c5006a 0x943db80110066 0x1b6c09786f88067)))) (q (q (q (w 0xd601280170f1a 0x187437c848d0a3d 0x5c2e0878d006a 0x1fda00bc011004a) (w 0x3f447386410486 0xdcc0a38a110652 0x2bb416840358506 0x2cf402a85af00da)) (q (w 0xe7406680950dee 0x284419480350cfa 0x1f144258373028e 0x943db80170086) (w 0x7ca00bc0110066 0x57c368822b154a 0x960f1828b1002 0x1bbc2108c4106a1))) (q (q (w 0x1b4441983390f3e 0x9406480cd0196 0x5c2e0879505e6 0x963b080110516) (w 0x5c0e0818b0025 0xce17887908027 0x4c53d831100a5 0x5c01280330516)) (q (w 0xde4af805e8027 0x4c3af80190edd 0x14a2009c017004a 0x255c301827d128a) (w 0x257c1968547001e 0x2a437780fb005a 0x1e7c3ca81e30366 0x963c18013002e))))) (q (q (q (q (w 0xb1c2768019002d 0x3382009c013004a 0xfcc18880a700de 0x16842dc8cd506b2) (w 0x8b42b582d705b2 0x18643c282ff0476 0x78c0098791018e 0xc8c00b802505da)) (q (w 0x9654b876e8027 0x1f40418c590059 0x78c203822b0016 0x1e7c01286fd0dbe) (w 0x5c219801d0086 0x1e52009c0110026 0xdb448d403f85da 0xd640e7886f0322))) (q (q (w 0x14fc47d829302be 0x14640d2404f80e2 0x86c58e40598a2a 0x544066810305f6) (w 0x18e432c8b57032e 0x1d8445781690e06 0x4c02c80710f26 0x15bc413883480b3)) (q (w 0x2d5c0c88263069a 0x13c02c8793115e 0x4c03880170b82 0x442f5803f0022) (w 0x1b3c48086ec809f 0xbfc15282650ad6 0xcc3c2875f16ae 0x13c30c8047018e)))) (q (q (q (w 0x4c0388017007e 0x182023c79f007f 0x1efc3b7828b0932 0x13c16384e8809f) (w 0xfe009803f008e 0x21ba023c25b00c5 0x11341b6886b0762 0x24402a80d5001e)) (q (w 0x324065847f0906 0x96c08583d3008e 0x11e25980710aee 0x30cc14080830015) (w 0x1b7c203804701be 0x36c2e082630dfa 0x10c00b879f004a 0xfc219801d0026))) (q (q (w 0x16bc03340478022 0xd3403c8835019a 0x5a45ab815102ca 0x9416380470f56) (w 0x10c06d801300e2 0x154c009c03f0022 0xe3201fc761004b 0x168c25b836d07e6)) (q (w 0x61c54f82790266 0xb414485bb042e 0x14941dd80fb1372 0x283441683310dde) (w 0xc6c0d1833b066a 0x1e0c0f181b30c3e 0x15dc2e0803f0f2a 0x4c2ea85e7002e)))))) (q (q (q (q (q (w 0x2ea40e840478022 0xd12027c5d51326 0xcc417083bb0512 0xcd45068263105a) (w 0x1bbc07d831b0346 0x1c402785d50b82 0x5c2bb80130022 0xfe023803f0f06)) (q (w 0x1ba44b784070d95 0xfc012875f002e 0xb9c1f78254804b 0xaac3308289051e) (w 0xcc419a889f01fa 0x105422a81b30346 0xc6c0a082c7046a 0xe3a023c2c70546))) (q (q (w 0x12dc1f78ce1008a 0xabc3308133051e 0xeec0a080fd0556 0xc6c41685d5141a) (w 0x124056802c808b 0x21c2016c1e305d2 0x1a5c23d83990bae 0xb43c287990cce)) (q (w 0x1e1c37681a3066a 0x20b40a083bb008e 0xb1c151831b141a 0x175400b8577004a) (w 0x2d5a012c03f0026 0xeec19a81330696 0xc6c50681a3105a 0x94038826b009e)))) (q (q (q (w 0x4c2ea80170aee 0xb61418044804b 0x16bc1e98b41060d 0x164c0ec80ff0206) (w 0x25240d18335008a 0x283418d882d0776 0x5c2bb80250baa 0xe5419340138026)) (q (w 0xe3c1b884db07f2 0x1a341f780270726 0x2f043308a070d06 0x215c4b2821f0626) (w 0x280c19c88010efa 0x33a012c3230516 0x3bc00089a702ee 0x632683ef0216))) (q (q (w 0x1b443b081750ddd 0x13b40e08027802e 0xc002803f8622 0x199433086330002) (w 0xd3a000c013002e 0x9409e833b007e 0xe00980170aee 0x2002c3130171)) (q (w 0x15dc01283230006 0x60098005002e 0x58c04284270939 0x101c27085e1001e) (w 0x1bb436786191836 0x5c00087910f06 0xb840ef83168003 0x1bbc2b789b912be))))) (q (q (q (q (w 0xe3cf86d10ec2 0x5c001801909d9 0x18ea001c2ab0512 0xc3c88783018e) (w 0x28e450e834f0662 0x9400880010632 0x600b85770026 0x29442108ca900a5)) (q (w 0x3341458a030672 0xddc3d640038196 0x442002c6750c62 0x26942ee82fd08d6) (w 0x19a4321865d051a 0xfe2012c34f04ea 0xe3c3d6835b00ae 0x1a0c31883770102))) (q (q (w 0x64013403f8cea 0x3a00cc4ed002e 0x18642c88163183e 0x643c186ed0d9e) (w 0x44191800309da 0x5c00980010192 0x9401f81d88003 0x33418d82c50212)) (q (w 0x2ea00cc02d0196 0x1d84377810102c6 0x32452180170da2 0x6c42b68828804b) (w 0x10401780ad00e6 0xc0c115840700fa 0x1d7c36787850412 0x1e6401287830dda)))) (q (q (q (w 0x135c0018019042e 0x20bc29285d50bce 0x401680c90636 0x5c2bb80130646) (w 0xe021879e8003 0x6c200cc01b0edd 0x93462c80410fd6 0x2c041807d010a)) (q (w 0x1b7c104822b080e 0xc00c80430dfa 0x12543e68433006a 0xaea005c01106e6) (w 0x24241c783910906 0x284400581030212 0x41b984950aee 0xcf2000c013002e))) (q (q (w 0x183a005c19903de 0x231426d83270a02 0x2f041a4834d0d1a 0x2e241bb83710ee2) (w 0x1c40ca800b0546 0xaac2d680ce8023 0x8c3d6401b8ee2 0x21bc5e0834d0cea)) (q (w 0x65400d80790022 0x42c5c4800b0546 0x46000801300e2 0x253c33288af0009) (w 0x1606580cd00e2 0x11ac24287fd0221 0x177422182fd0ac6 0xc4c14689a5066a)))))))) (q (q (q (q (q (q (q (w 0x58413689708037 0x654151801b000a 0x4406580710016 0x276a002c0010026) (w 0x24e41d885771422 0xdcc24a886b0796 0x5c0098001000a 0x1754587802a8003)) (q (w 0x20b40a083350776 0x1e32002c1cb105e 0x120459e400b818e 0x203c21c81e48023) (w 0x22e44f6800e8027 0x41958602802f 0x78400082988037 0x209416b81d70a9e))) (q (q (w 0x8e00084af0352 0x43cf82db0f21 0x1f341a3801c804b 0x9419c84330392) (w 0x740e9814a804f 0x10cc01387c509aa 0x52a013c02501d2 0xb1c01282df09ee)) (q (w 0x12c091402b804e 0x2594167855f05f6 0x24cc54883d312ce 0x9cc00f80e90672) (w 0x9c01587c5003f 0x62013c0250f7e 0x942198027000e 0x16cc00d40258002)))) (q (q (q (w 0x60429f81c914f2 0x188c489401b8002 0x170416d80278002 0x9400d802b8002) (w 0x6b4039804c8037 0xef2016c001045a 0x72453c845d0b72 0x170400d818100a2)) (q (w 0x416380250086 0xef42de82c2806b 0xfe00080ab0656 0x126c127809d0169) (w 0x7dc058803f04b2 0x2ac19583e106a2 0x4021878d0d9e 0x10c0c086ed0f06))) (q (q (w 0x6c01280350002 0x116195840a806b 0x9400d80350032 0x7d420e401b8002) (w 0x416385c1006b 0x105c1e18040808f 0x10541b4835514be 0x1260008297049a)) (q (w 0x1d84003c001000d 0x6c0a98047009b 0xac0124047804a 0xb1c01a402b808e) (w 0x942e0801b008f 0x25cc161404f8002 0xa5c00080ab0656 0x2c139804f0032))))) (q (q (q (q (w 0x10c00d802b0f06 0x672005c001004a 0x1f1a00dc00102aa 0xae005802586ce) (w 0xf82027c4570035 0xb6c3ce40518002 0x13e000800b009e 0x402780470055)) (q (w 0x94402486fa808f 0x1db414b80ab08a2 0x11e000800b008e 0x105402384570779) (w 0x1143b640478002 0x18640e480a2808b 0x112024c0010302 0x1243e187b3096a))) (q (q (w 0x96404d40458002 0x91409680170602 0x4195803f03ee 0x108c37d86dd0156) (w 0x11425781d304ee 0x11c3c7879d0092 0x40c0800b0f8e 0x1f1c0038034807f)) (q (w 0x2e000800b007e 0xfac49f82b708a5 0x55420e40358002 0xfe000802b0016) (w 0xaa2022c0010ae1 0xf7c5f083050682 0x1d84377829705d6 0x8401f87950bfe)))) (q (q (q (w 0x2c01a80470072 0x1f02005c0010056 0xb6c3ca402b8ab2 0xa240af82c2806b) (w 0x13240c98833039a 0xad418883150482 0x1fdc28b85ff0396 0xe600083390baa)) (q (w 0xa4416584370c6d 0xfe24085d50ce2 0x74c0c182f509a1 0x40c0800b0bce) (w 0xda403a803c808f 0xec0f0802d0082 0x60405583c30642 0xb0201dc0010392))) (q (q (w 0x1b4201ec29b01a2 0x179c30f86ef0076 0x1e0c3cd84d70016 0x1e54011879a8077) (w 0x5f2011c7830076 0xf0411286ef0312 0x74c0c1804704ee 0x6041098795095e)) (q (w 0x1e0c00085770016 0x52c3ca40238046 0x8c3cd81c90f9a 0x15840f3803e8077) (w 0x1f3414283390ff6 0x288400783c90baa 0x1e5c25980ab0cb6 0x10cc22e80010016)))))) (q (q (q (q (q (w 0x812007c03b0046 0x149402d8b59018a 0x343678407005e 0x179c16d80ab0642) (w 0xb143fd83230302 0x17543e085630aae 0xb0a006c0010016 0xb24011c2890156)) (q (w 0xc4418a84c9048e 0xc8c0c0800d0396 0x1f041eb8339056a 0x400587fb0baa) (w 0x3416d878c801b 0x6d2006c00f0002 0xb3c28b829106ea 0x1f045288889056a))) (q (q (w 0x3a42ea87cd0672 0x36006800b001f 0x19fc20980230b61 0xc4418a80c50402) (w 0x2194544896517ce 0xc8c19c83330ff6 0x2c0c084b30baa 0x11c62d40238002)) (q (w 0x2c2f384af0306 0xbe00080ab0302 0x34005800f0045 0x8e000803c801b) (w 0x17b201dc0e90f49 0x16a414885ef050e 0x99c1a5834d0592 0x6643dc8b710432)))) (q (q (q (w 0xd43c3403d80e2 0x231201ac001007a 0xc541a684c90326 0x8dc3e082d5056a) (w 0x1c42ea83230672 0x2c259803509ae 0x410e8a90806b 0xd4139897102be)) (q (w 0xd600682c703ea 0x2f6c06480a10071 0x2dbc00f40398016 0x3401a80398072) (w 0x2cf405e8bec801b 0xed405e88dc806b 0x175442a8aff0276 0xfe5b68aba807b))) (q (q (w 0x1d7a023c00d0ec1 0x34023800105b6 0xc443ea82c28093 0x78441781af0ad6) (w 0x1d9401482e90a4a 0x2ac190800b0966 0xa600081c90302 0x28441b983290a75)) (q (w 0x1d9c259876b0052 0xbc3b240298016 0x28401485770a26 0x4055800b0ece) (w 0xf2014c00d0092 0xbe2ea8071006a 0x2bfc3408295034d 0x269445d88710d62))))) (q (q (q (q (w 0xbc50884810fc6 0x1d9c25985d50142 0x42bb80ab0016 0x11641bc80ae805f) (w 0x25c4270815f089e 0x9cc0fa861d0dd2 0x2ac00580290bce 0x4006876b008e)) (q (w 0x124014802f0d96 0xef2006c007001a 0xa622b8001082a 0x6c006402f801a) (w 0x140c53a87828037 0x6c0cc8551001a 0x8401787870ebe 0x2a642674035801a))) (q (q (w 0x179c26083b706c6 0xd2005c0010016 0xbe006802f0372 0x2ac11c802d0015) (w 0x60401180410da2 0x340aa81b7088a 0x604137845b0002 0x340aa81b70036)) (q (w 0x41de400b8002 0x2c01c802e8037 0x1ba400a87608047 0x1d82016c00d0046) (w 0x1d94016876b0132 0x34010800b0046 0x148a005c007005e 0x362ac802b0332)))) (q (q (q (w 0xafa011c0010581 0x4161402b8002 0xbe00080aa805b 0x35a01ac001056d) (w 0x414b40398002 0x106000832a807b 0xf0a023c0010471 0x432f40498002)) (q (w 0x14e00083d8809f 0xb6a02ac0010491 0x408f40578002 0x16e000845880b3) (w 0x23202ec0010839 0x4175405f8002 0x18e00080dc80c3 0x5fa033c00102a9))) (q (q (w 0x412940698002 0x1b6000817880d7 0xc7a037c001015d 0xc7417c40018002) (w 0x72c3e787f7062a 0x176c230861080e3 0x1de19c809e80eb 0x1cc0a18119062d)) (q (w 0x14a039c0f90126 0xc2020c00b0082 0xc6024802f00e6 0xc426c834d053d) (w 0x1fec3fb847f07ae 0x1043cf85d50f32 0xce420a89650da2 0x1d843c1879b0f2e))))))) (q (q (q (q (q (q (w 0xc600586ef0f26 0x8e01c80690045 0x14a018c0070061 0x1e7c2ea88f90622) (w 0x1e4c3c18415004e 0x9e00580310aee 0x9a018c06d03c1 0xb92013c7830052)) (q (w 0xa603581ab0686 0x1eaa01cc5110f85 0x10600587a90c76 0x1e72024c57700b1) (w 0x1e7c0138003008a 0x1e743cf80490f36 0xe00580270006 0x24cc4448843040d))) (q (q (w 0x12607480458672 0x16600580270f26 0x26c42d8840f0f01 0x13e318804f02d6) (w 0x16600180590099 0x2f456c85ad14a1 0x3a41e982fb0ce2 0x30bc4c38b3f0f2e)) (q (w 0x1e4c02c80270a4e 0x13400580030baa 0xc01b86f08007 0x1eac00587a70f0a) (w 0x17fc3b140278016 0x24fc3d0806100ce 0x9c21980410042 0x9e00580030f56)))) (q (q (q (w 0x1e1201bc0570005 0x136005800300ae 0x91c26d82910991 0xad41678a510906) (w 0x3a43fd89670f82 0x9c02685d50672 0x82403f8028804f 0x8e01e802300aa)) (q (w 0x2c01380070ec5 0xdc0198002804f 0xb41af842a8053 0x16c433282890c62) (w 0x119c072899d0622 0x1dc0cf80750bae 0x1f3c25582c5074e 0xad44b28789005e))) (q (q (w 0xce01385d50672 0x45c367808303c1 0x8ec188805f025a 0xbc19c80710396) (w 0xa401987890dda 0x1ac0114029806e 0xa4003875e8067 0xdc3c64029806e)) (q (w 0x11437440298052 0xf6014811b004e 0xa401e80430df9 0x740f1814a807b) (w 0x2c34167896709b6 0x10cc00c80e90672 0x9c0248028803b 0x284409b8c9a8087))))) (q (q (q (q (w 0x1e6401483a7058a 0xc2022c0270baa 0x16e408b802d05ae 0xc44029812d0b7a) (w 0x28402280050eca 0x17543cc8029005e 0x10c0058767004e 0xf4014801d0063)) (q (w 0x1c00e404580d6 0x1c01e401d8052 0xf40118031007b 0x14200ec045003a) (w 0xec01440318c32 0x313c3fb403b8672 0x1ecc0f18889059e 0xee19c80e90076))) (q (q (w 0xc01480310f8e 0xf600e806b0eda 0xec00180310049 0xaa018c029003a) (w 0x1bea01dc311005e 0xf4018876d0046 0x5c4314401d803a 0x159c26486b10a6e)) (q (w 0x91c2d682910272 0xf4c16783d10096 0x259c4998ae114a2 0x3a42ff833912ca) (w 0x9c21980070032 0x1f8c02740238052 0x12ac1d38147161e 0x198401485d5004e)))) (q (q (q (w 0x444ce40318cca 0xe9c0a38031134a 0x17543cc8685058a 0x10c3b38029004e) (w 0xc62de80528023 0xbc00283110056 0x9c01485d50f32 0x7d4008800b0ece)) (q (w 0x8c002c043000e 0x8bc0c64011803a 0xbc0988001005a 0x4437d40018016) (w 0x11c01880548047 0x63403740278016 0x27c4092808506d6 0x9c101820d012e))) (q (q (w 0x2c01786dd080e 0x7400181f50046 0x16f400040118022 0x4600380108003) (w 0xc008861b0149 0x842ff8064803b 0x1ba2011c0030c36 0x440148023002a)) (q (w 0x61200ac01d0006 0x54008800300c2 0x1be4019876a8023 0xa401c80050086) (w 0xd411e40058022 0x1422d89b2802b 0x7600580110006 0x1401087130f61)))))) (q (q (q (q (q (w 0x127a011c0290022 0x10c4031830f188a 0x116c0118067005e 0x14001801d021e) (w 0x1c3b540058016 0x34002c011000a 0x460058172801b 0x2c3b1800d0f41)) (q (w 0xc0088790801b 0x1bfc6394011806e 0x157c18a831d0c82 0x215441784610ac2) (w 0xce43c487cf0fee 0x1e1400280110a4e 0xdc3af800b006e 0xce40094011800e))) (q (q (w 0x142ac80111266 0x6600380188027 0x4e00884330026 0x44002855f1651) (w 0x2c6c2958170803b 0x15842d68291024e 0x24cc52882cf0096 0x36c074896707a6)) (q (w 0x1400e80eb0026 0x170400884330082 0x4406d801f0672 0x442198019000a) (w 0x4c00780108027 0xc5450a803e801f 0x158423f848116a6 0x9cc3fb87cf10d2)))) (q (q (q (w 0x440018339001e 0x179c00285770c3a 0x5a007c5c10026 0xbc37486cb09c2) (w 0x3c42e882f0622 0x142bb861d0006 0x2c2e080130bce 0x84006400f800e)) (q (w 0x36005800f0f52 0x19c49f8a89021d 0x8419c87a1001a 0x1400187a90ec6) (w 0x1db2006c00b001e 0x44219806702e6 0x1740058003001e 0x28a4004836a8023))) (q (q (w 0x138425181150806 0x1bec3fd86dd08fe 0x3c2bb8003005e 0x1db430e800b000a) (w 0x942bb80670013 0x4e002800f0022 0x4401285770011 0x130a004c005001e)) (q (w 0x10c402d835902be 0x116c002802f0036 0x9400980090006 0x26006800f0022) (w 0x116c23a86170029 0xc002857703ea 0x46004805d0016 0x261c00d83110001))))) (q (w 0x116c0078025000a 0x24008800d0006 0xc44018803a8003 0x9400081f5130e) (w 0x1400680090022 0x3800b001e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h52 h58 h59 h63 h64 h78 h96 h100 h106 h110 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2694588 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 (R Z1059 u5 5) 21),Z2051,(R (R Z3207 u110 110) u122 122)⟩,⟨Z286,Z1224,(R u63 Z2394 63),Z3668⟩,⟨(R Z562 u76 76),(R u85 Z1478 85),Z2682,Z3982⟩,⟨Z924,Z1810,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4100⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1083 21),(R u106 Z2145 106),(R (R Z3314 u96 96) u127 127)⟩,⟨Z346,Z1288,(R (R Z2484 u80 80) u110 110),Z3757⟩,⟨(R u78 Z702 78),(R u78 Z1532 78),(R u101 (R u85 Z2745 85) 101),Z4007⟩,⟨Z957,(R u101 Z1890 101),Z2910,Z4141⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1133 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3428⟩,⟨(R u65 Z434 65),(R Z1338 u122 122),(R (R Z2566 u58 58) u178 178),(R (R Z3897 u8 8) u15 15)⟩,⟨(R Z771 u80 80),Z1591,Z2791,Z4030⟩,⟨Z984,(R u101 Z1937 101),Z3052,Z4159⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1171 85),(R u37 Z2278 37),Z3521⟩,⟨(R u12 Z515 12),(R Z1390 u123 123),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3961 u15 15)⟩,⟨Z894,(R (R Z1737 u33 33) u42 42),(R u63 Z2815 63),(R Z4056 u48 48)⟩,⟨Z1026,(R u101 Z1987 101),(R u121 Z3138 121),Z1026⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1064 85),(R Z2058 u100 100),(R u63 Z3227 63)⟩,⟨(R u78 Z291 78),Z1235,Z2412,Z3691⟩,⟨(R u16 (R u12 Z576 12) 16),(R u85 Z1488 85),Z2691,Z3986⟩,⟨Z929,(R Z1814 u100 100),Z2888,Z4127⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1105 85),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3319⟩,⟨(R Z352 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2488,Z3810⟩,⟨(R (R u78 Z718 78) u80 80),Z1544,Z2765,Z4012⟩,⟨Z962,(R u101 Z1896 101),(R u57 Z2925 57),Z4145⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1143 21),Z2214,Z3447⟩,⟨Z459,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2583,(R Z3901 u8 8)⟩,⟨(R Z775 u80 80),(R u32 (R u16 Z1609 16) 32),Z2796,Z4037⟩,⟨Z992,Z1958,(R (R Z3099 u122 122) u123 123),Z992⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1189,(R u37 Z2290 37),Z3546⟩,⟨(R u12 Z522 12),Z1422,Z2630,(R Z3965 u15 15)⟩,⟨Z898,(R u106 Z1758 106),Z2838,Z4060⟩,⟨Z1030,(R u101 Z1997 101),Z3166,Z1030⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1069 85),(R u57 Z2080 57),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z324 u5 5) u8 8) u15 15),(R u57 Z1248 57),Z2421,Z3742⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1500,(R Z2699 u100 100),Z3998⟩,⟨Z936,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2897,Z4131⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1109 85),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3325⟩,⟨Z402,Z1315,Z2537,Z3820⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z1553,Z2769,Z4018⟩,⟨Z970,(R u37 Z1906 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4150⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),(R Z2221 u123 123),Z3496⟩,⟨(R u78 Z491 78),Z1368,(R Z2591 u122 122),(R (R Z3909 u8 8) u48 48)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2802,Z4043⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R Z3104 u122 122),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u32 Z1197 32),(R u101 Z2316 101),Z3632⟩,⟨Z550,(R (R Z1441 u76 76) u96 96),(R Z2644 u123 123),(R Z3973 u15 15)⟩,⟨Z902,(R u36 Z1771 36),(R Z2853 u127 127),Z4084⟩,⟨Z1036,Z2009,(R (R Z3182 u64 64) u190 190),Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1077 21),(R u121 (R u106 Z2100 106) 121),Z3304⟩,⟨Z335,(R u121 Z1268 121),Z2469,Z3752⟩,⟨(R u78 Z648 78),(R u32 Z1511 32),(R u37 (R u21 Z2719 21) 37),Z4002⟩,⟨Z945,(R u37 Z1879 37),Z2904,(R Z4136 u48 48)⟩⟩,⟨⟨(R u65 Z70 65),Z1128,Z2188,Z3385⟩,⟨Z406,Z1328,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3825⟩,⟨Z764,(R u63 (R u32 Z1560 32) 63),Z2776,Z4026⟩,⟨Z980,(R u37 Z1911 37),(R u121 Z2942 121),Z4155⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1167 85),Z2255,Z3505⟩,⟨(R u106 (R u78 Z503 78) 106),Z1373,Z2610,(R Z3913 u8 8)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,(R u63 Z2811 63),Z4047⟩,⟨Z1020,(R u37 Z1974 37),(R u57 Z3112 57),Z1020⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1215,(R (R Z2350 u42 42) u48 48),Z3661⟩,⟨Z556,(R u21 Z1449 21),Z2675,(R Z3977 u15 15)⟩,⟨Z920,Z1782,Z2862,Z4093⟩,⟨Z1040,(R (R Z2035 u8 8) u48 48),Z3193,Z1040⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1060 85),Z2052,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u78 Z287 78),Z1227,(R u63 Z2399 63),Z3670⟩,⟨(R u16 (R u12 Z566 12) 16),(R u85 Z1481 85),Z2684,Z3983⟩,⟨Z925,Z1811,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4124 u48 48)⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1085 21),(R u106 Z2147 106),(R (R Z3315 u96 96) u127 127)⟩,⟨(R Z348 u69 69),Z1293,(R (R Z2485 u80 80) u110 110),Z3767⟩,⟨(R u78 Z703 78),Z1533,(R u101 (R u85 Z2746 85) 101),Z4008⟩,⟨Z958,(R u101 Z1891 101),Z2911,Z4142⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1140 21),Z2201,Z3443⟩,⟨(R u65 Z440 65),(R Z1339 u122 122),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3898 u8 8)⟩,⟨(R Z772 u80 80),Z1596,Z2792,Z4031⟩,⟨Z985,(R u101 Z1938 101),Z3096,Z4162⟩⟩,⟨⟨Z139,Z1180,(R u37 Z2281 37),Z3522⟩,⟨(R u12 Z516 12),(R Z1391 u123 123),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3962 u15 15)⟩,⟨Z895,(R u106 Z1755 106),(R u63 Z2823 63),Z4057⟩,⟨Z1027,(R u101 Z1988 101),(R u121 Z3150 121),Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1065 85),(R Z2060 u100 100),(R u63 Z3231 63)⟩,⟨(R u78 Z293 78),(R u57 Z1239 57),Z2413,Z3694⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u85 Z1490 85),(R Z2696 u100 100),Z3990⟩,⟨Z930,(R u36 Z1825 36),Z2889,Z4128⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1106 85),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3321⟩,⟨Z391,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3813⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R u78 Z1545 78),Z2766,Z4013⟩,⟨Z967,(R u101 Z1898 101),(R u57 Z2926 57),Z4146⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1144 21),(R Z2217 u123 123),Z3488⟩,⟨(R u12 Z462 12),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2586,(R Z3902 u8 8)⟩,⟨Z776,(R u32 (R u16 Z1614 16) 32),Z2797,Z4040⟩,⟨Z995,(R u37 Z1959 37),(R (R Z3100 u122 122) u123 123),Z995⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1191 32),(R u37 Z2291 37),Z3555⟩,⟨Z528,Z1424,Z2639,(R Z3968 u15 15)⟩,⟨Z899,(R Z1761 u100 100),Z2839,Z4061⟩,⟨Z1032,(R u101 Z1998 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1073 85),(R (R Z2086 u33 33) u42 42),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z331,(R u57 Z1251 57),Z2426,Z3746⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u32 Z1501 32),Z2700,(R Z3999 u48 48)⟩,⟨Z941,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2901,(R Z4133 u48 48)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1110 85),Z2170,Z3326⟩,⟨(R Z403 u80 80),Z1317,Z2541,Z3821⟩,⟨Z761,(R u32 Z1554 32),Z2770,Z4021⟩,⟨Z971,(R u37 Z1907 37),(R u121 Z2939 121),Z4151⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1158 85),(R Z2222 u123 123),Z3498⟩,⟨(R u106 (R u78 Z492 78) 106),Z1369,(R Z2592 u122 122),(R Z3910 u8 8)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),Z2803,Z4044⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z3105,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z173,(R u32 Z1200 32),(R u101 Z2317 101),Z3635⟩,⟨Z551,(R (R Z1443 u76 76) u96 96),(R Z2645 u123 123),(R Z3974 u15 15)⟩,⟨Z903,(R u36 Z1773 36),(R Z2856 u127 127),(R Z4086 u48 48)⟩,⟨Z1037,Z2011,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1037⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1078 21),(R u121 Z2102 121),Z3307⟩,⟨Z336,(R u121 Z1271 121),Z2478,Z3753⟩,⟨(R u78 Z651 78),(R u32 Z1513 32),(R u37 (R u21 Z2720 21) 37),Z4003⟩,⟨Z946,(R u37 Z1885 37),Z2907,(R Z4137 u48 48)⟩⟩,⟨⟨(R u65 Z71 65),Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3390⟩,⟨(R u1 Z408 1),Z1331,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3854⟩,⟨Z765,(R u63 (R u32 Z1562 32) 63),Z2777,Z4027⟩,⟨Z981,(R u37 Z1913 37),(R u121 Z2943 121),Z4156⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1168 85),(R u106 Z2261 106),Z3506⟩,⟨(R u106 (R u78 Z504 78) 106),Z1375,Z2613,(R Z3914 u8 8)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1724 36),Z2812,Z4048⟩,⟨Z1021,(R Z1983 u167 167),(R u63 (R u57 Z3117 57) 63),Z1021⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1218,(R (R (R Z2351 u14 14) u42 42) u48 48),Z3663⟩,⟨Z557,(R u21 Z1452 21),Z2677,(R Z3978 u15 15)⟩,⟨Z921,Z1785,Z2863,Z4094⟩,⟨Z1041,Z2045,Z3199,Z1041⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1061 85),Z2053,(R (R Z3210 u110 110) u122 122)⟩,⟨(R u78 Z288 78),(R Z1230 u96 96),(R (R Z2404 u15 15) u48 48),Z3689⟩,⟨(R u12 Z567 12),(R u85 Z1482 85),Z2686,Z3984⟩,⟨Z926,(R Z1812 u100 100),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4125⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1103 85),(R u106 Z2152 106),Z3317⟩,⟨(R Z349 u69 69),Z1296,(R Z2486 u80 80),Z3773⟩,⟨(R u78 Z705 78),(R u78 Z1536 78),Z2753,Z4009⟩,⟨Z959,(R u101 Z1894 101),(R u57 Z2923 57),Z4143⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1141 21),Z2205,Z3445⟩,⟨(R u65 Z443 65),(R Z1340 u122 122),Z2579,(R Z3899 u8 8)⟩,⟨(R Z773 u80 80),(R (R Z1601 u96 96) u127 127),Z2793,Z4032⟩,⟨Z989,(R u101 Z1941 101),Z3097,Z4163⟩⟩,⟨⟨Z141,Z1182,(R u37 Z2284 37),Z3524⟩,⟨(R u12 Z520 12),(R Z1392 u123 123),Z2623,(R Z3963 u15 15)⟩,⟨Z896,(R u106 Z1756 106),(R u63 Z2824 63),Z4058⟩,⟨Z1028,(R u101 Z1995 101),(R Z3155 u127 127),Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1066 85),Z2064,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z296 u69 69),(R u57 Z1242 57),Z2415,Z3701⟩,⟨Z618,(R u85 Z1493 85),(R Z2697 u100 100),Z3992⟩,⟨Z932,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2894,Z4129⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1107 85),(R (R u106 Z2167 106) u122 122),Z3322⟩,⟨(R Z400 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2511 u33 33),Z3816⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R u78 Z1546 78),Z2767,Z4014⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z4148⟩⟩,⟨⟨(R Z113 u131 131),(R Z1154 u151 151),(R Z2219 u123 123),Z3491⟩,⟨(R u12 Z473 12),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2588 u122 122),(R Z3905 u8 8)⟩,⟨Z830,(R u32 (R u16 Z1620 16) 32),Z2798,(R Z4041 u48 48)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R (R Z3101 u122 122) u123 123),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1193 32),(R Z2299 u173 173),Z3557⟩,⟨Z532,Z1429,(R Z2641 u123 123),(R Z3971 u15 15)⟩,⟨Z900,Z1765,Z2842,Z4062⟩,⟨Z1033,(R u101 Z1999 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1033⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 (R Z1075 u69 69) 85),(R u121 (R u106 Z2093 106) 121),Z3301⟩,⟨Z332,Z1256,(R Z2429 u127 127),Z3747⟩,⟨(R u78 Z645 78),(R u32 Z1504 32),(R u37 (R u21 Z2710 21) 37),(R Z4000 u48 48)⟩,⟨Z943,(R u37 Z1875 37),Z2902,(R Z4134 u48 48)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1111 85),Z2181,Z3327⟩,⟨(R Z404 u80 80),Z1325,Z2547,Z3823⟩,⟨Z762,(R u63 (R u32 Z1557 32) 63),Z2771,Z4024⟩,⟨Z972,(R u37 Z1908 37),(R u121 Z2940 121),Z4152⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1159 85),(R u106 Z2250 106),Z3500⟩,⟨(R u106 Z495 106),Z1370,(R Z2593 u122 122),(R Z3911 u8 8)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),Z2804,Z4045⟩,⟨Z1016,(R u37 Z1971 37),(R u63 (R u57 Z3106 57) 63),Z1016⟩⟩,⟨⟨Z179,(R Z1205 u8 8),(R u101 Z2322 101),Z3639⟩,⟨Z554,(R (R Z1445 u76 76) u96 96),(R Z2646 u123 123),(R Z3975 u15 15)⟩,⟨Z904,(R u36 Z1774 36),(R Z2858 u127 127),Z4088⟩,⟨Z1038,(R u36 Z2017 36),Z3186,Z1038⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1080 21),(R u121 Z2106 121),(R (R Z3312 u96 96) u127 127)⟩,⟨Z343,(R u121 Z1274 121),(R Z2482 u110 110),Z3755⟩,⟨Z656,(R u32 Z1515 32),(R u101 (R u85 Z2736 85) 101),Z4004⟩,⟨Z954,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2908,(R Z4138 u48 48)⟩⟩,⟨⟨Z87,(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3417⟩,⟨(R u1 Z414 1),(R Z1336 u122 122),(R (R Z2564 u52 52) u178 178),Z3866⟩,⟨Z766,(R u63 Z1566 63),Z2778,Z4028⟩,⟨Z982,(R u101 Z1932 101),(R u121 Z2944 121),Z4157⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1169 85),(R (R Z2274 u76 76) u100 100),Z3517⟩,⟨(R u106 Z505 106),Z1384,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3915 u8 8)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1725 36),Z2813,Z4052⟩,⟨Z1022,(R u101 Z1985 101),(R u63 (R u57 Z3118 57) 63),Z1022⟩⟩,⟨⟨(R u78 Z284 78),Z1220,(R (R (R Z2355 u14 14) u42 42) u48 48),Z3665⟩,⟨Z558,(R Z1470 u157 157),Z2678,(R Z3979 u15 15)⟩,⟨Z922,Z1808,Z2869,Z4096⟩,⟨(R u21 Z1044 21),Z2046,(R (R Z3205 u110 110) u122 122),(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1062 85),Z2057,(R u63 Z3225 63)⟩,⟨(R u78 Z290 78),(R Z1232 u96 96),Z2409,Z3690⟩,⟨(R u16 (R u12 Z570 12) 16),(R u85 Z1487 85),Z2688,Z3985⟩,⟨Z927,(R Z1813 u100 100),Z2887,Z4126⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1104 85),(R u106 Z2158 106),Z3318⟩,⟨(R Z350 u69 69),Z1305,(R (R Z2487 u80 80) u110 110),Z3774⟩,⟨(R u78 Z714 78),(R u78 Z1543 78),Z2764,Z4010⟩,⟨Z960,(R u101 Z1895 101),(R u57 Z2924 57),Z4144⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1142 21),Z2207,Z3446⟩,⟨Z455,Z1341,Z2580,(R Z3900 u8 8)⟩,⟨(R Z774 u80 80),(R (R Z1603 u96 96) u127 127),Z2794,Z4034⟩,⟨Z990,(R Z1957 u110 110),Z3098,Z4165⟩⟩,⟨⟨(R u12 Z149 12),(R u32 Z1187 32),(R u37 Z2287 37),Z3525⟩,⟨(R u12 Z521 12),(R Z1393 u123 123),Z2626,(R Z3964 u15 15)⟩,⟨Z897,Z1757,Z2829,Z4059⟩,⟨Z1029,(R u101 Z1996 101),Z3158,Z1029⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1068 85),(R u57 Z2076 57),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z322 u5 5) u8 8) u15 15),(R u57 Z1245 57),Z2417,Z3703⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1496,(R Z2698 u100 100),Z3997⟩,⟨Z934,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2895,Z4130⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1108 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3323⟩,⟨(R Z401 u80 80),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2516 121),Z3817⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R Z1548 u96 96),Z2768,Z4017⟩,⟨Z969,Z1905,(R u57 Z2928 57),Z4149⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1156 85),(R Z2220 u123 123),Z3495⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2589 u122 122),(R Z3908 u8 8)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2799,Z4042⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R (R Z3102 u122 122) u123 123),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1195,(R u101 Z2313 101),Z3613⟩,⟨(R Z538 u15 15),Z1435,(R Z2642 u123 123),(R (R Z3972 u15 15) u48 48)⟩,⟨Z901,(R u36 Z1770 36),Z2851,Z4063⟩,⟨Z1035,(R u101 Z2000 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1035⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1076,(R u121 (R u106 Z2096 106) 121),Z3302⟩,⟨Z334,(R u121 Z1265 121),Z2467,Z3749⟩,⟨(R u78 Z647 78),Z1507,(R u37 (R u21 Z2716 21) 37),Z4001⟩,⟨Z944,(R u37 Z1876 37),Z2903,(R Z4135 u48 48)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1112 85),Z2183,Z3328⟩,⟨(R Z405 u80 80),Z1326,Z2560,Z3824⟩,⟨Z763,(R u32 Z1558 32),Z2772,(R Z4025 u48 48)⟩,⟨Z979,(R u37 Z1910 37),(R u121 Z2941 121),Z4154⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1166 85),(R u106 Z2252 106),Z3501⟩,⟨(R u78 Z502 78),Z1372,Z2594,(R Z3912 u8 8)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),Z2806,Z4046⟩,⟨Z1017,(R u37 Z1972 37),(R u57 Z3111 57),Z1017⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1214,(R Z2325 u110 110),Z3641⟩,⟨Z555,(R (R Z1446 u76 76) u96 96),Z2674,(R Z3976 u15 15)⟩,⟨Z906,(R u36 Z1775 36),Z2859,Z4090⟩,⟨Z1039,(R u36 Z2023 36),Z3188,Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1081 21),(R u121 Z2109 121),(R (R Z3313 u96 96) u127 127)⟩,⟨Z344,(R u121 Z1277 121),(R (R Z2483 u80 80) u110 110),Z3756⟩,⟨(R Z670 u69 69),Z1518,(R u101 (R u85 Z2742 85) 101),Z4006⟩,⟨Z956,(R u101 Z1889 101),Z2909,(R Z4139 u48 48)⟩⟩,⟨⟨Z88,(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3420⟩,⟨(R Z429 u137 137),(R Z1337 u122 122),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3868⟩,⟨Z770,(R u63 Z1571 63),Z2790,Z4029⟩,⟨Z983,(R u101 Z1934 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4158⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1170 85),Z2276,Z3519⟩,⟨Z512,(R Z1389 u123 123),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3916 u8 8)⟩,⟨Z883,(R u36 Z1728 36),(R u63 Z2814 63),Z4055⟩,⟨Z1023,(R u101 Z1986 101),(R u121 Z3137 121),Z1023⟩⟩,⟨⟨Z285,Z1221,Z2382,Z3666⟩,⟨(R Z560 u76 76),(R u85 Z1475 85),Z2680,Z3981⟩,⟨Z923,Z1809,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4098⟩,⟨(R u21 Z1046 21),Z2047,(R Z3206 u122 122),(R u21 Z1046 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
