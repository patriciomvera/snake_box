import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2613086 : Store4 := (node (node (node (node (node (lf 57349) (lf 3557187603) (lf 53332690001999) (lf 3539313)) (node (lf 11745222791) (lf 16980091053) (lf 24696946768) (lf 14362001443)) (node (lf 1794203) (lf 1794255) (lf 141304224751809) (lf 2031811)) (node (lf 97318121824393) (lf 1531274456545656852) (lf 3506487) (lf 97318121824393))) (node (node (lf 11074084997) (lf 103366241173668) (lf 53332690051105) (lf 3408255)) (node (lf 46730922074131) (lf 141300197728433) (lf 2023603) (lf 116559507521576)) (node (lf 122058542629006) (lf 13758931085) (lf 3482023) (lf 16644833376)) (node (lf 1417261) (lf 1108007568621101266) (lf 3539273) (lf 1417261))) (node (node (lf 13355835527) (lf 135252682399910) (lf 15906414757) (lf 9664552976)) (node (lf 117110136316053) (lf 5704884293) (lf 140754200477912) (lf 16644472884)) (node (lf 29139809902597) (lf 1712209) (lf 3326241) (lf 29139809902597)) (node (lf 1433647) (lf 1117015867454554264) (lf 3408215) (lf 1433647))) (node (node (lf 92919001325703) (lf 1423205656064065580) (lf 876643) (lf 15771828248)) (node (lf 18143619768341) (lf 5436399685) (lf 1711436586065690684) (lf 15033958496)) (node (lf 2751782919) (lf 123159329734800) (lf 3309867) (lf 2751782919)) (node (lf 3288719401) (lf 139103053766869) (lf 3539297) (lf 3288719401)))) (node (node (node (lf 1597573) (lf 12550840499) (lf 6376054863) (lf 3449251)) (node (lf 26939175854089) (lf 1432179320012849198) (lf 24696717360) (lf 1925155)) (node (lf 14832328845) (lf 1053962173398220994) (lf 141304157438144) (lf 123159530176596)) (node (lf 1044928033423917192) (lf 990910679573217428) (lf 3309885) (lf 1044928033423917192))) (node (node (lf 13221666949) (lf 103366241058964) (lf 1585320401323032608) (lf 3539327)) (node (lf 46732801155093) (lf 140750441922736) (lf 1859795) (lf 15771959336)) (node (lf 158336117121040) (lf 5436465223) (lf 3440913) (lf 16912449643)) (node (lf 4094009381) (lf 123709622509781) (lf 3260747) (lf 4094009381))) (node (node (lf 22541666164743) (lf 8254890043) (lf 129757540286628) (lf 10200834072)) (node (lf 117110136283269) (lf 14295801989) (lf 1024123) (lf 13087719478)) (node (lf 11611218085) (lf 53331750412305) (lf 3309861) (lf 11611218085)) (node (lf 3154436111) (lf 1810525) (lf 3539287) (lf 3154436111))) (node (node (lf 92919001391241) (lf 12685107381) (lf 1925347) (lf 11275624488)) (node (lf 1261021641035644936) (lf 180324605132808) (lf 1153060609606910172) (lf 16913006716)) (node (lf 100617059377319) (lf 5704933395) (lf 3211569) (lf 100617059377319)) (node (lf 11215841098488869093392) (lf 15101305045) (lf 3457383) (lf 11215841098488869093392)))) (node (node (node (lf 1335443) (lf 12550824083) (lf 123710025162959) (lf 3391869)) (node (lf 792713258540826760) (lf 12953575607) (lf 1007667) (lf 2031779)) (node (lf 120958896783508) (lf 6241755205) (lf 3227907) (lf 138552693194836)) (node (lf 1433773) (lf 1761367) (lf 3350935) (lf 1433773))) (node (node (lf 4764803079) (lf 1396149973036711958) (lf 1153045214564942040) (lf 92368640737296)) (node (lf 117108257235091) (lf 581699) (lf 16712130775) (lf 12886376500)) (node (lf 417827) (lf 12322848423588720590862) (lf 3408153) (lf 417827)) (node (lf 12685025453) (lf 123709622509721) (lf 3457359) (lf 12685025453))) (node (node (lf 1677795333) (lf 12819325083) (lf 196819158614054) (lf 100065759117336)) (node (lf 30238247673863) (lf 647239) (lf 1007675) (lf 12214689846)) (node (lf 12148121765) (lf 794705) (lf 3424553) (lf 12148121765)) (node (lf 12819243183) (lf 53332555767885) (lf 3277151) (lf 12819243183))) (node (node (lf 9731940485) (lf 12953559221) (lf 8389500973) (lf 12215148598)) (node (lf 10268868744) (lf 876623) (lf 1153060608667254972) (lf 14362894422)) (node (lf 819750800968704162) (lf 14295916691) (lf 3424565) (lf 819750800968704162)) (node (lf 106114751766697) (lf 139103053717709) (lf 3342701) (lf 106114751766697)))) (node (node (node (lf 4630585349) (lf 1387141674136125460) (lf 14967038159) (lf 3506557)) (node (lf 5570224147) (lf 864796144299327662) (lf 1666398938913718322) (lf 100066832859176)) (node (lf 14966841499) (lf 14832771277) (lf 3326211) (lf 16644751446)) (node (lf 1433763) (lf 1540278906820018198) (lf 3408201) (lf 1433763))) (node (node (lf 9597689991) (lf 104465887019174) (lf 1859683) (lf 13087408144)) (node (lf 10268876933) (lf 1630403) (lf 141303956299993) (lf 117659824472116)) (node (lf 1466531) (lf 14966972615) (lf 3522841) (lf 1466531)) (node (lf 12684992653) (lf 136903762026649) (lf 3473749) (lf 12684992653))) (node (node (lf 2751602697) (lf 68723570860085) (lf 16712016041) (lf 116558433779736)) (node (lf 47832446984199) (lf 5839118407) (lf 2072701) (lf 1572931)) (node (lf 30239724216359) (lf 123709085573265) (lf 3162411) (lf 30239724216359)) (node (lf 12819226767) (lf 12839366271999406669900) (lf 3440993) (lf 12819226767))) (node (node (lf 918828891648401540) (lf 16980123837) (lf 139104127393965) (lf 1335363)) (node (lf 118757524668552) (lf 1679555) (lf 210014908956734) (lf 1925187)) (node (lf 1333091880732508196) (lf 51132995510293) (lf 3359031) (lf 1333091880732508196)) (node (lf 797232803100295312) (lf 9298167940976811344076) (lf 3441009) (lf 797232803100295312))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959873587) (lf 6510338135) (lf 3359091)) (node (lf 13892706439) (lf 1564735) (lf 24696946736) (lf 14362632278)) (node (lf 12550627475) (lf 1925327) (lf 141304224555201) (lf 16912449603)) (node (lf 128104984289417) (lf 121510599237829) (lf 3522871) (lf 128104984289417))) (node (node (lf 13221568645) (lf 103366241173652) (lf 1585320401457348688) (lf 3441023)) (node (lf 46732801122323) (lf 106115624304816) (lf 2056419) (lf 117659019165736)) (node (lf 14899724430) (lf 14832738445) (lf 3514795) (lf 138553498501216)) (node (lf 3288703013) (lf 1108004270019068102) (lf 3162443) (lf 3288703013))) (node (node (lf 13356032135) (lf 1107989974220161190) (lf 129757943185604) (lf 15771762704)) (node (lf 12147925125) (lf 5704818693) (lf 136905708339416) (lf 138550545711156)) (node (lf 10773096719422698307588) (lf 6510223439) (lf 3178789) (lf 10773096719422698307588)) (node (lf 3288719399) (lf 6376104027) (lf 3424599) (lf 3288719399))) (node (node (lf 84122371432581) (lf 106115557187765) (lf 1007723) (lf 16644243480)) (node (lf 18143619768329) (lf 4765294601) (lf 1711436586065559612) (lf 1572971)) (node (lf 3691372583) (lf 1728595) (lf 3326251) (lf 3691372583)) (node (lf 3288719377) (lf 14832853205) (lf 3359079) (lf 3288719377)))) (node (node (node (lf 1204359) (lf 12148170899) (lf 12913153249393756520526) (lf 3187075)) (node (lf 82209907429036952849055752) (lf 106115691405495) (lf 202317387923504) (lf 1335403)) (node (lf 14832607373) (lf 1679437) (lf 3162371) (lf 14227955796)) (node (lf 1044931881915941000) (lf 972894631594852500) (lf 3326269) (lf 1044931881915941000))) (node (node (lf 13221798021) (lf 1499191) (lf 141302345490649) (lf 83572547584016)) (node (lf 46732801122309) (lf 140750441906352) (lf 1859763) (lf 16644374568)) (node (lf 1335331) (lf 6376005711) (lf 3457297) (lf 16913358972)) (node (lf 7315234853) (lf 136903762043093) (lf 3293515) (lf 7315234853))) (node (node (lf 1677795335) (lf 94905178124558541550665754) (lf 129757942939812) (lf 10939990040)) (node (lf 7822230218758660702340) (lf 954875284410613892) (lf 8389615707) (lf 116560447045686)) (node (lf 99517145063557) (lf 6510223437) (lf 3227943) (lf 99517145063557)) (node (lf 4228243471) (lf 53332555817045) (lf 3178845) (lf 4228243471))) (node (node (lf 756683911430455428) (lf 139100906021045) (lf 2056427) (lf 12080021539)) (node (lf 1261025489527685128) (lf 180325276237832) (lf 1153060609606910140) (lf 14227767363)) (node (lf 96218610196615) (lf 5839151123) (lf 3309873) (lf 96218610196615)) (node (lf 106114751783081) (lf 139103322218701) (lf 3506535) (lf 106114751783081)))) (node (node (node (lf 1597587) (lf 1482805) (lf 15101321431) (lf 3416479)) (node (lf 936845489248256140) (lf 12953575599) (lf 811091) (lf 16912449571)) (node (lf 120958896783500) (lf 7315497029) (lf 3252619) (lf 123159664394326)) (node (lf 1417379) (lf 52232641372183) (lf 3227973) (lf 1417379))) (node (node (lf 2617434119) (lf 1396146124410372118) (lf 1153045214564942032) (lf 98965710602256)) (node (lf 12147925139) (lf 680003) (lf 16712130743) (lf 12080144436)) (node (lf 811043) (lf 14027448519) (lf 3424537) (lf 811043)) (node (lf 15906250925) (lf 136903762043033) (lf 3375445) (lf 15906250925))) (node (node (lf 2751537157) (lf 16845889723) (lf 196819158614054) (lf 12886147096)) (node (lf 47830433718279) (lf 712775) (lf 16980599003) (lf 15772074038)) (node (lf 12148056197) (lf 6510223377) (lf 3457321) (lf 12148056197)) (node (lf 11879702671) (lf 68725987057749) (lf 3318163) (lf 11879702671))) (node (node (lf 11611021453) (lf 139101174472885) (lf 13429788191944845393964) (lf 1572899)) (node (lf 118757524668552) (lf 876635) (lf 8255168575) (lf 15033172035)) (node (lf 783718705347707014) (lf 14698602707) (lf 3473717) (lf 783718705347707014)) (node (lf 97318390276241) (lf 14832804045) (lf 3285391) (lf 97318390276241)))) (node (node (node (lf 2483200005) (lf 1387137825643986964) (lf 1008928926708973774) (lf 3539325)) (node (lf 945853788618653843) (lf 106115691421873) (lf 2056439) (lf 12886278184)) (node (lf 12751945870) (lf 15906513101) (lf 3350935) (lf 138552827412566)) (node (lf 1532079) (lf 1540282755446259734) (lf 3424585) (lf 1532079))) (node (node (lf 11208302727) (lf 1107989974220161190) (lf 15906709701) (lf 116557896908816)) (node (lf 12147957909) (lf 1728707) (lf 141303956185305) (lf 123157382692916)) (node (lf 1859747) (lf 13893165199) (lf 3244315) (lf 1859747)) (node (lf 15906349229) (lf 136904298930329) (lf 3490133) (lf 15906349229))) (node (node (lf 2751668233) (lf 68723570810925) (lf 16644907176) (lf 117657945423896)) (node (lf 10256777027746147745798) (lf 5839052807) (lf 68727732019261) (lf 1597632)) (node (lf 3154452519) (lf 123709085556881) (lf 3195179) (lf 3154452519)) (node (lf 16040583343) (lf 12839492372788973043788) (lf 3473761) (lf 16040583343))) (node (node (lf 9731956871) (lf 12685058221) (lf 1135037413930401964) (lf 1597603)) (node (lf 155037179535378) (lf 1794253) (lf 25636356158) (lf 1597547)) (node (lf 1333088032240467976) (lf 1531274456545771588) (lf 3408183) (lf 1333088032240467976)) (node (lf 1466419) (lf 1826911) (lf 3457393) (lf 1466419))))) (node (node (node (node (lf 1106053) (lf 3691405331) (lf 6510338127) (lf 3391859)) (node (lf 927837190414786694) (lf 4228341815) (lf 202317387923504) (lf 15033172003)) (node (lf 10403094669) (lf 1794243) (lf 141303956119745) (lf 16913031292)) (node (lf 792726454291169416) (lf 119311307415701) (lf 3391803) (lf 792726454291169416))) (node (node (lf 13221601413) (lf 99517749035156) (lf 1585320401457348640) (lf 3473791)) (node (lf 29138736029701) (lf 140750441922748) (lf 2056403) (lf 123156577386536)) (node (lf 53328528744465) (lf 15906480269) (lf 3547567) (lf 2031723)) (node (lf 4094042157) (lf 1108007568621101254) (lf 3195211) (lf 4094042157))) (node (node (lf 891803995215036551) (lf 4228358203) (lf 129757943185572) (lf 16644177936)) (node (lf 14295408773) (lf 11953868503918561476612) (lf 140754200363224) (lf 12886392886)) (node (lf 10773132750418740527108) (lf 663631) (lf 3195173) (lf 10773132750418740527108)) (node (lf 4228259887) (lf 6376087635) (lf 3473751) (lf 4228259887))) (node (node (lf 92918464454789) (lf 12953559227) (lf 1941739) (lf 138548666662936)) (node (lf 18143619751945) (lf 5436383241) (lf 1711436585126035516) (lf 1925312)) (node (lf 3691307015) (lf 5839167571) (lf 3457327) (lf 3691307015)) (node (lf 3288703017) (lf 16980353243) (lf 3408231) (lf 3288703017)))) (node (node (node (lf 1335431) (lf 12550856883) (lf 123710025195735) (lf 3219847)) (node (lf 97316511015053) (lf 12953575611) (lf 1007715) (lf 1925283)) (node (lf 103364428988556) (lf 6241787981) (lf 3187075) (lf 15772319828)) (node (lf 483375) (lf 990909030104334484) (lf 3211583) (lf 483375))) (node (node (lf 7231862348606289805445) (lf 34638307581975) (lf 141302345474265) (lf 9663963152)) (node (lf 10268876947) (lf 1597507) (lf 1728691) (lf 138549740404776)) (node (lf 303139) (lf 6375989319) (lf 3277079) (lf 16913465468)) (node (lf 7315365933) (lf 119311441764505) (lf 3342667) (lf 7315365933))) (node (node (lf 2751537159) (lf 12819341499) (lf 24025776198) (lf 92369177608216)) (node (lf 30238247673875) (lf 1630279) (lf 8389615675) (lf 117659958689846)) (node (lf 12148088997) (lf 663629) (lf 3375401) (lf 12148088997)) (node (lf 11142112670088899641358) (lf 68725987057755) (lf 3277149) (lf 11142112670088899641358))) (node (node (lf 756688309476966532) (lf 16980091067) (lf 1941613) (lf 12080930868)) (node (lf 1261025489527668744) (lf 180325276221448) (lf 1153060609606779068) (lf 14228676692)) (node (lf 100616656707719) (lf 14430150867) (lf 3375413) (lf 100616656707719)) (node (lf 97318524493969) (lf 15101305037) (lf 3539303) (lf 97318524493969)))) (node (node (node (lf 873787397950718084) (lf 33538661720085) (lf 15101321423) (lf 3441021)) (node (lf 936845489248256136) (lf 12819325111) (lf 811059) (lf 16912769148)) (node (lf 120958896734348) (lf 7315628109) (lf 3260675) (lf 14362173526)) (node (lf 1532077) (lf 1540282755446358086) (lf 3342661) (lf 1532077))) (node (node (lf 4764917767) (lf 1396149973036613654) (lf 1153045214564909264) (lf 100065222246416)) (node (lf 14295408787) (lf 811075) (lf 16577650871) (lf 13087703092)) (node (lf 1351843) (lf 14966989007) (lf 3473689) (lf 1351843)) (node (lf 12684992677) (lf 136904298930389) (lf 3391829) (lf 12684992677))) (node (node (lf 22541666230281) (lf 9224227824150620029082) (lf 24025546790) (lf 10201096216)) (node (lf 47832447000599) (lf 5839052807) (lf 16980598971) (lf 16644489270)) (node (lf 6641602578041397330052) (lf 663569) (lf 3506473) (lf 6641602578041397330052)) (node (lf 12819226791) (lf 68725987057741) (lf 3375457) (lf 12819226791))) (node (node (lf 13758505101) (lf 12953559213) (lf 16980484301) (lf 1573027)) (node (lf 14496768148) (lf 12175328519692063703106) (lf 25636585566) (lf 15033983072)) (node (lf 819750800901554310) (lf 14430134419) (lf 3506485) (lf 819750800901554310)) (node (lf 106114751766673) (lf 16980353237) (lf 3375473) (lf 106114751766673)))) (node (node (node (lf 4630814725) (lf 11363464594523139899412) (lf 1843297) (lf 3359103)) (node (lf 1220629) (lf 141300197744829) (lf 2023651) (lf 11274838056)) (node (lf 14899429518) (lf 14832738501) (lf 3416479) (lf 15033262176)) (node (lf 1925295) (lf 9076798002144061571270) (lf 3457353) (lf 1925295))) (node (node (lf 13355786375) (lf 135252682399922) (lf 15906709669) (lf 117657408552976)) (node (lf 14295441557) (lf 1859779) (lf 1153058410315186392) (lf 12080472116)) (node (lf 1351717) (lf 14966972559) (lf 3211553) (lf 1351717)) (node (lf 15906218125) (lf 1008925627905638552) (lf 3539285) (lf 15906218125))) (node (node (lf 84122371432583) (lf 1423171021246464044) (lf 1925227) (lf 123155503644696)) (node (lf 10256777044238822162438) (lf 118211393151111) (lf 68726792364093) (lf 14228652116)) (node (lf 30239321546759) (lf 123159329751244) (lf 3244331) (lf 30239321546759)) (node (lf 8781505959783715618958) (lf 139103322218715) (lf 3490145) (lf 8781505959783715618958))) (node (node (lf 11745239183) (lf 139100905971885) (lf 16040935598) (lf 14227767331)) (node (lf 1269907) (lf 1925325) (lf 210014908956734) (lf 1925315)) (node (lf 1333091880732508168) (lf 1531274456545771540) (lf 3424567) (lf 1333091880732508168)) (node (lf 3691421747) (lf 53332690034775) (lf 3482023) (lf 3691421747))))) (node (node (node (node (lf 1335429) (lf 12282405043) (lf 6376087639) (lf 3252619)) (node (lf 1187857) (lf 4228309039) (lf 202317387923504) (lf 15033720928)) (node (lf 12684845205) (lf 1925339) (lf 141304157634784) (lf 117661971955796)) (node (lf 1044931881915957412) (lf 990910679573217476) (lf 3178813) (lf 1044931881915957412))) (node (node (lf 11074183301) (lf 846776247694688404) (lf 1585320401457250336) (lf 3506559)) (node (lf 46730922074117) (lf 1153027620231151792) (lf 2056371) (lf 11275165736)) (node (lf 158331889188880) (lf 1695823) (lf 3383707) (lf 2031851)) (node (lf 7315267629) (lf 1108007568553951430) (lf 3244363) (lf 7315267629))) (node (node (lf 1122313) (lf 4094124083) (lf 127558517031076) (lf 138548129792016)) (node (lf 14295670933) (lf 14295867589) (lf 2056315) (lf 12214362166)) (node (lf 99517413531813) (lf 6510223439) (lf 3227941) (lf 99517413531813)) (node (lf 4228243495) (lf 9224371956933029675162) (lf 3490135) (lf 4228243495))) (node (node (lf 92919001325701) (lf 139101174472891) (lf 1958123) (lf 11274616867)) (node (lf 1261025489527685140) (lf 180325276237892) (lf 141304224768189) (lf 2031808)) (node (lf 88858040197222780681601030) (lf 6107603027) (lf 3178801) (lf 88858040197222780681601030)) (node (lf 3288670225) (lf 139103322218709) (lf 3424615) (lf 3288670225)))) (node (node (node (lf 1597575) (lf 12282388627) (lf 15101321435) (lf 3375485)) (node (lf 97316511015049) (lf 106115691372719) (lf 1007699) (lf 2031651)) (node (lf 120956615032972) (lf 7315529805) (lf 3195139) (lf 16644735060)) (node (lf 10994736881380318609442) (lf 990910679573102740) (lf 3277119) (lf 10994736881380318609442))) (node (node (lf 1105927) (lf 1396149973036711974) (lf 1013431976714764496) (lf 10939924496)) (node (lf 99516071190675) (lf 565315) (lf 1126035161941164210) (lf 100067638165556)) (node (lf 319523) (lf 5302181903) (lf 3375385) (lf 319523)) (node (lf 11879686309) (lf 136904298930391) (lf 3359055) (lf 11879686309))) (node (node (lf 22541666164741) (lf 12685107355) (lf 24025776166) (lf 98966247473176)) (node (lf 47830433718291) (lf 5839118407) (lf 1007707) (lf 123157516910646)) (node (lf 11342749829) (lf 6510223437) (lf 3408169) (lf 11342749829)) (node (lf 11879702695) (lf 68725718605909) (lf 3211615) (lf 11879702695))) (node (node (lf 1155085) (lf 106115557138605) (lf 8389501005) (lf 12214255651)) (node (lf 119307280490633) (lf 876621) (lf 1139548160517701820) (lf 14362001475)) (node (lf 100617059360903) (lf 14698586323) (lf 3391797) (lf 100617059360903)) (node (lf 106114751783057) (lf 16980386013) (lf 3309933) (lf 106114751783057)))) (node (node (node (lf 2483101701) (lf 1387141674136125476) (lf 14967070935) (lf 3473789)) (node (lf 936845489248239752) (lf 12819292335) (lf 679987) (lf 98967321215016)) (node (lf 12819062927) (lf 14027432133) (lf 3293443) (lf 15772336214)) (node (lf 1925293) (lf 1540282755446358038) (lf 3375433) (lf 1925293))) (node (node (lf 4765048839) (lf 11437260579116744491030) (lf 1153045214430691536) (lf 12886081552)) (node (lf 117110136283283) (lf 1614019) (lf 141303956300009) (lf 116560312827956)) (node (lf 1368227) (lf 14027448463) (lf 3490073) (lf 1368227)) (node (lf 15906218149) (lf 123709622493337) (lf 3424597) (lf 15906218149))) (node (node (lf 1677860873) (lf 1548349) (lf 196819158614054) (lf 13087473688)) (node (lf 47832446984211) (lf 581639) (lf 1135045110511911098) (lf 138550679928886)) (node (lf 1368103) (lf 6510223377) (lf 3522857) (lf 1368103)) (node (lf 11745419407) (lf 68725718556749) (lf 3408225) (lf 11745419407))) (node (node (lf 13758734477) (lf 139101174472877) (lf 16980484269) (lf 1597475)) (node (lf 14496768136) (lf 1695949) (lf 25636585534) (lf 876611)) (node (lf 1384489) (lf 1744981) (lf 3522869) (lf 1384489)) (node (lf 106114751733905) (lf 16980353229) (lf 3408241) (lf 106114751733905)))) (node (node (node (lf 10000343173) (lf 1387141674136010772) (lf 53332690051153) (lf 3383707)) (node (lf 29138736029715) (lf 141300197744817) (lf 2023635) (lf 13087604776)) (node (lf 14899724442) (lf 15906480325) (lf 3449251) (lf 15772418144)) (node (lf 1053944579064430754) (lf 999917878962176198) (lf 3490121) (lf 1053944579064430754))) (node (node (lf 11208351879) (lf 135252212596902) (lf 15637979301) (lf 123154966773776)) (node (lf 99516071190661) (lf 1613893) (lf 140754200477928) (lf 15772057652)) (node (lf 29140078370853) (lf 8781650092566125265038) (lf 3293473) (lf 29140078370853)) (node (lf 8707709976289488437388) (lf 1117012018962530456) (lf 3359063) (lf 8707709976289488437388))) (node (node (lf 92918464454791) (lf 1423205656064114732) (lf 893035) (lf 10201423896)) (node (lf 1253401) (lf 113263053914246) (lf 1711436586065690716) (lf 14362869846)) (node (lf 3691323431) (lf 123159329751184) (lf 3260715) (lf 3691323431)) (node (lf 1450033) (lf 15101305051) (lf 3514795) (lf 1450033))) (node (node (lf 13892722831) (lf 16980091061) (lf 7315529777) (lf 14228414548)) (node (lf 1532059) (lf 1695939) (lf 141304224751841) (lf 2031683)) (node (lf 1333091880732491784) (lf 1531270608053633044) (lf 3473719) (lf 1333091880732491784)) (node (lf 3959857203) (lf 6510338139) (lf 3506545) (lf 3959857203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x902397c2d30729 0x176211cc2390942 0x8f2120c5330c12 0x52c1144731840e) (w 0x132427c414b8186 0x1cd61b283968e67 0x1cde26f848f06f5 0x86239cc48f09f1)) (q (w 0x1cf60fe873b8152 0x16fa39fc2710445 0x125411947418c3e 0x148c2f4858108a6) (w 0xe6c2e285c70a42 0x15e2290c2d302be 0x1d1629787438c3e 0x175c3a3c6130c21))) (q (q (w 0xa1c0ac822e8e93 0x150c2ae8143031e 0x142c288850d0a26 0x1d04297474b8006) (w 0x13e424882308e9b 0x147c29186230b02 0xc223a7c5c30b8e 0xe5a3a8c415081e)) (q (w 0x7f41184753892e 0x1d5e1b2837c8eab 0x183c3acc61f0c39 0xe7c24f83a48eb7) (w 0xe963a385f6873f 0x1b823aec48109be 0x1ba23afc50109fe 0x1d863af87230a0a)))) (q (q (q (w 0x1d8e1468293033d 0x16fc3b2c61f0b65 0x1da630685a48ecf 0x18743b5c61f0ba9) (w 0x12623b7c4270edb 0x15c2301c5270c06 0x17f42e247718c12 0x184c2da47738bd2)) (q (w 0x1b9a3bbc5d70eeb 0x16fa3bcc69b08b2 0x177c2ee476b8ed6 0x1dee25a823c8bbb) (w 0xe823bec6090b6d 0x123c27a477f8826 0x12841114781872a 0x1e160f8819e8f07))) (q (q (w 0x7260e581c9045d 0x86a0e5c0770225 0x187c2fa478783fa 0x17da3c5c5e30f13) (w 0x174c2d5478d8c26 0x1e3e0c782f50ac2 0x13023c8c4b10981 0xd8c1d147938966)) (q (w 0xcbe19787808f2b 0x13b23c0c1470451 0x95c276479784e6 0x146c2b147998792) (w 0xdb41c44563831e 0xa440b682388f37 0x1e7e13f84ec8f3b 0x1ada3d0c4d5033d))))) (q (q (q (q (w 0xe223d1c0bb017a 0x6bc0cf47a587ea 0x1ea6309856e8f4f 0x1c0634887010029) (w 0x86c2dd85df0ae9 0x1ddc21447ab86fe 0x1ebe13f82228f5b 0xe023d8c1690471)) (q (w 0x177c2dd47ad8f5a 0x1ed61e986648f67 0x1ede09a81370311 0x178a3dcc413073d) (w 0x12b411f47bb8c3e 0x125c1bf47bd893e 0x15862b0818e8f7f 0x1e7a3c4c7890c39))) (q (q (w 0x126c276479f87de 0x19c425a823e8f83 0x1eba3e1c1370272 0x9e415547af840e) (w 0x1f1e3b886148f8b 0x1f2e10f87c989c6 0x1f360ea81cf0545 0x8623e7c31f08f5)) (q (w 0x18242e147d1892e 0xe543eac6230fa7 0x1f66304859a8faf 0x1f7617587db8bb2) (w 0x18242be47df884e 0x8bc3f0c6230afb 0x16431547e389f2 0x157430385108fcb)))) (q (q (q (w 0xafc22147e78006 0x111c0db847a8fd3 0x6dc0c547eb8886 0x67a3f6c47b0366) (w 0x18242a847ef84fa 0x5e43f8c5f90aa3 0x9ae13587ee8fe7 0x1fbe214874909c5)) (q (w 0x149e29385790465 0x8923fac6070b4d 0x100c1ca47f7840e 0x16d430985988ff3) (w 0x4041f283c68ff7 0x1ffe23a84448ffb 0x882400c1fd045d 0xa040cf480382a2))) (q (q (w 0x94414c426d84da 0x165a128c123023a 0x146c28c42998e86 0x111c0d987ce8a33) (w 0x146e0a684450316 0x88c14a81b5033d 0x6d61038731044a 0x1f3e31385dd0845)) (q (w 0xdea402c2910479 0x177c2e347e98fd2 0x67a403c5810b8f 0x185426f4809841a) (w 0x202e1be85b70a3e 0x10a2406c3650729 0xeac25e480f86a2 0x204e40382329023)))))) (q (q (q (q (q (w 0x205606a81fd0736 0x155440bc5df0b3d 0x14e629285389033 0x9d43b1481b81da) (w 0x109a40ec2ab0552 0x1df430a481f86ae 0xafc26f83811043 0x208e222844708da)) (q (w 0x2096271848f06f9 0x147c29186150b76 0xa291c5710aea 0xdf2288c5130a22) (w 0x185424b851f0b6e 0x144e29184e30432 0x47a28fc1250851 0x154075457181fe))) (q (q (w 0xddc20e83bc8b6f 0x209e18984de8b77 0x155a414c2070441 0x20ae0be85578a4a) (w 0x8bc2c1c5250b05 0x20be14184f6905b 0xbaa418c1df0546 0x20d602d883386a2)) (q (w 0x1e1a41bc0ff0225 0x14942bb47878152 0x15de3f3818e8a4b 0x10a23f3c1511051) (w 0xd4428f48398fb6 0x124429182188a3f 0x15762ae818e9077 0x137a41ec495045d)))) (q (q (q (w 0x16cc307837d091e 0x210602d82e8907f 0x67a2d3c5a705e9 0x9a40cf484384c6) (w 0x2116372826984f6 0x18441bd848f09c5 0x17ea423c51d0b6a 0x21262ed85fb8bfa)) (q (w 0x212e2b786130a61 0x15bc2da87bf0435 0x86a2dac5990a3a 0x17f42ce47bf8152) (w 0x6fa426c5350b3b 0x2134076484f80e6 0x214e3fd837e90a3 0x13ba42ac09d0451))) (q (q (w 0x15c318485788ee 0x2144419485980b6 0x904214485180b6 0x11dc222485b81da) (w 0x217e3ba853090bb 0x142e286850b0005 0x15b2286c2910545 0x17f42a948618e82)) (q (w 0x218e3a683988aa7 0x1efa432c8130731 0x3aa433c12d0262 0x1634144486981a2) (w 0x14ce30485328b1b 0x8ca435c3650ff1 0xf241c4486d83fa 0x21c6164844690df))))) (q (q (q (q (w 0x3b2439c05b01d5 0xeac2614875814a 0x21e607e811090ef 0x138a43dc0730125) (w 0x15bc30882190922 0x1dac213451d8a3a 0x2134075456f8736 0x21f6164838e909b)) (q (w 0x1a8a43fc05b01d9 0x3f404d48818806 0x1782442c0b51107 0xee4261481b9036) (w 0x25403a835c910f 0xd442b748898122 0x222e1d984c28adf 0x15e4446c61f0a99))) (q (q (w 0x223e1b683a08af3 0x2246238825b09c1 0x173a3b5c76b0845 0x2122e7c2f50ed2) (w 0x201c1cc476983ae 0x9bc4214237846e 0x210e0a98224900f 0x224e27a87890905)) (q (w 0xc7c222489583c2 0xeec2614897888e 0x226e199842e9133 0x2276272882106f5) (w 0xe2a44fc7f102f9 0x208427148a186da 0x228e02d817c9043 0x2296226848d09f9)))) (q (q (q (w 0xe64453c4930899 0xa940f788069153 0x10f411048ab8552 0x126c25088ad89d6) (w 0x1e42457c4c50982 0x6bc1104791875e 0x22c60d984eb094e 0xdf2459c35505d5)) (q (w 0x1e2424448219042 0x182431148b589ea 0x22e61da84c0916f 0x1e4245dc7fb05d9) (w 0x188c39948bd8a0a 0x16fa2e1c5c30c12 0x1d9c1be45bf911a 0x177c2f548bf8e6a))) (q (q (w 0x99413a819e9183 0x11543b983989187 0x2306460859e918b 0x5ca463c6090bf1) (w 0x12b43de823d03aa 0xa1c203878e9193 0xcac1878471050a 0x122424184f709ea)) (q (w 0x187c30485f50c46 0x57c22a85e30bce 0xec07b430f8992 0x1d5c3b383989197) (w 0x130a3b3c36505a6 0xa3c46148cd8966 0x1132467c2a90556 0x9cc45748d1891a))))))) (q (q (q (q (q (q (w 0x22de45b85e691a7 0x22d230ec7650c39 0x1afc3a847658992 0x17f42f447518d6a) (w 0x22d620984348bd3 0x103446ac3df0861 0x178e44685e291af 0x3d2446c43f0715)) (q (w 0x8a246cc0f7003e 0x231c2cd48db8176 0x1d8c0e782a88b37 0x1d8a463c26f100e) (w 0x237615282ab03ea 0x1d8c0f7807d03b9 0x23741378807118e 0x231e253822283bb))) (q (q (w 0x67a46fc3ef09d9 0x3fc12a48e18516 0x223e1d4888e91c7 0x1e9a472c46d0891) (w 0x8a410487a783a2 0x48a473c2ab0446 0x167c17548e98102 0x3041c5459f8bbe)) (q (w 0x137c1d2848a91d7 0x23be255822091db 0x892478c2bf05d9 0xc6c21b48f38956) (w 0x146628c800291eb 0x1122476c4c911d9 0xb4c22a48f78366 0x23ee03e812291f3)))) (q (q (q (w 0x81c39881d5047d 0x23fe2cd82ea91fb 0xba2480c3550912 0xa0c11c490390a6) (w 0x1e34241490582ae 0x75c09146118c22 0x8e23c6c2970472 0x23f40da4907839e)) (q (w 0x24260f3862a836b 0x1e4a485c2d31189 0x79c323490d8a0a 0x24460f3863a921f) (w 0x244e01d803f0121 0x13ea48ac7630551 0x18242f34917916e 0x18261aa862a8bcf))) (q (q (w 0x67a48cc22b0f85 0xaa248dc27704ce 0x22fa483c28f120e 0xd543b248bf86ca) (w 0xa4411c491d83ce 0x24860f38636923f 0x13da491c43b09d1 0x1fd42c949258992)) (q (w 0x128c22447f585ea 0x129c23284ea924f 0x9cc152822311ce 0x1da601f876891cf) (w 0x135a0b8c13702e1 0x119c23e44d788d6 0xb7e15c82de88cf 0x5d2165c2b70595))))) (q (q (q (q (w 0x4dc0b94175826e 0x11ee232847a82e7 0x1cc20aac13502a9 0x12c4408447d8966) (w 0x24a625984be9023 0x1e9a43bc4b110ed 0x2ec39f47a7826a 0x11ce22f84728e7f)) (q (w 0xb120b3c12f02cd 0x4b40a142c5855e 0x51609681448287 0x22c2422c6751089) (w 0x11943f6427d84fa 0x22c624f88c88fdb 0x1d2a197c409065d 0x145c001474b825a))) (q (q (w 0x143e28780028a2f 0x63a001c5150005 0x156c0c745158ab2 0x63e2af818e8ab3) (w 0x92a0e6c5650399 0x168c17a424b8b0a 0x157e2d282f48ab7 0xbd22b2c5a905e9)) (q (w 0x16b417a45858b56 0x168e2d7833085eb 0x1262198c5b10661 0x187c2d144998c0a) (w 0x92e309824a8b47 0x14aa24cc6130931 0x17f40e6452b8bfa 0xcc62fe8330839b)))) (q (q (q (w 0x145229bc5df0a6d 0x182c2ad45158c16 0x151630685448ab7 0x1562287c60d0a1d) (w 0x18342af45598c1a 0x151e30385468abf 0x164a2a5c6070a95 0x17cc00145938c0e)) (q (w 0x63e2f9818e8007 0x14fa2b2c5f30ac9 0x174c28b453f8ba6 0x16162e985848a2f) (w 0x15022c5c5910b15 0x1bf400a45418b22 0xbfe17f80148b23 0x5215dc2bb0029))) (q (q (w 0x19dc00a42b7856e 0x16a637d80148b4b 0x52156c2ad0029 0xaf400a42b98572) (w 0xbe617c8014857b 0x52182c3050029 0x1bb400a45ab8d3e 0x16be36d80148b5b)) (q (w 0x522d8c7050029 0x1b2400a45d38de2 0x17ce32b80148bbf 0x522fec6f50029) (w 0x18e400a46058d6a 0x4e0098308802b 0xc22303c67b0611 0x3c18440098012)))))) (q (q (q (q (q (w 0xc263468606801f 0x16922c8c68d0b21 0x1a2c2d445a58256 0xab633c82ac8b53) (w 0x16aa15ec13b0579 0x19fc2d645ab8cd2 0x16be33a85ae8b5b 0x174a2d8c6950b61)) (q (w 0x19c42ef45d38d06 0x17ce32585f28bbf 0x18122fec6870bf9 0x18bc00a46058cda) (w 0x146e22c851a802b 0x181e10081ff0aed 0x182e10f82190282 0x2400780130e01))) (q (q (w 0x160c118460d8e4e 0x7d447046138c52 0x187e15582a503de 0x246c0f7828f0551) (w 0x764048462f8c3e 0x9c110463983a2 0x19de1a882ec8caf 0xe9a33dc83905d9)) (q (w 0x6cc3d0468d87f6 0x144a34fc4f109da 0xeac26045139076 0x5842bb46b58962) (w 0x7bc0cf457782b6 0x33428846c983ea 0x1bb614182a28db7 0x1bc61a3834f05e9)))) (q (q (q (w 0x5f237ac20911c5 0x5e237dc0eb045a 0x1ff237ec12f025a 0x1c16269841706e6) (w 0x26a3d0c5390c01 0x2cc07e820b06ea 0x1c9c36486448137 0x14e437d47fd8d22)) (q (w 0x180424446fb8aae 0x374001852c9073 0x16142f7847281bb 0xc4e18983808bdf) (w 0x81606682050461 0x20ee25a82071009 0x23261e583ff0849 0x114a470c07b0245))) (q (q (w 0x31c1c4492b82be 0x106420b860c925b 0x3c00985ae925f 0x11b424049318012) (w 0x24d603980909267 0x1b6a1a7c34f0851 0xf4c21446db81a2 0x24e62c3825c926f)) (q (w 0x137c23182490a2a 0xa0c153424989ca 0x24f623184de9277 0x13da49fc4cd09c5) (w 0x2740764941838a 0x251610382229287 0x24f24a3c49508a5 0x4b40bd493d88be))))) (q (q (q (q (w 0xd42294949825e 0x13c05380ec9297 0x252e019894a929b 0xf6a4a7c05b02f5) (w 0x159428885cd0142 0xdb41c649518b4e 0x255602d82ea92a7 0x21a24abc40509e9)) (q (w 0x2641be48698092 0xafc4a940998142 0x31c1c64959813a 0xfec1cf495b86da) (w 0x24c6372893092bb 0x13e24aec2cd12b9 0x134427b495f880a 0x426084809292c3))) (q (q (w 0x4c004800f0ba5 0x1f6c17649638e2e 0x10a24b3c42712cb 0x250c4a947dd8fba) (w 0x250e2f082bf0a72 0xdea4b4c42712ce 0xa540cf496b86ce 0xfdc1f2860c92db)) (q (w 0x25c626a84ee92df 0x25124b9c92f073d 0x5ea4a2c271018e 0xc2c306497582be) (w 0x25e6143856092ef 0x24a4bdc2cd073d 0x160c2f6497d80e2 0x16124c0c22f12ff)))) (q (q (q (w 0x169a2c2c40507fe 0xe224c1c40507fe 0xe8a4c2c36d0756 0x18a427d4987859a) (w 0x105c20c89309313 0x2636199835c9317 0x77445581db100d 0x4d411041dd91ba)) (q (w 0x90421348ab8272 0xf4c36b498f81da 0x25964b284229323 0x18ea4c9c2710451) (w 0x265633f870d03ba 0xdf24cbc2711155 0x88a4ccc4250eee 0x1d6427b46578cae))) (q (q (w 0x26763b684f49337 0x132427a499f884a 0x268e03e80929343 0x8ca4d2c07b0121) (w 0x157428b86db02ca 0xabc17349a78ac2 0x94c26b49a98562 0x12c41d984c089af)) (q (w 0x26b61a884229357 0x1d724d7c125103d 0x132444949b18992 0x26ce27f84c09127) (w 0x13ea4dac3bb0966 0x17ec24449b78c4e 0x115448284f69373 0x24024ddc2d30992)))))))) (q (q (q (q (q (q (q (w 0xf416f49bd85a6 0x3e603180f8937f 0x1cba4e0c5010981 0x1ef41d149c38e82) (w 0x239615f88e4938b 0xe8c1d0833905bd 0x3da4e3c4b106ea 0xb4422649c980ba)) (q (w 0x122442484289397 0x273e24e8446939b 0x8a24e8c78b08a9 0x11041c649d382a2) (w 0x88c25384ad09de 0x27562ea84228883 0x26de39785c7136d 0x16aa4ebc36d0745))) (q (q (w 0xb4c1cd49d98166 0x27760ab823893b7 0x277e13286c91039 0x1d04167832f0b45) (w 0x1dcc226432f8eb2 0x27863b984528b47 0x13d43c4c7890901 0x23764ef88dc93c7)) (q (w 0x200a421c0c31085 0x1b24151426f84de 0x277e02b89bc9007 0x22a23cdc3a90f35) (w 0x14d2454c7410f76 0x165c17549e59372 0x27a63ec862293cf 0x13da3eac7d509e9)))) (q (q (q (w 0x9ec3f349eb916e 0x27b61b2890a84f7 0x13924ecc0c313b1 0xf54237880f0e92) (w 0xf0c1e2837c89cb 0x4bc098822e8e93 0x27c606a839893df 0x10c24f9c1fd0431)) (q (w 0xa41c449f58a0a 0x9e427649f7870e 0xacc15889f093f3 0x27f60a6822893f7) (w 0xab244dc4111135 0xba24ffc0130012 0xcdc0914a01808e 0x9e42784a03886a))) (q (q (w 0x281e23a84ee940b 0x10d2504c3511351 0x11642624a0b86b2 0xe8419c83a2941b) (w 0x28461dd80f4941f 0x237a509c3ab0741 0xebc3bf48df89fe 0xeec28284c48eff)) (q (w 0x285e45b844c942b 0x77c50cc2830551 0xac450b84f49437 0x126250bc4c9056a) (w 0xf242174a1d83fa 0xb741cf4a1f8682 0x12c41b68a129443 0x222e258888a9427))))) (q (q (q (q (w 0x111a511c4b10985 0x1b623ffc7ff0596 0xac42264a258a0a 0x17142f48a27856a) (w 0x27ee1dd865513f6 0x1fe615982b10ff1 0x1fe42e2859d1411 0x28ae16e83a69453)) (q (w 0xa8a3d2c0bd0f49 0x12941d04a2d8ec6 0x23d42784a2f8936 0x28c61b8838891eb) (w 0x27fe37c800f13fd 0x1e5a0dec1bd08f5 0x103c4ff4a338a06 0x289421b49ff882a))) (q (q (w 0x10d251ac6ff07da 0x11ea4ffca3513fe 0xf7c1e34a358376 0x1bfc51289fe878f) (w 0x28961b983a093ff 0x11342f588171351 0xd0415ac2b50562 0x27ec37749a993fe)) (q (w 0x1bfc4d486c7075e 0x1bcc1a882b48d8f 0x17ec24346c78d8e 0x26a62c18988890f) (w 0x13ea4fdc0bb01e9 0x2f44c249ff8ede 0x111c1c28224946f 0x217e42f80e89473)))) (q (q (q (w 0xdce1b984170741 0x1b1c4da8a290de5 0x1eec3ac89ba9453 0x1b1c51dc5b31377) (w 0x28fe04e80f4947b 0xabc1598a3d06fe 0x3da159ca290e06 0xe8419c82df007a)) (q (w 0x12d412143398746 0x28f6256823c9453 0x12d401d803d1389 0x290605e80f4938b) (w 0x291637f8a438772 0xeec52282b30dd5 0x1fe63fc82b38de6 0x17142ce8a090565))) (q (q (w 0x232c45842b38ff2 0x130c22c83390f7a 0x19e415986ef0766 0x892159c6c70966) (w 0x1bfa19cc14d015e 0x40c12a42b38566 0x9560a687f68207 0x16b21c2c385088d)) (q (w 0x1c3400780090026 0x2b405c85ac8ff3 0xfb403a810e9163 0x53410482209197) (w 0x1e160f587849413 0x291614282870f1d 0x552523c3b50979 0xc441734a498056)))))) (q (q (q (q (q (w 0x292e237834d09be 0x38e17580e3084d 0x25c60cf826d12e1 0x293605180ab0a31) (w 0x17ca527c3d3108d 0x1984004800f0026 0x294e126819e94a3 0x239a303c6070431)) (q (w 0x96c2714a558a02 0xd94201872e94af 0xf4c30189d494b3 0x19f41a883650806) (w 0x4c41d983b90d02 0x1a4c07a84c90266 0x275628285010d0a 0x19ca52dc81905d9))) (q (q (w 0x199a52ec09d13aa 0x5444b64a5f88b2 0x29862f1844e92db 0x112a3eec3510fb9) (w 0x4ac1344a63857e 0x299625988fd0d12 0x884344812b12d9 0x12cc47e820714ca)) (q (w 0xb4c229496d88fa 0x1eec532c133025e 0x23ae1dc88ea94cf 0x253e096812f129d) (w 0x1bf24b6c96d0d1d 0x18bc3168a6983ce 0x29ae344812b0a06 0x169605780bf0b49)))) (q (q (q (w 0x3da536c05501d9 0x9cc3394a6f938a 0x892538c4ff115e 0x29c43474a73895a) (w 0x29c41dd868e94e3 0x29d627f868e94e3 0x29de11980d50d01 0xd9414182d3046d)) (q (w 0xed406a867d054a 0x12fc25884c50d02 0x19bc098812f04e6 0x29d4538864912da) (w 0x8ca11bc6730d1e 0x1e4453b4a7981aa 0x16c0bd854d0e86 0x19bc0968131025e))) (q (q (w 0x29d4538864912da 0x1a3c11b8a5f0d1e 0x128451c83bc846f 0x53425f84c5093a) (w 0x8dc06f839108b2 0x297e22c84be9473 0x28e651c86810962 0x2992409c813072d)) (q (w 0x20342e28a718bd2 0xee433e840305a6 0x26ac3408459098a 0x8dc3428a390c92) (w 0x28e6538857e846f 0xa0c33982730549 0x25b43378a3913de 0x16c53089489473))))) (q (q (q (q (w 0x4bc4d5864914c3 0x1a0411b86670266 0x1a3a11bc68f1472 0x8de11b86730a02) (w 0x113a51cc5010ce5 0x1fc42444917922e 0x1f863f084f68fe3 0x130a538c3510911)) (q (w 0x12c41d98a7588b2 0x29ee18f82ca94ef 0x4bc22c8a610ccd 0xb343464a618266) (w 0x17741b188350846 0x153c2aa8499102e 0x4cc098805b1292 0x274411455586a2))) (q (q (w 0x53413889fd11de 0xf4c53085550cce 0xecc1d586490cfa 0x1a4c26486730962) (w 0x1e5424c4555846e 0x113c2d285e5007a 0x298432480f501ee 0x13240998131025e)) (q (w 0x155426182370d26 0xfec27a45558962 0x155445e86848b4b 0x27b433e45558ce6) (w 0x131432483b501aa 0x1e56282812f142a 0x155c53481dd0c59 0x11643338a650bda)))) (q (q (q (w 0x1e5428286890256 0x25b433785550d02 0xd9424c412b8ce6 0x1532316c1330262) (w 0x100c27a468994ce 0x4bc53c47958992 0x4bc22748238262 0x188c2f389498266)) (q (w 0x1a0409586850f2a 0x1a3c11b86930aaa 0x8de1318a088257 0x1f3a2aac06101e1) (w 0x1a1420184f506a2 0x25b61c483c907d2 0x278a530c99d0845 0xd442018a6109ba))) (q (q (w 0x2744b683b50d0a 0x1ea4096821b042e 0x4ac335849906c6 0x19f434781310266) (w 0x299e2a9894e92db 0x29924b6c4c912d9 0x25b64b68a698bca 0x29a44b684c90c59)) (q (w 0x25b622c8a148c5b 0x1a121a7c3d1069d 0x171c53583950806 0x29942f685eb0aae) (w 0x1a4c22c866705a6 0x12fc34783650c5a 0x2032534c68f0966 0x12642e389ef09e6))))))) (q (q (q (q (q (q (w 0x17b42f285eb0b06 0x4cc09882d314ca 0x4ce534866f06ca 0x19ca24cc4b314bd) (w 0x297432441338266 0x4b409888670436 0x15b2279c12b0cd6 0x100c1b284f31386)) (q (w 0x1a3c09984ff0d0a 0x1922099c62d0d26 0x1d0c4118673142a 0x95c04e821f0ada) (w 0x12cc27683890cde 0xf9c523849b093e 0x19ac09684ff076a 0x1a4c099867d0256))) (q (q (w 0xb4c40a48238c5a 0xee433786490806 0x4bc25f84c50966 0x4cc33e812b0cd6) (w 0x1a4c28088230d0a 0x4be22c86730c5a 0x19f41dc89c10ce5 0x12cc31686930266)) (q (w 0x199c344894e8267 0x4ce0998649025e 0x155c4f78a1b0df9 0x19cc53285ed0b06) (w 0x19bc09786671472 0x4be31686930266 0x238a099c335086d 0x4bc347462d841a)))) (q (q (q (w 0x4ac433866a825f 0x16c52d894e8cdf 0xafc1f4868506a2 0xdb404e838b0712) (w 0x86c09786810756 0x4ac335812d0262 0x4b63dd89488257 0x4ae0958a670ae5)) (q (w 0x116409788770d01 0x2752095c12b0cce 0x1a0433989ab017a 0x4ae0958649025e) (w 0x15b2098c3d30a25 0x13cc33e412d825a 0x19f2279c12d0256 0x4ae096812b0cde))) (q (q (w 0x13cc09789ab0d01 0xb2a095c12b0c92 0x77c3e2402b8056 0x4be1f588f4825b) (w 0x1952095c12b0d1d 0xc940de42b38566 0xc96258877e837b 0x271a1f5c4b513ad)) (q (w 0x117c2f7400b8016 0x17be281862e89e7 0xd7a197c409065d 0xce21afc36105ee) (w 0x100c4db43398416 0xcbe1a2832e86c3 0x18be1e583d105e9 0x1cd2324c05b0fc9))))) (q (q (q (q (w 0x199e06b86558faa 0x1ccc0d6824512f1 0x1d1c313893d09be 0x1cbc09585c10b8e) (w 0x8ac36380d90a2e 0xd9433386550256 0x270c30784e30586 0x270c2d941ad86ca)) (q (w 0x6b61b281ad06f6 0x5ea333c8bb06f5 0x13c2335c1610092 0x1d344f8466f863e) (w 0x35402d82d301d2 0xdac06783988ce7 0x11640c3436b85a6 0x1a0606a87668cfb))) (q (q (w 0x1a161228247045d 0x714344c83d089d 0x1a3e169844c838b 0xb541cc803308a9) (w 0x124c19782f50a32 0xb5609587bb0e82 0xdea349c2d30731 0x1d1c3ba83d7104e)) (q (w 0x1d360d181448dfb 0x523bfc0af01e9 0x190c00780090026 0x4ce09984308f8b) (w 0x13ca3eac1c30911 0x120424487e5834e 0x1dbe3b784f4902b 0x4440ec81b914a5)))) (q (q (q (w 0x43e08f811d021e 0x8c4117803301b5 0x6e601e839e81b7 0x766267840709e9) (w 0x4ac20384090f1d 0x20f60ff873a9047 0x10921c6c4a90719 0xc3a212c427061a)) (q (w 0x4ac305430f8256 0x15de09585768953 0xa285c12b0a15 0x4ac28740038256) (w 0x146609585188a1f 0x145a288c12b0a21 0x4ac2b045178256 0x158e09585628ac3))) (q (q (w 0x14522aec12b0ab9 0x4ac2ac45158256 0x63e095818e8ab3 0x372124c12b0491) (w 0x4ac3c740dd8256 0x1e3e09589508c17 0x269a36dc12b0db5 0x4ac52248678256)) (q (w 0x181e095860691eb 0x2332095c12b1499 0xeb438c494988b2 0xee432d494f8cc6) (w 0x1c024a7c94f0756 0xecc32c4951815a 0x2e438049798e0e 0x15942e649a7815a)))))) (q (q (q (q (q (w 0x173616b84528acb 0x15224bcc94f12f1 0x3da4dbc1430a2e 0x152c0b349c380d2) (w 0x26ca2a5c55d02cf 0x3c2fe49c7875e 0x275638f80130012 0x20024f7c51905e9)) (q (w 0x28e60b182870fc2 0x3ca18ec31d0cdd 0x172c1ec466f8372 0xb7c1cf43d98ab6) (w 0x86400d89b68ab7 0xff42d345cb842e 0x5a440449b78802 0x20262598239047a))) (q (q (w 0x188a522c2c113dd 0x13dc0bc85518aa2 0x1122523c4c902be 0xbf4523813d0596) (w 0x8c2523c46908ca 0x1b4a526c1fd01aa 0x11ac2754a538522 0xac2224a5b88ca)) (q (w 0x11a423282fd0886 0x29761d987268057 0x6b2532c4a10e7d 0x21aa0d6c4c90806) (w 0x275416984030b86 0x1c9c1dc83bb0e1a 0xa0c183830305fa 0xa7c14d8a5b0e56)))) (q (q (q (w 0x27ec2e1ca5d0e2e 0x20042bc817c90d7 0x11c0c186a902be 0x1afc14180f703be) (w 0xa7c39384c510d6 0x21ac3c986d290d7 0x2002435c29f0e4e 0xd941b04a5d82be)) (q (w 0xecc38689d50e2e 0xc0c17e83b90776 0x21aa533c283060e 0x1f8452645c38b86) (w 0x1afc38b87e18992 0x12fc369814d0962 0x119422c8929088a 0x170c528828308d2))) (q (q (w 0x1cac17e8303060e 0x1c9c14f829b14b6 0x195c35a8a4690d7 0x1afc06a81fb12c6) (w 0x1d0c52e8235045e 0xbf40af88a30a9a 0x1cac14183070606 0xaa0fdca5314b6)) (q (w 0x7ec3544235876a 0x170c528872710d6 0xbf40ef829f0536 0x3a20fdc3070606) (w 0x3dc330429b8152 0x111439388a30976 0x5e40be813d008e 0x170e354846908ca))))) (q (q (q (q (w 0x1b4a32bc53901d1 0x170c0ab815f0472 0x170e35481fb03be 0x1c9c2828a7113a9) (w 0x77c2e185570c02 0x170e183830305fa 0x1152015c8770055 0x95c152486b92f6)) (q (w 0x1cac13c8a5a92f7 0x100c1a88764948f 0x294e0ef86b50e2e 0x17dc3a3897b09c5) (w 0x294c38683d314e2 0x25ee26481fb03be 0x25ea529c4710c15 0x228a4bdc7270b86))) (q (q (w 0x2774534c4550bc6 0x12cc26083bb14a2 0x1c5c169830f0da6 0x77c4bd871f0f22) (w 0x1174183830305fa 0x170c35481fb0df2 0x125434741fb8e4e 0x170c0fd8a4692f7)) (q (w 0x9e42808a5a83f7 0x296e16982e68b87 0x110c01582bf0e2e 0x29ae234846508b2) (w 0xd5424485f90fb2 0x7dc3e281df0e4e 0x7ec17e83070606 0xc0e06a839a83f7)))) (q (q (q (w 0xb2a183c05502f9 0xbf411484490052 0x13a217ec46908ca 0x110a235c46508d6) (w 0x11940cb84451492 0x2e4078419788d2 0x1ef63de83a08f8b 0x1b92524c35114d5)) (q (w 0x11ac39541fb83f6 0xae015871688d7 0x11ae1e483d308d5 0x132e26583cf09bd) (w 0x160c3dd8947045d 0x29ae2508220928f 0x3ca53cc05b02fd 0x5ca53ec3a3137e))) (q (q (w 0xfaa0c0c03b0302 0x5c60b981710086 0xb7a1f5c0430745 0xeac0b84a7f8086) (w 0x7ec53382a882e3 0x1f4c4ed4a81898a 0x100c06a87950c46 0x291c25f84b10e2e)) (q (w 0x13124edca810cc2 0x1b944ed871f046a 0x8d449486d2846b 0x276e5328886846b) (w 0x1e5431087750fd1 0xf4c234846506ca 0x140439585050e3e 0x29240cb4465846a))))))))) (q (q (q (q (q (q (q (q (w 0x188c38687d913b6 0x222c38b879508ca 0x141438f85010e56 0xe6a0cbc661046a) (w 0x17741a882d301c6 0x188c3e987d90c4e 0x100c280872b0f2a 0x8d4282871f032e)) (q (w 0x1eec347402b8056 0x109c3b785d5091a 0x1b92071c40306a2 0xa0c492402b8056) (w 0x8d60fd82a8832f 0x1f6453388350cc1 0xb4c3ca86230552 0x130422c86a903f6))) (q (q (w 0xe6e2e1872b0056 0x11960fd82710555 0x2a428982570555 0x1c3423584650d7e) (w 0x1c5c4d583ab0cc2 0x170c39581fb0736 0x3544f6439b8982 0xa4411a446582be)) (q (w 0x1c5c33084650da6 0x22e43c883bb0e1a 0x1aa4260839b0e3e 0x249211ac02b08b2) (w 0xe6e2f486251432 0x1c5c0af82d308aa 0x8d425984b10da6 0x1aa42e1872b03f6)))) (q (q (q (w 0x1a3a11ac02b08b2 0x1f4c2f3872f0926 0x11a620187950c46 0x11ae0af898708a9) (w 0x179c235891f0da5 0x284c1fd84f50c46 0x1aa40ce836d02e2 0x132425d84b708b2)) (q (w 0x141438f84690e2e 0xac2e1872b046a 0x1fa60f387648f23 0x1740dc864307f6) (w 0x3dc00588d90b22 0xd4425d84590d52 0x141438f84690e2e 0xac2e1872b046a))) (q (q (w 0x5ec2a889248b23 0xbf4151813d0506 0x1f8a17ec1fb04e2 0xa8c2b082830b0a) (w 0x28e4289825704b2 0xbf435f80a903fa 0x57c2c8866100b6 0x1aa40fd86f908ba)) (q (w 0x11c423784c908b2 0x1e4438683d31362 0x8d4282871f06a2 0x7ee01585c30e56) (w 0x8e425683eb02e5 0x7ec3698291047a 0x141438f84690e2e 0x116411a84b70976))))) (q (q (q (q (w 0xac0ce85c30e56 0x67620184228057 0x184a085c10b0125 0x13d20fdc74f0ea6) (w 0x166c4aa42358fae 0x124c2f3868e85fb 0xb4c27a82350c46 0xae01586e487d7)) (q (w 0xb7a22ec2570a25 0xe7c09185518082 0x170e36d855c8b23 0x39a181c4030605) (w 0x27c4f74613819a 0x19860ff82168c87 0x2212354c3cf12d5 0x3a21b8c371041e))) (q (q (w 0x1b4e06786bf8142 0xd2c17683110851 0x1b9636d80e68697 0xbb237cc53f0251) (w 0x91441e470d80b6 0x15740ae85108e2f 0x33c06985188e3f 0x133412c84e08e57)) (q (w 0x23d23a7c60b099b 0x69c240475388e2 0xa4415447918912 0x1f8e04e82548faf) (w 0x20f6195832d05cd 0x1bf2442c4b5111d 0xfbc50246fd86ca 0x31443e488f8a06)))) (q (q (q (w 0x25ae246844e90fb 0x161c12f498789ea 0x19c3e249db8a2a 0x286606c85108f8b) (w 0x14b2523c1c7089d 0xe9a001c0db0006 0x2ac28840db895a 0xae01587268a5b)) (q (w 0x12602480d301d1 0x13d2393c32b0911 0x5f2524c4ef098e 0x3a23a6c17b0e9a) (w 0x46a171c39905c6 0xb8c1bf439981fe 0x1bf417a42e386ca 0x299620384090992))) (q (q (w 0x299e13985030555 0x24164c3890509f5 0xa2c1478137033d 0x2a06015823d047e) (w 0x1d2e0fe813f0e95 0x5e2022c07b0089 0x5e6116825f034a 0x1572541c2790d89)) (q (w 0x169a542c1e503c2 0x1b822d3c3d7079e 0x9643304a8787de 0x2a2613c82a48cc3) (w 0x1c72545c03f02e5 0x4dc11d4a8d87de 0x4dc48d423b8272 0xa4415289070472)))))) (q (q (q (q (q (w 0x57c22a4a8f8056 0x67e015819e9523 0x6d23b1c02b0ec5 0xac40e41b58056) (w 0x146e015851a903b 0x9a2136c02b04d9 0xac3f542698056 0x201e01588068fd7)) (q (w 0x233a461c02b1185 0xac3d348cf8056 0x245601589148f4f 0x9aa48dc02b1235) (w 0xac004426b8056 0x187e015861e8013 0x1b2234fc02b0d3d 0xac00746c98056))) (q (q (w 0x4e0158012801f 0x200a0eec02b03b9 0xac46e48038056 0x17be01585ee91bb) (w 0x25c23c2c02b0f09 0xac08749718056 0x28b60158a2c821f 0x24e2015c02b1011)) (q (w 0x4c2d848098a2a 0x2a4e3c282a29273 0x4c2d54a958ec6 0x5240c54a978012) (w 0xa9414587849533 0x124410b4a9b8556 0x240078938953b 0x197405486ba9273)))) (q (q (q (w 0x2a7654e84e2953f 0x2a8609c81350449 0x242551c14d1051 0x2e42fe4aa580fa) (w 0x3fc0cf4aa7815a 0x9b408a811100e6 0xa5c14a819e9553 0x2a4a555c27b052b)) (q (w 0x51c4144a9381fe 0x43e07e810e955b 0x67a54bc00f152d 0xb0c174428b8516) (w 0x1cac19482f4955f 0x29c21388c9084a 0xac6158840301c2 0xca636287af0dd1))) (q (q (w 0x444212c0ff1529 0xc8c0fb80788f5f 0x1d8c3d7810d0546 0x231c3cb4079884a) (w 0x5a40c0410d84e6 0xa4411c82a301e2 0xaac0f887628303 0x1e1448a4323854a)) (q (w 0xc8c13bc27704ce 0xa2a3cbc503084b 0xb0c522428b851e 0x28405385188f5f) (w 0x2916008810e9193 0x3c254ac2970f61 0x6ac10b4ab1813a 0xa542b8819e8357))))) (q (q (q (q (w 0x2a4e4618a928ae3 0x169a559c91b0549 0xdec05180ab0a22 0x15642c64ab586fe) (w 0x2ade0d481428b1b 0x230a55cc30d05cd 0x2a6e54d88cf03d6 0x2aee09a87f70cd9)) (q (w 0x1a4c2e3862709ed 0x1dce3b98692957b 0xb622581bd0059 0xe520dec8490911) (w 0x171c2ee87350562 0x141454d42b186ca 0x2b0620186bb157f 0x83c11e828306c1))) (q (q (w 0x1aec07880670c0a 0x12cc1b285551422 0x2b161de89c09587 0xac431389a10d86) (w 0x2b0c3278abf0d76 0x2741c883771582 0x1f8c36084b30d62 0x2ab2158c09d1576)) (q (w 0x1f8e14b829504d2 0x1c040b686910472 0x95612a80b30186 0x11f411f81370fc5) (w 0x95612a84b3040e 0x24943f1c8b708a9 0x2aee4cb8674955b 0x2af61b284c91579)))) (q (q (q (w 0xdf42d987591341 0x140454d4ac387a6 0x2b0435d8ac30d86 0x1ac43368365157e) (w 0x95615882550d82 0x1e2158c14910b9 0x1e06138814b0f02 0x183255fc3df0c19)) (q (w 0x2802560c35906b6 0x27844f84a018b3a 0x2b0e20a860c93c3 0x1a4445f809d0f01) (w 0x22fe2e382e28f03 0x15ec2c087750a6e 0x3c403387008b03 0xce405d8ac78aaa))) (q (q (w 0x279a564c0d50cc6 0x2af2197c32f059e 0x1e1413882a30506 0x2b243738691046e) (w 0x1b9a55ec2550daa 0x9fc11084a71466 0x28ce396814d07de 0x67a46dc27f11b5)) (q (w 0x53446d4ac988ee 0x61402f864491b7 0x67c380816b135e 0x175427784770296) (w 0x1cd43c087410792 0x8dc34887850cc6 0x9cc110820b094e 0x236c3738403029a))))))) (q (q (q (q (q (q (w 0x52e3968a330e42 0x198a11bc85d033d 0x1cb40a580d511b6 0x52e12a86d5157a) (w 0x9ac50488ef046d 0x8de0c4818b039e 0x6b23c0c0bb1421 0x1842d841ad87a6)) (q (w 0x11b444e485d80ce 0x111c22283d3057e 0x1e0447982570d9e 0xd9422c814d13fa) (w 0x19c28d489d8176 0xce42aa88f30bfa 0x1e040d680bb029a 0x146e0a58255113a))) (q (q (w 0x73c05d82690451 0xce442e818b0312 0x146c34a8459029a 0xeec4d9451b8296) (w 0x5343db82368aab 0x18415e87fe846f 0x53419c823700ce 0x146c0a5837708b2)) (q (w 0x1b5c23486ce846f 0x146e32b85c88673 0x11140dd831f08f5 0x11644798229088e) (w 0xa453d41bb829a 0x1eba014c447088a 0x171c017837f06d6 0x17942f585df0eea)))) (q (q (q (w 0x102420388430166 0x1b5c26483eb0d1e 0xdae04e86c706ca 0x55c0c4804701d1) (w 0x171429c85e908a6 0xdac06a89f10b92 0x5341b2865305a6 0x10e425f8505013a)) (q (w 0x6ec014849d0956 0x6ee1bb814d08b2 0x127425080290449 0xef427f81ba86d7) (w 0x5341b584c3097e 0x9541c8837708b2 0x294a0a5c2370296 0xfb400941bb88de))) (q (q (w 0x2854358423787be 0x6b435d465788b2 0x1abc32786570f6f 0x52c36086c304aa) (w 0x1ffe0ef89de8caf 0x141446e881d0c66 0x195c360866d0d62 0x95435787b70296)) (q (w 0x283232bc14b0d86 0x210e27f87b78776 0x13a423a87510865 0xdec17383c90682) (w 0x17043ba86c109fe 0x193c4f885c50b3a 0x1eba3a8c36505a6 0x76417283450da6))))) (q (q (q (q (w 0x11b44f681650902 0x1d4406a82bf0886 0x116425f849b093a 0x171c29c85fb0c4e) (w 0x193c4f885c90b8a 0xd9427f82d31086 0x195c12a86af0d8e 0x1a3a0ecc14b0d82)) (q (w 0x17a431384f5091a 0x100c52c85c50b8e 0x52c0ec86bb04ab 0x76646e86328297) (w 0x195e1bf801710bd 0xbaa347c2cb0fd5 0xdac25f46d38b3a 0x2afa3a8c459029a))) (q (q (w 0x25ec118484387da 0x17242e285830bd2 0x11dc3b1485d8d26 0x9dc42fc4eb054a) (w 0x227602580e884ef 0x236e06a85811499 0x2b1c216842b021d 0x198c087c69101ea)) (q (w 0x17e24bdc09d0152 0x1ecc17149b38ee2 0x15b42ba87410a6e 0x2a4504c73d05c7) (w 0x20be417823c9467 0x266a015c2950055 0x3545044a538506 0x73c0ba4a098152)))) (q (q (q (w 0x1e744a8810e94b3 0x1e7639086e70f8a 0x1844a8c0ad0b5d 0xeec07b80f511b2) (w 0x230c1514a7b8a0a 0xa4401587b103e2 0x29ec37086870057 0x23d427b479d8f3a)) (q (w 0x183c37e86271122 0x17042e38409080e 0x1a4c1f582d31152 0x13da55ec4c906ca) (w 0x1eec3ac8455045a 0x35c3d7837f0b66 0xb4c55e8409080e 0x2afe264836507d6))) (q (q (w 0x43c0568701005e 0x1c8436a87c512f6 0x1e7406f82b30296 0x1844a880f4821f) (w 0x2ac450085b892a3 0x3643d78abf156a 0x2af4204840701ae 0xacc1b283eb05a6)) (q (w 0x1b3c4bdc4c901be 0x52c3ce810f14f6 0xb4c45489e6821f 0xf5c1e7860a8f3b) (w 0x7dc20a876893cf 0x2a4c151811f0236 0xa4448f87b11186 0x50c00e86569403)))))) (q (q (q (q (q (w 0x1e1c14385150a86 0x96c2c082e3149a 0x195e06a8a3304b2 0x198c0548a010daa) (w 0x5dc1b286910dce 0x65c11c4a018296 0x242c2e381570c4e 0x14416a41978d26)) (q (w 0x186422682e91496 0x16e43d987bb0b3a 0x34c3d7837f0b66 0x65c2048407019e) (w 0x1b641b283eb05a6 0x1414264814b0152 0xb5632b86c4832f 0x141432980a9032e))) (q (q (w 0x52c0bb83651402 0x3543798abc832f 0x1b8401586cf0cba 0x43c0cb87210d0e) (w 0x1d84396410f8296 0x95c376410f821e 0x11c3d782e8832f 0x1bb60d686c48caf)) (q (w 0x1dae1a8876b0e5d 0x1e52485c53f0ac1 0xd941be85b30eb2 0x12342d1479587a6) (w 0x168e1f582d30e5e 0x9540874a018806 0x28ce348881c821f 0x9963c282650645)))) (q (q (q (w 0x43c37386911466 0xdf43bb84229467 0x28cc08784988eef 0x43c3db86529497) (w 0x292c16a4a7b9466 0x29ec054817706ca 0x1bb216ac6e90296 0x1ba416a86e11496)) (q (w 0x1bb646182aa85ab 0xce650a897b0671 0x182453285f70911 0x237455f812b03be) (w 0xfac55e80d9103a 0x116419c864b0ca2 0x28cc16a84990566 0xce6264814b021e))) (q (q (w 0x8c412b82830549 0x7f406a85811412 0x1ffe3ff863492f7 0x25ec33888dd103a) (w 0x28cc16a810f0932 0x52c19c810f8152 0x25b412a87228673 0xce451982d50cca)) (q (w 0x1b9a087c14b021e 0x133c1f542d58a06 0xb540874339880e 0x25ee500872085ab) (w 0x120216ac36505aa 0xb6c432459b8b36 0x18ba525c1651467 0x1094373412b8256))))) (q (q (q (q (w 0xb5616a8691021e 0x914532c1a913b5 0xb543af810e94f7 0x44a087c3651402) (w 0xeec21a4a9381fa 0x1e663cc8218956b 0x21262408849084d 0x9da55ec7630549)) (q (w 0x43c3258a5f0936 0x1a1c21242778ca6 0x2afe0878459142a 0x1b841dd87790989) (w 0x95413b8177157e 0x1f0452f4277821e 0x1a0450483c904ae 0x52c08782770152))) (q (q (w 0x109424c867084ef 0x24a2338c10f04ee 0x5dc33886c50ef2 0x1d2a13bc10f04ee) (w 0x36452546718282 0x4b6096817c8e97 0x126c334827910bd 0x1d9a3e0c6a50aaa)) (q (w 0x1f0432647678f32 0x1f063dd8a908f33 0x270434383bb0c95 0x13b40e8849b0d3e) (w 0x95c1e482ab054a 0x4b2525c21906fa 0x1a7a096cab1008e 0x2074558c2a503a2)))) (q (q (q (w 0x2a7c13c83ef157f 0x16cc525812d0c96 0x57c3e0854d0ada 0xd9416982550f32) (w 0x4b60fe821304ee 0x28ca3ccc27911bd 0x5e410b4a3382ba 0x149452e82850ce2)) (q (w 0x5e60fe85830aae 0x204c0bc85c90e5d 0x142c2c3815f0806 0x1a6c3a582b30156) (w 0x292e051836503fa 0x5e42e482d31019 0xeec21883fb1026 0x161c52586e1150e))) (q (q (w 0x136405580a30a16 0x57c1b281fd0e96 0x4b434d82b30ca6 0x103c498417984ee) (w 0xf2409784310266 0x16cc10c837d04ae 0xeec16987c10ada 0x1a6c0bc82550dc2)) (q (w 0xd940fe812d0ca6 0xe442dd412d84ee 0xfbc55888ce825f 0x84c13c812f153e) (w 0x194425989c10c96 0x1eec3ac8904825f 0x12cc2dd89c082f3 0x101c27945878722)))))))) (q (q (q (q (q (q (q (w 0x121409f82c10812 0x17fc0bf837f072a 0x205c2ab87750e82 0xbac2d085990b2e) (w 0xb4c32489090c12 0x4bc2c3865d0bde 0xd94325864d0ca2 0x237a097c2b309b2)) (q (w 0x126c25986cf1506 0x155454786ce890b 0x4b40978255090a 0x954370412f84ee) (w 0x194c36289b5090b 0x1d8a096c12d025e 0x280435d412f84fa 0xa922ddc2730b0f))) (q (q (w 0x192c097ca67025e 0x9cc45783bd04e6 0x22b22f7c3910c9e 0x9f40cf84d50412) (w 0x7442c386099156 0x12fc1b282a50556 0x161e1b285550b76 0x217a2ddc66d10bd)) (q (w 0x126c2dd86499156 0xddc2f782790b0e 0x1554242412d825a 0x10242038656890b) (w 0x205c2e3839501ee 0xeec2f580d901ae 0x57c3708a91118a 0x12cc36282d31402)))) (q (q (q (w 0x4b4329869b090a 0x4b6159827706ca 0x4b609682550ebd 0xa9a242c1250b6d) (w 0x49453645558d92 0x49440f82410b0f 0xddc1de84c08b6f 0x140409680df0722)) (q (w 0x2a446d45bb883a 0x195e28d87348bdf 0x5fc3df81ff1509 0x1a4a39ac5570a4a) (w 0x1c5c2bb451b8a36 0x189c09f8455114a 0x171c29287350bd2 0x14441ca85c90b8a))) (q (q (w 0xe5616989030586 0x16c28d80cf01a6 0x171e1b280a90d8e 0x171c20484070f5d) (w 0x146c06980cf1206 0x2a41b282d300b6 0xa0c2aa45c78d8e 0x13b4526863109aa)) (q (w 0xf2412b858100ae 0x3543408a090a36 0xd942e386690d32 0x2aca2aac0a90a02) (w 0x1c5e48382910476 0x155239ac2af0f5d 0x1aba2aac5010e2e 0x22ac52a446588ca))))) (q (q (q (q (w 0x27423287c184e6 0x207e02d851a901b 0x1822339c6730d5d 0x9cc53382a50526) (w 0x20343398609897e 0xd941c88377158a 0x19ce2aa850101be 0x19cc34b86090d49)) (q (w 0x1c5a2aac5550a02 0x9dc2dd85550a02 0x9cc42f4555825a 0x171a2ddc6970cd2) (w 0x171e09685550966 0x3540fe82e30ecd 0x9dc05485c70d32 0x12cc24d8501025a))) (q (q (w 0x9cc32442e38aaa 0x12cc24d850108ca 0x16ec1718555025a 0x9dc2aa849b05c6) (w 0x160411942e38a02 0x195a232c0d503fa 0xd9428d455580b6 0xe5228dc05b0152)) (q (w 0x33c06986d906ca 0x9dc34d805b0a36 0xe56171812d0152 0x101c1c987af1205) (w 0x34c06783950812 0x1a6c1b2805b0a36 0x9dc09680a90db2 0x155434d439385c6)))) (q (q (q (w 0x1b84463879e872b 0xe4c358827f013a 0x207a2aac25505c6 0x100c32a458186ca) (w 0x4b42aa85808b77 0x155617182770d36 0x23f414a826b0fcd 0x354362826b88fa)) (q (w 0x19d409685550b03 0x155617183930d62 0x16ec248815f1025 0xca406a840306ca) (w 0x1d7c26c869b013a 0x4b42018277072a 0xe4c35885550ebe 0x19d4096858105c6))) (q (q (w 0xca617183930d62 0x1ac21c9c0a908c9 0x1d7c37083930f3e 0x12cc362815f04aa) (w 0xb8c34d83290936 0x2702096c277025a 0x207c35342778776 0x14041b28a5f05c7)) (q (w 0xca613b865f0152 0x140406a87170da1 0x4321c9c2770cbe 0xb8a086c09d151a) (w 0xd941bb810d0ea2 0xe4c13b865f0a02 0xca435e410d8e3a 0x95438e8393021a)))))) (q (q (q (q (q (w 0x13f2086c12d0dc6 0x18841cb844f045a 0x2af212ac5c10bca 0x13ac53581b70d16) (w 0x95450e86bd04e6 0x118423183650806 0x12cc368849b0a02 0x9543cc871c84ab)) (q (w 0x4b4371810d0936 0x4b626984ec821b 0x1d8a12ac081033d 0x18a44c342778d22) (w 0x1eec3ac898685c7 0xf2453186668653 0x1ff4278805906aa 0x9dc0ca81af0366))) (q (q (w 0xd9415282ab08b6 0xb54355427782ee 0x9e4086872504ee 0x9dc281897a84ef) (w 0x1bd213bc10d06ca 0x2adc39e42d5851a 0xe562a183938f0e 0x8ea232ca1d0d79)) (q (w 0x212c10f423b8522 0x150e20a8a0289fb 0x1b9a2aac28b0549 0x13b2086c10d04ee) (w 0x1dc306427787ca 0x160608881150202 0x109a2ddc62d033d 0x135456443498692)))) (q (q (q (w 0x11dc14a85ba8b8f 0x26a452e45bb89de 0x13b42e384f08c13 0x13441945c784da) (w 0x195640c86768c93 0x1c0232bc13f042d 0x364519467380ba 0x1bd605e88b081b3)) (q (w 0x1ef238bc4b1138d 0x2a840da4751896a 0x6ee22f81ba8ecf 0xcba0e2c1630389) (w 0xfd4220432f868a 0x110613f80c70452 0x127c1c3843b0989 0x126c1f384e9076a))) (q (q (w 0x29123ccc4ff1172 0x9b42dd479f815a 0x18a424a882c8b77 0x27ba3d7c4fb122e) (w 0x67a3dec34d00a6 0x16ec25184d50562 0x203620387348563 0x15c2409c40f1585)) (q (w 0x16ca40cc29511f6 0x114a40fc5bd128e 0x1ef4174445392fe 0x149c29747bd85ce) (w 0x20b62f384548a4f 0x2192425c1410435 0x217e06a89e1092a 0x5fa452c2d31521))))) (q (q (q (q (w 0x1cd43de417f8caa 0x1ef640984328cab 0x13da456c5fb0afd 0x12ac11e48af92d6) (w 0x6f421348b1893a 0x22e612080e6837b 0x263a462c3f51409 0x1a7a463c05b06a2)) (q (w 0x206a34fc2a703de 0x4dc11f481b80b6 0x31408a48db8272 0x1fc09148df80e2) (w 0x48c19a809491f7 0x7440cf490380fe 0x24261a6848083a3 0x862369c6d30a69))) (q (q (w 0x2d443c494783fe 0x25ee1ac87f890f3 0xc240078013056d 0xa92184c2c9058e) (w 0x140c55f497f8a06 0x20024c3c3ef04f2 0x3d24d4c28702b2 0x10ac09149c7876e)) (q (w 0xf841b7838693c3 0x27be02b864486df 0x3b2501c3b91381 0x13f407646d38da6) (w 0x27e61fa89f889fb 0x114a426c84d05d5 0x114e43282330926 0x88a42fc85f092e)))) (q (q (q (w 0x35442f40c18182 0x217a504c15f10bf 0x4ca42fc15f05a6 0xee426243b7876e) (w 0x134c491836e943b 0x93e127811a86df 0xfae1f5848f0b45 0x19b22d1c15f0651)) (q (w 0x15941ed48ab9156 0x1596027887487b7 0x120243ac0d71431 0x64162492388be) (w 0x50a50cc2eb05ce 0x27c28c401b8036 0xb4c4204a33814a 0x29161fd83ea9083))) (q (q (w 0x1eec454822d08a9 0x29360fb82a29497 0x248a52ac5150acd 0x29fc11c4a6386a2) (w 0xf4c51b870a94cf 0x27142d44a6d8792 0x3d446c80f7015a 0x28f41d04a838762)) (q (w 0xa0c1fd84fa947b 0x13da543c2390ea2 0x106453f4a8d88c6 0x12b4550c3a10746) (w 0x2a341418ab1847a 0x298c2fa8759150e 0xecc25a89b50e3a 0xecc25a8ab0936b))))))) (q (q (q (q (q (q (w 0x55c2308916951b 0x114248bca8d0506 0xfec1cf82cd13d6 0xecc2308463122e) (w 0x1146546828302ae 0x137c5418a6d0e39 0x114454386210e8e 0x117c1d989b50e52)) (q (w 0x1146368872508c6 0xebc25a85050981 0x1b4438a87250dc6 0x1d4653f8750922f) (w 0x20ba4dac309070d 0x5c2417c4b508c6 0x21dc47e823f08b2 0x1c920b8c207096a))) (q (q (w 0x1c5425a868b04d6 0x1d641e9883e84d7 0x6d4417870b013a 0x12d4345845f02e2) (w 0x9ac3948725040e 0xe8a0b8c7150e3a 0x6d625a836d0756 0x1af435380a9118d)) (q (w 0x1ca412b813084d7 0x237410685011006 0x19043718291047a 0x12d4345826b024a) (w 0x9ae35e80a90e4a 0xe9c25688050dc5 0x6d4385826b07f6 0x1dba0dac725096a)))) (q (q (q (w 0x20be1fd826b86a2 0x23f6345802b0dc5 0x6d2135c46304d5 0x20d20dac72511fa) (w 0x55c22b48fd8b3a 0x1b8c3dd82910472 0x118422f83d3107e 0xdf222bc0a9059a)) (q (w 0x17ec40a47d18fa2 0xbbc178880f0bb6 0xbbe1a886f705e6 0xac654a84590561) (w 0xf2415888510d4d 0x2a422b872905de 0x1a2c1fd8a130e16 0x9ae13582cd0d7a))) (q (q (w 0x1b2419d833312f9 0x8340218a7f0b52 0xa444028239041e 0x9ac09286410dc6) (w 0x1c9425a868b036a 0x197c48b871d02e2 0x5c6368871508a2 0x1c7a0dac1bb09c1)) (q (w 0x106416f415982b2 0x288c2e9426b8746 0x2b450a85fd035a 0x3d40c186f5134e) (w 0x1a0a158c7c501ee 0x14141d98687035a 0x3bc03c86910cfe 0x2a9c0d685d280f3))))) (q (q (q (q (w 0x269c05685050766 0xac403c80f10dea 0xa8c0f882a50f8a 0x6b436f40798506) (w 0xac61d983bb0dc2 0x1f14158895101ed 0xe8a158c6dd0dce 0xaa4282841b0962)) (q (w 0x7ac18282bb0572 0x46c19e80850332 0x1e40568107023e 0xac446c80f50506) (w 0x269c07b806100d2 0x1a607b80f500c2 0x1e629b87b3117d 0xac60a082c30f55))) (q (q (w 0xbbe35b810d0d71 0x25fa178c475111d 0x19fa179c2790522 0x1fe219ec683021a) (w 0xb7a228c963021a 0x10c222bc333001e 0x140c1d883ef0826 0x19062088a0a87df)) (q (w 0x29c07680190701 0x175c3ba85e10a72 0x1bd6148877a8033 0x40e26a82670205) (w 0x21c2133c25b0cad 0x1e6a32bc15311e6 0x12b41ce46f7818e 0xaec1ce471f8942)))) (q (q (q (w 0x14942d0477b8572 0xf4c4ad85ac8f37 0x43436547ab8792 0x17c423947c58d9a) (w 0x100c1f544738ac6 0x1fe61a987de8be3 0x236411c803b0b59 0x201414880f7041e)) (q (w 0x29c2428c6dd0966 0x17c4384487193a2 0x37c42883bb12f2 0x223e1dd890c90a3) (w 0xa922b7c2d30add 0x8c3f648bf9186 0x1e6438b833c8047 0x1fb62588a74867b))) (q (q (w 0x160c2f48629115d 0x22be0af8a5d0afe 0x44003800d0b5d 0x245e1888ab891e7) (w 0xa2e7c5cf0815 0xe0fe80a30156 0x1152296c0a30a59 0xdf24a8c16505ae)) (q (w 0x291c305495b86d2 0x1a2c33c849306ce 0xe7c19d82de92fb 0x341d884130246) (w 0x15341fd85a292ff 0x77c047817d0246 0x11740af80470546 0x3dc00689c30b56)))))) (q (q (q (q (q (w 0x192c47980f5013a 0x212047c0070022 0x3408d811f0832 0x1a40fc40858332) (w 0x23c04281070546 0x270407a869507a6 0x1a1c34884b10766 0x6640c9828312fe)) (q (w 0x3400885d311e6 0x1a61bb864b000e 0x342e987ed0d21 0x1c02042c0070022) (w 0x174c04281078766 0x3400380110c96 0x1a60348a5d0cd2 0x21609b81350cf9))) (q (q (w 0xecc07b81830985 0x46e32586910962 0x21608d80850d21 0x1a4402383b301ed) (w 0x46e32581df02fa 0x27410c81971249 0xecc4e080f50d2a 0x46c479864b0962)) (q (w 0x2142d5815f0d22 0x160c3d485530c52 0x7f4034857b0afe 0x1c00680110ba6) (w 0x12c41358a1280d3 0x192c38083ad06da 0x16b40068011000e 0x1c00885d300d2)))) (q (q (q (w 0x11643344069801a 0x192c5218690810b 0x60e2f886868237 0x65e479864b142a) (w 0xd940fe82d310c9 0x6b434a419982be 0xa0c40f426b821a 0x14442d3837d011e)) (q (w 0x3dc04e806b0562 0x1a2c33c8a110776 0x7f43a5810d0d2a 0x66406b815f06ca) (w 0x192c08d867f0b56 0x44006800705a6 0x9ac343408f80d2 0x1a408d867f011e))) (q (q (w 0x23c22c8196811f 0xb7a034c69100d2 0xeec3c9408f8666 0x192c44788f28237) (w 0x177c48c86830306 0x60e008800d000e 0x44034891f0bbd 0x23cc09b800d000e)) (q (w 0x19b413988aa80d3 0x1a44cb866c832f 0x297c334406991e6 0x111423689e28333) (w 0x1134334848d08b2 0x9ae09d81351522 0x26ac158c5f10d05 0xeb6479864b0a02))))) (q (q (q (q (w 0x1a542f486251341 0x60c1d6826b08bb 0xd0c16884050d22 0xcf422e426b80d2) (w 0x2121d6c26b0d0e 0xe7c2e9445d9522 0x1c00883fb0812 0xeb422e457b801a)) (q (w 0x15ec16888f3142a 0xeec006832705be 0x192c034826b0d0e 0x1c00887010306) (w 0x4d444b4069801a 0x60e222847b0276 0x3400880070e01 0x17543ac84fa84d7))) (q (q (w 0x4dc09c8a28875b 0x117649984488273 0x177c14881390561 0x19d400680070022) (w 0x19a40fb867c8273 0x15bc0928a09002a 0x1c008806905a6 0x19d409b8135001a)) (q (w 0x64c0c141378272 0x1c020c1c13b026a 0x340038011026e 0x4dc06a8068826f) (w 0x23c44a941378272 0x7a20c9c09d01ca 0x2aec33642b194aa 0x15be4d0869489f7)))) (q (q (q (w 0x15bc28085a30331 0xd4421185d50eb2 0x174c25881390cea 0x340088007026e) (w 0x131c4f1457b8d22 0x140427884ed08da 0x165c3ac856e8c97 0x16c1c382bf0cee)) (q (w 0x16b42d583ab06da 0x1a540c183d308b2 0x174c33a83510c96 0x340088007026e) (w 0x19da2b7c3c90d22 0x27415f82190f36 0xdb44c2805b070e 0x11642d685ab0756))) (q (q (w 0x174c34a818307a6 0x340088007026e 0x13ec09c869103fa 0x15bc12b82790792) (w 0x4de034857b0cea 0xc7628082790639 0x1c0088a130e01 0x4420185d3001a)) (q (w 0x4dc1fd800d000e 0x15be142896089f7 0x1404258805b0331 0xa1c0dd419980d2) (w 0xb0423787368af7 0x60c02d80848c97 0x16aa042c19900d2 0x60c034845900b6)))))))))) (q (q (q (q (q (w 0x9ac0428683021a 0x19d400680070022 0x3a2042c4fb0cfe 0xbb439a88c9019a) (w 0x14e43dd87d912a2 0x120430085f50bf2 0x4ec09a844908da 0x4e41a8868b0cf2)) (q (w 0x1a404284fb0cfe 0x66609b840507fe 0x19d427d831d0595 0xbb218ec00704d6) (w 0x17e417a87d90582 0x1a2c33c84810332 0x21427d867f06a2 0x1124236840507fe))) (q (q (w 0x4ec09a831d026e 0x1a5423689b0826f 0x694342897c8333 0x1eec4e5822f1146) (w 0x124c2c18557108e 0x16842cc8597092e 0xb2c33b86670616 0x57c0cc8449057e)) (q (w 0x60c1e984590b56 0x9ac03481370d2a 0x4e427d867f010a 0x4d400680070022) (w 0x27c2042c3510276 0xcf4343413790c2 0x22f43434139810a 0x12cc11d4085810a)))) (q (q (q (w 0x214341885f0bbe 0x4e40c184590b56 0x44006800700d2 0x4e618c8430810b) (w 0x1bda042c08511e5 0x214380413b87d2 0x1e0068011000e 0x3625a82910485)) (q (w 0x4625883af0739 0xaec15c84130e02 0xec43dc4085800e 0xae408383a28307) (w 0x1c02083c0070576 0x41e08381998962 0x192a11dc46f09bd 0xae41d1424387ae))) (q (q (w 0x29c28b426b8576 0xfa41c3431d8142 0x5760ae874c89f7 0x1832325c8bd0e01) (w 0xbe417f819914be 0x20e2333c007060a 0xd4409281e70df6 0x24c40ee801500b6)) (q (w 0x2144ea81070be6 0x1c18282f905fe 0x177a042c6670b56 0x66414180850e62) (w 0xbfc41d8930810b 0x199e003830505f2 0x16aa33ac4bb0fd5 0x188c2f3845908d6))))) (q (w 0xe7426183fb09ea 0x66400382bb0572 0x14042d886750992 0xbfc49882b7057a) (w 0x214003830505f2 0x21638086670bbe 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509329334361160360861263421866418182),(3,163),(4,119860593524869),(5,136903694934163),(6,968380035039117478),(7,119860593524871),(8,9187491980683735875782),(9,119860593524883),(10,657604719426961424),(12,13023815693936053395461),(13,1315075283132653589),(17,76171071437359853291774085),(20,1044959372592316565),(21,1121502422369640610),(22,76170886807767536089759877),(34,891803995416363143),(36,10330568516986596392967),(52,1335320),(60,15827698275141298602004),(66,7932915183501003751487),(71,14027382918),(76,12544200348019135275027),(77,14429888659),(96,959370086871089305),(108,3210102794234831904775),(109,1108007568553853107),(110,25994340335139282386731012),(113,6510272544),(124,972861642084851845),(129,9334921800491271078035),(131,968358042323173508),(132,8154397726069541183630),(133,8154397733217776050318),(134,16979255381),(135,1157518020081016917),(141,1153058408905498777),(149,2150175606465360032561456377667590),(150,1153060607593504956),(151,77380587521253595862704290),(152,4612122914324513988628),(153,1153045214430691535),(155,11400479695804758941721),(156,9445746397715736699085),(157,123709488275637),(161,1315075283132653572),(162,1315079681447600132),(165,761166616981053492),(170,810742502202318980),(172,2150098843603716459575852614696964),(174,732948756871153048499234332676),(179,14646958014196714102790),(184,7181353014),(185,95668787273862),(186,100067236438150),(188,27717460062),(191,3578974621465345032200),(192,7121289989798489170068),(193,123709488152729),(199,1806001728584532012),(201,812155164624347527336851349525),(203,139101174259764),(204,1112507315259490436),(206,1585320401323090000),(207,102266259734690),(213,11363685274753373192237),(214,563003285574426679),(218,7707625171273014369665196663193646),(220,999917878961578119),(221,37782953658532082238308398),(222,436900846270545952),(226,1612459094592331823),(228,1396146124410445839),(229,990904630581239962),(230,15680011712221449338894),(232,860289795288826018),(236,9445602259434291494928),(238,1153027619626958993),(253,14130629346659406372886),(258,1396149973036507155),(282,549490837424848966),(283,123709890871443),(284,12752183462),(285,1711436586065559629),(288,2892057),(289,1711554783766814797),(292,114852565035847539765919788),(293,126035017979635242799349786),(295,104466289746062),(296,999904682607755406),(298,837764099563708551),(306,1153027619358580898),(307,11363757328498919055401),(308,103915996954786),(309,74356907868102526896226436),(310,139100905914530),(311,106115020243117),(315,1153060609606770876),(317,12282405037),(318,1153060604975915181),(325,869299743725289634),(330,105015642783906),(332,2695479),(333,10330559516384411435016),(342,80273342496835),(344,32038674262801896899411984),(345,548888),(346,655427),(347,887298196832829572),(348,896305396087570564),(349,950348591616016516),(350,124804368744580),(354,1459212463857246212),(357,116561924366468),(362,1126006022332702901),(367,13826056326),(369,237518537343014),(375,1139528367697461300),(376,139103322087617),(377,139103321989303),(378,15053020595190753755202),(380,923326993851793540),(382,1661872247662780441),(383,932334193106534532),(385,12618009843414642122777),(386,986377388634980484),(387,10920688686960707051537),(388,119861063303365),(391,309517049565613613484863782953),(393,12544276913065118244884),(398,14942245541958624911366),(401,1153027620096778402),(402,136904298914002),(404,27716730918),(407,5839118344),(408,15680155845003858984974),(412,745559),(414,139104932864163),(420,12986944728737727643665),(421,12987985061900783452168),(423,1585320400853245984),(431,15034097808),(432,53332153090110),(437,1112516665537896612),(439,77380587557297238369304789),(440,14295687315),(441,135254628827351),(450,8560307183028324827285),(454,1022438075987951764),(457,762659318920820336917485920260),(458,960734560909759639418044620804),(460,12752216206),(461,1616933016667816061),(463,122060287959238),(466,3121521),(470,23690199102),(475,9445746396616023728281),(483,9224385468831423414426),(492,262472305979671137239970709570),(493,307041169708493863709275947074),(501,770135),(503,1139534415212847257),(530,1153060605781156002),(544,16980287669),(552,9335034403677772824780),(553,3210048751039303434262),(555,119860794851527),(558,1657448920840962128),(562,126037158072189611890327607),(563,1958062),(564,8389402711),(569,37480722275684918933962796),(573,138554371571884),(574,136901949841589),(578,10330613552982870114321),(579,233653469315120),(588,140754199961769),(596,51177427936563469212387987541813526534),(613,1711436585126027349),(614,1711436585125765173),(619,138555311210687),(626,563003284903133216),(633,37480722203628425615786028),(637,1013428677710069956),(638,18135842811238431282331656),(645,1751936540138848260),(646,106115490046128),(647,1769950938648330244),(648,1787965337157812228),(649,4612100396326377136148),(650,1751958533056086060),(651,1823994134176776196),(652,1842008532686258180),(653,3210116303933598277654),(654,15385147558008749203476),(655,1585320401322582033),(656,423386197419958294),(657,11400650838089163833364),(658,3547445),(659,1265541735216627734),(661,3481873),(662,14647097636781151133702),(665,3449113),(667,3514649),(668,3547417),(671,3318049),(672,3350817),(673,1153045214162182334),(674,3219749),(675,3252517),(677,262460819745340580137078677510),(680,13826056335),(681,3481897),(682,9445602263833748275362),(683,3547433),(684,1769972931565568044),(685,999917878962143366),(686,1783483730447679532),(687,14499618272979467206722),(688,1819512527466643500),(689,1842030525603495980),(690,10330415394599735599109),(695,25636069431),(696,999899734268543138),(699,262463237744544753136515039236),(700,2548009),(701,309517956370694817696558039095),(702,3449143),(704,9150575965740274655380),(705,3547447),(706,14942340134597927993410),(707,10330613552982870097937),(709,3350845),(710,3910993502292410744876),(712,999917878962143422),(713,3252549),(717,22079701072),(718,3481929),(719,235850613440520),(721,227055459819561),(722,25637412986),(723,119688268305299409180672066),(724,80273342496875),(725,756685010740740136),(726,954843394345042004),(727,105562915258500),(728,1134987379439861884),(730,12138340443856163864596),(731,3579091711206292094993),(733,9335178522162437144738),(735,2810153),(737,2150098843603716468584700197396484),(739,1153060607593136290),(741,6247145584145743035067464222392326),(742,196819158351879),(743,262472306053458114634320543810),(745,963850593599782998),(750,3514721),(751,819735405523927094),(753,2941225),(755,3449191),(756,3481959),(759,3210116308882340356121),(760,794711),(761,684627416702812184),(765,3481969),(766,1008886589873487968),(769,1860053722890649650),(770,810728206269186100),(771,51177427936563469212387987540404125700),(772,423372453524709417),(773,262470492037476332793191841836),(774,136354073264332),(776,25569361968),(777,10330424396850718212115),(782,3137877),(783,9445602263833748193425),(790,1126004373065261239),(791,123314344747336099095494722),(796,860283745827127432),(800,9445746394417134690449),(801,17614096554156082120614521895129235460),(804,1477234008789426183),(805,8302003213201853956228),(810,54500497985454437489163651991176626182),(811,1044952223686230149),(816,1387177408666705956),(821,1333088032106160135),(823,8191327264454321799303),(824,51509734935509093791522631834990166022),(825,9150274191577006022788),(827,180326417072136),(829,3579082725450399875080),(832,3394592769463074103316),(836,1612459095062143014),(838,1108003719927611487),(839,9298203972522206658692),(841,188022327492630),(847,633901772789642017670159417489),(852,1531292598890307652),(858,140754200223957),(863,10330559500991047294984),(867,1491011),(868,869296994543485073),(873,2951794321361308123144),(877,14647012062339038109700),(882,983009018435182895615164186628),(886,1153027619291512994),(888,15053020599039849799746),(890,118210453495986),(892,222657547345936),(894,15385147574503235821645),(896,136349240836228),(898,16980336855),(902,1477224662806372377),(907,139104932864215),(911,999917878962077875),(915,202316515500080),(917,15089828501747556081668),(919,188022797295698),(920,135252682399925),(921,210015110283326),(922,32039855016569794759639046),(924,210013029818430),(925,11363577188362316300313),(926,11363577188362450542617),(927,106115020243097),(928,3383639),(929,3383607),(930,2547993),(931,3416445),(932,1531276106215890964),(934,89471283784231328468238340),(935,517249969098023311461261407400700556984364),(936,8191327264457878986935),(937,2535571103424878000936832075292727),(938,1396149973036736534),(939,1531274456680013844),(940,3383679),(941,3137917),(942,563017030879117392),(943,141304224751712),(944,141303955292256),(945,106115691282594),(946,68725785624624),(947,135252212621460),(948,113260906021007),(949,436900847076171858),(950,3137889),(951,549492487162036256),(952,3449141),(953,197368176328726),(954,3416405),(955,29319919527918515348176916),(956,15637938216),(957,609133602681357510002217107588),(958,3449173),(959,118759403757715),(960,136904298635417),(961,135802303979668),(962,869296994543542434),(963,11363577185613537116185),(964,25703579728),(965,3023207),(966,14899667119),(967,168797668150216573936684183442075429158916),(968,24696717357),(969,140754200232119),(970,563003285574426644),(971,1139534413736255650),(972,139104932864213),(974,47834124697608),(975,122060555886739),(976,3023129),(977,84122639433780),(978,1139529467276443801),(979,105015844151461),(980,3416373),(981,4361203391989789400602839052197981),(982,29319845709414273399390228),(983,51681207705638),(984,104465886994601),(985,3514709),(986,9297843613625530097688),(987,1153058408905384089),(989,3383655),(990,9445849982156702089420),(991,11363577184513824161817),(992,1139547607875887252),(993,14429741110),(994,1139528367697477686),(995,3121461),(996,1391681012522254396),(997,37783433282875301464145940),(998,106115489980583),(999,1724931989905834064),(1000,102770058275970783923052564),(1001,3449175),(1002,202315508604967),(1003,140750441865392),(1004,3449161),(1005,2892105),(1006,436899746087698440),(1007,3579091732649788833800),(1008,4612077865683521019929),(1009,25703268390),(1010,37480722203628425615786033),(1011,103366375415981),(1012,563001635836862481),(1013,1135034664614461636),(1015,37783433305410893599178784),(1016,19931988016),(1017,1661854653530554404),(1018,11990861078954968186946),(1019,100617461989524),(1020,3579091727149680435208),(1021,2793801),(1022,1116998822943662096),(1023,6715412059134997479449),(1024,1396149973036736550),(1025,7121298999747663904913),(1026,135252883726514),(1027,869298644079460514),(1028,3910984495093021786156),(1029,37783433354950489835978772),(1030,262472003526832783400886222854),(1031,193520556802080),(1032,1153058409375523029),(1033,136354543165644),(1034,111225750602444116205338690),(1035,3514697),(1036,999899734134243473),(1037,1589793210597842964),(1038,140750441808034),(1040,37783433282889047305846804),(1041,262472003526792244406432153644),(1042,114860497212360430753120276),(1043,14020088513049064480837),(1044,103366375415972),(1045,1950085029682266120),(1046,28253405222),(1047,122603734573088),(1048,1720481173145075761),(1049,180326417088520),(1050,1477234008789426201),(1051,120958897053836),(1053,118210453495989),(1054,180326282944580),(1055,15200680126069894455316),(1056,1477228511097069593),(1057,136354543149262),(1058,105565801324718),(1060,486442092378849312),(1061,11363433067675876753413),(1062,2951794321361308139528),(1063,8707709976289488437393),(1064,1121512867729973332),(1065,1481731012152557588),(1066,103366241058837),(1067,1139548159443697837),(1068,92368640614409),(1069,29319845686869884097691656),(1070,391858251719172118),(1071,47832447131673),(1073,1265559329550417942),(1074,26297162157928486757777430),(1075,421967748591690496340042742049644080152580),(1076,10330424401798990340103),(1077,1612410726886596646),(1078,1396146124611698710),(1079,972894631594459229),(1080,53331011960870),(1081,1261030437799796758),(1082,14647106643980540108804),(1083,136904768676053),(1084,120960574783635),(1085,936845491127328910),(1086,120960776315013),(1087,1261030437799796756),(1088,963862685744357416),(1089,115460667506835),(1090,1013431976379195575),(1091,1121531562716471449),(1092,8265069183311872639112),(1093,136904768675993),(1094,8597155632980245651604),(1095,1121520015226888345),(1096,1711436586065240109),(1097,68726725263408),(1098,549498534475718697),(1100,1121531562716569753),(1101,8302025743849005637831),(1102,1261021641035644935),(1103,1661854653530554376),(1104,972895731307806868),(1105,1333091880732508185),(1106,196818420293673),(1107,24025653318),(1108,227054990180374),(1110,3023159),(1111,34088551882793),(1112,15235268791),(1113,180324604715016),(1114,1153045214162247888),(1115,3137895),(1116,1589788262325731348),(1117,187472101801992),(1118,136904298913985),(1119,1153027620231037090),(1120,2941257),(1121,106115557081250),(1122,1153060608667197633),(1123,3579091711206761898004),(1124,15089819494548301324294),(1125,1013422626436186257),(1126,136904768684215),(1127,1153027619761291426),(1128,24025980998),(1129,9445872513348709916853),(1130,1153045214564933848),(1131,1153045214363582679),(1132,14496768133),(1133,16510279843),(1134,140750441693329),(1135,990909028627521669),(1136,122058542555271),(1137,1126004373065261234),(1138,124255820685381),(1139,9445872482560035274900),(1140,122058542801031),(1141,9187437930889862357145),(1142,563009333223882800),(1143,124807187701924),(1146,262470492037476332793527459884),(1147,1017921279804940452),(1148,24025686054),(1149,122059683774609),(1150,1914083172644364313),(1151,202865264607240),(1152,38486128336904),(1153,932349588282679432),(1154,210030747377758),(1155,140750441865391),(1156,24696946765),(1157,1301598570319036460),(1158,1121520016770474167),(1159,1134986279256465449),(1160,954842291477291049),(1161,792725353370058887),(1162,1153027619291496610),(1163,180326148710470),(1165,1139516821281816738),(1166,68725785305105),(1167,12953510054),(1168,105562780344361),(1169,24696938576),(1170,25636610110),(1171,138004548583588),(1172,140754200363191),(1173,1612342547366469673),(1174,990910679573217461),(1175,136354408882380),(1176,119860593524928),(1178,792728651904958600),(1179,12987070831176964505632),(1180,1135026966690889852),(1181,1153027620096835647),(1182,208915598762076),(1183,1711436584052031547),(1184,210014908588079),(1185,874052166588616535034426499080),(1186,117110941868213),(1187,1387141674538803220),(1188,136903694672041),(1189,196819158228999),(1190,10330559509787811454981),(1191,119311306506264),(1192,24025423879),(1193,990910129817288852),(1194,1477224662940590105),(1195,210014908981327),(1196,990910129816248341),(1197,1531274456545263635),(1198,118761684983879),(1199,1720442134375030846),(1200,25636094011),(1201,981902380337037398),(1202,3579091739247529984008),(1203,3579091732649654616072),(1204,4462662491399139192998252698083336),(1205,24025980966),(1206,1121520015226773657),(1207,139104865722574),(1208,9335115471767049961634),(1209,1117011469273759942),(1210,1333095729023189000),(1211,136354073264205),(1212,1121515609998917656),(1213,68010121088617062100770900),(1216,1616826354777866278),(1217,14610298741271156064322),(1218,1121517267924459668),(1219,139103321989282),(1220,28991799358),(1221,122609976574144),(1222,123159329734855),(1223,29319919473846178935898120),(1224,9297978721614351212598),(1225,106115020128404),(1226,9445687834975312445456),(1228,29319919527918515347783700),(1229,27716960318),(1230,23690428510),(1231,549492487162134560),(1232,25636610142),(1233,936845491261546636),(1234,792713258406576263),(1235,136349710721158),(1236,1396146124611772457),(1237,140754200223897),(1238,193520556818524),(1239,1585320401456799761),(1240,68726725247056),(1241,3023157),(1242,8117549295912521187534),(1243,119687567288493311217205314),(1244,28521922608),(1245,227061433081943),(1246,47831977173000),(1247,13826056329),(1248,1139547611432943809),(1250,972895729294057607),(1251,123709353566356),(1252,118757524643975),(1253,24025776207),(1254,436899746758918176),(1255,135805256892580),(1257,103366241132692),(1258,1008926177124515936),(1259,1108004270019092678),(1260,815243901531111464),(1261,4575269945379467411500),(1262,12752183335),(1263,47831977238545),(1264,1157548813856522382),(1265,67077457821776),(1266,18858246192),(1267,2535563671855448907461402672087084),(1268,3137865),(1270,47834460373014),(1271,136349105725449),(1272,12617964804669589348377),(1273,1387141674270367764),(1274,9187491980684071469249),(1275,990910679573217413),(1276,1153060609606721729),(1277,14496997529),(1278,103366241099924),(1279,436900846270660640),(1280,6510272594),(1281,9335174032858474356889),(1282,1153060608667254977),(1283,1139548159443837116),(1284,391851654179528729),(1286,140754200232105),(1287,1108004270019068111),(1288,136904298406036),(1289,136904097587413),(1290,1121523865665151129),(1291,8389378115),(1292,12102523324817591599174),(1293,140750440882225),(1294,1153058409375506585),(1295,1013431976445321297),(1296,999917878962151559),(1297,136904768684247),(1298,1108007568822436055),(1299,2932803),(1300,968378385771675814),(1301,9076798001593970188423),(1302,869298093988085922),(1303,138003609223383),(1304,990910679572709523),(1305,15089733919008555704326),(1306,138554371571901),(1307,1121517267924459673),(1308,67073900716079),(1309,187479014482007),(1310,9076798002144061407415),(1311,14496768021),(1312,14497259673),(1313,16711852185),(1314,1826903),(1316,14094452012776959737950),(1317,1860034479557959735),(1318,869299194304995473),(1319,15385147560759206117436),(1320,981897982155882520),(1321,27717525626),(1323,14020088513049064284205),(1324,100067437764742),(1325,180325746081860),(1326,1396149973036736553),(1327,140754200477865),(1328,549492487162134608),(1329,24696938593),(1330,4575269945379467411493),(1331,113263053881527),(1332,315278364946776089),(1333,135802303979684),(1335,972895729294188679),(1336,24696856624),(1337,116010624778388),(1338,136905708208297),(1339,136903627448473),(1340,1333091880732491801),(1341,4575269946479180365861),(1342,74356907868128919201980564),(1343,13826056359),(1344,1107991623487602860),(1346,1783483730447704105),(1347,1720493819341234342),(1348,140754468479166),(1349,95668787273871),(1351,140754468479159),(1352,196817279442985),(1353,120958896726156),(1355,981897982156013608),(1356,1044931882184417416),(1357,1153027619761234082),(1358,114859316620739711664037924),(1359,8264952076524132671509),(1360,1108004270019068071),(1361,103366375415977),(1362,792729751416569992),(1364,9335043388883439091857),(1365,105015642857634),(1366,68724174864422),(1367,1477227411719389189),(1370,9445854485756463677593),(1375,9445872497404247769250),(1376,1117016417277452433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140452f85a30b55 0x24c41fd89a10b62 0xc1417f860d0332 0x1d642ef800705f2) (w 0x116428087ea88d7 0x19d62d5866794be 0xaec15c846b074d 0x199a235c0070332)) (q (w 0x66449882b7057a 0xbe418282ff0c1a 0x17a41714667800e 0x16b2171c57f0b06) (w 0xe8c33883ab0f7e 0x16a411980d1019a 0xa6a156c1fd055a 0xae41d3429b80b6))) (q (q (w 0xfec17146798576 0x16ac0af82ad0cf2 0xa14235856d0cce 0x17cc15d82b90bbe) (w 0x2143028199020e 0xbe418282ff0c1a 0x55422e4107800e 0x8e40b9819106a2)) (q (w 0x275415b82bd0bea 0xbe417f8931117a 0xab60bb8007060a 0xab422ec9dd0651) (w 0x183408380850506 0x1c18282f905fe 0x66415b82bd0cea 0xbe417f89310c1a)))) (q (q (q (w 0x6643468007060a 0x21600382bb0572 0x254083c07d1185 0x16dc00a88030d92) (w 0x2a401585ab00da 0x20ec4028605041a 0x17cc1ae85ad0522 0xe9c1d983ab07f6)) (q (w 0xaec15c841d0746 0xc1417f89310962 0x2752015c00705f2 0xbfc498802b117a) (w 0xae00382f9060a 0xaec15c84130021 0x12c41354011800e 0x14042d8406d800e))) (q (q (w 0x108c00a87ab03ba 0x24c41d682b7135e 0xd441d985f3010a 0xbfc00889d500da) (w 0x666003830505f2 0x16c408c85010d3d 0x541e483d30222 0x95c1d689af0846)) (q (w 0x1c1a885250e7a 0x66430280cb1312 0xecc1d585f30b5a 0x177c042893100da) (w 0xbfc00889d50056 0xe9c003830505f2 0x1c25882bb0572 0xa943d382aa8023))))) (q (q (q (q (w 0xadc15e87ea802b 0x1122015c00705f2 0x1a34008406d88f6 0x1c15d82b90962) (w 0x2161d483868023 0xaa008c0110e01 0x52c2d6844108b2 0x444b182130b52)) (q (w 0x1c18282f905fe 0x6664a289308057 0x177a135c4d70479 0x17cc1698a090332) (w 0x258c15d82b711d6 0xc1417c82ff0022 0x66601585ab000e 0x9aa129c2530479))) (q (q (w 0xc14008819908a2 0x81c25782ff05f2 0xaf400382bb0966 0x28243c08a5084d7) (w 0x16ac13585df05a6 0xbe400889630056 0xae003830505fe 0xd940158a0113a9)) (q (w 0x440cc85ad12c6 0x1c17c82ff060a 0x1b60aa806c8057 0x27520aac1af11ed) (w 0xa8c282828306c2 0xbfc00889630dda 0x9d4003830505f2 0x1b40aa85af0322)))) (q (q (q (w 0xadc15e87eb08b2 0x258c086802b06ca 0xc1417c82ff0022 0xed427d402b800e) (w 0x16b400382bb056e 0x17c44b1402b8056 0xbfc01589d50022 0x1c04003830505f2)) (q (w 0xdec3fd8a5a8057 0x19c2e9406d86ca 0x4dc39e415580c2 0x2234114413786ca) (w 0x124424b88208333 0x2a720d7c523043a 0x88a135c7a90e8e 0x130a156c4a709ce))) (q (q (w 0x57c43642b7887e 0x25c19b80908573 0xbe60f788c2857b 0xc160af82d308a5) (w 0x12c0b2852701d5 0x996132881c82cb 0xd864fc849b14bd 0xdee540820d033d)) (q (w 0x221d6c05b12e9 0x10fe1f983e3057a 0x11261f983e30011 0xa92228c25902b1) (w 0x103451244538a0e 0x11ee20b830888d7 0x87a257c2731469 0x156a0d1c1a50346)))))) (q (q (q (q (q (w 0x178c54844d78826 0xeec52044e782fa 0x148e2c2856089f7 0xc3c54881df0735) (w 0x1ac44d586b905a6 0x1e4c35786bd0d66 0xe6e3db86970776 0x1b0c4d584fb05dd)) (q (w 0x2714008439b8736 0x4600588d901ee 0xe6e1cd85050d61 0x297a293c14b0d6d) (w 0x1b0c358855b8a02 0x16a62f886b90962 0xca43a685471305 0x1abc0af86bd0d66))) (q (q (w 0x1c3416182c10aaa 0x17d42fc85570fb2 0x11b423b84810c02 0x1ae44d5864f00b6) (w 0x1adc2d486970be2 0x1b0c13c850106a2 0x179c34445558cda 0x188c0af85ab8b06)) (q (w 0xa4427b86af0c52 0x131c15285ad8506 0x140413c855509d6 0x15562d486970d86) (w 0xe1c408843b1189 0x15541d5836d07ea 0x17c435c86c30a02 0x1e64177443b8d62)))) (q (q (q (w 0x1c5c21d86bb0d86 0xbbe361843b0d76 0xaa40ef89df03b1 0x141433686970b5a) (w 0x1ae41cd864f0992 0x11640ecc2ef117a 0x13141da85268737 0x22f435c85050d7a)) (q (w 0x15420ecc1d90736 0xcb42e7439b8676 0x111c18f80228877 0x2982011c14f088a) (w 0xd4417784c907a6 0x1546264899c8a4f 0x230422a455585de 0x203a2d6c8350b53))) (q (q (w 0x79c18345af9036 0xa141438808860f 0x15562aa89ac8b63 0x284c23dc41908f5) (w 0x1adc1b683870bbf 0x178e17783c907a6 0x13dc31485ab0c45 0x6ec1a889b08b57)) (q (w 0xa1435983ff080a 0xbbc26485ab050e 0x178e2f1815f0aaa 0x178c2f9c4690d71) (w 0x28f22f1c6c105de 0x2012302c3fb0522 0x149c35b46678966 0xb343f189a08ceb))))) (q (q (q (q (w 0x8e425681570746 0xbbc3028291100a 0x1b042f186af0966 0x1ae423482ee8bc7) (w 0x17ca2f1c6c10bc6 0xbbc22c84c30962 0x178e2f186970d82 0xbba0fdc1fb0e65)) (q (w 0x57439a45f3924a 0x1f64102870d0586 0x18a431185830aae 0x260c47a85470be6) (w 0x1acc26f846f08e2 0x16c1a884c90d7a 0x10141ff82ef07a6 0x6ec3ae415d8a4e))) (q (q (w 0x1d642f98285050e 0xffc202815d0c1e 0x132435983d30a4e 0x57634b835105de) (w 0x1ae2102c1e50915 0x178c1d5848b8be2 0xf4c3ae45278d82 0x13241a885270d6e)) (q (w 0xbbc14386b30376 0x1552293c2850d82 0x1b0417783cd07fe 0x193c16783028aab) (w 0x1adc1d583b90d72 0x1f4c2ee842307a6 0x10144d086230c4e 0xb3e36082ef068e)))) (q (q (q (w 0x178c16785550a4d 0x100c06a81fa859f 0xeac1dc86b90c9e 0x5240df41fb85de) (w 0x29340fb876300e6 0x147c23682570c66 0x1d1c2ee84df09c6 0x5742f986210c4e)) (q (w 0x6b435c83b30c9e 0x1adc1e984c90cda 0xb3c17785e303f6 0xcec091415d8d82) (w 0x12b411c83a714fe 0x19d41fd86670522 0x1abc25985e30756 0x57624586c102ba))) (q (q (w 0x1b040ae81d90d75 0x233c17c861e82bb 0x7ee45c842883b3 0x1442167c4b5074d) (w 0x48217cc0510096 0x1cd2083c2a3020e 0x2892181c2d705a2 0xe7219dc4b10766)) (q (w 0xfe425883ab06da 0xd741fcc98d0602 0xc641fc448b8632 0xe74166844c87f3) (w 0x108a1cec3630926 0x17521a1c4050686 0xfec3ef45278652 0x15561d183a1059a))))))) (q (q (q (q (q (q (w 0x24a2f1c5930589 0x230c41b45f380f6 0x254a0f7c1ef0d92 0x16409346058592) (w 0x18ce4a783888c3f 0x9601283210595 0x74612681b103a1 0x93650789bf0745)) (q (w 0xb2e364828d0731 0xc8614588070fcd 0x2ce05980c30055 0x30e32c810d0cb5) (w 0xe66387810d0e31 0x4be1398503025d 0xbee17b82fb0835 0x54c111820b0055))) (q (q (w 0x3fc090441b8452 0x19b625989c08c9f 0xcea33ac5011355 0xa3c3d8433b882e) (w 0x32606486568cf3 0xc82081c28d0205 0xf841b7428f851e 0xdbe22f84728643)) (q (w 0x47a129c20d04a5 0xcd41fc44738522 0xfe65078a7c866b 0xa0b2c0d102c9) (w 0x119436840038566 0xaa231c46308c2 0x1f4c1cb40098012 0x13d44cf862301c2)))) (q (q (q (w 0x34446440e18806 0x184a075c0ed01d6 0x14402585191192 0x91411840eb81d6) (w 0x2d45184247848e 0x9c428282a4816b 0x104c09c88b4872f 0x3dc01e84d68273)) (q (w 0x1202232c1830762 0x1d242e7436f86de 0xcfc0ed846689af 0x111a0edc2dd0246) (w 0x71c22a42dd871a 0xe361f68938867f 0x24a2233ca150dd1 0x199406a86d70ec2))) (q (q (w 0x116438d841d08ce 0x43c3db44678d5a 0x184e38d86ad0e52 0x273c36b813d0f0d) (w 0xafc22c849914be 0x14943ba80a906fe 0x17242e0810f0296 0x1ab41b287290d26)) (q (w 0x119c38886130cca 0x1d84506414b8e36 0x4f40ef818688cf 0x52c1da84668933) (w 0x29d20a5c6ad083a 0x1ab40a584b1075e 0x119e02c89bc8297 0x24e22e4c40f11a9))))) (q (q (q (q (w 0xcec09c88b50666 0x5f209cc3bb0306 0x1b5c0af872f0b7e 0x10c402c83fb0236) (w 0xd6c18c890f0c8e 0x1c441b283bb0296 0xc6609c871b09f6 0x1b5c0af82d309cd)) (q (w 0x243c32380590236 0x52c18c893906b2 0xeec2e481390e36 0x103c20a838c8237) (w 0xeec08d8437156a 0x16aa08dc41d0ec2 0x22f438d413982be 0x1ba408d866510be))) (q (q (w 0x2aac39843198296 0x1b5c25982ef0d2a 0x214c42042ef8632 0x102439a433b86ca) (w 0x1d043ab872f0786 0xd942cc85970eea 0xd1419c8734871b 0x1ca4169838d12aa)) (q (w 0x52c08d86650676 0x52c28d80cf01a6 0x199405483af0e36 0xbbc1da87110236) (w 0x46c3b087928237 0x46e20e83190dae 0x191a0a5c101078d 0x46c39642ef824a)))) (q (q (q (w 0xce643a8a848633 0xc6618c85f10e45 0xe3606a84030a41 0x48a1e3c1410a31) (w 0xda439a42fb85f6 0x10561c0837d06ce 0xec407b84130371 0x13ee1d989fa89cf)) (q (w 0x146618c871b0e5a 0x113a290c8231341 0xd8c1d045bf82b6 0x5760ae86b08b93) (w 0x125424b87731255 0x1be42a44613860a 0x3e605c80f88caf 0x81233ec1c308a9))) (q (q (w 0x144176420588e2 0x1a16068889c8cff 0x69627081a50905 0x120424481a70561) (w 0x9cc28082a48563 0x1a26403815c8d0f 0x209a345c27302b9 0x201c4e943118622)) (q (w 0x92a346c2930ec6 0x80e2688203050a 0x92e47783850451 0xe1646181ef1549) (w 0x230a34ac3430829 0x1d8c32746978526 0x13d20fac6c903ea 0xc6438d464f91a2)))))) (q (q (q (q (q (w 0x1abe1e9837c8d3f 0x295a098c0a90261 0x5d2358c2670f8e 0x103c0a5417583aa) (w 0x58c0e281cc8297 0x29920e2c2870392 0x8cc1188247038e 0x73648388be8393)) (q (w 0x1992123c94502b9 0x1cfc0ae440f8a32 0x190e05286428a33 0x172a359c7fb0701) (w 0x1c8a2e5c219013e 0x21e401546b78236 0xd6c21b46b991be 0x1af61da890c8d77))) (q (q (w 0x1d9a2aac05b0aa9 0x17415d46c1818e 0xe1a07cc0f301f2 0x264a15dc36d0756) (w 0x1d3a361c15d018e 0x285438946ed9122 0x141452f46f78cb6 0x8bc01980028df3)) (q (w 0x1142001c1fd0462 0xce11586c704b6 0x572117c22302b9 0x3c004423189f6) (w 0xfb411b83df0013 0x260098008801f 0x4e35d88d70c82 0x8de36e810d0dbd)))) (q (q (q (w 0xf7e37083af0dbd 0x13e2220c44102b9 0xbd2228c4c90b62 0x11c4228840507fe) (w 0x1d64075824309be 0x175429c87750e8e 0x24dc3f785e10bae 0x13241a8822b0d8e)) (q (w 0x238c3c2445187a6 0x11bc2c244f98546 0x137c2bd84f689f7 0x8ac36386190c4e) (w 0x2324372457b8992 0x8ac3638869129a 0x1ecc2b7857a8b63 0x22320c5b30eb2))) (q (q (w 0xbb21f2c3e507ee 0x34402587550532 0xf841f880088097 0x8cc3a2829a8533) (w 0x1b1c2ae81590db6 0x24da0acc1fd0456 0x90428f43e19172 0x1f1c4f942418b0e)) (q (w 0x6ac27043f189c2 0x8c34741ab84b6 0x2d61f480b48047 0xf4c1b280e10f29) (w 0x11c07b40e18992 0x23740ef86311202 0xb4c334869b103a 0x141434d44e18776))))) (q (q (q (q (w 0x27ec0ae44e189c2 0x17744a886948d77 0x17d42ff87750f76 0x1a9c1a884810bee) (w 0x1b96138815c8d2b 0x18c442c81df1201 0x141433488dd103a 0x138616984e10c9a)) (q (w 0x138627088bd0d45 0x105237dc7cf1341 0x19f412e82d70152 0x29c428f81e9031a) (w 0x179c2fd85dd09c6 0x189431387750e8e 0x11c426486210c46 0xf4c37d84051362))) (q (q (w 0x1f340b9418d86a2 0x4c4167804304ae 0x1bd40ae84ad0472 0xa0c47a86991076) (w 0x15ac2c4818d124a 0xfec20283ff0b0a 0x26c4238846f0df6 0xecc350864d07a6)) (q (w 0x17c41a886a30756 0x138435286a70d3a 0x9762808a88831b 0x15ae27b82830d5a) (w 0x27434a467d831a 0x10f441482290d32 0x9cc25f84eb08da 0x17c435184b10a02)))) (q (q (q (w 0x276a139c4e10d4a 0x86422781a90faa 0x14943dd85fb0436 0xdf42de85b30b72) (w 0x1344139815d0152 0x1244263848d091e 0x63435686a70cfa 0x19341d586a106a2)) (q (w 0x1a942f886a30766 0x3ac34c41a989c2 0x108430086670a72 0x255c27a84810c5e) (w 0x13c425384c708da 0x6a41e4827909da 0x1ab428086a70d3a 0xeac3508351031a))) (q (q (w 0x17c435183b30c9a 0x28120d4c4e10d4a 0x237431842738792 0x120423682730a3e) (w 0x189431385fb0bba 0x1a8c1d9864d0352 0x1a9433485f106a2 0x634356850109c2)) (q (w 0x6a62378a18831b 0x145c21ec5490725 0x640668525091b 0x24dc0b283e10bc2) (w 0xf4c0fe80a906a2 0x185c378848687c3 0xf4c40584df06ce 0x1dd41b386ae890f)))))))) (q (q (q (q (q (q (q (w 0x268437d86210de2 0x7a4243846f0b0a 0x158c2b085590ad2 0x1a9c34e84c91472) (w 0x96412d80a907a6 0x121e27086a50262 0xa4440182530c59 0x95c24386990966)) (q (w 0x138435286690262 0x9c416a42538c62 0x11b40a881be85ab 0x18840b187470492) (w 0x24942d581a100e6 0x200c36482830ec6 0x9c427086a507a6 0x6860ae84c90cd2))) (q (q (w 0xa8c4ec807b0595 0x684104828d0446 0x384351883b0d32 0x18c4129815d04e2) (w 0x13843528669024a 0x6860c688d881c3 0x1a9407a809d0f29 0x384326818d09c2)) (q (w 0x9261b187768447 0x12c40dc83a307f6 0x2741e982230d46 0x3d4056802b007a) (w 0x19340c681a101ee 0xd4427086a501c2 0x1dea070c4e10d4a 0x272407b80630016)))) (q (q (q (w 0xf8422841a18962 0x1a640ef850c8447 0x19341a88223139a 0x267c1fd88810342) (w 0x19a4353869d0992 0x138435283d3031a 0x4c4372422381c2 0x4c612b84e10d4a)) (q (w 0x267c1fd81a11101 0xf4c0c686690992 0x193407084e10d4a 0x29c2098c2230262) (w 0xa0c12b82a303be 0x1d6426489250fde 0x10a42ed85fb0baa 0x384098863106ae))) (q (q (w 0x38627086a507a6 0x182c2bd85dd069d 0x267c51c840507fe 0xaea098c3d30992) (w 0x7d4084422387e6 0x42c15341098242 0xfec1a886fa8217 0x18c403f810b03ea)) (q (w 0xf2427086a50cd2 0x1a841f183f3152e 0x26ac440410b81c2 0xd5c09286fb0c9a) (w 0x42c090c4e10d4a 0x122c440410b8792 0x1a941a086fb07f6 0x2a5a129c3c909b2))))) (q (q (q (q (w 0xfcc1f1887b00fe 0xa343b186c904e3 0x48431882530216 0x38435084e10cd2) (w 0x2904326410b8792 0x63427086a5024a 0x1a8a090c0e10d42 0x9c41a08335033a)) (q (w 0xf8c54b81210c62 0x249431385dd07e6 0x19a41418763053e 0x1a8427086a509b2) (w 0x42e08583c901c2 0x4220cec5f10d45 0x1fc0ce83350832 0xf8c0908a970c62))) (q (q (w 0x1384352866907e6 0x42c07086a109b2 0x17c42ef86a28213 0x38435084e10d4a) (w 0x42c15d819c8217 0x38435084e10d4a 0x38c35141098212 0x284a071c4e10d4a)) (q (w 0x1a9426480e3105e 0x38435084e10212 0xa6418482ba81c3 0x12f41b68321141e) (w 0x254420a40e38962 0x188431187750bce 0x11b427584c70ad6 0x1a9c1e4869504f2)))) (q (q (q (w 0x1a6407186a10152 0x57427086a50cda 0x19340c6850111a6 0xc9c07086ad0cea) (w 0x42e06687348213 0x10541bf81c90796 0x25441ce87870e7a 0x1df42f387710afa)) (q (w 0x15aa090c0a903fa 0x120423684e9098e 0x42409085f90c46 0xd4435383270832) (w 0x1a6407186a10962 0x57433a864d0cda 0x384356850111a6 0x42627086a5031a))) (q (q (w 0xd0c21183ff1029 0x4861a885d90bf2 0x67624989cb0829 0x1df42f3837d12a2) (w 0xc2c23a82730242 0x1a8405486a70d3a 0x1a94336869901c6 0x1404469815d09c2)) (q (w 0x1ab433a864d031a 0x42454b40e181c2 0x634258837301c2 0x38e247899e81c3) (w 0x1a8c27085f10d49 0xb2445040e181c2 0x48606286048213 0xfcc03a89130d71)))))) (q (q (q (q (q (w 0x38607086aa831b 0x1812129c85502b9 0x4ec0ae42718892 0x31e063815c8277) (w 0x57205dc0bb02b9 0x82c0ae427388fa 0xe3c15b8a728417 0xa360ae8389093e)) (q (w 0x25ea15bc9410911 0xd34176432186b6 0x186c41242ed8622 0x51c0ae43358b7a) (w 0x886110815c828f 0x572112c22502b9 0x89c0ae426384c6 0x8a6114815c844f))) (q (q (w 0x572065c2130195 0x2dc0ae40af815e 0x2fe05f815c816f 0x572103c20702b9) (w 0x5340ae42098412 0x5460a8815c829b 0x5720a9c15302b9 0x21140ae427f84fe)) (q (w 0x9a6134815c869f 0x5721bfc7f702b9 0x23bc0ae427d84fa 0x26e04d815c871f) (w 0x5721f0c8e702b9 0x7740ae4449932a 0x9ee13d815c83bb 0x572228c9fd02b9)))) (q (q (q (w 0x1e0c0ae447d8f82 0x122e3bf815c890f 0x2a7a25eca6b02b9 0x2a8c0ae44c78426) (w 0xdae1b5815c89c3 0x572060c0c102b9 0x3240ae44e991a6 0x6660cc815c8193)) (q (w 0x572257c4af02b9 0xa3c0ae42ad855a 0x4be097815c851f 0x572109c21308c5) (w 0x106c0ae40b38166 0xe5e1cb815c8837 0x572207c40f02b9 0x1a340ae44638d82))) (q (q (w 0x13b6343815c89d7 0x572125c24b02b9 0x9bc0ae450d925a 0x57616a815c84df) (w 0xa8a16ac5051569 0x4fc10f456b8dca 0xf8c1f980088af7 0x8cc4d485c287c7)) (q (w 0x124c227423383fa 0xa14338457d86fa 0x18b6052884a8b87 0x4fc40082850465) (w 0xf543ae46318282 0x158c30586f10376 0xb8c14283ff080a 0x132431885ab1472))))) (q (q (q (q (w 0x1404282871b0e26 0x4fc0af86ef0e2a 0x9e4492871a8c9b 0x77c15482ab0506) (w 0x160c2a986291146 0x1bbc38a86310afe 0x972326c64d02be 0x15343a188010506)) (q (w 0x976326815f075a 0x15742a9866b0a21 0x13241198a390afe 0x27c0af86ef0e2a) (w 0x99c330862d0436 0x7f4326825d0e36 0x15fc2f489508467 0x28e42ae88670a22))) (q (q (w 0x29404f81fd0992 0x198410b821b04b6 0x85e0fe86ef0e2a 0x1c6c28083610e0d) (w 0x1a8c3c3821704bb 0x18c41d642178466 0x15cc3a1855306c3 0x57c11985538ada)) (q (w 0x19a637787150c9b 0x260c47a804b0a21 0xc9c237847107fe 0xf241f1875d0df6) (w 0xe2c1c48351057e 0x99428284b90e26 0x19a4351825d0992 0x127c37786830e2a)))) (q (q (q (w 0x1c1c04f80a5013a 0x1264538404b8152 0x55c29285fb042e 0x24942d586290c4a) (w 0x85e26486690d46 0x976250849b09f1 0x1d642b085851341 0xfc42b6846f08e2)) (q (w 0xa1412e825713e6 0x132451c82170506 0x141425b871b0e26 0x19a435182650a02) (w 0x1bbc34187150096 0x26842b785228097 0x15842c286fa842f 0x14942e5825909ba))) (q (q (w 0x69c23782170c52 0x17ec4a884890902 0x28e41a881fd0bd2 0xf5411d41a78992) (w 0x185c3128891042e 0x1c6c2648a39034e 0x1be452f87130a02 0x1bbc38a86690d46)) (q (w 0x223c38c404b8096 0x90c26b41a78e26 0x85e2fb87750e8e 0x8ee1d4836d1369) (w 0x138a12ec5a30ba9 0x25e407a438b87b2 0xc6608683188933 0x23d225bc4a10449))))))) (q (q (q (q (q (q (w 0x17940f285ab0dfa 0x1324548830f02be 0x3c227cc4070812 0x1ff449a4523934e) (w 0xe9a0cac1950c8a 0x1f422e5c3a30856 0x126230bc7a90eea 0x126638c837701be)) (q (w 0xfec244834105a9 0x15342ab85a30c02 0x77c07b804702fa 0x13242d582830552) (w 0x1b340af85050776 0x69e351841d034e 0x1a0c0d389870e35 0x1b7a0d3c6df0e32))) (q (q (w 0x10740d384590dee 0x1b7a0d3c71901be 0x83c0aa41818302 0x297c14e80f1047a) (w 0x6060c087190dbe 0x19e41bd81f11531 0x60452f80ef0976 0x252436f87190d06)) (q (w 0x29d438c41818e32 0x249445b8950841f 0x190447a8415053b 0x11c423783ff080a) (w 0xf4c1a889b10df6 0x1c5404e820f12f2 0x69c38980df0dde 0x83e0c086cd0e32)))) (q (q (q (w 0x95c20a800308a1 0x1d1c2f384e312a2 0x18a431086230b06 0x101432088f5124a) (w 0x1bec238846f07fe 0xd441e984c91362 0x1bbc38a8a7512f2 0x1b340d3871301be)) (q (w 0xe10787190302 0x1b7c001855b0e35 0x140421240038e32 0x60638c86830dbe) (w 0x249412b8a4f0c41 0x110c47a8323057e 0x11b423883ff080a 0xf4c185875d0df6))) (q (q (w 0x283450e89790046 0x1a0c38a835108b2 0x127436f80df0dde 0x1c6c26484b30d9a) (w 0xc0d387130302 0x2b40aa40238e32 0x8c25c80f701ea 0xa32001c0030e32)) (q (w 0xf4c3d1870712f2 0x69c38980df0792 0x2ec23e40238e32 0x20720aac7190dbe) (w 0x20aa0c0c6df0d06 0x29c431e860100b2 0x69c389868311ba 0xc351815f0dbe))))) (q (q (q (q (w 0x12620c0c18103be 0x4c2107c707017a 0x14fc06f8087024e 0x83c1e986b10ac2) (w 0x7f40d387130dde 0x28e435188af050a 0xc280871b0992 0x1c5436f87190302)) (q (w 0x1d9427d88ec8263 0x4c431e81e706ae 0x83c1e986b10ac2 0x13244578a39050a) (w 0x7f40c085010e36 0x69c38986ef0e2a 0x1c6400186a30dbe 0x1e3454581228263))) (q (q (w 0x6061fd82910472 0x1b7c00183510df6 0x83c0d3871307a6 0x1c6c2808a8e8007) (w 0xe38c86df0006 0x1bec1fd84eb11d1 0x106c0a8819f06a2 0x8240d387130d06)) (q (w 0x1b9405d82290a32 0x55438d80230dbe 0xe00186cd0262 0x181a011c20b045d) (w 0x4fc0a084950b7e 0x1222098c21f0432 0xbbc332415583c2 0x83e12386e6834f)))) (q (q (q (w 0x21ba123c507054d 0x237a146c0bd06da 0x9fa16ac3f504f2 0x292424882570e76) (w 0x38434d42ef89ea 0xc2e1a2848081c3 0xc8e25883af08d5 0x70e4a081c312d5)) (q (w 0x10960a8876308a5 0xe72221c52d0829 0x5721cec48f0b4a 0xf9c099415d89aa) (w 0x27bc3ce41338a06 0x3543de83411582 0xf9c18082f70e32 0x4cc1da83a90a06))) (q (q (w 0x4cc3cc86628267 0x4ce28183e7076e 0x4cc06187170cc5 0x22bc14185428187) (w 0xe641dd8a0d01c2 0x4cc28180c307de 0x217c3cb80e08187 0xe64061833d0096)) (q (w 0x18c43c3404b8266 0x4ce34889868187 0x4b2025c04b0e2e 0x9e4178800907ba) (w 0x4ba025c04b0a06 0x1c3a025c04b032e 0xa1c4cd412d917a 0x65e0d68318825f)))))) (q (q (q (q (q (w 0x28a20d6c0c504e1 0x382138c16f052e 0x15dc2e642f189c2 0x7fc10081410262) (w 0x4c610c821f092a 0x34606680d10a15 0xe52100c9910d95 0x18f2068c0d10a4a)) (q (w 0x13f2086c63b021a 0x382027c0a5009e 0x1a2c117414d829a 0x13a433486cc843f) (w 0xc32d83bd0cda 0x261c1fa850101c2 0x1a0c13c8abf0d06 0x27942c342f78a02))) (q (q (w 0x38c4cc430186ae 0xbde17b86de81c7 0x99219ec78909ed 0x1b7c28082f70d06) (w 0x62e0c580e085ef 0x1b941cac1530451 0x2fc1ca43b7817e 0xec4245864a817f)) (q (w 0xf763728228872b 0xe542fe80af0045 0x8e3728003076e 0x18fc07083fb1239) (w 0x3dc02e80610372 0xecc33a86b7072b 0xf9e255822e876f 0xc01183b70e41)))) (q (q (q (w 0x8e001802309ce 0x8921dbc0bb07b9 0x87a1eec0af0416 0x281a057c0af0416) (w 0x48c20c892f12de 0x3c41f082ad0072 0x2bc38080bb09d6 0x2be00180bf0d22)) (q (w 0xaac15282090f4d 0x107428383b70a32 0x8c43728023015e 0x11041cc40238006) (w 0x1092057c0230722 0x2bc20e82290d22 0xee40cc40af8e42 0x3042568487110e))) (q (q (w 0x87e53a80e08183 0x67c04089e101e9 0x2fc0a884eb0056 0x82400a820b026a) (w 0x26f2118c229045e 0xede31f82ad83ce 0xe427582fb0d1d 0x12ec05f802b01e2)) (q (w 0x2bc28080c101ea 0x82410580150462 0xf9c0118391045e 0x563728229026a) (w 0x52011c06101c1 0xc1407040158176 0x1a440e403983fa 0x164480406181be))))) (q (q (q (q (w 0x99446e80e10c6a 0x1e4c06f806905a6 0x1861dd806103be 0x38431f81df08cd) (w 0x1b3c54d81d9119e 0x17c406f806900c2 0xfac087818080c3 0x17c436785050e3a)) (q (w 0x65c030c0610a0a 0x1c740878264815f 0x2bc06f806912da 0xb4c27c83ea8177) (w 0x2bc06f82b30e3a 0x2be03080bb01c2 0x1d0c10d85c314b9 0x153c2a687a90426))) (q (q (w 0x3dc04e804702fa 0x57c01c80d71422 0xeec11580df0566 0x540fe836501b2) (w 0x1a440e81df01c2 0x184057850501be 0xfec3b240398176 0x268445b8a9080c3)) (q (w 0x461d98010815f 0x2c46c89c90055 0xecc00540bb8766 0x93404e82488017) (w 0x12c41d980f701ea 0xd441e980390006 0x23640dc806a817f 0x3061d9806b81ee)))) (q (q (q (w 0x2fc1fd8a770342 0xc1d980df00d2 0x236401540698072 0x1a42608505072a) (w 0xc1d984b10016 0x168c2fa40398072 0x30448783fb0912 0x29dc05d86d701c2)) (q (w 0x19d435b83510022 0xe418c800300d3 0x2fe22e85f48073 0x1a4060c5f10005) (w 0x1e9206bc6b700d3 0x35c501849f0772 0x12c034870881b3 0x36406b88510d96))) (q (q (w 0x29dc06040698072 0xe422c8a150e12 0x2444030806a8183 0xc4bc80bb06a2) (w 0x37c28287090be2 0xe406080e100d2 0xc3c50d85aa80d7 0x26ac00182d30992)) (q (w 0x304070815f00d6 0x1c2c03480df0566 0x290c01c88510d96 0x1a605e89c68073) (w 0x382035c45901c1 0x105c4ea40bb8312 0xf544d840c18832 0x249c27740d788de))))))))) (q (q (q (q (q (q (q (q (w 0x40e108810281b3 0x302087c4191441 0x128406d40c18826 0x60646d837a826b) (w 0x76a0c4c071087d 0x7c407041978106 0x6e60f980e08343 0x3820a3c14701c1)) (q (w 0x7dc07041db83d6 0x7b60f680e083d7 0x382033c06701c1 0x17c070406580ca) (w 0x5a60b480e080bf 0x3820b5c16b01c1 0x53c07041498292 0x5b60b680e0829f))) (q (q (w 0x3820c3c18701c1 0x5dc0b940e1830a 0x6160bb81f882e7 0x230a0bbc17708b5) (w 0x1f0c11c82a302d2 0x86a0f8c22b0522 0x5e05280e9002e 0x3820f9c1eb03e1)) (q (w 0x256c28b41f78292 0x9e413b41f9863a 0xadc305420989a6 0x13241ea8405083e) (w 0x189c2f5864e8423 0x2161b68084845f 0x8c632289ef1165 0x17ca124c2390da9)))) (q (q (q (w 0x7c16e424d83de 0x7b44d140218042 0x9de0b6823884cb 0x9361b8824d0055) (w 0x6ec0fe83c50c05 0x71c01b854b065a 0x249427a844f089a 0x96412d87590f76)) (q (w 0x86201bc4db08be 0x9640ff86610036 0xaa00dc5450ab2 0x3d446c8a6f015a) (w 0x275c5078a66838f 0x3a215bc4b506da 0x222a018c031006a 0x1ac43b403580d6))) (q (q (w 0x168c21d8a9085bb 0xbee38e86f30f76 0x18c4240832b05c5 0x1cf43df89e709ba) (w 0x183c2b685f51122 0x1bcc1eb83cf05f6 0x28e40fe815f0e3a 0xbee45782850992)) (q (w 0xfec1d182cd015d 0xc161b684b11426 0x1eec3ac839d0c05 0x30416382228657) (w 0xfec0ab886a8183 0x1eec3ac8905150e 0xdee1cd81228447 0x15340be4395873e))))) (q (q (q (q (w 0xee603584c4873b 0xe721e2c06b1199 0x296405d439d8652 0x1ac25f43e18316) (w 0x3fc12a802a87cf 0x95608f812301fa 0xdfa20bc0390dc1 0x105c390437f829a)) (q (w 0x109612c8946882f 0x11bc33083c705e9 0x17c4d243c78376 0x10e403584448877) (w 0xb6c4318048887f 0x51c0c5404981a6 0x51e0b5803b033e 0x1b7402582f30d95))) (q (q (w 0x51e0a3818682d7 0x9b61e4826d09dd 0x52403981b9037d 0x11dc0a4844485b7) (w 0x8c033802a85e7 0x6cc0db818a88a3 0x3860a680e08367 0x6de1ad83590011)) (q (w 0x12021acc07f0011 0x11dc16d435b89ba 0x116626e848288a7 0x22fa22dc1eb0545) (w 0xd7222ec2a903b6 0x25c15e81bf0636 0x105c32e409780e6 0x119e16b864886bb)))) (q (q (q (w 0xca0ebc1d702e5 0xce14d88a3019a 0xa6c01986db1509 0x132a019c22b0d8e) (w 0x1d1c3ba86a911ca 0x11be1c7802888d7 0x213a20dc0b30835 0x11f613f815108ee)) (q (w 0x75a20dc6e50835 0x1fc0074487807e 0x125601f81728917 0x126636280150ca1) (w 0xb9402c81270851 0x12ae026873485cb 0x24fa133c1fd04cd 0x19401544b984b2))) (q (q (w 0x1d421d44bb80be 0x6b60d680090056 0xb7c53f803d01c1 0x386090802a807b) (w 0x4c2090c30912a5 0xb7e1a8820506b6 0x6fa184c149037d 0x9e4516807708f2)) (q (w 0x3f42284077800e 0x602088c0f10222 0x20620c0c1a103b6 0x11dc38280090832) (w 0xb3a0dfc00708ea 0xbaa021c1730086 0x97a173c2e70956 0x97e10c821b027e)))))) (q (q (q (q (q (w 0x86a1adc1e114e1 0xdba23cc21914f6 0x1d64177436f8f22 0x175423682ef8a4a) (w 0xd1c21388490bc2 0x129c2774347880a 0x27bc1a989688957 0x2f41c443538c8a)) (q (w 0x177c15d40bd929e 0x8f21c4c3c90577 0x1c14a819f041a 0x134e04f83c68997) (w 0x37401786050055 0x21cc076809d013e 0x1bfc1c885330aca 0x10c11f44d580b6))) (q (q (w 0xa042dd84ab094a 0x12c40df88190f1a 0x1ac5114043800e 0x114e1408452847f) (w 0x1c419980450055 0x12ec31c8889012a 0x7b408e812301fa 0x9c04b404580fa)) (q (w 0x10ec07e84bb0056 0xa040c88aa90226 0x9e00380730372 0x224c3b283450375) (w 0xcb417e8726812b 0x64604a85cf068a 0xebc1cf889b0ea1 0x226c23241b98826)))) (q (q (q (w 0x5a426542fd8306 0xcb6458823905e6 0xbf2199c7170d6d 0xf4c37442fd8762) (w 0x154a232c6dd0dc2 0x205c41a44db82be 0xbbc2fa44e1845e 0x138416888150c02)) (q (w 0x1b6426c898b08ea 0x1f92177c3fb06a2 0x136442481bd068e 0xa1c23c44e786a2) (w 0x13a60fe84db115e 0x1e8407544eb8d8a 0xd1c075c62f102a 0xf441e584d90792))) (q (q (w 0x167c117434786a2 0x48c0ea8044845f 0x132c0b48238808b 0x75600384b1052a) (w 0xc0631b89210601 0xbbc180804309d5 0x2a436c86e309b2 0x46414081ca8087)) (q (w 0x12c44c5832d03aa 0x26cc40a411980d6 0x4f416887870397 0xc5c023844b045e) (w 0x7b403e82650122 0x18dc229807512e2 0x11d436284e7024a 0x13641fd898b0232))))) (q (q (q (q (w 0x1c03583510db2 0xbcc251826c8123 0xcb40ea829708ee 0x466003806b0962) (w 0xd62022c07d0089 0x1144b8825108ea 0x18dc00384530e0a 0x4643628347024a)) (q (w 0x1b8c1e480430122 0x1b841e883cb0db2 0x48a021c6dd0ca6 0xa9c00481d30832) (w 0x171c278829308ea 0x11600382790412 0xe2402185010792 0x24614188ae8087))) (q (q (w 0x79409f87f30905 0x4660af88af11ea 0x179c2fd82df0ef1 0x18a431186250a4a) (w 0x20441fd809d09ea 0x14242648a13130a 0x1b8c36c86e908ca 0x7320e9c3c90dc2)) (q (w 0xd820e6c0070522 0x4620f6c15f14c6 0xf4c1ea81bb0e16 0x4664578287050a) (w 0xb4440a8291017d 0xf441a8805b045e 0x2fe38887030796 0xb5c1ad84d305bd)))) (q (q (q (w 0x179c2fd89e305a2 0xd4402d822f0a4a 0x268431486230c4a 0x2fc2648a17079a) (w 0x2fe1c8822b02e2 0x8e43c684950245 0x2fe05f83fb0522 0x1c4439480a908f1)) (q (w 0x18b438588668413 0x33410483d304ce 0x168c171856d0572 0xa1c142815f03fa) (w 0xf440e5422f915e 0x101408c87110412 0xa1c11783ff083e 0x1b1c10081fd115e))) (q (q (w 0x1ed432c40bf817e 0x7ac0d381bc8233 0x6f61a881f103be 0x7c20e5c1f3034d) (w 0x18942fd8a7103be 0x15c20dec1bd1342 0x7ce0f8878d0342 0x6f600381bd07f6)) (q (w 0x1784143852508f1 0x8260fe842713fe 0x61c0c5805f02e9 0x1e1c12b813d08b6) (w 0xdba02fc1eb0e7a 0x1d642fd81c50ade 0x15b42b987430f76 0x5d402f81a682eb))))))) (q (q (q (q (q (q (w 0x7f403583510412 0x1c441e880a90e52 0x29c20c3c1190402 0x6c2b489af03d2) (w 0x17ec31485250e16 0x224431385dd0c4a 0x13244d086210e8e 0x61c26483d31472)) (q (w 0x3aa00dc1190402 0xffc388872907a2 0x3ae2028421083e 0x27cc212825b0c15) (w 0x15bc3c88210830f 0x15b42b987590bf6 0x7f40b28a33030e 0x132451c8421083e))) (q (q (w 0x10141ff83d505ea 0x3ac1e9870b030f 0x6f436382010036 0x1bb200dc119017e) (w 0x4c426e830b112a 0x1d1c2f385fb1122 0x188431186250a4a 0x1bcc38e89a10c52)) (q (w 0x96c2bd40bf8992 0x24944f482ea81d7 0x163c1a282d10512 0x4c208cc18f0c16) (w 0x155c3dd860108b2 0x7840ad88a30a9a 0xf3c21280eb0232 0x4d208cc05b07ae)))) (q (q (q (w 0x8f411c832714fe 0x1ecc492828309ae 0x4642b685750eb2 0x1b3c379871d0962) (w 0x2fc1fd839105f6 0xbaa05fc3cf07ae 0xb4419881e90112 0x14543058567068a)) (q (w 0x188c3ec8625012a 0x2a4c25d40899342 0xa2c0a4809700e6 0x25600381eb08b6) (w 0x18fc1aa81e30ec9 0x1c0e088c3012a 0x169c16b8166812b 0x10fc4e5844d089e))) (q (q (w 0x133410e846d027a 0x25404481ff04b2 0xf3c379871d0792 0x18a4292822b07ae) (w 0x1d1c44886230bce 0x25626489a10c42 0x11c444881a30c21 0x199c1bd8134812f)) (q (w 0x2fc04a83fb0522 0x25c2128088812b 0x13244d086290a4a 0xc2c02b88fe8113) (w 0x1cf402f84dd0c7e 0x17e16883450d9e 0x15bc17580570561 0x15cc3ac859d0bf6))))) (q (q (q (q (w 0xd14168805f0ada 0xe4403580890b9e 0xf5c1e786f30e3a 0x13243678a39017e) (w 0x1c2435b84c7012a 0x74c1c4801b0cba 0xb5c321401b8086 0x16741a5404385a2)) (q (w 0x101429a85d907b6 0x231c07684d507fe 0xddc37f87250792 0x6544b8405f80b6) (w 0x28a403d82710076 0x19140df86b90956 0xa441b8805f024a 0x1b9c13c84d90792))) (q (q (w 0xaa01dc0070456 0xdc423d81211456 0x2744a986050e0a 0x12d41b683c90076) (w 0x16742f0834a8077 0x101429a853907b6 0x16c46380ed07fe 0xa8c141860880bf)) (q (w 0x191435c807b0596 0xf2402f8421024a 0xddc26c86ff0e4a 0xec36a86e704f2) (w 0x215c3b1403b800e 0x28ac041849b0246 0x21e423d81210056 0x2744a986050e0a)))) (q (q (q (w 0x9e41b683c90076 0x198c39080070dce 0x25dc1ed403b8036 0xfec1ff84051456) (w 0xdb41bb86ff0e4a 0x1d8c48181ac80bf 0x114c0f584bb012b 0xd4a05fc0070e0a)) (q (w 0x191409283c900be 0x1d8c497825480bf 0x126c277885708ea 0x38400280bf00be) (w 0x13641e4870510f2 0x1c84373800704f2 0x12ec013809480bf 0x9e443c870503d6))) (q (q (w 0x741624095800e 0x67c48d8856817f 0x8e4253820d02d2 0x46600382910dea) (w 0x6c331803b00bd 0x1bfc39283468077 0x114c0f58a2c80bf 0x9e402f81250c8a)) (q (w 0xec38786630dce 0x17e003801b0e42 0xf2402f81190da9 0x72202fc01b0dce) (w 0x1cf43c3862d0db6 0x14c429787a90e86 0x10144c1862f0b62 0x4660fe83d10842)))))) (q (q (q (q (q (w 0x7bc55480710195 0x200c151819b0206 0x652081c00704f2 0x3f408b80cb003e) (w 0x1d8c55480730226 0x16dc32281030526 0x1bfc39283c90232 0x9e433180a909b2)) (q (w 0x7e00386e70e1e 0xe7c29a82cd11f9 0x198c39083c110fe 0x198c05483fb0842) (w 0x1c8401d805f0e1e 0x23ec30641038036 0x44e3828291125e 0x3425283c11541))) (q (q (w 0x9e40df84ab09de 0x2a42db8645096a 0x40c39086630e1e 0xf2402f801f0daa) (w 0x6c390803b0dce 0x21e434b811e803f 0x1bfc0c3403b81fa 0x73436a405f8e4a)) (q (w 0x45e373805f0207 0x4662648a390111 0x46431187d90325 0xf241a884271342) (w 0xf342a883d30e1e 0x40c39286ff07aa 0x40e39686e7022e 0x198a01dc0070075)))) (q (q (q (w 0x1c8400f872d00be 0x104070405f8036 0x1b5414882cf0246 0xf241fd803b00be) (w 0xf4c387836d0dce 0x6c390801f0e5a 0x10646e86448077 0x11c429285e70261)) (q (w 0x18a4311804309ba 0xf544d084e113c6 0x17e1a884c9079a 0x1cb401d86ff0e4a) (w 0x198c00f85070206 0xe1200dc01b0e42 0x1c46f807100ca 0x19144f787f8803f))) (q (q (w 0x2fc052821a8077 0x104411d4065858a 0x52c22b4071881a 0x2141638a2f12e6) (w 0x21621783a906da 0xf2403883a90792 0x3862a38392817f 0x96c300855d0a4a)) (q (w 0x13241f8848104b2 0x1f6441e41038152 0x120408185f90586 0x8c404382b08207) (w 0x1d642ce85fb0ade 0x137439e856d0ae6 0x4642e782d10206 0x132437f87251472))))) (q (q (q (q (w 0xe441eb83cf0152 0x1b9c099872d083a 0x462081c0bf0e1e 0xe4408183450b9e) (w 0x2a437f8725083a 0x2fc38783d7079e 0x2fe37381330e5a 0x1b9c05f81f30da9)) (q (w 0x104c00d8663000e 0xb0c33f40bf8036 0x2a44168840a8207 0x15fc17185e90786) (w 0x63c36d85d10572 0x99c31682850aba 0x57c51c84db115e 0x3208bc4c903fa))) (q (q (w 0xe6c2e584ad03ae 0x3208cc4b50246 0x2b0425683370ed2 0x11cc08082cf0246) (w 0x48c219839b0522 0x1408cc2910232 0x32c2c041218792 0x48c07e82750106)) (q (w 0xa44239811904aa 0x22544f340cb800e 0x109409884dd0616 0x14942f385fb01d6) (w 0x13d431486230c4a 0x48406540eb8992 0xe4408b86d5110a 0x1bfc392841d0792)))) (q (q (q (w 0x1b9c099872d0cc6 0x21205fc0bf0036 0x1f1c21240858752 0x79423f860b0dda) (w 0x2fa065c4c903c2 0xa2a05fc01b0826 0x46600388cf0342 0x2fc090c3af047d)) (q (w 0xebc21841358036 0x6c05f83c90a0a 0xcca09ec01b0826 0x6e4362414b883a) (w 0x1b8c20e8391022e 0x52c32983c90db2 0x6c05f8135027a 0x68414f82548037))) (q (q (w 0x1c140cb800900ee 0x76c4b84009800e 0x1c23a80770342 0x7d4082843a80ef) (w 0x2419b835f023a 0x2afc03b892f0c1a 0x269c05c870504f2 0x11d44974009800e)) (q (w 0x1d8c0ed825512e2 0x2e40048149145a 0x1b9c1e482790222 0x1de39680070036) (w 0x3dc07a8023134d 0x25cc048837a817f 0x253c53786d508f6 0xac163839101be)))))))) (q (q (q (q (q (q (w 0x18cc4fb83870162 0xe44387836d129e 0x2c600d80df0792 0x21c416b82d10255) (w 0xa1c151847903be 0x57c45781750506 0x45e1a883d103fa 0x8e425387cd0b75)) (q (w 0x45c36a82910dea 0x9e439280df0566 0x1cb403b80b10036 0x1c39083c90dce) (w 0x2c607a801a80ef 0xf4c387836d0179 0xf241c8872100ee 0x3da03bc01b01be))) (q (q (w 0xec405889a70046 0xa32058c01b00ee 0x2f600d80770762 0xfec1418a210b21) (w 0x37c15980eb115e 0x1b541f7872d0e4a 0x2f438783b1038e 0x1b9c03b89a7013a)) (q (w 0x23a058c0b10036 0x104c0c1842f0cde 0x1dc05883b10792 0x6c01a80778036) (w 0x5d420f8328811f 0x17fc24440b18ada 0x19dc07c88171242 0x12c400583f906a2)))) (q (q (q (w 0xecc07980470072 0x1b7404e8379000e 0x2e01c83c9146e 0xa1c00580b108f1) (w 0x1b140fe815f115e 0xf4426c86e30022 0xe41e48a370dba 0x1b840478a3708ca)) (q (w 0x6c03b80390792 0x104c1bd81828017 0x4436288af0506 0xe400580350023) (w 0x19ea005c01b00ee 0x27bc092851f1286 0x2c1a880950c8a 0x42a00dc72107ea))) (q (q (w 0x1eb40fd83ff080a 0x7f4054820902ca 0x108c247899c80ef 0x1d8c1ca83fb0eee) (w 0x1dc0928645004e 0x2a426c87250016 0x1c841a8801b0e1e 0x198c00d83c1000e)) (q (w 0x178400c80d0804f 0x66054842903f6 0x21ec4c683c112e5 0x7ac03f88fb0ec6) (w 0x106400c81250c8a 0x1c3c37f800b06a2 0x25bc33187210036 0x6e003802707ee))))) (q (q (q (q (w 0x14943ac84790e71 0x123c2f085d5025e 0x9e0fe87770846 0x1de25a818103e1) (w 0x6e00d808f8daa 0x182c492875b0971 0xffc20288f5012b 0x35c4d886fb08e2)) (q (w 0x1bfc392800b06a2 0x102058c4c91472 0x2c439640bd824a 0xc0a00dc7210036) (w 0x23a058c36906ce 0x1f244f9401b8036 0x96412d855c81a3 0x6e00d86e681d7))) (q (q (w 0x16c2d789590cf5 0x24415140f386a2 0x93418d84aa8123 0x44c0c68075001a) (w 0x1ec16580910daa 0x49432282d50d72 0x2c13c83f501e6 0x1c00d87210cc6)) (q (w 0xbb42f18a84801b 0x155c3a387d914f2 0x175c2ec8259042a 0x19ec3f780a50bc2) (w 0x16c39285af101e 0xf8c0f7409186a2 0x1c165808d00fe 0x132405e8090811b)))) (q (q (q (w 0x2c006872d0a0e 0x198c39083770036 0x2574211400d800e 0xd442cc85d7106a) (w 0x97c122833c8123 0xd0c27982f50b16 0x136437f87250016 0x257c20a40bd86a2)) (q (w 0x20d41ad803108f2 0x14e43ac87d90bf6 0x17842ea85d90bb6 0xb043df813f017a) (w 0xe0424b848f06ce 0x1ea43ba861706fa 0x1c9426c83c10122 0x1c84005870f0152))) (q (q (w 0x198c00d86e7001a 0x2a412080408063 0x198c387801b0016 0xc428380070e42) (w 0x212006c6e7001a 0x6e00683e900e2 0xe0407582c301c1 0x14bc3d48775025e)) (q (w 0x132405480d10a62 0xb0c35981028063 0x3a4066848d0083 0x1bfc32289ef06aa) (w 0x1c638780a90d0a 0x15841c082c303f1 0x15b42ba812f0f66 0x195c1c940858152)))))) (q (q (q (q (q (w 0x7f4054801701ce 0x4a4097890a802f 0x1441c080ed0b66 0x5c066848d0586) (w 0x5e0548685010a 0x107400b808700e1 0x96c0188685010a 0x132405480d104b2)) (q (w 0x3437381330e5a 0x198c00587250dfe 0x124c01b40178e1e 0x1dd43a3837d09be) (w 0xcd426485310a5e 0x1cc18440318a72 0x6c00b808e806f 0xda40ac40178dce))) (q (q (w 0x1dd4097862d06fa 0x2a4298852f0f52 0x15e4019407183fa 0x2143c3862d0ce2) (w 0x1c414d8685019a 0x144c12d825903fa 0x28a2019c4c90152 0xe6c16784ad090e)) (q (w 0x104c14880718246 0x179c0ce837c810f 0x268431086230eea 0xcc04386d4811f) (w 0x2c33186ff0e4a 0x4cc396801b0e1e 0x363738017001a 0x1d8a00bc007033d)))) (q (q (q (w 0x1c40e401b800e 0x2f60038268810f 0x230a070c0070d11 0x1c48a40f3800e) (w 0x42e00382fe81f3 0x2372089c0071005 0x1c4b84117800e 0x4be0038a2c8257)) (q (w 0x15c209ac0070529 0x1c55f413d800e 0x56600381d88297 0xa3a083c007020d) (w 0x1c0f74165800e 0x5a600382ca82cf 0x7d20c0c00703a1 0x1c34b4183800e))) (q (q (w 0x63e00381dc831b 0x11720c9c00704a9 0x1c0a3419b800e 0x1e003824c828f) (w 0x6760af889f14e1 0x283c1b982991369 0x974211419f86da 0x26a4456835a8347)) (q (w 0xfec2938422834f 0x1ecc1898480835b 0x185c2ba85f702ea 0x4720dcc1fd0432) (w 0xdd407e83a70736 0x5a408282bc837b 0x65c041835f023a 0x11440788083934e))))) (q (q (q (q (w 0x65e0068419037a 0x52409581db025d 0x1834088800908ea 0x1c1413c800d12de) (w 0x3c444184508013 0x20a088c4a1093e 0x10640cb811101de 0xa92004c009001a)) (q (w 0x76c0d080f30036 0x21e2838083810e 0x1b9c00680bf0012 0x1640f3819c8013) (w 0x3be13c8112817f 0x1f407780f3048d 0x3fc05f86450ffa 0xa0c1fd8123023e))) (q (q (w 0x2c36a88af0346 0x3be39086e706a2 0x8e403881570359 0xd4400580ef0522) (w 0x2639080090dce 0x3dc07a80ad08a1 0x255c3b68342815b 0x28844d380f481df)) (q (w 0xec417e88430822 0xa8a004c009001a 0x182a006c1930342 0x1dd43a384b90486) (w 0x44612c81ba81ff 0x47e258850107cd 0x7f42c281750879 0x7142b782b08257)))) (q (w 0x160c3dd87590bf6 0xe042de85b30b72 0x9c092812b0582 0xd4402081fd0032) (w 0x198152 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14362550358),(3,544758000260176629965469614212),(4,16644759605),(5,14429167669),(6,8191223667921345609768),(7,15101305038),(8,75263934274223318692700201),(9,9445746396616225120401),(10,12953264180),(11,12483674284),(12,20605184110272359158532617990587088921),(13,12953575596),(15,8117526765265436581928),(16,8560280159230396276869),(17,84121834545192),(18,14228693133),(20,1044959372592316565),(21,9798992004),(22,76170886807767536089759877),(24,695760084404830423473342185492),(25,2535563671553217398508502200426521),(26,136903627317288),(27,8707709976289488281640),(28,16711688345),(29,74958713915301082781974553),(30,927850936456871976),(32,3394583759513026985989),(33,262470491963666838499881066517),(34,1153060607593472193),(36,3210102786536572616711),(37,139103321989175),(39,18135842833758628912242693),(47,2535563673064706836023352693694489),(48,122603935760432),(50,802278235844432060472678039577),(51,84121834528808),(52,15101239449),(53,16712015912),(54,414379000178802756),(56,999917327528419369),(59,118210453495848),(60,15827698275141298602004),(65,17181450280),(66,3445631208582175829640865964195373035452309510),(67,1135043460573175848),(68,20771337602317228611982110482386714644),(70,117110941819025),(71,37782842996089736346632198),(72,125736255201688529068695577),(74,170158797597617918186886011468198363643948),(75,11363757366432271540244),(76,12544200348019135275027),(77,14429610036),(86,14496768040),(87,563001635165888553),(88,477428295316070469),(89,10000318516),(90,123709555384467),(91,117107988783156),(93,1044926384022028328),(94,12685000756),(95,53330005270545),(96,1121518917191901280),(97,51513832081292395226898473336812388377),(99,14295408692),(100,127557644099636),(101,170158797557030816058875533770407606034452),(104,37783433282875301598502932),(107,68725986951245),(108,9335115471768526487716),(109,1108007568553853107),(110,25994340335139282386731012),(112,106115557081140),(113,3579091739247865233428),(117,14610384314609596538926),(119,67076719607887),(121,12953559214),(124,140750441808044),(127,567611759361722722525695781229241762693164),(129,1477227412390617093),(131,8191223667920540483729),(132,972895731307413637),(133,113809252466820),(134,1139528367697166352),(135,118761685901447),(136,309517956370694817696423780398),(137,869299194305134737),(139,17181450385),(140,1153027620298219560),(141,138555177050236),(143,1139547609352380456),(144,136904298913832),(150,1013428127887007828),(151,106115489988780),(152,7261865241210467266272974264934420),(153,139104865755329),(154,12819292332),(155,26297272838395678129823769),(156,67074370494505),(157,123709488275508),(158,122058073030828),(161,1315075283132653572),(162,1315079681447600132),(163,70124560519167615516966952),(164,11611185192),(165,1153060607593291964),(166,11073388584),(167,11074052136),(168,11611185204),(169,11074052148),(170,202315508604969),(172,140750441865361),(174,139101174456372),(178,106115691372596),(179,990898032773046412),(180,106114751537294),(181,139103322144852),(182,100616522227752),(184,7181353014),(185,95668719894569),(187,16644907049),(188,27717460062),(191,3578974621465345032200),(192,12819341489),(193,999905232027787406),(194,797232803100098601),(195,2535563673064743729511500247113753),(196,8154420244067006873733),(197,1044931881580167208),(198,12953575613),(199,140750441553972),(200,1393940870584300003486468770947451776208805913),(201,122058542776452),(202,9150454350405306482704),(204,70427898945374173921443892),(205,140750441922600),(206,436879403646263304),(207,1139545960152228053),(208,106114751766568),(209,3579091739247529877545),(210,14021182889409796472877),(211,436879403981856809),(212,99143871261569238558179398),(213,114859316620756203868667949),(215,37782326446705681499455508),(217,1067480666646577192),(218,7707625171273014369665196663193646),(219,123709689569425),(220,307036938172932258135854718996),(221,37782953658532082238308398),(225,210030746279983),(229,5111699592674536649705068914081825),(230,17181450423),(234,1121514516997570600),(237,106114751782952),(245,106114751537192),(246,7464694346432261268883700044865561),(251,792728653314195496),(256,9298113876332685008950),(257,1878034033922203674),(258,1657393387718156329),(259,12282388532),(261,12013690932),(263,136353737531444),(265,1878101107352944693),(267,61313176869252007149931193747896811540),(271,136905708208168),(272,103366039732276),(273,227063648411831),(274,97867541938228),(275,846774597487591476),(276,103365100077108),(280,1477317026883616793),(281,6247598716748930789887573974392857),(282,549490837424848966),(283,139102583947456),(284,12752183462),(287,136903694934056),(288,3579082704007037354001),(289,1711554783766814797),(292,136352193888310),(293,8560266648430977515572),(295,104466289746062),(297,103365099290645),(305,106115557187636),(309,15385147558008749203492),(311,106114818875444),(313,136901949841460),(315,104465886666792),(317,12282339380),(318,1153060604707446836),(319,16980090932),(332,139103053717710),(333,10330559516385485201430),(334,68723637936135),(342,47831507410952),(345,548888),(346,655427),(347,972895731307757751),(348,1396146124611723286),(349,136903963369685),(354,1459212463857246212),(365,1062952877763469352),(366,136903627808808),(370,871596833895002686230836215817),(371,6652892820490043647825519931891730),(374,14021002745424701399048),(376,103366374359080),(378,15053020595190753755202),(379,139104932773974),(380,1787965337627672585),(386,75263602232841534913830953),(387,1333088032240377873),(388,8707709976289488240680),(389,24696946767),(391,309517049565613613484863782953),(392,1711436586065436741),(396,8322211925),(398,14942245541958624911366),(400,8302016734450324480084),(401,136904298946775),(402,136904298914002),(405,124830667646190452587905074),(407,5839118344),(412,2150150839503328814785093066481668),(413,3210116312179935485972),(414,67077457707070),(415,196817279508527),(417,193520556802127),(420,12986944728737727643665),(421,12987985061900783452168),(423,105565801267252),(430,15033171992),(437,1112516665537757236),(440,14295687315),(447,100615246479400),(453,517249969381977047726216280651070498684988),(454,436896996302069785),(455,124807187562548),(457,762659318920820336917485920260),(458,122060287959230),(459,1121520015226945588),(460,139104865665236),(462,423364756003667976),(463,122060287959238),(466,3121521),(470,1333095729023189017),(475,8264789916150617415688),(476,140754200231976),(482,136903694671912),(483,3434484919870058033868481706730741713162354694),(492,262472305979671137239970709570),(494,90170222338100),(495,1121515617112555606),(496,8560108995502494761000),(497,14832804046),(498,16980353230),(499,140754200477736),(501,770135),(519,138546787024920),(522,102762605791365006471888902),(523,15033639008),(525,12953108532),(530,1387177408666705940),(544,16980287540),(545,8052958443916356020440079561826310),(548,9445687834968802623504),(552,84122438541352),(553,139099831935016),(555,119860794851527),(557,869299194304798760),(561,135254225903668),(562,1135030265628328029),(563,180326416850951),(564,8389402711),(565,15385602461157894611029),(567,8560244116687334580276),(572,762608544811195802385639653396),(574,1139507474359001140),(578,10330613552982870114321),(581,123709890371727),(588,100059182432280),(596,51177427936563469212387987541813526534),(599,1067465274826399796),(603,135800693096500),(604,1711436584052023349),(605,80274080735272),(606,135802303840308),(611,8264825944947502260245),(614,1711436585125765173),(619,56494339993990114379708428226505752596),(621,93393430572241545704316953),(624,436900845599399961),(626,563003284903133216),(628,307041168712212040697088516116),(630,1139547607875960884),(633,37480722203628425615786028),(646,990910679573217332),(647,1769950938648330244),(648,1787965337157812228),(649,4612100396326377136148),(651,1823994134176776196),(653,3210116303933598277654),(654,15385147558008749203476),(656,7748189985644503742582932820574252),(657,136349710614662),(658,3547445),(661,3481873),(662,14647097636781151133702),(665,3449113),(667,3514649),(668,3547417),(671,3318049),(672,3350817),(675,3252517),(682,4990007617582793082260203461935129),(683,3547433),(684,1769972931565568044),(686,1783483730447679532),(687,14499618272979467206722),(688,1819512527466643500),(689,1842030525603495980),(693,106115624206388),(699,262463237744544753136515039236),(702,13209400031232584368148),(705,3547447),(706,14942340134597927993410),(707,10330613552982870097937),(710,3910993502292410744876),(713,3252549),(717,22079701072),(718,3481929),(724,22079389734),(725,67074370494502),(726,436887649513685017),(730,12138340443856163864596),(740,1108007568621101139),(741,9482734463104530923718),(743,262472306053458114634320543810),(745,963850593599782998),(750,3514721),(755,3449191),(759,3210116308882340356121),(760,794711),(765,3481969),(773,262470492037476332793191841836),(777,391851654179528726),(779,15384998935372755279892),(782,3137877),(783,1297059234885861385),(790,11363433067675876794373),(800,12581242458806910828599),(806,41376562282337582873115541740768796697),(810,54500497985454437489163651991176626182),(819,136902151168178),(820,616558824216299311820578299929),(822,1139547609419489463),(825,9150274191577006022788),(829,3579082725450399875080),(832,3394592769463074103316),(834,1261038133911388167),(837,139101174472756),(841,188022327492630),(847,16913186940),(856,37783433282871452972195881),(858,140754200223957),(859,138555176222816),(860,990909028627521670),(861,14496768052),(862,1121520016569147575),(863,10330559500991047294984),(865,117110941712436),(867,1491011),(873,2951794321361308123144),(877,14647012062339038109700),(882,12953559092),(886,517249969381982002508687944186045084901422),(888,15053020599039849799746),(893,563003286044246096),(902,1477224662806372377),(907,139104932864215),(911,999917878962077875),(917,15089828501747556081668),(922,32039855016569794759639046),(928,3383639),(931,3416445),(937,2535571103424878000936832075292727),(939,1531274456680013844),(940,3383679),(942,563017030879117392),(943,141304224751712),(944,141303955292256),(946,68725785624624),(949,436900847076171858),(951,549492487162036256),(954,3416405),(955,29319919527918515348176916),(965,3023207),(966,14899667119),(967,168797668150216573936684183442075429158916),(968,24696717357),(969,140754200232119),(972,139104932864213),(974,47834124697608),(975,122060555886739),(980,3416373),(982,29319845709414273399390228),(983,51681207705638),(989,3383655),(991,11363577184513824161817),(994,1139528367697477686),(997,37783433282875301464145940),(1003,140750441865392),(1004,3449161),(1005,2892105),(1006,436899746087698440),(1007,3579091732649788833800),(1008,4612077865683521019929),(1012,563001635836862481),(1013,1135034664614461636),(1016,19931988016),(1018,11990861078954968186946),(1022,1116998822943662096),(1023,6715412059134997479449),(1030,262472003526832783400886222854),(1031,193520556802080),(1033,136354543165644),(1034,111225750602444116205338690),(1046,28253405222),(1048,1720481173145075761),(1049,180326417088520),(1050,1477234008789426201),(1055,15200680126069894455316),(1062,2951794321361308139528),(1069,29319845686869884097691656),(1070,391858251719172118),(1071,47832447131673),(1074,26297162157928486757777430),(1076,10330424401798990340103),(1081,1261030437799796758),(1082,14647106643980540108804),(1083,136904768676053),(1086,120960776315013),(1096,1711436586065240109),(1100,1121531562716569753),(1103,1661854653530554376),(1105,1333091880732508185),(1106,196818420293673),(1107,24025653318),(1108,227054990180374),(1111,34088551882793),(1112,15235268791),(1114,1153045214162247888),(1117,187472101801992),(1118,136904298913985),(1120,2941257),(1123,3579091711206761898004),(1124,15089819494548301324294),(1125,1013422626436186257),(1135,990909028627521669),(1136,122058542555271),(1146,262470492037476332793527459884),(1148,24025686054),(1152,38486128336904),(1156,24696946765),(1160,954842291477291049),(1163,180326148710470),(1167,12953510054),(1169,24696938576),(1170,25636610110),(1175,136354408882380),(1181,1153027620096835647),(1182,208915598762076),(1189,196819158228999),(1190,10330559509787811454981),(1194,1477224662940590105),(1198,118761684983879),(1200,25636094011),(1202,3579091739247529984008),(1203,3579091732649654616072),(1205,24025980966),(1207,139104865722574),(1212,1121515609998917656),(1216,1616826354777866278),(1217,14610298741271156064322),(1222,123159329734855),(1223,29319919473846178935898120),(1232,25636610142),(1235,136349710721158),(1239,1585320401456799761),(1240,68726725247056),(1243,119687567288493311217205314),(1244,28521922608),(1245,227061433081943),(1246,47831977173000),(1254,436899746758918176),(1259,1108004270019092678),(1261,4575269945379467411500),(1263,47831977238545),(1267,2535563671855448907461402672087084),(1270,47834460373014),(1272,12617964804669589348377),(1274,9187491980684071469249),(1287,1108004270019068111),(1289,136904097587413),(1295,1013431976445321297),(1299,2932803),(1301,9076798001593970188423),(1305,15089733919008555704326),(1308,67073900716079),(1309,187479014482007),(1311,14496768021),(1314,1826903),(1317,1860034479557959735),(1321,27717525626),(1325,180325746081860),(1326,1396149973036736553),(1329,24696938593),(1332,315278364946776089),(1336,24696856624),(1346,1783483730447704105),(1351,140754468479159),(1366,68724174864422),(1367,1477227411719389189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x15c09282bf0cf5 0x11dc0a486370896 0x754362402788a6 0x13640358019004e) (w 0x1b741a886e30db2 0x9e1d5811f0ca6 0x12c4013875f07cd 0x252013c0090016)) (q (w 0x1dc36588f51472 0x1bec077847107fe 0xd4426480d71362 0x1b74375870b0e22) (w 0x1e4407f8814812b 0x1d642fd81c31246 0x10141ff82c10f76 0x27342eb85d50bb6))) (q (q (w 0xd4440780e30f5a 0x72c00c86d681c7 0x21200cc6e90e52 0x21605483930d0a) (w 0x7ac22d80370035 0xde23686c50c6a 0x1dc0ea82db0c6d 0x964042846d006e)) (q (w 0x15240a181af04ae 0xc422f84710b0a 0x132437d80d71362 0x38c02081250032) (w 0x110a00cc3510152 0x194432088f5053a 0xffc4c1847100ee 0x1bec06b89b101de)))) (q (q (q (w 0x197c32986650992 0x2541a882b50032 0x9c004800b0756 0xde03b86ce8033) (w 0x1b8405484c901a2 0x28e42a380ea80ef 0xdc12c84c9010a 0xc402089b108e2)) (q (w 0x1c7437086f30152 0xb84453403180ee 0x1dd42f3838106fa 0xa0c49286210c46) (w 0xc41aa863f08b6 0x2a4370807704ae 0x6432e87090e46 0x241d783ab0016))) (q (q (w 0x140408b4019804e 0x904013c6dd0c76 0x21cc0f680dc8063 0x160c29c85570bf6) (w 0x1f742f085db05ae 0x29404f805b101e 0xdc0928026806f 0x227a013c6eb0062)) (q (w 0xc60aa81e102b6 0x14943ec80650e19 0x12e40ff861b0c2a 0x260c2c980310376) (w 0x35c4d880ef07fe 0x9c38884c90df6 0x1bac385805b06a2 0x11e445740278cb2))))) (q (q (q (q (w 0x13ca01bc1fd09b6 0x1e4424082c107fe 0x17dc38683430846 0x1961a885990bae) (w 0xa6c227822d02e1 0xcf429c87bb08f2 0x4fc27986010bea 0xd9c3df80ef102a)) (q (w 0xb0424b848f0926 0x1ea43ba838106fa 0xad426c803100ca 0x9c054805b06a2) (w 0x44a03bc3910756 0x95c1488667041a 0x19401b86170dae 0xc437487290c8e))) (q (q (w 0x16c1a880a90482 0x3bc1ff8110810b 0x132437d89b10a26 0x16c03b8031010a) (w 0xe441d580270152 0x194203bc351056a 0x17ec3c84095951e 0xa1423c89db0ae6)) (q (w 0x7f40dc88af034e 0x194c280809506a2 0x38e01384d90cbe 0x14b414189611509) (w 0x1d643ec8467054e 0x27342ea85d903be 0x44e32f83510852 0xa9c1f2807f0305)))) (q (q (q (w 0x18ac14183fb008a 0xd4405f88af0346 0x194c280809504f2 0x187c4e6404580ee) (w 0x96430581e10062 0x157c29e83510a26 0x3bc06b865f056a 0x26c423883ff0992)) (q (w 0x16a203fc3510df6 0x14b416b846702c2 0x1bec06b898300fe 0x197c022866500ff) (w 0x9c1a882b500ee 0xe02022c3910756 0x73436740779176 0x1c74370875f006e))) (q (q (w 0x16c26c80310152 0xebc37983ab0e12 0x13a40ac86ce806f 0x1c7437986e10ebe) (w 0x13641d587090152 0x197401b83550c7e 0x294a01bc045075e 0x173c03885b3099e)) (q (w 0x2561c883fb09ae 0x16741be80b112a9 0x1dc29885350eea 0x230417340b180b6) (w 0x124c1b382d71296 0x2661be8099082a 0x14942c1815f0185 0xb840b08a688187)))))) (q (q (q (q (q (w 0x47e1a28381082a 0xa440f3806100e1 0x1584076853f0252 0x1b8402d80310162) (w 0x1c7437980330d9e 0x2a4289825b04b2 0x47c1b380ca80c3 0xd141a680a906fa)) (q (w 0x1d6404a89a080e3 0xd341a280710b66 0x1c8c01986cf00c2 0x1c7438480a9006e) (w 0xeac022865d0de6 0x240058019075e 0xde14882b68033 0x11600c823f0011))) (q (q (w 0x67a04ac0c50211 0x43c08540cb8962 0xe7c16685ac8213 0x17241be410b82be) (w 0x42c36580910eea 0x7f423c8a5c8217 0x47c3bb86ca823f 0x298c16683a306c6)) (q (w 0x14943ec85fb106a 0x17842ec85db0b06 0xc408583fb0846 0x3ba085c35100b6) (w 0x3a41be8099091e 0x1b7404880b10eea 0x42c115866d02e2 0x136402d84b10722)))) (q (q (q (w 0x32c01380a906a2 0x1f6c21140998722 0x284c16683fb106a 0x2c61a884b113ae) (w 0x3fc2bb82d10b59 0xd9c3a3893d084a 0x125c10d813f06d2 0x2a43d4877506fa)) (q (w 0x1dc1578031010a 0x9c04880a90082 0xd4404c805b0722 0xdc32940278162) (w 0x32c33283050ca2 0x1340bf4037804e 0x143c16081df027e 0x150417a82a70ab2))) (q (q (w 0xffc14182850a7a 0x68c4578127080a 0x194408980bf034e 0x194c336850104f2) (w 0xe4407180a30156 0x19641a8865f0566 0x1fa020c027006e 0x19941a8865f0566)) (q (w 0x9c01b86590082 0x64004800b008a 0xde08c819a804f 0x4c2020c0c11425) (w 0x186c09f8a270a4a 0x147427187cb0bca 0x9c020404d8992 0x17b42be40418012))))) (q (q (q (q (w 0x1de061815f0b7a 0x18403882230b65 0x1b3c370866d0d6e 0x1c7438484c700ee) (w 0x1c5c00440618de6 0x9c022804100c2 0x1c6004800b0032 0xae448889b90afd)) (q (w 0x18b436d83410642 0x1c2c26d855d116a 0x1fe457828503fa 0x117c230832b107d) (w 0x1ac403f80a900ee 0x1de26481fd1472 0xfec31a83410fd1 0x4e2188013086e))) (q (q (w 0x104421a8457073d 0x1dc009800f07da 0x12c428287930d8e 0x1b8c019400f8646) (w 0x4e36386c50dba 0xa0c1be861d1249 0x2a4192839506c6 0xb5c0b0882c8067)) (q (w 0xfec4d0808f0c46 0x5c436e80a90066 0x3c1c880130456 0x2c03080710d6e) (w 0x2402280270032 0x104c1ca400f8082 0x194445782830027 0x194c32e85050f26)))) (q (q (q (w 0x1140138019001e 0xd4004400f8012 0xfec0d14019801e 0x22bc1418395004f) (w 0xaec50782988067 0x12c41b686b50a12 0xca01ac0390766 0x28fc20a403386a2)) (q (w 0x16cc2ea84670686 0xcc36282230b2e 0xecc37180350dba 0xce01c86e10072) (w 0x6401980390021 0x260058009001e 0xffc2c286f101ad 0x242f887188017))) (q (q (w 0x165c48b83d8801f 0x22a41e184090023 0x1c9437f82d307d6 0xddc004871901aa) (w 0x15d40d585208033 0xa1403c86190c4e 0x17bc05483d7050e 0x1c9437f80190e1e)) (q (w 0x1c84099872d0992 0x2438c80d503fa 0x66373800f0cc6 0xf0c20489bb0021) (w 0x1c9437f82d307d6 0x4cc39680090e32 0x41a008c3770e42 0x7ac21781b70202))))))) (q (q (q (q (q (q (w 0x441188291077e 0xfac4dd83fb0b2e 0x241e4871905a6 0x1c84099872d0cc6) (w 0x1b9c00c86d5001e 0x4cc2f887208023 0x245a00cc0090e32 0xce18a830d0b36)) (q (w 0x1c9437f837707b1 0x5042da8102806b 0x33c39583410e6a 0x2a428d842f01a6) (w 0xbd401a870f077e 0x1c841fd83c30066 0x1bfc2f882d307d6 0x1c6419783c90e4a))) (q (q (w 0xce331805b0012 0xa4440988e10d71 0x460198010806b 0x237c01a8075000d) (w 0x109404b860a800f 0xce376861b0a4a 0x3cc15181a10279 0x102411a40358522)) (q (w 0x64373404185b2 0x1c32240198e5a 0x102447a87e0800f 0xa0c124404584b6) (w 0x23e449280d502ae 0x183c3dd87591152 0x1c6416984c909c6 0xd344d840618012)))) (q (q (q (w 0x132451c80450376 0x1c612c8409080e 0x7844de8341000d 0x70401a805b0062) (w 0x1c841f483eb07f6 0xd3419e40078be2 0x1324305858d0376 0x1c640038662806b)) (q (w 0xcfc49240078012 0x1d5c2d987bb0eb2 0xd4003870f0152 0x96412d80710daa) (w 0x101c204806104ae 0x1c9437f83eb05a6 0x1b9c33180090e32 0xea003c0190022))) (q (q (w 0x8e2008c645024a 0x1364043401982e6 0xe94102403b883a 0xec37340619122) (w 0x1c613585988077 0x19ca03bc01b0325 0x414184406380c6 0x4740c6801b053e)) (q (w 0xa7c0fb407f8246 0x204079800d0036 0xd5419e400d807e 0xa0c00d846d032a) (w 0x269c006812300fe 0x1e7c22880f10172 0x1324041842b085a 0x1b9c099872d000e))))) (q (q (q (q (w 0x1a006c00f0e42 0x1c62006c00d015a 0x1e7a03fc009148a 0x232c409811d0916) (w 0xab4322806301fa 0x3c3908007008e 0x3e0048719001a 0x65202cc0590559)) (q (w 0x1fc05c807700f6 0x191400380f10a46 0x2438c800d00b2 0x1744d3800e80c7) (w 0x1c6402c864500c6 0x1b9c004800d000e 0x18f42f8863e800f 0x3e02d86d2801b))) (q (q (w 0x1b8a027c141009d 0x1b7202cc65f0072 0xee202ec6590072 0x87a031c3b50a0a) (w 0x1ee00384b3076a 0x2492001c0030cb5 0x182a03fc7591496 0x96c0b185ff0616)) (q (w 0xf5c1e784dd04b2 0x1a0409b886500f2 0xb4c1b281fd01aa 0x20617b871a80f3) (w 0x52a042c5010105 0x1adc3b0827907ea 0x1b82043c0810be2 0x1c04080870be2)))) (q (q (q (w 0x21436e40878012 0x20418c80870e22 0x432042c009000e 0x5e40ac85d5135e) (w 0x14041c684030f8a 0x1c4438486dd00ba 0x20418c8085010e 0x202042c009000e)) (q (w 0x1e6408d40878be2 0x46a047c085000e 0xc64047808502d6 0x20600480070102) (w 0x61c019811101a1 0xd4406b83ff080a 0x222019c4c91472 0x35c01986fb079a))) (q (q (w 0xce2648a3906a2 0x50c0d4825900e1 0x15242c984710376 0x16144c180431362) (w 0x35c1ff8405030e 0x2942648a3906a2 0x1f6402182ea80e3 0x1dbc31183cd01ca)) (q (w 0xcc03889a10df6 0x1bbc1a884c901ae 0x1c600480810e2a 0xfcc1c188b10fd5) (w 0x84016408589b2 0x86062814f0592 0x21401082770ba5 0xf14035829106e2)))))) (q (q (q (q (q (w 0x24003808109b2 0x1b7c1bb80710d9a 0x8600487130012 0xdc4015816d123d) (w 0x7c25d8188805b 0x7e1b8802d03d6 0x12040d483110fe9 0x101c16984c914b6)) (q (w 0x165c30783eb0812 0x1141c5402d8bea 0x1fc307802d069a 0x102420382d30992) (w 0xd54016404587d6 0x1b3c00f89bb001a 0x1bcc38e86e1008a 0x841bb80090be2))) (q (q (w 0xf34021400d8102 0x20d41a580ed101e 0x15d42ce85370bba 0x12a200fc05b0ae6) (w 0x13241ff80610086 0xb5c1a8805b0062 0x1bbc38a801f09ca 0x1582010c0090102)) (q (w 0x96412d85630016 0x1c541a8805b0062 0x2e00480810dde 0xa44017878d0031) (w 0x3c426809f01ba 0xfec005804f0042 0x8cc366805b06a2 0x2043778715003e)))) (q (q (q (w 0xb12005c009000e 0x14442ca80eb09ca 0x29404f82d71466 0x2c46389670fbe) (w 0xc438a86ef06ee 0x204004835100b6 0x10c3ec88348017 0x96425c804d0c2a)) (q (w 0x10841ff84050c16 0x18406b805b0062 0x1bea007c3510992 0x204005800f00be) (w 0x241a887150dde 0xa8a005c0090dbe 0x2a00cc291011a 0xe2a005c00d0be2))) (q (q (w 0x165c00c82ed04ae 0x10244dd83b70c1e 0x1bcc1bb84c9080e 0x217c367805b0e3a) (w 0x2c38983eb0dc2 0x2e00680810012 0xd74006c5f10005 0x2e00580090033)) (q (w 0x27d436f86e30089 0x10741bb80810012 0x2c1f48007076a 0x20a00fc22b0d8e) (w 0x2436f80218a0a 0xfac003800b005b 0x1ec362801f07f6 0x7e003800b00c6))))) (q (q (q (q (w 0x7c021c0690ca5 0x7e003800b00c6 0x2438a864d0dbd 0x217c11586c7000e) (w 0x1af43664045803e 0xf1c266404d8dbe 0x166401a85250e8e 0xc401780cf0b42)) (q (w 0xac3ce895500c2 0x1b8c217887d0682 0xfec20389f50db2 0xfa426483eb065e) (w 0xb4c02d83b5016a 0x2c0408009009a 0xd60228007003e 0x23d40dd85f51211))) (q (q (w 0x10243dd81e5050a 0x22941878aad080e 0x57c26480af1472 0x164159804585a6) (w 0xe435e8650809b 0xd4001804d0086 0x1c0408009003e 0xcc366400b8016)) (q (w 0x1c5438380a9078a 0x20400387130dde 0x2c00480df077a 0xf1403c86ce803f) (w 0x1bcc38e87090152 0xef404080070be2 0x7c005800901be 0x1bea00fc0090032)))) (q (q (q (w 0x2a402d885b001e 0x1c54383835107a6 0x7c04087130dde 0x1952007c00b0012) (w 0x26ec02480cf0b2e 0x101c1b2851b0152 0x1c7438486cf065e 0x217c02d83eb0de6)) (q (w 0x204007846905a6 0x2400c801f0016 0x3c0108006801f 0x18ec48889008033) (w 0x217c02d86cb02b2 0x1b7400c850505a6 0x1c004870700ba 0x1a005c00f0016))) (q (q (w 0x1e200cc00f005a 0x27c436385c10426 0x2a416983650456 0x7c01086c4803f) (w 0x2c00c8007001e 0x15c094401f8102 0x150439580e701d2 0x1044dd82f50a5e)) (q (w 0x141401b402d8992 0x165c0288aae8067 0xb4c1b289bb005a 0x2a420e83cf07ae) (w 0x1d5a016c0330db2 0xb201ac0a91476 0x7c01980350dc6 0x204007800b0032)))))))) (q (q (q (q (q (q (q (w 0xeec0564019800e 0x1c00780210ca6 0x2433440198032 0xb4410b401f800e) (w 0xd543b289010912 0x1f5c0ac81df0c7a 0x16c282801f0d9a 0x2437787150dbe)) (q (w 0x64007841d0102 0x7e00580a9000e 0x13241f580411019 0x33c19d802186ca) (w 0x20442f851b0da2 0x2a400c83650092 0x732016c01f0016 0x1b8c01040338a0a))) (q (q (w 0x146c19d80cf0066 0xb405483650092 0x3c0408007003e 0x194200fc0190016) (w 0x1641598039008a 0x8402286c48043 0xbaa010c0590566 0x2740238757143e)) (q (w 0x165c2d980f501ee 0xb4c1f589bb07f6 0x8401986530776 0x1c004801f0006) (w 0x64005800f0102 0x260b58710800f 0x4940f383570115 0x31c0cc400b80aa)))) (q (q (q (w 0xeac1b688770dca 0x110437480070e5a 0x1104396400f800e 0x3c0434019800e) (w 0x1c22080190d6e 0x661c78444801f 0x1c37380150cc5 0x82c05b8224803f)) (q (w 0x1b9c00386c28043 0x860038020805b 0xb6003814d0059 0x141c0ef893b0b55) (w 0x16c26c84c9033a 0xce003815f0dca 0x4ec390802d001e 0x1c6400386e7003e))) (q (q (w 0xb6016801f10be 0x1c016820f0da9 0x3c1828498805b 0xc003802d05ba) (w 0xd6016837712f2 0x143404d810907c5 0xeac04a800706da 0x31c25b4037805a)) (q (w 0x1c016814d043e 0xa8413181468073 0x1c26184c5097a 0x3840ed8146808b) (w 0x114125804784c6 0x8436f80c90056 0xb40a682dd00d6 0x77c2b54045800e))))) (q (q (q (q (w 0x16ac141805b033a 0x12600384c902be 0x77c1aa87f1060d 0x14140c782a90c7a) (w 0x16ac14180490e26 0xb40af800f0992 0xdc36686df000e 0x184a01ac035008a)) (q (w 0x74174403785a6 0x165c2a6805302f6 0x1162f88034803b 0xc3c13781df01f1) (w 0x10c28284c10942 0xd7416983b50072 0x1b1c016800f00b2 0x11c370400f800e))) (q (q (w 0x92c06483b50056 0x53403580390042 0x3a010c007005a 0x114010803510be) (w 0x63c3ff80f8801f 0x141426084a104de 0x1b1402286cf076a 0xb401a800f0932)) (q (w 0x12cc231400f800e 0x3e003800f005a 0x86015806707c1 0x62c0d881b30031) (w 0xd2200cc007029a 0x161c36d878f1306 0x572015c869090a 0x2534015402d800e)))) (q (q (q (w 0xae1e883cb024a 0xaa01ac8c90829 0x14a429585330bb6 0xf2408a806f0016) (w 0x4403a81668017 0x24bc4b782cd007a 0xe8408783a307f6 0x107406f83c10836)) (q (w 0x12f438783190e32 0x1a2c11084ad001e 0x1b9c003814d0e5a 0x25743694011803e) (w 0xb4447a402b931e 0x67427087af03ca 0xf44015842102be 0x16c392870f0796))) (q (q (w 0x362015c351001e 0x48c497847507ee 0x1ff423e812e8073 0xb401582410c8a) (w 0xe52015c0070d16 0x1cc03a801b125e 0xf2400581150c8a 0xac04e868b0e4a)) (q (w 0x1cb438783190e32 0x107406f800f0782 0x263438f400b800e 0x45404983fb07ee) (w 0xe415f802512ca 0x11f400d801700fa 0x155409286450ffa 0xf0411384a1095a)))))) (q (q (q (q (q (w 0x16c20e80df001e 0x96003802d0d16 0x54c00d80270325 0x274005802502a2) (w 0x1cb406f83c10056 0x1c3c18c8719083a 0x1b9c0038351001e 0x1b5400f86c70022)) (q (w 0x1b9c20e80328017 0x7c36a800b0076 0x4600386ba8017 0x172012c46f0451) (w 0x92013c00b001e 0x42012c007001e 0xb6005802b8766 0x1c0a6806b0049))) (q (q (w 0xfc1278016804b 0x6405d8181039e 0xf7401080230316 0x2c0a6806b004a) (w 0xb944194017800e 0x17143a0859d0baa 0x26dc2a088750d26 0xff416182c105ea)) (q (w 0x11943b5806d0802 0xc11b836505a6 0x541a880170056 0x9c20e86c7001e) (w 0xe003800b00b2 0x13b4155827d0035 0x103c00bc5010d16 0x105200cc0070ca6)))) (q (q (q (w 0x1dc320815104a6 0x1bec07783fb07fe 0x1b941e983510992 0x1c20d802f000a) (w 0xc329801900b2 0x1942001c00b004e 0xe0068003005a 0x92006c27f0a11)) (q (w 0x112200cc0070dca 0x3c00c8501017e 0x124388401b800e 0x3c36e80190036) (w 0x1c372800c8033 0xf9c012841d001b 0x3c035814d06d6 0x16aa00dc00b000e))) (q (q (w 0xf4447a860b09a2 0x3ec10140218796 0x16242b0853b04c2 0x29c050831d0a22) (w 0x68c3ba83ff082a 0xb5c0f2802100ca 0x16b4018819d05a2 0x113a010c35100b6)) (q (w 0x8e2308a630f16 0x1c00c815f0042 0x1d741ff87528043 0xd4407786fb01ae) (w 0xf4c26485ab0992 0x640af80230042 0x5e00380168033 0x2c36380190035))))) (q (q (q (q (w 0x5c10040198006 0x6400586c5001e 0x8600b86d68037 0x1d642fd883114e1) (w 0xbd401a85b30b72 0x35c37d80ef07fe 0xbc00d80210992 0x1b4436386e50836)) (q (w 0x1b1400786cb06a2 0x1c00180190016 0x2e00382208007 0x81a00cc007044d) (w 0x1c0a2401b800e 0x8e00381508043 0x9ca013c00702a5 0x1c1a7402b800e))) (q (q (w 0xbe00380bc805b 0x9ea018c0070dc9 0x1c25e4033800e 0xe6003836a806b) (w 0x59201dc007095d 0x1c1cb4043800e 0x11e003826e808b 0x532024c0070165)) (q (w 0x1c00a404d800e 0x13e00382f0802b 0xf2028c00706fd 0x1c20d403d800e) (w 0x145c17c8aae800f 0x279c2b0855d05a2 0x1284014801880a7 0xd7202ac00f093a)))) (q (q (q (w 0x5c39040578006 0x5e00187230dc2 0x94035800d097d 0x3600187210962) (w 0x8c0c8843908d5 0x1eec0c98243089e 0x15341fd87750e8e 0x77c0be839d0a9e)) (q (w 0xc400382a3000a 0x1c7400787090d8e 0xa1c001805b0722 0x16ac3708283050a) (w 0x5c264800d02be 0x87a006c00300ae 0x13400783bd0072 0xc20b872100d6))) (q (q (w 0x1c4c1ae885f001a 0x1da006c003001a 0x1c15180050342 0x6ec0d240058062) (w 0xa7c01e401793ce 0x20c0028a2b0b96 0x12b401a80070826 0x1b9c02680310016)) (q (w 0x1cb2002c00d0242 0x26044b5400b8d6e 0x1b9a01ac5ab0922 0xc005804b0e2e) (w 0x33435f400b801a 0x12e09686dc807b 0x8e01180270325 0xec00c805501b5))))))) (q (q (q (q (w 0x111c2228029063e 0x115421c82cd0046 0x57c00787bb089e 0x29c02983808033) (w 0x151c01080010586 0xeb445181e5150a 0x15342cb85b3007a 0x198c02d80190a5e)) (q (w 0x1b9c0bb80150826 0x3c02586c70e4a 0xa1c142828302be 0x3400584c90272) (w 0xebc0094001800a 0x3409c82830002 0x6002800b0992 0x17d40dd801709bd))) (q (q (w 0x1fc0b182850c1e 0xb4c4f6885d080e 0xd94264804107d6 0x1c3c39280d50d3e) (w 0x3c00f87190732 0x6d2002c0010d8e 0x101c03f82850c1e 0xb4c020885d0382)) (q (w 0x1b741b2802d07d6 0x132432983df01aa 0x226427f85050d3e 0xe412b83e7043e) (w 0x134002806b004a 0x3400186c7001e 0xa0c022400b8002 0x4e0af80350dbe)))) (q (q (q (w 0x1400983190011 0x3c00680010016 0x461dd80108013 0x1fc00e82850671) (w 0xb4c01b8139061e 0x4c363805902be 0x34000800b000a 0x4c42f80090992)) (q (w 0x4006800b000a 0x1b5445e86c48003 0x1600180010d9e 0xe425f85050d89) (w 0x1b54367804d00d6 0x260008003001e 0x1b3c36a80110ca1 0x277a005c0030002))) (q (q (w 0x141408b863503ce 0x1b54004800b0d8a 0x436780050d9a 0xa5c13b40018006) (w 0x13c028802f0092 0xcc09a40038002 0x16000802b0002 0x5bc01f81690309)) (q (w 0xc400382a3123e 0x6c02380430006 0x286e70002 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h28 h32 h36 h44 h51 h56 h58 h59 h63 h64 h75 h78 h79 h80 h92 h100 h114 h115 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u56 (R u51 (R u36 Z2653 36) 51) 56)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1245 57),Z2387,Z3832⟩,⟨(R u79 Z343 79),(R u78 Z1546 78),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),Z3997⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1895 101),Z3303,(R Z4098 u60 60)⟩,⟨Z1021,(R (R Z2143 u44 44) u58 58),Z3578,Z1021⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1336 u92 92) u122 122),Z2439,Z3882⟩,⟨Z463,Z1647,(R u121 Z2938 121),Z4023⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1938 101),Z3335,(R Z4138 u60 60)⟩,⟨Z1076,(R Z2219 u75 75),Z3660,Z1076⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1392 u75 75) u92 92),(R u114 Z2586 114),Z3912⟩,⟨Z501,(R u36 Z1723 36),(R (R Z3101 u92 92) u122 122),(R Z4047 u60 60)⟩,⟨Z897,Z2011,Z3475,Z897⟩,⟨Z1129,(R Z2275 u100 100),Z3718,Z1129⟩⟩,⟨⟨Z175,(R (R Z1526 u14 14) u32 32),(R u37 (R u21 Z2719 21) 37),Z3935⟩,⟨Z566,(R u36 Z1819 36),(R (R Z3180 u58 58) u64 64),(R Z4070 u32 32)⟩,⟨(R u51 Z946 51),(R (R Z2063 u100 100) u120 120),Z3524,(R u51 Z946 51)⟩,⟨(R u56 Z1189 56),Z2361,Z3764,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1268 121),(R u63 Z2399 63),Z3861⟩,⟨Z359,(R (R Z1574 u15 15) u32 32),(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),Z4006⟩,⟨(R u78 Z706 78),(R u101 (R Z1904 u69 69) 101),(R (R Z3314 u120 120) u127 127),Z4115⟩,⟨(R Z1039 u92 92),(R Z2166 u122 122),Z3603,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1340 u92 92) u122 122),(R (R Z2461 u44 44) u64 64),Z3886⟩,⟨Z475,(R (R Z1657 u80 80) u92 92),(R u121 Z2942 121),Z4029⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 Z1959 37),Z3394,Z4158⟩,⟨(R u21 Z1081 21),Z2250,Z3666,(R u21 Z1081 21)⟩⟩,⟨⟨Z149,(R u21 Z1456 21),(R (R u114 Z2592 114) u122 122),Z3920⟩,⟨Z505,(R u114 Z1758 114),(R u63 (R u57 Z3106 57) 63),Z4052⟩,⟨(R u114 Z922 114),Z2020,Z3495,(R u114 Z922 114)⟩,⟨(R u21 Z1141 21),Z2329,Z3724,(R u21 Z1141 21)⟩⟩,⟨⟨Z184,(R u78 Z1532 78),(R u101 (R u85 Z2745 85) 101),Z3982⟩,⟨(R (R Z589 u28 28) u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3205 u122 122),(R Z4077 u32 32)⟩,⟨Z967,(R u57 Z2074 57),Z3546,Z967⟩,⟨(R Z1203 u32 32),(R u78 Z2368 78),Z3789,(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1280 121),Z2413,Z3874⟩,⟨(R Z400 u80 80),(R u79 Z1585 79),(R u57 Z2925 57),(R Z4012 u60 60)⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1910 37),Z3321,Z4122⟩,⟨(R u85 Z1060 85),Z2170,Z3613,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1364 u28 28) u59 59),(R Z2484 u80 80),Z3900⟩,⟨Z489,(R u37 (R u1 Z1672 1) 37),(R u121 Z3028 121),(R Z4035 u32 32)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1983 u55 55),Z3433,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1104 85),Z2256,Z3684,(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1487 85),(R (R (R u51 Z2617 51) u52 52) u55 55),Z3924⟩,⟨Z520,(R u51 (R u36 Z1771 36) 51),(R u63 (R u57 Z3118 57) 63),Z4059⟩,⟨(R u114 Z927 114),(R u56 (R u36 Z2028 36) 56),Z3510,(R u114 Z927 114)⟩,⟨(R u85 Z1157 85),Z2340,Z3754,(R u85 Z1157 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1538 78),(R u56 Z2768 56),Z3986⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R u37 Z1880 37),(R Z3210 u122 122),Z4084⟩,⟨(R Z984 u115 115),(R u121 Z2100 121),Z3566,(R Z984 u115 115)⟩,⟨Z1219,Z2372,Z3817,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1311 u28 28) u58 58),(R u79 Z2426 79),Z3878⟩,⟨(R u1 Z421 1),(R Z1601 u127 127),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4018⟩,⟨(R u79 Z766 79),(R u101 Z1933 101),Z3327,(R Z4130 u60 60)⟩,⟨(R u85 Z1065 85),(R (R Z2194 u44 44) u59 59),Z3653,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1388 u75 75) u92 92),Z2488,Z3905⟩,⟨(R u78 Z496 78),(R u101 (R u65 Z1698 65) 101),Z3084,Z4040⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1995 101),Z3439,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1110 85),Z2265,Z3712,(R u85 Z1110 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1507,(R u114 Z2688 114),Z3929⟩,⟨Z532,(R u51 Z1782 51),Z3158,(R Z4065 u32 32)⟩,⟨Z941,Z2046,Z3517,Z941⟩,⟨(R u85 Z1169 85),(R Z2351 u14 14),Z3760,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u78 Z1542 78),Z2799,Z3991⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1890 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4092⟩,⟨(R (R Z1011 u28 28) u52 52),Z2135,Z3572,(R (R Z1011 u28 28) u52 52)⟩,⟨(R Z1231 u120 120),Z2376,Z3828,(R Z1231 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1248 57),(R u63 Z2388 63),Z3833⟩,⟨(R u79 Z344 79),Z1553,(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),Z3998⟩,⟨(R u79 Z656 79),(R u101 Z1896 101),Z3306,Z4099⟩,⟨Z1034,Z2154,Z3579,Z1034⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1337 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3883⟩,⟨Z469,(R (R Z1653 u80 80) u92 92),(R u121 Z2939 121),Z4024⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u101 Z1940 101),Z3337,Z4139⟩,⟨(R u21 Z1077 21),(R Z2220 u75 75),Z3661,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1393 u75 75),(R (R u114 Z2588 114) u122 122),Z3913⟩,⟨(R u78 Z502 78),(R u36 Z1727 36),(R (R Z3102 u92 92) u122 122),Z4048⟩,⟨(R Z906 u50 50),(R u36 Z2016 36),Z3488,(R Z906 u50 50)⟩,⟨(R u21 Z1130 21),(R u37 Z2278 37),Z3719,(R u21 Z1130 21)⟩⟩,⟨⟨Z178,Z1527,(R u37 (R u21 Z2720 21) 37),(R Z3937 u60 60)⟩,⟨Z570,(R u36 Z1822 36),(R (R Z3181 u58 58) u64 64),(R Z4073 u32 32)⟩,⟨(R u51 Z954 51),Z2064,Z3525,(R u51 Z954 51)⟩,⟨(R u56 Z1192 56),(R u78 Z2362 78),Z3784,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1271 121),(R Z2404 u15 15),Z3866⟩,⟨Z379,Z1580,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4007⟩,⟨(R u78 Z717 78),Z1905,Z3317,Z4118⟩,⟨(R Z1041 u92 92),(R Z2167 u122 122),Z3604,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1341,Z2467,Z3895⟩,⟨Z479,(R (R Z1658 u80 80) u92 92),(R u121 Z2943 121),(R Z4031 u60 60)⟩,⟨Z830,(R u37 Z1960 37),Z3395,Z4159⟩,⟨(R u21 Z1083 21),Z2252,Z3668,(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 Z150 36),Z1470,(R (R u114 Z2593 114) u122 122),Z3921⟩,⟨Z509,(R Z1760 u100 100),(R u57 Z3111 57),Z4054⟩,⟨Z923,(R u36 Z2022 36),Z3501,Z923⟩,⟨(R u21 Z1143 21),Z2330,Z3742,(R u21 Z1143 21)⟩⟩,⟨⟨(R Z190 u100 100),Z1533,(R u101 (R u85 Z2746 85) 101),Z3983⟩,⟨(R (R Z590 u28 28) u44 44),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3206 u122 122),Z4081⟩,⟨Z968,(R u57 Z2080 57),Z3550,Z968⟩,⟨Z1213,Z2369,Z3791,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1288,(R u79 Z2415 79),Z3875⟩,⟨(R Z403 u80 80),(R u79 Z1587 79),(R u57 Z2926 57),Z4013⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1911 37),Z3322,Z4124⟩,⟨(R u85 Z1061 85),Z2188,Z3635,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1365 u28 28) u59 59),(R Z2485 u80 80),Z3901⟩,⟨(R u78 Z491 78),(R u37 (R u1 Z1677 1) 37),(R u121 Z3029 121),Z4036⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1985 101),Z3434,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1106 85),Z2259,Z3707,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1488 85),(R (R (R u51 Z2618 51) u52 52) u59 59),(R Z3925 u32 32)⟩,⟨Z521,(R u51 (R u36 Z1773 36) 51),(R u121 Z3137 121),Z4060⟩,⟨(R u114 Z929 114),(R u36 Z2029 36),Z3512,(R u114 Z929 114)⟩,⟨(R u85 Z1158 85),Z2341,Z3756,(R u85 Z1158 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1539,(R Z2778 u50 50),(R Z3987 u32 32)⟩,⟨(R (R Z613 u75 75) u80 80),(R u37 Z1885 37),(R u63 Z3227 63),Z4085⟩,⟨(R Z985 u115 115),(R u121 Z2102 121),Z3568,(R Z985 u115 115)⟩,⟨Z1220,(R u78 Z2373 78),Z3823,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1312 u28 28) u58 58),(R Z2429 u127 127),Z3879⟩,⟨(R Z455 u75 75),Z1634,(R u121 Z2935 121),(R Z4019 u32 32)⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u101 Z1934 101),Z3328,Z4131⟩,⟨(R u85 Z1066 85),(R (R Z2195 u44 44) u59 59),Z3654,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1389 u92 92),(R u114 Z2579 114),Z3907⟩,⟨(R u78 Z497 78),(R u101 (R u65 Z1703 65) 101),Z3095,Z4041⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1997 101),Z3445,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1111 85),Z2268,Z3713,(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1518,(R (R (R Z2698 u100 100) u115 115) u120 120),Z3930⟩,⟨(R Z534 u15 15),(R u51 Z1785 51),Z3167,(R Z4066 u32 32)⟩,⟨(R u51 Z943 51),Z2052,Z3519,(R u51 Z943 51)⟩,⟨(R u85 Z1170 85),(R Z2354 u14 14),Z3761,(R u85 Z1170 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1543 78),(R Z2803 u120 120),Z3992⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1891 101),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),Z4093⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2138 u44 44) u58 58),Z3574,(R (R Z1013 u28 28) u52 52)⟩,⟨Z1235,Z2382,Z3829,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1251 57),(R u63 Z2390 63),Z3835⟩,⟨(R Z349 u69 69),(R u63 Z1566 63),(R u56 (R (R Z2882 u52 52) u55 55) 56),Z3999⟩,⟨(R u78 Z702 78),(R u101 Z1898 101),Z3309,Z4100⟩,⟨(R Z1036 u92 92),Z2158,Z3591,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1338 u92 92) u122 122),(R (R Z2458 u44 44) u64 64),Z3884⟩,⟨Z473,(R (R Z1655 u80 80) u92 92),(R u121 Z2940 121),Z4025⟩,⟨Z795,(R u101 Z1941 101),Z3339,(R Z4156 u60 60)⟩,⟨(R u21 Z1078 21),(R Z2221 u75 75),Z3663,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z139 u75 75),(R u21 Z1449 21),(R (R u114 Z2589 114) u122 122),(R Z3915 u60 60)⟩,⟨(R u78 Z503 78),(R Z1737 u50 50),(R (R Z3104 u92 92) u122 122),(R Z4050 u32 32)⟩,⟨(R Z908 u50 50),(R u56 (R u36 Z2017 36) 56),Z3489,(R Z908 u50 50)⟩,⟨(R u21 Z1131 21),(R u37 Z2287 37),Z3721,(R u21 Z1131 21)⟩⟩,⟨⟨Z179,(R u78 Z1529 78),(R u101 (R u85 Z2736 85) 101),Z3938⟩,⟨Z576,(R u36 Z1831 36),(R (R Z3184 u58 58) u64 64),(R Z4074 u32 32)⟩,⟨(R u51 Z956 51),(R u57 Z2067 57),Z3540,(R u51 Z956 51)⟩,⟨(R u56 Z1195 56),(R u78 Z2365 78),Z3786,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1274 121),Z2409,Z3868⟩,⟨Z382,(R u79 Z1582 79),(R u57 Z2923 57),Z4008⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1907 37),Z3318,Z4119⟩,⟨(R u21 Z1050 21),(R Z2168 u122 122),Z3608,(R u21 Z1050 21)⟩⟩,⟨⟨Z87,Z1358,Z2473,Z3898⟩,⟨(R u78 Z486 78),Z1659,(R u121 Z2944 121),Z4032⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1969 37),Z3427,(R Z4165 u60 60)⟩,⟨(R u21 Z1085 21),Z2253,Z3670,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1475 85),(R (R (R (R u51 Z2615 51) u52 52) u55 55) u59 59),Z3922⟩,⟨Z515,Z1765,(R u57 Z3112 57),Z4055⟩,⟨(R u114 Z924 114),(R u56 (R u36 Z2023 36) 56),Z3508,(R u114 Z924 114)⟩,⟨(R Z1154 u55 55),Z2332,Z3746,(R Z1154 u55 55)⟩⟩,⟨⟨(R Z191 u100 100),(R u78 Z1536 78),Z2753,Z3984⟩,⟨(R (R Z591 u28 28) u44 44),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z3207 u122 122),Z4082⟩,⟨Z970,(R u121 Z2093 121),Z3563,Z970⟩,⟨Z1214,(R u78 Z2370 78),Z3792,Z1214⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1305,(R u79 Z2417 79),Z3876⟩,⟨(R Z404 u80 80),(R u79 Z1591 79),(R u57 Z2927 57),Z4014⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1913 37),Z3323,Z4127⟩,⟨(R u85 Z1062 85),(R (R Z2191 u44 44) u59 59),Z3641,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1366 u28 28) u59 59),(R Z2486 u80 80),Z3902⟩,⟨(R u78 Z492 78),(R u37 (R u1 Z1678 1) 37),(R u121 Z3041 121),Z4037⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1986 101),Z3436,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1107 85),Z2261,Z3708,(R u85 Z1107 85)⟩⟩,⟨⟨Z158,Z1496,(R (R (R (R u51 Z2619 51) u52 52) u55 55) u59 59),Z3926⟩,⟨Z522,(R u36 Z1774 36),(R u121 Z3138 121),(R Z4062 u60 60)⟩,⟨Z930,(R u56 (R u36 Z2030 36) 56),Z3514,Z930⟩,⟨(R u85 Z1166 85),Z2343,Z3758,(R u85 Z1166 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1540 78),(R u114 Z2796 114),(R Z3988 u32 32)⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R u37 (R Z1888 u5 5) 37),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),Z4086⟩,⟨(R Z988 u115 115),(R u121 Z2106 121),Z3569,(R Z988 u115 115)⟩,⟨Z1222,(R u78 Z2374 78),Z3826,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1313 u58 58),Z2435,Z3880⟩,⟨Z459,Z1636,(R u121 Z2936 121),Z4020⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u101 Z1936 101),Z3331,Z4135⟩,⟨(R u85 Z1068 85),Z2217,Z3656,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1390 u75 75) u92 92),(R u114 Z2580 114),Z3908⟩,⟨(R u78 Z498 78),(R u101 (R u65 Z1704 65) 101),(R Z3099 u122 122),Z4044⟩,⟨Z883,(R u101 Z1999 101),Z3470,Z883⟩,⟨(R u85 Z1112 85),(R Z2271 u100 100),Z3715,(R u85 Z1112 85)⟩⟩,⟨⟨Z172,(R (R Z1521 u14 14) u32 32),Z2700,Z3931⟩,⟨(R Z538 u15 15),Z1809,Z3178,(R Z4068 u32 32)⟩,⟨Z944,(R (R Z2058 u100 100) u120 120),Z3521,Z944⟩,⟨Z1180,Z2358,Z3762,Z1180⟩⟩,⟨⟨(R u79 Z334 79),Z1544,(R (R (R Z2854 u115 115) u120 120) u127 127),Z3995⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1892 101),(R u63 (R (R Z3237 u55 55) u59 59) 63),Z4094⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2140 u44 44) u58 58),Z3575,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u57 Z1239 57),Z2383,Z3830,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1265 121),(R u63 Z2394 63),Z3854⟩,⟨Z353,(R u63 Z1571 63),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4000⟩,⟨(R u78 Z703 78),(R u101 Z1901 101),(R (R Z3311 u120 120) u127 127),Z4114⟩,⟨(R Z1037 u92 92),(R Z2164 u122 122),Z3598,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1339 u122 122),(R (R Z2460 u44 44) u64 64),Z3885⟩,⟨Z474,(R Z1656 u80 80),(R u121 Z2941 121),Z4028⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1958,Z3341,(R Z4157 u60 60)⟩,⟨(R u21 Z1080 21),(R Z2222 u75 75),Z3665,(R u21 Z1080 21)⟩⟩,⟨⟨Z141,(R u21 Z1452 21),(R (R u114 Z2591 114) u122 122),Z3916⟩,⟨(R u78 Z504 78),(R u114 Z1755 114),Z3105,Z4051⟩,⟨Z920,(R u56 Z2019 56),Z3491,Z920⟩,⟨(R u21 Z1140 21),Z2325,Z3722,(R u21 Z1140 21)⟩⟩,⟨⟨Z181,Z1530,(R u101 (R u85 Z2742 85) 101),Z3981⟩,⟨(R (R Z588 u28 28) u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3188,(R (R Z4076 u32 32) u60 60)⟩,⟨Z957,(R u57 Z2070 57),Z3545,Z957⟩,⟨(R u56 Z1201 56),Z2367,Z3787,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1277 121),(R u79 Z2412 79),Z3873⟩,⟨Z385,Z1584,(R u57 Z2924 57),(R Z4011 u60 60)⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1908 37),Z3319,(R Z4121 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2169 u122 122),Z3610,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z88,(R (R Z1363 u28 28) u59 59),(R Z2483 u80 80),Z3899⟩,⟨Z488,(R u37 (R u1 Z1666 1) 37),(R (R u121 Z2945 121) u122 122),Z4034⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1971 37),Z3432,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1103 85),Z2255,Z3680,(R u85 Z1103 85)⟩⟩,⟨⟨Z155,(R u85 Z1481 85),(R (R (R (R u51 Z2616 51) u52 52) u55 55) u59 59),Z3923⟩,⟨Z516,(R u36 Z1770 36),(R u63 (R u57 Z3117 57) 63),Z4056⟩,⟨(R u114 Z925 114),(R u56 Z2025 56),Z3509,(R u114 Z925 114)⟩,⟨(R u85 Z1156 85),Z2335,Z3752,(R u85 Z1156 85)⟩⟩,⟨⟨Z247,Z1537,(R u56 Z2767 56),Z3985⟩,⟨Z606,(R u37 Z1876 37),(R Z3209 u122 122),Z4083⟩,⟨Z979,(R u121 Z2096 121),Z3564,Z979⟩,⟨Z1216,(R u78 Z2371 78),Z3816,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1310 u28 28) u58 58),(R u79 Z2421 79),Z3877⟩,⟨(R Z405 u80 80),(R u79 Z1596 79),(R u57 Z2928 57),Z4017⟩,⟨(R u79 Z764 79),(R u101 Z1932 101),Z3325,Z4128⟩,⟨(R u85 Z1064 85),(R (R Z2193 u44 44) u59 59),Z3652,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1367 u59 59),(R Z2487 u80 80),(R Z3903 u32 32)⟩,⟨Z495,(R u101 (R u65 Z1692 65) 101),Z3083,Z4039⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1988 101),Z3437,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1109 85),Z2262,Z3710,(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1500,(R (R (R u51 Z2620 51) u55 55) u59 59),Z3927⟩,⟨Z528,(R u51 (R u36 Z1775 36) 51),(R Z3155 u127 127),Z4063⟩,⟨Z936,(R u56 Z2031 56),Z3515,Z936⟩,⟨(R u85 Z1167 85),Z2346,Z3759,(R u85 Z1167 85)⟩⟩,⟨⟨(R u78 Z293 78),Z1541,(R u114 Z2797 114),Z3990⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R u101 Z1889 101),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),Z4091⟩,⟨Z989,Z2117,Z3570,Z989⟩,⟨Z1225,(R u78 Z2375 78),Z3827,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1314 u28 28) u58 58),Z2437,Z3881⟩,⟨Z462,Z1641,(R u121 Z2937 121),Z4021⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u101 Z1937 101),Z3333,Z4136⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2218 u75 75),Z3658,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1391 u75 75) u92 92),(R u114 Z2583 114),Z3909⟩,⟨Z499,Z1712,(R (R Z3100 u92 92) u122 122),Z4045⟩,⟨Z894,Z2009,Z3473,Z894⟩,⟨Z1128,(R Z2273 u100 100),Z3716,Z1128⟩⟩,⟨⟨Z173,(R (R Z1524 u14 14) u32 32),(R u37 (R u21 Z2710 21) 37),Z3934⟩,⟨Z565,(R (R Z1814 u100 100) u115 115),(R (R Z3179 u58 58) u64 64),(R Z4069 u32 32)⟩,⟨(R u51 Z945 51),(R (R Z2062 u100 100) u120 120),Z3522,(R u51 Z945 51)⟩,⟨Z1182,(R u78 Z2359 78),Z3763,Z1182⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1545 78),(R u56 Z2875 56),Z3996⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1894 101),Z3302,(R Z4097 u60 60)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),Z3577,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u57 Z1242 57),(R u63 Z2385 63),Z3831,(R u57 Z1242 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
