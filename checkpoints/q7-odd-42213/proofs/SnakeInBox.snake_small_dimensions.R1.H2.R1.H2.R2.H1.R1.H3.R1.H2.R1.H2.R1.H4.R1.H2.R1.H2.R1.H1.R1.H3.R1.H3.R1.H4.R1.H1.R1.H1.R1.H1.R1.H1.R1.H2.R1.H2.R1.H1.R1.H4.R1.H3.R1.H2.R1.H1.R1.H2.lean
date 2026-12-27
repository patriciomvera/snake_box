import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040468655) (lf 51682885648406) (lf 3227941)) (node (lf 96216999387271) (lf 105015777091751) (lf 53332690051153) (lf 1335324)) (node (lf 10805797007) (lf 17114325179) (lf 8389500973) (lf 138550679928886)) (node (lf 6715398561535624495238) (lf 6241755205) (lf 17114816731) (lf 6715398561535624495238))) (node (node (lf 1409359877) (lf 97318524493969) (lf 14967087323) (lf 3211583)) (node (lf 10134659219) (lf 4228358203) (lf 59380406698052) (lf 12080930868)) (node (lf 1368227) (lf 6778626117) (lf 8523735119) (lf 139652339056726)) (node (lf 128105521225897) (lf 7449731143) (lf 141304224522429) (lf 128105521225897))) (node (node (lf 1543577607) (lf 12282388627) (lf 139103322218715) (lf 3178845)) (node (lf 98966046916740) (lf 4094124085) (lf 60480052543558) (lf 16912449571)) (node (lf 99517413531813) (lf 56630687883271) (lf 7382859824) (lf 16644923512)) (node (lf 1532067) (lf 6510223437) (lf 140204578824415) (lf 1532067))) (node (node (lf 73735) (lf 103916265447573) (lf 12913288357382577635406) (lf 3260783)) (node (lf 118209782145159) (lf 139100905971885) (lf 128108608659625) (lf 13087703092)) (node (lf 30239321546759) (lf 5369266184) (lf 1728691) (lf 30239321546759)) (node (lf 15906218149) (lf 1794259) (lf 3187075) (lf 15906218149)))) (node (node (node (lf 1106053) (lf 16040583343) (lf 14967038151) (lf 3227943)) (node (lf 1187857) (lf 855785096552530070) (lf 17248821457) (lf 1597468)) (node (lf 999903581619568790) (lf 17114325167) (lf 13429788191944442740780) (lf 15302418532)) (node (lf 26940786647049) (lf 14027432133) (lf 2072701) (lf 26940786647049))) (node (node (lf 4630683653) (lf 97318323159184) (lf 1810525) (lf 3227973)) (node (lf 14161207443) (lf 4228341811) (lf 59380406452260) (lf 1597603)) (node (lf 29140078370853) (lf 15369609413) (lf 13503584176538181550126) (lf 136354475212896)) (node (lf 8560118005452542083208) (lf 4058707078566841466894) (lf 1139548160517701820) (lf 8560118005452542083208))) (node (node (lf 4764917767) (lf 33538661834789) (lf 16980353229) (lf 3211615)) (node (lf 3691175943) (lf 68723570860061) (lf 131407277777095) (lf 98967321215016)) (node (lf 125906229469349) (lf 127007486173319) (lf 1007715) (lf 139654620758136)) (node (lf 4094042157) (lf 6510223377) (lf 1153061709118554302) (lf 4094042157))) (node (node (lf 139273) (lf 846777897163571348) (lf 15101321431) (lf 3187075)) (node (lf 1476558856) (lf 138551150149804) (lf 128108541542568) (lf 126455917625396)) (node (lf 56628540137479) (lf 1695949) (lf 17249018041) (lf 56628540137479)) (node (lf 8707709976289488437388) (lf 1728709) (lf 3260675) (lf 8707709976289488437388)))) (node (node (node (lf 1204359) (lf 3288719401) (lf 999917328870719638) (lf 3162411)) (node (lf 6493974569610265067656) (lf 101717107974313) (lf 6913040483) (lf 15435874332)) (node (lf 15100813457) (lf 507964) (lf 139104127393965) (lf 16913031292)) (node (lf 26391030824968) (lf 15906611405) (lf 68727664902204) (lf 26391030824968))) (node (node (lf 13221568645) (lf 3557187603) (lf 68725987057741) (lf 3162443)) (node (lf 1946329107) (lf 12685107355) (lf 130307497435301) (lf 15033720928)) (node (lf 55528088969221) (lf 1026932878448541828) (lf 140203773255855) (lf 15772450916)) (node (lf 483373) (lf 16040714439) (lf 69827176546398) (lf 483373))) (node (node (lf 13355786375) (lf 32988906012692) (lf 69825498701915) (lf 3342687)) (node (lf 47832446984199) (lf 4094009373) (lf 127008828350631) (lf 123156577386536)) (node (lf 125906229436549) (lf 1035945575395639430) (lf 811059) (lf 125906229436549)) (node (lf 4094009357) (lf 123709085556881) (lf 141304359002361) (lf 4094009357))) (node (node (lf 79174032212100) (lf 1499191) (lf 140202699612375) (lf 92368640737296)) (node (lf 12550627475) (lf 4228309039) (lf 1958123) (lf 139650057355316)) (node (lf 88859811120685952352403462) (lf 1794255) (lf 8523849851) (lf 88859811120685952352403462)) (node (lf 7449485359) (lf 1810581) (lf 3211535) (lf 7449485359)))) (node (node (node (lf 1597587) (lf 3288703017) (lf 16644833494) (lf 3309867)) (node (lf 7674638256168252833928) (lf 101717040857256) (lf 1876069) (lf 17046683676)) (node (lf 319523) (lf 1630403) (lf 1957999) (lf 126458199326806)) (node (lf 101716705222821) (lf 5436465223) (lf 139105067180253) (lf 101716705222821))) (node (node (lf 11074183301) (lf 12282405043) (lf 12839492374438441861196) (lf 3293515)) (node (lf 3556941829) (lf 12550824091) (lf 1062975421309026468) (lf 15436374118)) (node (lf 88253503491431971867082756) (lf 6912925767) (lf 7449976913) (lf 15772467302)) (node (lf 1532077) (lf 1712209) (lf 141304358985967) (lf 1532077))) (node (node (lf 13356032135) (lf 101716973740181) (lf 69825364451415) (lf 3309933)) (node (lf 118209782145171) (lf 68723570810909) (lf 1044962122311188646) (lf 136350717116456)) (node (lf 8412526040113556504708) (lf 5436383241) (lf 2056403) (lf 8412526040113556504708)) (node (lf 12685025453) (lf 5839151123) (lf 141304291885280) (lf 12685025453))) (node (node (lf 112711552868493) (lf 30239925518358) (lf 14967038159) (lf 123154966773776)) (node (lf 33537050976269) (lf 69823216672815) (lf 8389501029) (lf 125356540198966)) (node (lf 127005875314855) (lf 1679437) (lf 8523833403) (lf 127005875314855)) (node (lf 4228243471) (lf 52232641470535) (lf 3227927) (lf 4228243471))))) (node (node (node (node (lf 155653) (lf 12819226791) (lf 47834259308566) (lf 3309861)) (node (lf 11745239183) (lf 101717107859607) (lf 6510329948) (lf 11274616860)) (node (lf 10805764239) (lf 12819292335) (lf 7315497005) (lf 139650191573046)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 17114816699) (lf 8486285992611741450374))) (node (node (lf 2483101701) (lf 97318390276241) (lf 16846135515) (lf 3277119)) (node (lf 10403094675) (lf 4094124083) (lf 59380406698020) (lf 12214255651)) (node (lf 1466531) (lf 5167947781) (lf 8523735087) (lf 125359358771296)) (node (lf 6789194545579406164104) (lf 5302181903) (lf 1153060609606910172) (lf 6789194545579406164104))) (node (node (lf 2617319431) (lf 12550824083) (lf 16980353243) (lf 3244381)) (node (lf 1237015) (lf 4094124061) (lf 60480052543526) (lf 16912769148)) (node (lf 95119098552453) (lf 12027736550504854511622) (lf 60480387940400) (lf 16913358972)) (node (lf 1053944579064430754) (lf 663629) (lf 140204578824383) (lf 1053944579064430754))) (node (node (lf 2751537159) (lf 101716973625493) (lf 140202833862875) (lf 3285391)) (node (lf 1543675913) (lf 103916332548268) (lf 136904835915945) (lf 117659824472116)) (node (lf 56628540153895) (lf 647245) (lf 137454121795762) (lf 56628540153895)) (node (lf 12684992653) (lf 1728659) (lf 3195139) (lf 12684992653)))) (node (node (node (lf 1204357) (lf 16040452239) (lf 14430036119) (lf 3260711)) (node (lf 360314359609655304) (lf 828762948696850582) (lf 17248821409) (lf 14362001436)) (node (lf 999903581619568782) (lf 4228358193) (lf 139104127590605) (lf 15436636262)) (node (lf 26391030841380) (lf 15906513101) (lf 68727732019261) (lf 26391030841380))) (node (node (lf 4630814725) (lf 1466419) (lf 68725987057755) (lf 3293509)) (node (lf 12013756563) (lf 4228341787) (lf 130307766132933) (lf 14362001443)) (node (lf 55528357437477) (lf 13758931077) (lf 140203773452495) (lf 138553498501216)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 1153060608667254972) (lf 8560118009301034123400))) (node (node (lf 4765048839) (lf 29140480991253) (lf 1135030266232520908) (lf 3244383)) (node (lf 5838659591) (lf 4094074925) (lf 131407277777063) (lf 100066832859176)) (node (lf 125905424130181) (lf 127008023044231) (lf 1007699) (lf 139654889193596)) (node (lf 7315267629) (lf 663569) (lf 1153061709118423230) (lf 7315267629))) (node (node (lf 335881) (lf 828761849185206420) (lf 140202833862863) (lf 3219847)) (node (lf 180232) (lf 1564735) (lf 136355080093864) (lf 15772057652)) (node (lf 88858040197222780681601030) (lf 1679555) (lf 16712016057) (lf 88858040197222780681601030)) (node (lf 1433647) (lf 1728661) (lf 3293443) (lf 1433647)))) (node (node (node (lf 1335431) (lf 3288719401) (lf 1843415) (lf 3195179)) (node (lf 7674566190327676371080) (lf 136901614297269) (lf 1594330349893869602) (lf 1925148)) (node (lf 15033704592) (lf 507952) (lf 1135037413930598604) (lf 17047249022)) (node (lf 101716168335525) (lf 15906480269) (lf 68727664771132) (lf 101716168335525))) (node (node (lf 10000375941) (lf 3959873587) (lf 53332555702301) (lf 3195211)) (node (lf 3556941843) (lf 16845873339) (lf 1062977070778040516) (lf 15301640227)) (node (lf 55528894341157) (lf 1630279) (lf 1144045712696983726) (lf 136354743648356)) (node (lf 1342104577880981538) (lf 13893165199) (lf 69827176546366) (lf 1342104577880981538))) (node (node (lf 13355835527) (lf 29140413874196) (lf 53332690001999) (lf 3342691)) (node (lf 10256777044238822162438) (lf 8389107757) (lf 131407143297191) (lf 125355600674856)) (node (lf 6641602578041397330052) (lf 5436399685) (lf 679987) (lf 6641602578041397330052)) (node (lf 7315365933) (lf 123159329751244) (lf 141304359002337) (lf 7315365933))) (node (node (lf 92368171745412) (lf 34638307581975) (lf 14967070935) (lf 98965710602256)) (node (lf 14698111123) (lf 8523341879) (lf 1925347) (lf 13087719478)) (node (lf 100617059377319) (lf 1925327) (lf 8389615707) (lf 100617059377319)) (node (lf 4228243495) (lf 1613973) (lf 3227925) (lf 4228243495)))) (node (node (node (lf 873787397950718084) (lf 401453) (lf 6376104027) (lf 3326251)) (node (lf 1204243) (lf 136351858475176) (lf 59930162520133) (lf 11274616867)) (node (lf 417827) (lf 1728707) (lf 8523735143) (lf 15772336214)) (node (lf 128104984289445) (lf 6376005711) (lf 139105067180221) (lf 128104984289445))) (node (node (lf 13221798021) (lf 12550840499) (lf 12839366271999406604316) (lf 3342667)) (node (lf 10182836931262867980292) (lf 16845856923) (lf 1062977070777794724) (lf 1925155)) (node (lf 88255274378863047984037892) (lf 5839052807) (lf 7449976881) (lf 136354877866086)) (node (lf 1925293) (lf 6510223439) (lf 141304358985919) (lf 1925293))) (node (node (lf 7305658333200028598407) (lf 103915996995733) (lf 69825364418639) (lf 3342701)) (node (lf 12282159239) (lf 68723570745373) (lf 1071984270166769830) (lf 138549740404776)) (node (lf 1368103) (lf 5369282628) (lf 2056371) (lf 1368103)) (node (lf 15906250925) (lf 6107586579) (lf 141304291852512) (lf 15906250925))) (node (node (lf 112161729912964) (lf 34088551759894) (lf 17114587351) (lf 136349106503696)) (node (lf 51129237020685) (lf 11732696719070832541742) (lf 7315693645) (lf 126456051843126)) (node (lf 127004935774343) (lf 5436448837) (lf 17114833147) (lf 127004935774343)) (node (lf 7449600047) (lf 52232641470487) (lf 3277079) (lf 7449600047))))) (node (node (node (node (lf 155655) (lf 11745419407) (lf 51682885550102) (lf 3326245)) (node (lf 13892722831) (lf 105015642742935) (lf 6510329936) (lf 12080021532)) (node (lf 14966595727) (lf 140200551833775) (lf 68726792429645) (lf 14362894422)) (node (lf 1384489) (lf 7315628109) (lf 16846119099) (lf 1384489))) (node (node (lf 4630585349) (lf 97318457409704) (lf 16846119067) (lf 3350935)) (node (lf 12013707411) (lf 4094124059) (lf 486444291670442020) (lf 12215148598)) (node (lf 1859747) (lf 6778560517) (lf 69826438291535) (lf 126458870415456)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 1153060609606910140) (lf 8560118009301034123428))) (node (node (lf 4764803079) (lf 6863008549520194945170) (lf 15101305037) (lf 3277149)) (node (lf 3691175955) (lf 8389107771) (lf 56631426072614) (lf 17046683683)) (node (lf 125905692598437) (lf 127008023109831) (lf 7382630448) (lf 17047576702)) (node (lf 1417261) (lf 6510223437) (lf 140203773386943) (lf 1417261))) (node (node (lf 2751537157) (lf 103915996881045) (lf 15101321435) (lf 3342703)) (node (lf 1476558856) (lf 138551150198964) (lf 136904835899561) (lf 123157382692916)) (node (lf 56627600613383) (lf 745549) (lf 2039929) (lf 56627600613383)) (node (lf 15906349229) (lf 14698602707) (lf 3227907) (lf 15906349229)))) (node (node (node (lf 1335429) (lf 8781505959783715618958) (lf 118211661586583) (lf 3309863)) (node (lf 88520417992845) (lf 855785096552431766) (lf 9445746397716005126304) (lf 15033171996)) (node (lf 999903581619536014) (lf 4161241136) (lf 139104127590573) (lf 1925315)) (node (lf 22542538801160) (lf 15906480325) (lf 68726792364093) (lf 22542538801160))) (node (node (lf 10000343173) (lf 3691421747) (lf 53332555816989) (lf 3342661)) (node (lf 7748434236364146507923) (lf 8254906427) (lf 130307766132901) (lf 14362632278)) (node (lf 29139809902597) (lf 125907840311429) (lf 140203773452463) (lf 139653010145376)) (node (lf 8560118009301034107016) (lf 16040730831) (lf 2089087) (lf 8560118009301034107016))) (node (node (lf 10134560903) (lf 33538661720085) (lf 1826911) (lf 3277151)) (node (lf 5838921751) (lf 4094074909) (lf 128108608413863) (lf 13087604776)) (node (lf 125906229502117) (lf 963883583311200390) (lf 1007667) (lf 125906229502117)) (node (lf 4094009381) (lf 6510223377) (lf 1153061708313116862) (lf 4094009381))) (node (node (lf 92918464454791) (lf 846776247694688404) (lf 15101321423) (lf 9663905808)) (node (lf 163848) (lf 4228341815) (lf 136355080077480) (lf 136351522422836)) (node (lf 88859811084653856798556166) (lf 1794253) (lf 140754200363192) (lf 88859811084653856798556166)) (node (lf 3288719399) (lf 14161584277) (lf 3326211) (lf 3288719399)))) (node (node (node (lf 1597575) (lf 401455) (lf 2040023) (lf 3244331)) (node (lf 7674638247921714299016) (lf 136901614297257) (lf 15504023779) (lf 16643981340)) (node (lf 1335331) (lf 491568) (lf 1067481769849749676) (lf 123159664394326)) (node (lf 92919941079177) (lf 8707854109071898083468) (lf 68726725247036) (lf 92919941079177))) (node (node (lf 11074117765) (lf 3691405331) (lf 68725987057693) (lf 3244363)) (node (lf 1946329093) (lf 12819325107) (lf 1062977070778040484) (lf 15302156388)) (node (lf 55528357404677) (lf 5839118407) (lf 1076488969238724782) (lf 138553766936676)) (node (lf 1433773) (lf 16040845519) (lf 69827176415294) (lf 1433773))) (node (node (lf 11208417415) (lf 32988905898004) (lf 69825498701911) (lf 3178861)) (node (lf 12282159251) (lf 8389107741) (lf 1071984270166999238) (lf 126455112319016)) (node (lf 8412490009117514285188) (lf 4765294601) (lf 67076786634802) (lf 8412490009117514285188)) (node (lf 3984766962290204639244) (lf 1728595) (lf 141304358969569) (lf 3984766962290204639244))) (node (node (lf 95117487743109) (lf 34088551858214) (lf 17114587355) (lf 100065222246416)) (node (lf 14698373275) (lf 8523341871) (lf 2056427) (lf 117659958689846)) (node (lf 127005338443943) (lf 1794243) (lf 8389615675) (lf 127005338443943)) (node (lf 3154436111) (lf 120960373522580) (lf 3277077) (lf 3154436111)))) (node (node (node (lf 1089541) (lf 401449) (lf 8255152219) (lf 3309875)) (node (lf 1543675923) (lf 136351858458792) (lf 55531981545509) (lf 11275624488)) (node (lf 811043) (lf 1859779) (lf 7449927759) (lf 136353804124246)) (node (lf 128105521160357) (lf 7449747535) (lf 141304224653533) (lf 128105521160357))) (node (node (lf 7231862348606289805445) (lf 12148170899) (lf 12839492372788972978204) (lf 3227987)) (node (lf 12147925139) (lf 9224227824150620029082) (lf 1892455) (lf 1925283)) (node (lf 88255274414891845003001860) (lf 6912794631) (lf 7315529777) (lf 138553901154406)) (node (lf 1433763) (lf 663631) (lf 141304358887647) (lf 1433763))) (node (node (lf 1122313) (lf 99517816152213) (lf 12913153249393756520526) (lf 3162479)) (node (lf 14429642887) (lf 95509714816837451367415836) (lf 1071983720075411622) (lf 139649252048936)) (node (lf 30239724216359) (lf 4698177544) (lf 1859795) (lf 30239724216359)) (node (lf 12684992677) (lf 1522266157846519826) (lf 141304157634784) (lf 12684992677))) (node (node (lf 1216014781417381894) (lf 105015777091763) (lf 17114587343) (lf 139647641436176)) (node (lf 51131384569877) (lf 12819325111) (lf 7315693613) (lf 15772074038)) (node (lf 127005875364007) (lf 6241787981) (lf 16980599003) (lf 127005875364007)) (node (lf 4058562945784431820814) (lf 52232641372183) (lf 3162395) (lf 4058562945784431820814))))) (node (node (node (node (lf 1161947396767268868) (lf 16040452263) (lf 14430134471) (lf 3211559)) (node (lf 113811198713999) (lf 855785096552530086) (lf 6510313552) (lf 12214255644)) (node (lf 855771900466610318) (lf 17114325175) (lf 68726792429613) (lf 15033983072)) (node (lf 26940786663461) (lf 3984911095072614285324) (lf 9372081034554964132026) (lf 26940786663461))) (node (node (lf 2483200005) (lf 97318457376912) (lf 9224371956933029675162) (lf 3178821)) (node (lf 14161191059) (lf 8254890043) (lf 55531914428452) (lf 1597475)) (node (lf 1351717) (lf 1459221259950268420) (lf 69826438291503) (lf 15772418144)) (node (lf 8560081976655523119240) (lf 7449731087) (lf 1153060609606779068) (lf 8560081976655523119240))) (node (node (lf 2617434119) (lf 1482805) (lf 16980386013) (lf 3293533)) (node (lf 5838659603) (lf 68723570860085) (lf 60480052314150) (lf 17046986878)) (node (lf 99517145063557) (lf 118211393151111) (lf 7248412720) (lf 138555109113976)) (node (lf 3288703013) (lf 794705) (lf 1153061709118554334) (lf 3288703013))) (node (node (lf 73733) (lf 846777897163571364) (lf 140202833862871) (lf 3252619)) (node (lf 180244) (lf 138551150198956) (lf 136355080093924) (lf 125356405981236)) (node (lf 56628540203047) (lf 181425459019852) (lf 17249018089) (lf 56628540203047)) (node (lf 15906218125) (lf 14430134419) (lf 3252619) (lf 15906218125)))) (node (node (node (lf 1597573) (lf 1450033) (lf 122609976533143) (lf 3326247)) (node (lf 97317584773263) (lf 855784546461073558) (lf 1859683) (lf 15301640220)) (node (lf 999903581216882830) (lf 4161241136) (lf 130307497500845) (lf 16644595832)) (node (lf 26391030841352) (lf 13758931085) (lf 68727664902236) (lf 26391030841352))) (node (node (lf 11074084997) (lf 3959857203) (lf 68725718605853) (lf 3293511)) (node (lf 1220629) (lf 12819341499) (lf 128108474179749) (lf 15033172003)) (node (lf 55528894308389) (lf 15369543813) (lf 131407143362735) (lf 126459138850916)) (node (lf 385069) (lf 14966972615) (lf 69826438225983) (lf 385069))) (node (node (lf 11208302727) (lf 32988906012708) (lf 53332690034775) (lf 3318163)) (node (lf 47832446984211) (lf 8389107765) (lf 131407143526599) (lf 117659019165736)) (node (lf 125905692565637) (lf 1035941177349128326) (lf 811091) (lf 125905692565637)) (node (lf 7315234853) (lf 123709085573265) (lf 1148555359906676926) (lf 7315234853))) (node (node (lf 92918464454789) (lf 846777897163456660) (lf 17114603743) (lf 9663963152)) (node (lf 1270064576834273307) (lf 8523341883) (lf 1941739) (lf 138550545711156)) (node (lf 88859811120682653817520134) (lf 1695939) (lf 2056315) (lf 88859811120682653817520134)) (node (lf 4228259887) (lf 1810629) (lf 3350935) (lf 4228259887)))) (node (node (node (lf 1335443) (lf 3288703017) (lf 2040033) (lf 3260715)) (node (lf 7674638256168252850312) (lf 136901614280873) (lf 8634112179769926238370) (lf 16912449564)) (node (lf 303139) (lf 1614019) (lf 1135037413930401964) (lf 125358687682646)) (node (lf 128104447402149) (lf 1695823) (lf 141304224768221) (lf 128104447402149))) (node (node (lf 13221601413) (lf 92484965266054652776169490) (lf 68725718491165) (lf 3260747)) (node (lf 3557007381) (lf 16845889723) (lf 1044961022799544484) (lf 15435874339)) (node (lf 55528894275589) (lf 6912860231) (lf 1144045712696787118) (lf 139653278580836)) (node (lf 1417379) (lf 16040714383) (lf 69826371108926) (lf 1417379))) (node (node (lf 13355901063) (lf 103916265447603) (lf 69825498701903) (lf 3260781)) (node (lf 14429642899) (lf 68723570810925) (lf 1071984270166999206) (lf 15771959336)) (node (lf 8412526037914533249156) (lf 5436399625) (lf 2056419) (lf 8412526037914533249156)) (node (lf 11879686309) (lf 6107619411) (lf 141304224751841) (lf 11879686309))) (node (node (lf 112709673787525) (lf 34088551858198) (lf 140202699579599) (lf 117657408552976)) (node (lf 119859250946194) (lf 69823216705591) (lf 1941613) (lf 123157516910646)) (node (lf 100616656707719) (lf 1053962173398220994) (lf 8523833435) (lf 100616656707719)) (node (lf 7449468967) (lf 1761367) (lf 3326229) (lf 7449468967)))) (node (node (node (lf 872488965) (lf 401425) (lf 6376087635) (lf 3277117)) (node (lf 3025491222364862709779) (lf 1531963) (lf 59930162274341) (lf 12080021539)) (node (lf 1351843) (lf 1613893) (lf 7449927727) (lf 138552827412566)) (node (lf 128104447385737) (lf 6375989319) (lf 141304224653501) (lf 128104447385737))) (node (node (lf 1105927) (lf 12550856883) (lf 15101305051) (lf 3277139)) (node (lf 12147925125) (lf 1548349) (lf 61029808136231) (lf 16644333688)) (node (lf 88255274414894044026257412) (lf 56630687948871) (lf 7382859856) (lf 139653412798566)) (node (lf 1532079) (lf 6510223439) (lf 141304358887615) (lf 1532079))) (node (node (lf 2751537159) (lf 103916265447589) (lf 12913288357932669026382) (lf 3244399)) (node (lf 14429905047) (lf 139100906021045) (lf 136904835916005) (lf 100067638165556)) (node (lf 56628003282983) (lf 5369282568) (lf 1859763) (lf 56628003282983)) (node (lf 11611185293) (lf 1761491) (lf 3162371) (lf 11611185293))) (node (node (lf 9731956871) (lf 101717107957927) (lf 1843297) (lf 286748)) (node (lf 270231922305826828) (lf 140200551866551) (lf 8389501005) (lf 136351656640566)) (node (lf 127005875298439) (lf 7315529805) (lf 16980598971) (lf 127005875298439)) (node (lf 12819243183) (lf 51682885648454) (lf 3178789) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a523a6c33907fd 0x8e4144474f859a 0x1d4e2b885b48ea3 0x10123aac54b0b69) (w 0x157c26b47578672 0x1d6e28d85b28eb3 0x9b40a481410a29 0x1d762b083ed071a)) (q (w 0x9da3afc06901d5 0x154c20047618a9a 0x1d962bd85a28ec7 0xb343b3c0b704a1) (w 0x3da3b5c5530ed3 0x182a3b6c241047e 0x17443b2460b8cc6 0x1bb437786f10edf))) (q (q (w 0x1dce24884c08ee3 0x195a3bac66b0c65 0x15ec2d346578cc6 0x15ec17085a68eef) (w 0xc1c14647798ba6 0x1df618382888ef7 0xffc3bfc54b0b61 0x1e0e2bd85a48f03)) (q (w 0x16a3c2c2f30b69 0x174c3bb405b82f6 0x1e1e0a081c28eef 0x7d60fc81f504e9) (w 0x16a20fcc22d04a5 0x18e23c4c42909ee 0x6cc1b386190c9e 0x2f411e82688f17)))) (q (q (q (w 0x1e3e05e801a8f1b 0xe8e1d183a70f01 0xe9e0d985ef0c35 0xc4a30dc57f0385) (w 0x199c2fc479185d6 0x1afc387801a8bf3 0x1e4e22a84848e1f 0xa323cac17909b5)) (q (w 0xbfc0e1479782e6 0x1e662e8856c85ff 0x16d23cdc2970ad9 0x1584145479d8aee) (w 0x1e862be84268f3f 0x1dda30cc6190365 0x146c2db47a3888e 0x1e9e0bd81aa8f4b))) (q (q (w 0x1ea621a82d90b25 0x1e3a3d5c12f04a9 0x13e42ca478f817e 0x1ebe11682508f5b) (w 0xc4a3d8c4350b25 0x1ed617987b3843a 0x164a3dbc20f0629 0xbcc18947b98ae2)) (q (w 0x1ef617982748f77 0x158a3dfc12f049d 0x15342c945858b0a 0x1f0e1e384848f83) (w 0xb3c2c947c588aa 0x1f2616a83148f8f 0x1ef43c2c54d0f09 0x8b413a47cb88aa))))) (q (q (q (q (w 0x1f3e2bd85c68f9b 0x1c30a86670bc9 0x12dc0f085168fa3 0xfcc13747d38966) (w 0x52425a84b70b3e 0x1f5617081c28b3f 0x9bc2b085a107e9 0x4bc0c547d784d6)) (q (w 0x1f6e21483f48fb3 0x9a43eac2df0fa9 0xa243b6810e8fbb 0x1f8615d85868fbf) (w 0x16423f1c435090d 0x1e1c13547e5859e 0x1f9e0ad82788f0f 0x151a3f4c32f0fa5))) (q (q (w 0x8b412747eb89f2 0x1fbe2a484a28fdb 0x151a3f8c23904d5 0x8ec0e147f3843a) (w 0x1fde28584b48feb 0x17b23fcc2bf04d1 0x8f405645ed8bde 0xbf40ee81c28bdf)) (q (w 0x8e43a8826b04d2 0x1ff611f85628ff7 0x1f323ffc23f0385 0x13e437c47cd85e6) (w 0x200e1e384869003 0x1732402c0cd04f5 0xb3c18848078812 0x60414b86e31013)))) (q (q (q (w 0x173417582030502 0x10542b6834d075e 0x202e02c81210632 0xa5c40488050dbd) (w 0xbac10182810302 0xc641a683af0b9a 0xfdc02c815b0242 0x1334269856d1016)) (q (w 0x202e2c181c2900b 0x1b8a406c2cf0629 0x1bd40c082970f9a 0x63a407c15b0242) (w 0x204e0358811843a 0x203c0bc88158d9e 0xf1c1af480f82b6 0x1b3c40cc06b102f))) (q (q (w 0xccc390880f02ea 0x1ac1af480f80b2 0x207619988189037 0x1b2a40fc0cd0809) (w 0x8b413c481d903a 0x207a411c0cd1043 0x1f2c40e481f88aa 0x14042c8481d82b6)) (q (w 0xf543f08562904b 0xdcc1d7810f07fe 0xccc18c834d06e2 0x9fc1a683b30b12) (w 0x115440e82810506 0x203c26880590632 0x1f8605b80ec84ff 0x9fc413c8130db9)))))) (q (q (q (q (q (w 0x14ec2c8427f82b6 0x1c0c41186f09053 0x5e414b882b8f8a 0x10540ad880f04fe) (w 0x203e10e880c84ff 0x3aa13fc80504fd 0x9fc2b648058186 0x1794003427f899a)) (q (w 0xf942c245e58bce 0x1616035835c87cb 0x163a2f3c0c301cd 0x2bc3fc482d8706) (w 0x20c61078312905f 0xa22419c06b0d05 0x20d6090817d0ffe 0x158a41bc23904cd))) (q (q (w 0x70c41a823f056e 0x6a41cc17d0242 0x5d40e1483b847a 0x1f463e881b2907b) (w 0xd6a41fc2930fe1 0x18540d94841878e 0x210e2a882748c2b 0xd9a422c5490941)) (q (w 0x51c41d46358c6a 0x1e1a41dc26f04d2 0x1e1e27a855b0566 0x211e39a85d10e6d) (w 0x1f62424c05d01d9 0xe413447d9843a 0x21360ee82689097 0x20da055c0ab0489)))) (q (q (q (w 0xa4c3a842458526 0x214628684b4909f 0x1a429c54d0b69 0x158a2efc5e10bbe) (w 0x33420140a98152 0x215606184048bc3 0x3aa405c4f51015 0x2bc07348578192)) (q (w 0x172242dc0c310b3 0xc641a6485d8af6 0x21861a2881490bf 0x2184431c41510bd) (w 0x209a432c05902b6 0x219440ec15b103a 0x80c0ba817d10ba 0x794171486589a6))) (q (q (w 0x3b2158c2b110cf 0x19c07648698172 0x56c3e2882690d7 0x21940c0828110ba) (w 0x13342b680590242 0x1f3c415486589a6 0xfdc18c834d075e 0x56c4328179052e)) (q (w 0x13342b684d300b2 0x1f3c3de87209057 0x1bd437183af045a 0x1640ad841510be) (w 0xa5c0bc882b09a6 0x2052432c4cd0ada 0x20ac432886d882a 0x1f3437a482b82b6))))) (q (q (q (q (w 0x105422a815b0dc6 0x1f340bc886c8f9b 0x1f363e1815b08aa 0x1f2e37e87cb0e35) (w 0x1c84432c0cd04f1 0x56c381822d082a 0x20ac3e685d10de2 0x21b40bc882690db)) (q (w 0x20ac2e8815b0f9a 0xa5c3ea883a8f9b 0x209c436c12102ea 0x1e3c2e8815b0e8a) (w 0x209e18c812100b2 0x4840c082390fb9 0xd143c988148fbb 0x1640ad8863078e))) (q (q (w 0x21b420a87ca902b 0x1e3c413881502f2 0x48418c882b0f9a 0x6a3e5c05902b6) (w 0x158411e83f50062 0x5040ec826b035a 0x6a3e6c78f1076 0x9ac2b1814707c6)) (q (w 0x112c3e687f50f1e 0xd341b4837106e6 0xa5c41d8787082a 0x1e3c26884cd02ea) (w 0x1f3618c812100b2 0x2056201855304f1 0x2052413c0cd0666 0xcbc25b482b819a)))) (q (q (q (w 0x6d43e582e69077 0x2074430486d837e 0x134c0ad85690b9a 0x16418c834d075e) (w 0xfd401d801a903b 0x9a41378561047a 0x48402c878f103a 0x11fc3e587cd0632)) (q (w 0x1054436817d0406 0xda423f87cb0896 0xc6420a834d06e2 0x1ac075444b80b2) (w 0xabc2e785d8903b 0xdcc1d781c30566 0x9a40ee8415069a 0xa4c11c883f0ada))) (q (q (w 0x1e3c3e6844b0302 0x164090847f0632 0x112e3e584d3099a 0x21860f282b305cd) (w 0x2102436c3070b9d 0x87c406486f863e 0x21ce175831090e3 0x94243ac21f0629)) (q (w 0x1f8c34348778f82 0xb3c1284879878e 0x19a42fe487b816e 0x1f063e0887a8bfb) (w 0x1a1c167887d886a 0x1a2a43fc7cb0e02 0x21fc0ad8827082a 0x21fc11682cf0ece))))))) (q (q (q (q (q (q (w 0x1054415871e904f 0x1f2c0ad8333104e 0x8b443d482790fe 0x2206199885490ff) (w 0x39a441c429090d 0x11542414885816e 0x22261158288910f 0x1a5a445c21d0629)) (q (w 0x223636d806b0fc2 0x223e41381790f96 0x217a448c06b01d9 0x16ec2c3489380b2) (w 0x13d441c82890372 0x3aa41cc55b0ab2 0x20e2419c0c31066 0x224c1b888330ad2))) (q (q (w 0x209c0bc87cb09a2 0x21b42ec44d1882a 0x1ec4268483388fe 0x1f2c26988330ade) (w 0x223c1678827075e 0x1b3c22a86dc89a3 0xf8c12085628f63 0x20e621a86849067)) (q (w 0x56c26888130d91 0x20ac36f44d18896 0x13440bc88270dc6 0xd14225833302b6) (w 0x56c415870089a3 0xa5444648138e3e 0x9fc2b686ef1026 0x1334199834509a2)))) (q (q (q (w 0x164431844b0f96 0x112e27c858e84ff 0xaee15d82b90ac5 0x134628082d70b21) (w 0x11841b387750c91 0x19d610f86748eeb 0xba23e5c1dd05cd 0x1c52172c2e50372)) (q (w 0xccc20b86f71056 0xba620a827f02b6 0x201c2e683af0699 0x16418c82e90502) (w 0xa06266856d09a6 0xa04174c4170e59 0xa4c2b6428184fe 0x201e035818e869b))) (q (q (w 0x201a174c27f05d1 0x1a32409c21d02b6 0x8b4128827f016e 0x17443e64827859e) (w 0xba42ea88130da2 0x1b923e6c27f0502 0x174439587cd104e 0x204c36881790dee)) (q (w 0x9fc14082e90baa 0xba62a884a28503 0x153c26047cd84a6 0xd7a413c4031027) (w 0x20c04b48638796 0x223628d85b0812f 0x137c447c49509b1 0x225e29681c2912b))))) (q (q (q (q (w 0x212e11c884b0489 0x12e244cc46f0b95 0x1244261489b863e 0x28401c870e913b) (w 0x227e11c8269106e 0x1e2a450c3b10a6d 0x1312292c5250a4e 0xc643c748a38a9e)) (q (w 0x229624a84d68f1f 0x130a453c51b1139 0x146426348a98a36 0x22b62a484c09157) (w 0x1642457c5710b61 0xccc26e48b189f2 0x22d61ac84a89167 0x1f2a45bc0c30515))) (q (q (w 0x1f2e1358269055e 0x100a45cc17d050d 0x111c2d548a39146 0x22f618f84a69177) (w 0x22ba45fc05109b1 0x157c13348c18a36 0x231618f83609187 0x1ea463c55f04d5)) (q (w 0x17b400348c98726 0x232e2b8858e8bdb 0x432466c339098d 0xc1417f48cf8106) (w 0x23460df82e685ff 0xa1a469c15104d5 0xc142e488d5840e 0x80c14543058af6)))) (q (q (q (w 0x151246bc2390ea2 0x9aa46cc3cb0a36 0xbac146484d909a 0x150246ec15b11b7) (w 0x81408648df8a36 0x151a102c303051a 0x124426248e18796 0x16a2472c33911c7)) (q (w 0x892473c4f70ade 0x235c3fd422583ae 0x8e418287d48ff7 0x23a60ef8094860b) (w 0xa1a475c0a70ac5 0x15c42d948ed80aa 0x1c0416a868691df 0x1cf416a869091e3))) (q (q (w 0x23d62ab84b891e7 0x202c0e183010b95 0x161e27a858691ef 0x14ca29ac4f10a69) (w 0xc641a7453389e2 0x125e18e8496869f 0x602198c3170661 0x4840c141818242)) (q (w 0xd4618c83508307 0x144a29bc4f10a6d 0x13bc28a451389de 0x145e27785168a2b) (w 0x54a0aac11f02a9 0x47c0ab4153823e 0x56608f815882af 0x2182055c2b90155)))))) (q (q (q (q (q (w 0x13c445042b98b36 0x5be08c816e90c3 0x5c20b5c11902d5 0x4640b641718232) (w 0x8de08d823682db 0x4ea09cc1170271 0x45c09f413b822e 0x4f608b813c827f)) (q (w 0x1d72425c2931095 0x116c1d1475d89de 0x17ae2f580068747 0x1a2f1c5e3000d) (w 0x18440d940078bd2 0x184630981b28bd3 0x8da0d9c6170365 0x18c41b342378c3a))) (q (q (w 0x185e31983668c27 0xd9a30ec63706cd 0x18ec1b346318c72 0x18ce31e83dc86cf) (w 0x124a1eec63f07b9 0x19a432e44938ca6 0x17a633485e88c6f 0x178a309c6690c25)) (q (w 0x19ac30845e38cd6 0x185e33586168c23 0x18022f9c6670be5 0x199c30446018cce) (w 0x18a633386288c13 0x1982319c6670c65 0x198c00346398cc6 0x6ce33181b2800f)))) (q (q (q (w 0x18aa30ec6630c39 0x193c317462b8c9e 0x18ee32786468c5f 0x18c22f5c64f0bd5) (w 0x189430246318c9e 0x183e312860e8c0b 0x6a2fbc6250bed 0xdbc00d46258e1a)) (q (w 0xc6e18d801a86df 0x6a18bc3170035 0xc6400d463d8d4e 0xc7618e801a8633) (w 0x6a1b5c36b0035 0x1b3400d437586ea 0x191e384801a8c7f 0x6a327c7110035))) (q (q (w 0x1c1400d46538e26 0x1986379801a8cbb 0x6a331c70b0035 0x1b8400d46678e0e) (w 0x6e344801a8cd3 0xdda00cc01906ed 0x3c1bb466b8d52 0x5600a8376801f)) (q (w 0x18921bbc6bd0cd5 0x49424b46258d7a 0x2ae09180aa892f 0xc7231ec1150c79) (w 0x474249431d824a 0x18fe34e863e8927 0x193a323c6b50c8d 0x1b1c329464f8d86))))) (q (q (q (q (w 0x1976356865c8ca7 0x198a330c6a50cc1 0x1ac433346638d72 0x19a635086688ccf) (w 0xa3200dc6810035 0x1544129466b906a 0x1a9e09787cc8d13 0x1aa6118822f0fa1)) (q (w 0x3c00a80190e1d 0x5e426c46cd8e82 0x1bce0f285a68dc3 0xb9c13447058a2a) (w 0x1c1e2ad8583109a 0x2382384c2ff0511 0x1ba2385c21f09f2 0xcec2f2470d8672))) (q (q (w 0x1c46200840507b2 0x9aa389c21f0625 0xb543424741828e 0x5dc18d47cd859e) (w 0x1c142d148358f3e 0x22c42a687be8e0b 0x23861dc80989143 0x99a47cc2bf0629)) (q (w 0x15242c748fb8072 0xf1c1b048fd8946 0x24060f0851491ff 0x186a481c44d0821) (w 0x186e2d585a703b6 0x57e0af81650fa1 0x5523e8c57b0b95 0x99c134803903c2)))) (q (q (q (w 0x24162d585a70ab6 0x1e72483c0c50bc9 0xf141b3479d88a2 0x13ec1b34909877e) (w 0x243627d853e9217 0x151a487c0b501d9 0x63a3c4c4870f12 0x171a488c0eb04e6)) (q (w 0x17ea489c519089a 0x14222fdc0d3000e 0x9da32cc6310cb2 0x245e0628915846a) (w 0x120a24dc49b0aa9 0xe4428a491988a2 0x247628c85449237 0x169a48fc55304ed))) (q (q (w 0x6cc30f49218afe 0x1c2fa42dd85ba 0x187e21689188beb 0x1e2248cc38f00f5) (w 0xe442d34923878e 0x231646283f4924b 0x1302493c0b10bd5 0x151a494c4910a36)) (q (w 0xd84495c191093e 0x16c2496c06b078e 0x9d2473c53f11ce 0x54329492f8a9a) (w 0x14fa498c745001e 0x128c39b493389ee 0x47425186b2926b 0xe9429f4937822e)))))))) (q (q (q (q (q (q (q (w 0x241e06489069273 0x121c18f80af0fb5 0x1ac1e3836101da 0x24ee07086528fb7) (w 0x155249ec4f90941 0x15d42c9493f8466 0x164a4a1c2c91283 0xf7c3ed494585aa)) (q (w 0x251e21a868a8fb7 0x1c5c496c21d1259 0x1c3a4a5c7db1293 0x16ca4a6c0d701ba) (w 0x3b24a7c1ef03e2 0x8e414d4951815e 0x253a4a9c26f04da 0x24be0f781ed125e))) (q (q (w 0x1f524aac3070fa1 0x255e09084f1040e 0x256607080d90c9d 0x256e0f781ed04f5) (w 0x257608c81170319 0x25024afc1c90b29 0x21142c74961858a 0x25724b1c50506f6)) (q (w 0x17d405d495d80d6 0x259609389528beb 0x22724b3c0490989 0x128a4b4c1f103da) (w 0xe94260496b8922 0x11c4b3496d873e 0x25be24884a092cf 0x12a24b8c3bb0c69)))) (q (q (q (w 0x10f24b9c381070a 0x18742f286450162 0x37c14749758c6a 0x9b42ad85a692ef) (w 0xbbc2bc85b492f3 0x25f620d877492f7 0x259a4bfc3850941 0x11ec2e749818922)) (q (w 0x26161ef83f49307 0xafc1884987863e 0x16424c5c2eb1313 0xc424c6c5070392) (w 0x21142c8498f85de 0x26461dd835e908b 0xd824c9c03b062d 0x1fbc4c649958792))) (q (q (w 0x2f4323498d8a0e 0x266602f8856932f 0x191a4cdc0270319 0x26760078019002a) (w 0x172a4afc1cb12bd 0x1940c8499f8bba 0x2fc32741318262 0xa3c0ad818e9343)) (q (w 0x269609381909347 0x5fc14749a792a6 0x64405789649353 0x26b617585b49357) (w 0x16d24c9c11f1325 0x15e42d949af88ae 0x26ce23f84189363 0x263a4dac7c90d15))))) (q (q (q (q (w 0x85c30c498f858a 0x5432e49b78422 0x26e638d8019001e 0x2ea4ddc62305f5) (w 0xd82069c0d30002 0xbc418949bd80d6 0xb141768310937f 0x270e1ef84109383)) (q (w 0x9da4e2c2c30621 0xc941ae47858f0a 0x272624884a6938f 0xd9a4e5c4490d99) (w 0x14642d849cd8642 0x27461798752939f 0xa4c41b884b02a9 0x274e18f835c82ab))) (q (q (w 0x120a4c9c0151325 0x10d44a249d5886a 0x115c2288630928b 0x26fe10889be93af) (w 0x276622b84510c69 0x11824edc3bb0909 0x6449844618836 0x17443c149318e8a)) (q (w 0x277e226848493bb 0xf4a4f0c3b10b9d 0x47c13343ab8756 0xccc20849e38246) (w 0x2fc00d49e58186 0x27a616a831093cf 0x279a4f5c2d30629 0xbcc3c249e7817a)))) (q (q (q (w 0x135410381808f0b 0x13cc24b418189b2 0x23ee47d8268892f 0x27724f6c2090a69) (w 0x108c2c34925924a 0x22740c3854093df 0x37432941878946 0x1fae10e87ea93e3)) (q (w 0x556149830502a9 0x91245cc3031171 0xc140aa85a503c2 0x55614985d10af6) (w 0x61e248851b030d 0x26521d6c3ad0a6d 0xe7c242499580d2 0xa4437c49f386b6))) (q (q (w 0x181409c49f58da6 0x27ce1dd89f293ef 0x3aa4fcc4350d05 0x10d434349fb80c2) (w 0x27fe4b4831293fb 0x280619085050941 0xd6a501c38d0661 0x25b42424a05873e)) (q (w 0x282602e81a6940f 0x282e178816704e9 0x17ac483816904f1 0x1302506c6190c2a) (w 0x281c507c39d0732 0x28460b98286940f 0x164a509c3df0ac5 0xa0426b4a158a96)))))) (q (q (q (q (q (w 0xd3a140c5ad09aa 0x217a50bc4c90762 0x103e02b83af081e 0xa3250cc4b107e9) (w 0x13e42a04a1b8186 0x287e27c8844943b 0x22fa510c4f70975 0xb3c50f404f809e)) (q (w 0x287e16787ac917f 0x288e28e83370981 0x232a512c50d0b51 0x9fc26b4a2789f2) (w 0x1254259427f89aa 0x82446a4a2989be 0x35406d863e91ab 0x2fc05e863e9457))) (q (q (w 0x28be0bf8894945b 0x23b611c88ed109d 0x15ec2e883050b4d 0x28ce0ad828c9463) (w 0x16c251ac4df0ad9 0x32c2f64a378a42 0x18d41b38711018e 0xcd41d183a89473)) (q (w 0xce41af43a38a42 0x28ee06d828a8753 0x28f6215844f0905 0xc5251fc4311005) (w 0x2906169895f92be 0x290e08c811b04e9 0x2282522c4950ac5 0x20a42d948a1859e)))) (q (q (q (w 0x291e105810c9053 0x1ee249fc2a7127d 0x7840a94a4985aa 0x293623785cc9497) (w 0xc423b4c22d0ed1 0x17443e84a4f859a 0x294e167824e94a3 0x1d6a52ac38d0a29)) (q (w 0x3742084a5785e6 0x296e00880f694b3 0x295a52ec50f02a5 0x27b42e54a578ae2) (w 0x33413b49ed8b8e 0x298606680ea94bf 0x9b21a3c3470821 0x145a0cec269033a))) (q (q (w 0x125425b4a6383ce 0x299e179830e94cb 0x9da412c2d31049 0x29ae1168a6985e6) (w 0xf2c2a24a6d819a 0x79428b4a6f843e 0x29ce10e854494e3 0x173a53ac1790351)) (q (w 0xc1c1474a778f22 0x29ee1dc848c94f3 0x1d9253ec22b051d 0x2a062238a7f8ba6) (w 0x5c2541c1790515 0x77c0a94a858c12 0x2a261488268950f 0x2a2e14881490fe1))))) (q (q (q (q (w 0x9e2546c3f3096d 0x1fc02d4a8f8ec6 0x80429b405b8696 0xe1420d83669523) (w 0x2a5601d81529527 0x130426281f702d5 0x2a6624a86e0952f 0xf0c2c7838106b5)) (q (w 0x2f42f74a9b89fe 0x174c44c4a9d87c6 0x2172550c559153f 0x1d8c13b4aa385fe) (w 0xabc0e14763819a 0x2a962d385a303ca 0x69a354c6a904a1 0x2a9e03781430446))) (q (q (w 0x2a62554c50f0971 0xedc29a4a9989c2 0x1ef436243b78416 0x2ab606d863c9557) (w 0x18f424b82b711d5 0x5040bb81790386 0x23ae11c86bb022a 0xa1a557c95d0d35)) (q (w 0xafc149823910e6 0x1e1c24b80a89563 0x1540b981790c7a 0x1a6c54581471562) (w 0x20fc134811512ba 0x2a611c829310b6 0x1e1e054898b109d 0x1eca42dc14911d5)))) (q (q (q (w 0xa2c42d869b05d6 0x1e1c134884b04ce 0x213c14988d70472 0x22a435b40a98152) (w 0x4644ae869b09c2 0x2fc3a04787823a 0x1acc27c89368e83 0xbfc143485b8f0e)) (q (w 0x454135884d032e 0x22a614882390d76 0x2f431e81771475 0x8e414888eb9152) (w 0x24de557885b0d8a 0x24dc05f88a9155d 0xa2a42dc85b0d8a 0x11540bc86ab01be))) (q (q (w 0x39a454c7c309ce 0x1d0447548b7916e 0x22a2475c2390522 0x2a447586c50f0e) (w 0x22a655782910472 0xc12475c4130d55 0x1e1c13386c50ba6 0x8e435d81150292)) (q (w 0x22a4357885b0d82 0x20bc18847878522 0xa1c06182eb01ce 0x8e427381790516) (w 0x257434d87870522 0x1d0431e40a98152 0xa2c0bb80bd0f0f 0x6a242dc2910472))))))) (q (q (q (q (q (q (w 0x2ab4454c147005a 0x28414880a9050a 0xa1c02a87868153 0x8e442d80a10152) (w 0xc0c14640a98522 0x22f41fa485b82e6 0x1ee42aa842907aa 0x46c3ea86c10ae2)) (q (w 0x47408b86bb022a 0x35455648bd857e 0x22f40b98303051a 0x8e4134826b028e) (w 0x2a454586b30522 0x35406d87868153 0x8e405486c50efa 0x8e43a040a98522))) (q (q (w 0x113420046b38522 0x229245ec5cf0f0f 0x1dfc20048a582fa 0x2a60548aae8eff) (w 0x1b1417584670fa1 0x46c08c87bd1486 0x1ef622385a288cf 0x24de08d811904f1)) (q (w 0x46c08c85d31555 0x1aaa51dc0a90d46 0x4642338279019a 0x2a43518a3b0236) (w 0x46c08c886488cf 0x2aae0a688509477 0x290c05482f30d45 0x16a2556c0a90d46)))) (q (q (q (w 0xc5421484f7057e 0x87c1e684870a8e 0x9a40a087f4879b 0x1fd635d811504de) (w 0x18f40e180a30579 0x4540a3814104ba 0x134c4544aaf8d76 0x8f4208863d0992)) (q (w 0x1fd455782670ac2 0x16e036805a8feb 0x14b402d87d50fe9 0x173c28c84c30d6e) (w 0x46406686ab08f6 0x30c08e86bb022a 0x257434d82eb126e 0x1a8c1e6866f1486))) (q (q (w 0x119c357857b0152 0x158c26784108feb 0x96612c83df1153 0x22a40a383e70c79) (w 0x134c5534aaf84da 0x104431e81c30992 0x2abc2b0823d0476 0x14b402d87d504b2)) (q (w 0x173c28c84c30d6e 0x1fd406686ab08f6 0xbac34d83cd0cde 0x24dc0618a4312ba) (w 0x1aec08a81190af6 0x1abc05486a3023a 0x2ab4362411588ce 0xe0c1ad4115822a))))) (q (q (q (q (w 0x4762ea856c8233 0x9662b884550b61 0x1a8a233c4350cfd 0x2a647580a91476) (w 0x45436084671005 0x217a054c0a90d5e 0x14fa08ac4d70762 0x45437044678a32)) (q (w 0xe4c0f385148c7b 0x19fe166867e8cdf 0x294234dc3391031 0x93a351c44d060e) (w 0x2a434f81170cfe 0x88404b40a98236 0x45e4378984812f 0x23b208dc39314c5))) (q (q (w 0x37402d467f8526 0x1a7e2bd870680b7 0x28c2355c57b1249 0x71c4c646af8526) (w 0x1aee10d89ea8d6f 0x8a21d1c45b0745 0x1aaa113c227036a 0xdf44b142298ba2)) (q (w 0xe8e1de83a28d57 0x1b0605480b5124d 0x94a362c0191325 0x17c0c64707826e) (w 0x174c3e747f582ca 0x23ae14a856c90df 0x23b648283f104d1 0x24961ec80c70805)))) (q (q (q (w 0xa8c13a49278672 0x210c26142758542 0x1302421c1f103de 0x257624889378672) (w 0x26724b1c0cd01d1 0x15ec2b1498d8e62 0x2676021816a9327 0x117a518c0c70801)) (q (w 0x100a51dc6170c92 0x13ec2504a438672 0x2ab62a78a638642 0x2abe067823504f1) (w 0x158a558c1c7027d 0x14b42e74ab38b72 0x13e43f788b0956b 0x137427888968fdf))) (q (q (w 0x2ade2e887ce912f 0xf7251bc54b146d 0x8e454443dd883e 0x15dc22c85b0883f) (w 0x2ae63b085b29513 0x2a422c845b0f15 0x2af62e989549577 0x120a2aec55d07e9)) (q (w 0x149255fc48506fa 0x2a40af45258152 0x177e05485de82bf 0x178a003c0a9000d) (w 0x2a42f645e38152 0x179605485e48bdb 0x18622f5c0a90bd5 0x2a41d346198152)))))) (q (q (q (q (q (w 0x18560548614874f 0x18422f4c0a90bd1 0x2a40d946118152 0x1c4605487108367) (w 0x1e2a2fdc0a90bf5 0x2a44db478b8152 0xb7605482dc936f 0x17d24bac0a912e9)) (q (w 0x2a448345f58152 0x28360548a0c920f 0x1aa251cc0a91471 0x18340b640a98152) (w 0x187432246a98bd6 0x2b062f586188c3b 0x2b0e2f5860d02d5 0x135a562c7590515))) (q (q (w 0x2b1e24a817909c2 0x180a564c0a3084d 0x2b3609d8acb8bd6 0x2b3e30a860902d5) (w 0x2b463818ab70e01 0x1512569c45b0b6d 0x543334ad5878e 0x2b5e3938019001e)) (q (w 0x26da56cc5ed06cd 0x2b6e188831505da 0x2b760d5802f0349 0x10ea41ec1211079) (w 0x2b3256fc6130c82 0x2b361278251004e 0x14fa0a7c14f0975 0x2b8629085b10736)))) (q (q (q (w 0x2b8e0da81bf05c5 0x32c01181c70151 0x2b9607380ed04aa 0x93a4ddc1b31375) (w 0xa4441b4ae78266 0x5ec1a584d895d3 0x114c227863495d7 0xa240b987fe95db)) (q (w 0x173a3ffc295051a 0xa443a04aef85fe 0x2bc605f83f48e83 0x22ca579c5710eb5) (w 0x8b452f4af582b6 0x2bde097819094bf 0x201a57cc17909b9 0x13cc278881b15ea))) (q (q (w 0x2bee21a869295eb 0x158a57ec05110bd 0x16426a4aff87d6 0x1ac4b14b0189ae) (w 0x29661a58a589607 0x287244dc89b06c1 0x36c3124b058a36 0x2c26280878a960f)) (q (w 0x1ef2585c1631041 0x1d123dec4f509de 0x105c3934b0d8b92 0x2c4605b8692961f) (w 0x13d45094b1384a2 0x2c5611c8a1389e6 0x2a4a58bc33309b5 0x22041474b198bda))))) (q (q (q (q (w 0x2a54259488189ba 0x13cc27781bb096a 0x2a5619784b88377 0x1a4a58dc0cf0801) (w 0x11344364b1d85aa 0x1e1258fc4f109ea 0x1cc2590c455019a 0xbac41841bb8376)) (q (w 0x247e48f85e09063 0x173c3a24b23819a 0x13d417582f3164b 0x13c457c4b2789e2) (w 0xb2c5734af989e6 0x1d6c2a4893695cf 0xbc43c54b298a36 0xbcc4c187449657))) (q (q (w 0x2cb623785ce9307 0x4e2597c239050d 0xbac4c14b31804e 0xc3a4c1c4f109ea) (w 0x105438d4b33859e 0x2cde209871a966b 0x2ce614682390539 0x228e1a080d11145)) (q (w 0x1a4a300c6010c29 0xbac5264b3b8f92 0x1ac0c84a4d89e2 0x286e1758a1a967b) (w 0x2192332c3a70cc9 0x1641a74b3f8456 0x2d0e28f878a9683 0x2cf25a2c24d0629)))) (q (q (q (w 0x2d260978b47843a 0xa5436b834d0dd6 0x6ee1a682950376 0x13d417582f31619) (w 0x297c59a4b0d89e2 0xa5c37586fd161a 0x1ecc36b4b4b8376 0x6ec37e8b0d1696)) (q (w 0x2c362b885908377 0x2d2e28d80cd104d 0x6ec2b64b4d8672 0x17443e287448377) (w 0x2d3e0dd85d70e4e 0x2cd25a8c21b0f15 0x21cc2e74b4f969e 0x33419c8405089a))) (q (q (w 0x1ce427a84150e36 0x2d4e27984f10502 0x20d458f833910a9 0x10543a088330e36) (w 0x13c414087390d7a 0x13cc27a82390ac6 0x2d4c37e888b0dae 0x1af65a78743163a)) (q (w 0x2d4c37e8b1f0909 0x6ec2ea8727078e 0x1d0c35e86eb059e 0x17ac30645d5969e) (w 0x105c2ec46bd952e 0x15a42ea8b4f0376 0x49c12a41bb8376 0x20d619c89288bab))))))))) (q (q (q (q (q (q (q (q (w 0x1f0a42ac745166a 0x13d44f68b1d889a 0x2c3c1b981bb09c6 0x1ce4272873110aa) (w 0x200a1b9c1bb09c6 0x159c1b9485595f6 0x29da0ddc1bb0dae 0x23e42d44373889a)) (q (w 0x121253bc4830852 0x87427884f506e6 0x252a1b9c1bb078e 0x1cc257dc4990f8a) (w 0x6440938afb1136 0x13bc03583730e8a 0xf1c0dd821d09e6 0x13f427d878a8377))) (q (q (w 0x6ee0dd8b0e86e7 0x2c4a44dc053069d 0x19c4834afb857e 0x2c4e0598a0c961f) (w 0x173a59ac0c501cd 0x18b41934b4f85d6 0x8c42fd4b538bda 0x4ac10b819096ab)) (q (w 0x5941a088e296af 0xd841c0848691c7 0x25fc2434b598782 0x26c24bfc3c10642) (w 0x28dc1ff4b5b85de 0x111c2d44a378732 0xc5415f84ef09ea 0x2d7636b821d0e4e)))) (q (q (q (w 0x8745ae8b3b0e85 0x1942f54b3b8dae 0x17925afc0ed16bb 0x1ce25b0c61502c2) (w 0xf1c2a2851b15ea 0x2bd636b8b3b043a 0x2d8e3a284ef1501 0x26925b2c3071659)) (q (w 0x106c2c74b6780d6 0x13d453b4b698ae6 0x172253bcb3b09de 0x1d1427884f50bba) (w 0x6ec59d847f15ea 0x24220ddca7705d6 0x29de24184850856 0x2cee06380cb0bd9))) (q (q (w 0x2d3a0ddc1bb0625 0x2bd43a284f109ea 0x6ee18981bb089a 0x2bd62ba82c70b21) (w 0x6ee36b821d0375 0xffc39c833315f1 0x15dc1eb888d0daf 0x2b1c3984b4f8376)) (q (w 0x14843c5873909f6 0x151c2a281d30a36 0x1a4a5b5c1bb09e2 0xf0c3c54b6d85a2) (w 0xc545b58a3716da 0x1bf417782f5169e 0x174c5264a3785e6 0x1c9c51b8745149b))))) (q (q (q (q (w 0x1bf428d86d6946f 0x6ec3b185b70eaa 0x2dac540874496d7 0x1d0c39384ef146e) (w 0x2dae1bf8508946f 0x2cda5b6c5230c29 0x1d4251bc727146e 0x13cc27a8833160e)) (q (w 0x32c56784c289e7 0x146c446877f0a92 0xe8c556878a960f 0x2b1c199873107fe) (w 0x2d3c583873915f2 0x6ec0c284f105de 0xbcc37e873984e2 0x1b5a526ca4d0e8a))) (q (q (w 0x6144bd8755160e 0x2d8c0dd87630dfa 0x1d0c10d8215149a 0x1b5e3938a37166e) (w 0xbd437e88250e71 0x2cb239cc9d10ae2 0x1d1417584f109ea 0x1ce639386d70e72)) (q (w 0x1bf427884f516c9 0x1ce43a987630e8a 0xc3a36bc6d70e4e 0x1c9a39cc2d30436) (w 0x1b5c38d87558826 0x72c29f46d78f86 0x174c2e347638a8a 0x14fa2e3c4f109ea)))) (q (q (q (w 0x86c55d837d070a 0x16bc17a82ef062a 0xcec2f24a378dae 0x27ee06589fa949b) (w 0x2b9405c80b30bca 0x111c27785a9057e 0x1d042794ae589ea 0x2b9437582910472)) (q (w 0xbbc18a821b0c2a 0x1d140dd82eb05ea 0xafc36b844d0b8e 0x13d422384ef0b52) (w 0x171e19d835e89e7 0xc42572c32106b5 0x111c2d482bf09e6 0x1c9c3a184ef09ea))) (q (q (w 0x2be6179831089e7 0x16a42e982bf0e8a 0x13cc37e84470f7a 0x1c9c3a184ef09ea) (w 0x1ef610a861889e7 0x13ce39384f3166d 0x1c9e22a8b1f0e89 0x33402280431029)) (q (w 0x114c4ba88028e8b 0x2c1e01086d7089e 0xf1424384330d25 0x3ac3a28b06963f) (w 0x1c9c37e80cd01ce 0x2c1e2798b1f0dae 0x16a458fc4291005 0x260c18882bf165b)))))) (q (q (q (q (q (w 0x2c5437e84ef09ea 0x13cc3a18b070e36 0x33458880e69307 0x1b5c38d87270dfa) (w 0x2bec59647278dd6 0x13bc27a8a130456 0x13cc4c186eb0e4e 0x49c3f744ef8e86)) (q (w 0x2a2c13582bf0e62 0x6ec1488239083e 0x184430344f389de 0x5dc439828c8e4f) (w 0x1a4c31280c305aa 0x1d0405780bd01ce 0x6ec148823909e6 0x113459341bb89de))) (q (q (w 0x245c16a85f489e7 0x843a284f30622 0x1bf406680e701d6 0x1bac27786d70376) (w 0xdf429f41bb8e36 0x1ee2279c4ff0b1e 0xbac59284ef146e 0x13c427a82cf0622)) (q (w 0x13bc38d86d7089a 0xe6c50241bb8376 0x6ea27ac31f09e3 0x1c9c0b641bb8eaa) (w 0x13bc42a81ba8c4b 0xbd417786188377 0x146c456875a89df 0x56c46d875a8d27)))) (q (q (q (w 0x1bae2bc875a8daf 0x1bf6146815b098d 0x130a38dc15b04f5 0x10ac3c547318a92) (w 0x1d0e0b488a28e83 0x1d560f981fb0985 0x2156318812b0c31 0x228e02f80cb01d1)) (q (w 0x22b61d2839b0a89 0x25ea46dc46f1579 0x22ba4c1c36708b2 0x7b40b84a058742) (w 0x1642509c18d0322 0x6bc0b84a378aea 0x634558818e957b 0x1b9446d86f0831b))) (q (q (w 0x95257dc6df0dde 0x2c460978b07859a 0x4ce165813304a9 0x28da58ac13f0315) (w 0x2a1430a4b25858a 0x2c9e0bf84d8950b 0x2cb62b789ad0511 0x6424cdc0211335)) (q (w 0x14fa59bc021004e 0x150a5a7c3990742 0x150e109818f03ee 0x1be439188db0e6d) (w 0x864109861496c7 0x2d961c285088427 0xa1a01ac035150d 0xd72543c1230242))))) (q (q (q (q (w 0x21ba5b7c33b00c6 0x33c48a4b718a5a 0x24562868152819f 0x1fa20e1c1bb0385) (w 0x6ec33547e98376 0x1fee0dd87fa8cd7 0x1f723e9c1bb0fa5 0x6ec17f47dd8376)) (q (w 0x1f560dd87d485ff 0xc1247bc1bb11ed 0x6ec38443058376 0x3e0dd800e8e13) (w 0x5230dc1bb0c35 0x6ec00c40158376 0x5560dd81548033 0x2a92357c1bb0d5d))) (q (q (w 0x6ec5514aa58376 0x1b160dd86c49547 0x2bba3ffc1bb0ffd 0x6ec41e4aef8376) (w 0x20f600786688377 0x18625b9c0db0519 0x643304b7585e2 0xccc2014b77801e)) (q (w 0x6400a883c96f3 0xd8c1b2845e907b 0x3c00c863e86cb 0x2df618481c296f7) (w 0x16524b3c967152d 0x15341274b7f859e 0x29962708a649703 0x2e0e16082cb0c31)))) (q (q (q (w 0x191a5c2c2d50d05 0xcec2014b8781aa 0x48c08f826a9713 0x2ad61848ab49717) (w 0x2e225c6c5190b99 0xb1418840d181a2 0x2e3e27c84a89713 0x28425c8c14914c9)) (q (w 0x30c3be4a1185fe 0xccc54c870c9727 0x2e5e0fd82fa972b 0x1b2a5ccc5ff0275) (w 0x2ba25cdc6db11b6 0xbf40e14b9d8292 0x124454b4b9f8606 0x2e8e54c873e9743))) (q (q (w 0x3c00c80150035 0x2e9e0ee85aa974b 0x217244cc55b1131 0x1f542d34ba98a5a) (w 0x48414586a49757 0x11f456b4bad8246 0x545bd4baf88ea 0x2dde00a8b7696f7)) (q (w 0xc4a5d8c2391505 0x2ed61788bb3842a 0x33c5dbc1f302d9 0x5e41434aaf955e) (w 0x2dce0bb8b729773 0x17b25ddc05d0345 0x36c3334bbd803a 0x148c2d94bbf81aa))))))) (q (q (q (q (q (q (w 0x2ba40a08b9e9783 0x1e5c3ea4bc38faa 0x2a644308ac6978b 0x2f260e7824e978f) (w 0x13bc2d9853b061d 0x15c4167859109a2 0x1bf617586fc9797 0x15025e6c94f061d)) (q (w 0xc0c5234bcf8a46 0x291e37084d710c2 0xd6a5e8c6090c69 0x3543874bd386fa) (w 0x45426c4bd581b6 0x135a5ebc4e3022b 0x32c2f54bd990c2 0x1b84104886097b7))) (q (q (w 0x157c14684e30eb2 0x138c2b64bdd8516 0x2f860a2885097bf 0x2f8e1e783d10d99) (w 0x12325f2c0cd01cd 0x11bc38285a30716 0x1d325f3c57b0ba6 0x14b41404be9889a)) (q (w 0xe3428b4beb89c6 0x14544ee4bed896a 0x8840d24bef8452 0x253c5e74bf182ea) (w 0x2fd62e8879a97e7 0x9bc11d81410385 0xcfc2024bf784d2 0x59c2614bf988a6)))) (q (q (q (w 0x13fc5844bfb8a3e 0x151c1ce85409613 0x14c629885ce97fb 0x1b32437c52b10dd) (w 0x2f32231c46308d6 0x8545e74bcd85ea 0x136e28c84da979f 0x217a510c31f1441)) (q (w 0xedc2e74bff8a56 0xcec56c4c01821a 0x117c2f2864a9807 0x301e0bc8bd6980b) (w 0x1d62604cb9f0ffd 0x5e4541828d0b7e 0x2caa606c4e31817 0x36c3274b2b85da))) (q (q (w 0x138453a4c0f81aa 0x304622a874c94eb 0x2f1c609c303051d 0x13942b64c1582f2) (w 0x30663048aec982f 0x2f8226dc33309b5 0x142c3664c1b8aae 0x17f42ff4c1d8b52)) (q (w 0xb2c09d40ef81de 0x70a2fec25104a6 0x8840e14c1f8106 0x180409d4c218446) (w 0x180642f84dc8277 0x21725bac2ed16e9 0x1e0a611c52d0612 0x8c12a4c258a1a))))) (q (q (q (q (w 0x11544aa8748984f 0x87c46c4c29889a 0x32c1a088269857 0xbd410d8ace985b) (w 0xed43e84c2f85de 0x2252618c57b0b92 0x23da619c33302b6 0x1f4418487d5184a)) (q (w 0x12cc48a84b6984b 0x30d602a84d8922b 0x229261bc52d09ad 0x2f6426c4c398402) (w 0x41c232876c97b3 0x14542d44c3b821a 0x30fe2a4888c987b 0x30de0e181bb186d))) (q (q (w 0x149226dc15b09b5 0x14962da85b105de 0x2a8a180c30116f9 0x14d442e4b7d8a5a) (w 0x310e22689549883 0x2e0a622cb9f0cd5 0x2ebc4aa4c478bd6 0x312623a8b7a975f)) (q (w 0x3aa625c37f0cb1 0x30c46204c4d80be 0x313e15782e29883 0x2142609c17d1825) (w 0x15125d3c50d174e 0x8545c14c518b5e 0x315629688a498a7 0x63a5a1c51d1685)))) (q (q (q (w 0xdc48c406380c6 0x24661488bb0806f 0x2fda5d8c2951819 0x236c5d74bf793c6) (w 0x30365c587fa975f 0x2cb2421c1671085 0x145574b2d8ab6 0x1f445b88aa4955f)) (q (w 0x312e625854498af 0x3b2565cacb0271 0x5e45234c5980d2 0x316e2ad828e948f) (w 0x1f5262ec8910db1 0x2df63bb877916fa 0x94a332c6650a51 0x58c4084c5f825a))) (q (q (w 0x30962e88c2498c3 0x14c623e83090a61 0x125426f852b0501 0xf3e1e7848c8503) (w 0xe9a631c74501d5 0x2fda632c21b042a 0x30c48c4c678faa 0x31ae2af828898d3)) (q (w 0x70a636c0db0ca5 0x169a490c7d51242 0x8fc61b4c6f8aae 0xbfc1438c718abe) (w 0xb045664c7382f2 0x224436e41b18362 0x31de44886c898eb 0x94a63cc2cd0d31)))))) (q (q (q (q (q (w 0x13bc1894c7b8462 0x31f616082cb136e 0x3b463e805f16b9 0x17e0978c7b0f56) (w 0x2a25aec0c701cd 0x31f60998255026e 0x121263fc4ef0621 0xf1c640c3f70f62)) (q (w 0x321662184849907 0x1b641e38c830ba2 0x15bc2d94c839122 0x322646d8728990f) (w 0x2d2439984170e45 0x322e20b86d09693 0x105c3724c8d8db2 0x32345a486ed191f))) (q (q (w 0x3543344b499906 0x64402181709907 0xbd430886070fb2 0x1eac16082cb0626) (w 0x1b2a3d5c21d025e 0x201a3eccb491122 0x2d2610e88191866 0x2dea619c3e10ff9)) (q (w 0x2dea648c4430892 0x2e9c28581c31866 0xa042e88c910b46 0xf1c640857b18aa) (w 0x1a7436584df191a 0x1f6424a88910db2 0xc540c482548fb3 0x2cb622a8b2c8313)))) (q (q (q (w 0x6260c482cd0d0d 0x221c2418c430db9 0x15ec379876496f7 0x169c0f285a28de7) (w 0x10a437986dd165a 0x39c0618c4516f6 0xa74448869d0d96 0x173a3b2c7d90aca)) (q (w 0x1a6422683070a56 0x221e5d288870906 0x1134144876d0211 0x42607384830186) (w 0x173c0ab84cb1229 0x7a4498800f0d8a 0x1f7c046808f010a 0x424635828d0226))) (q (q (w 0x113407380c308fe 0x293c378408d8906 0x19aa047c2eb060e 0x1154443808f011a) (w 0x167424184490886 0xa7421485a10b2e 0x2362b280e70186 0x23e09181210515)) (q (w 0x42634286a70d1d 0xc4c2a082c3172d 0x1884084821d062a 0x14342ed85ad0bc6) (w 0x42623f856509ee 0x16a40abc2bf1115 0x426144855b0212 0x4242cbc3070bb5))))) (q (q (q (q (w 0x1d9423f808d188a 0x31c07680651146 0xa7407380c3011e 0x2222046c7d90aca) (w 0xb34188825105d6 0x1b2407380c30d06 0x1f642b2829d011a 0x1b7c0c486ca811b)) (q (w 0x23604680ed0213 0xc4a0c4c17d0385 0x13bc2d0c31118a6 0x188403385ea8c43) (w 0x31145cd81c50dba 0x162407688910da2 0x23c06580c7011a 0x1f642b2829d0186))) (q (q (w 0x3b4073810918ee 0x1a3446d8698811b 0x1b160968a128213 0x21623680850219) (w 0x1d9628583290971 0x120a3b6c2eb14f9 0x138c47547d99852 0x2f723ecc7d90fbf)) (q (w 0x221e0bc82951762 0x1d3c128876d0621 0x30c3ec8179110e 0x1f7c614476d8852) (w 0x1db63b680e68fb3 0xbac14a85b50e91 0x5e40618c5b1506 0x39c2bd856f0ab6)))) (q (q (q (w 0x1b822dac5a70fb2 0x1f662718c0700ae 0x69456e81e102b1 0x5640ed8b9e82b3) (w 0x49424a85a9050e 0x221c3ec85570abe 0x5e41fb84e3052a 0x8ac3a7825082b3)) (q (w 0x5e40618597051e 0x16d40ac80e70b6a 0x272a0acc08d0eda 0x21cc14745978886) (w 0x94411585b58bce 0x222654881a68edb 0x70a498c1790ed9 0xafc49841ff83fe))) (q (q (w 0x2e7a0acc08d02b2 0x19e43588bbf154e 0x30c2af82870ebe 0xa543cc8bdd0fb2) (w 0xfdc0ac872909c6 0x1bc20acc08d02f2 0x138c14a87990f8a 0x2340ac86ed0dca)) (q (w 0x110c2248b7682b3 0x2b443e8852b154a 0x1c0c2bd86a50b12 0x1f143818c23163a) (w 0x29f610a8c7c9397 0x272c2e887c50e05 0x5660ac86ff0dee 0x21823efc5d70fbd)))))))) (q (q (q (q (q (q (q (w 0x156c26b86e11826 0x272e0bc85a718de 0x14fa31ec1790c79 0x1d3c3764ad18786) (w 0x1f7c37689310fbe 0xeb61d684d68fbf 0x5643ef84170dfd 0x11245d24159811a)) (q (w 0x83c50447df8886 0x49c498c31501da 0x11d441e4a0984aa 0x2dde10d84ee965b) (w 0x10623b6c2cd0ed9 0x2e5e2b28b7b87ee 0x2e9624a814b1075 0x22225eecb9702b1))) (q (q (w 0x94c37081270762 0x5e4115855f0eb2 0x9434484a69113 0x1a6431085eb0046) (w 0x1744448c150d1e 0x31c0658a090596 0x1db407380ed0186 0xe0c55d468982f2)) (q (w 0x214c5e084a70946 0x9262a685510492 0x2f3c5698a891215 0x2cec2f286150a46) (w 0x4cc16082490e0e 0xc3a099c0cb018e 0x4ce065813314fa 0x16a404c85570759)))) (q (q (q (w 0x5e40d381e103be 0xc6437041df8446 0x236c34441e1863a 0x8fc0ee81c28493) (w 0xafc57185b51262 0x111c35081791396 0x4440ef438391b6 0xbac5cf87130ce6)) (q (w 0x1a840bc828f1826 0x122c61d41df91b6 0x1b8443083030416 0x236c0bc855f0eb2) (w 0x16d415f81de8417 0xe0c076805d0416 0x92422381790bce 0x7f20efcbdd011a))) (q (q (w 0x39a105c2150a46 0x1a6434782498266 0x1db4270828f05d6 0x3a21c1c8db02f2) (w 0x2e7c09982231776 0x1802099c2eb04fa 0x30ec041807f0a6e 0x19b40888133010a)) (q (w 0xfdc34c868f18b2 0x94c093855f02f2 0x1db427083830456 0x922099c8db02f2) (w 0x1b1c35a828f05d6 0x13840bc81330246 0x4ce04685e711b6 0x1c1c07380c717b5))))) (q (q (q (q (w 0xb443de83128493 0xa3c2da82eb0586 0x1862129c0e70186 0xc5213ec2c305a2) (w 0x82a1c1c31116ee 0xe0c168827d09de 0x17c4303807d02de 0x32c03385e30bd6)) (q (w 0x1a1407380ed018e 0x4cc57d8c590746 0x2340c284bd0b12 0x5640ef8b9708fe) (w 0xc841e18386811b 0x13ec568413389f6 0x18d20acca8906ce 0x100438883d7155a))) (q (q (w 0xe1e01284a683bf 0x15ec2e9846f18ad 0xe0c0d78b82875b 0x18862f586018c42) (w 0x32c06380ed00ce 0x1a9422383ad0e06 0xd9a344c6df01ce 0x114c59d835b0702)) (q (w 0x1f0c033841b07fa 0x39c0768803078e 0x23604686890dee 0x116431883c315c9) (w 0x8fc147468987fa 0x8bc12847bd85fe 0x146458b8b2290a7 0x33438d80cd1572)))) (q (q (q (w 0x222622383ac8e37 0x1892046cbe50119 0x7cc3a281cd0542 0x297c13c89630f5e) (w 0x242e066822d03f2 0x207c54784db0efd 0x9540e3831489b7 0x33426d481f8596)) (q (w 0xe9c0ac44db88aa 0x282600a885e9397 0x2a6431e8057148d 0x2822523c4e1092a) (w 0xca426c84d70762 0x15fc2be83f50376 0x282627084950ab2 0x220253ecb790dc1))) (q (q (w 0x155c2ad856f139e 0x157411f8880939f 0xda41c682e30a6e 0x168c38281e515c6) (w 0x2a3e2d689cf0b4e 0x26b62b789ad139d 0x2b1c19985190f01 0x2d140c847819532)) (q (w 0x2ab610e806b139f 0xddc00a8019062d 0x2dea568c32f0652 0x15743704b1788fe) (w 0xd841af831f0666 0xd7418f855c968b 0x17b401f833b0c7a 0xfdc5a283c306ce)))))) (q (q (q (q (q (w 0x2e40658620968b 0xc8460146218166 0x17aa5bbc36106be 0x188430080eb00c2) (w 0x782310c0b30172 0x18840464b7981aa 0x2dee31383268c43 0x3f407c81330dcd)) (q (w 0x4441c18635148e 0x18433986c10bca 0x2d405885ad00d2 0x1b9c4e6835c948f) (w 0x3ac27083fd1676 0x113422c8a47168a 0x2d405880af07ee 0x2a3c2888b9e939b))) (q (q (w 0x26b43c087050b46 0x2bc0bc83a3139a 0x26b634284470d42 0xc4c40380c311b9) (w 0x237610e806b01d6 0x2344d6829d0d92 0x1b924d6c6210dbe 0x18844d68a478f8a)) (q (w 0xe0c291827c935b 0x32c59d86c102b2 0x27343c086e703be 0x56605a84470746) (w 0x1b043c0c0cb1899 0xc5418982d109de 0x1a140ac86c9043a 0x1b7c2d6808d0bb6)))) (q (q (q (w 0x12920acc9ad0c42 0x1b9c1b98029004e 0x13842a882330d52 0x9ec0678bc108b2) (w 0x1c6c1d1833b04ee 0x1d8425e8b230f0a 0x12960c280cd05e6 0xbcc25287b30d91)) (q (w 0x5660ac808d14da 0x1296271888711d5 0x26da3c2c417148d 0x1e140ac488785de) (w 0x236c36341598c42 0x42608486868c43 0x1a6434088890d19 0x1e1604680b702b2))) (q (q (w 0x23405b81590d31 0x27362958ad0935b 0x1e12523c22d0fcd 0x277c47b4785962e) (w 0x11f455b4a8f8de6 0x1f7c5474b458a56 0x308c05b8681078e 0x2dc20b85d10d1a)) (q (w 0x1e1404689ad168a 0x1e1628c886c811b 0x1a844448b170dc9 0x1f7e04681590de2) (w 0x21724d6c4491079 0x1dc455284f708ce 0x1bc42bd86a10b12 0x110c4d64a8f878e))))) (q (q (q (q (w 0x2d146118a8f135b 0x1b9437885d10aca 0x56404687df082e 0x19660e7865882b3) (w 0x11643efc3d70801 0x15142818b6c951f 0x18d410983c30a8e 0x2c6e1ec8b1a962f)) (q (w 0x2afc242861f12e1 0x87410f867092e3 0x168c11f8866957f 0x219e62d828f0b4e) (w 0x10041eb8711162d 0x24e03f80928e23 0x2f925b6c2cd0f7d 0x15841434bbb816e))) (q (q (w 0x2f762a783fe97b7 0x19ea572c3c115c9 0xf842b14c0380d2 0x48c0928377180f) (w 0x30565dd868286ef 0x2a92619c0c107e9 0x239261dc57b0612 0x2db43484c4382b6)) (q (w 0x1f9c26c4b6d8e5e 0x31161f784ba8fcf 0x9bc2ad89010b49 0x314e0578890989b) (w 0x2b5a62bc0cd1039 0x17aa635c4430892 0x31be05980b90e8a 0x154424886a904f1)))) (q (q (q (w 0x1d141fa831f0942 0x3ac05780b50162 0x173263bc0cd01ce 0x31bc30c4c819876) (w 0x39c07582f105da 0x8b40668a5f15ce 0x32360b1882a98df 0x324e0b183391055)) (q (w 0x249c51183d715b1 0x1e1c3e84c959486 0xbac05783f507aa 0x1e1e0668a5f0f5e) (w 0x2e3264bc2910609 0x2e36591882705d6 0x14d42e64c99819a 0x302627cae3189e))) (q (q (w 0x308c4904c9b8142 0x55453086f69847 0x1b4403587e10dca 0x14c46334c9d8d62) (w 0x2eec372829707e2 0x1a3464e857b0d62 0x11ac4374c6b98d6 0x3264226840488d7)) (q (w 0x14644ae486f819a 0x1b7463c87be9933 0x9f456d47bf845a 0xf04219848698f3) (w 0x327e1088312993b 0x271263cc9bf18f1 0x9f418a49c585de 0x1b045ae8b5e9943))))))) (q (q (q (q (q (q (w 0x32864db8ca096bf 0x25ec650878116bd 0x2d7e17a8c9e92f7 0x161264fc15b18b5) (w 0x1ec43e14ca18672 0x22342a5874c9947 0x329e0bf8286994b 0x15124f1c9e30d41)) (q (w 0x2dae28d88df16d6 0x2dd2654c1fb1375 0x32ae18a83110436 0x2d4076801f01fd) (w 0x3fe23f8b96803f 0x2cea656c61d0879 0x1944874caf80ca 0x147419f87729963))) (q (q (w 0x1a9e05786a69967 0x87444582bf1245 0x85c18a49238af6 0xaa42aa4cb585a2) (w 0x32e62ef8626996f 0x32ee227842d0905 0xc6a65ec2391325 0x10b44844cbf802a)) (q (w 0x2a22660c4850906 0x2ed413e4cc38a36 0x331e3188cc59956 0x1c0a664c33503bd) (w 0x9f46554ba39746 0xd6c01283269997 0x30644ce4ccd86be 0x124428f835f12fe)))) (q (q (q (w 0xf1c19c895d11ca 0x33343148aec9833 0x333e243835b0702 0x1f9e19983fd0fcd) (w 0x33463188b831955 0x21ba669cc9d198d 0xe146564cd58672 0x2cc2f64cd78a7e)) (q (w 0x335c2434cd98172 0xb8450887d499af 0x333a508c2390522 0x30661e383391832) (w 0x333e2a783f90981 0x5ac10a81f30625 0x33761ec85f499b7 0xe1e4348137070d))) (q (q (w 0x2dca636c0d518d9 0x146c4734cdf973e 0xe2c1c484b291cf 0x158a670c3d30717) (w 0x30dc16f823b0eba 0x2dc3b6475d8af6 0x2e1e5b98b868edb 0x5cc0bb899718cd)) (q (w 0x2c1a4cbc6b30522 0x4ea671c6f1016e 0x207c12a81ef045e 0x2dc18a831104a2) (w 0x309c076413b859a 0xb3405b813b184f 0x29ac3df87368277 0x1b2c19c80cd10de))))) (q (q (q (q (w 0x2d3436547bf8daa 0xafc57c4a6b8daa 0xc54360888699cb 0x17aa443c0ed0622) (w 0xbbc4db86c116ba 0x260a4dbc311062a 0xc94507815f0bda 0x124447188e516ae)) (q (w 0x32c65c48e386f6 0x1a3c65880eb064e 0x328440d837b11c6 0x238e19c806b124e) (w 0x260e2c4886f1735 0x24525cdc0b70d21 0x123c0b28367177a 0xdec1d18937098e))) (q (q (w 0x3284493881b063e 0x2ef628d8a890672 0x14643798aa30f7d 0x1b4c41a895d0dba) (w 0x2e5c223869d0d92 0x20d40978afa8f7f 0xac2f6862d064e 0x8740c7819102ca)) (q (w 0x249c650881b06f6 0x162419c8c9300d6 0x1b2a3dfc7bf01fe 0x14643bc8aa310de) (w 0xce441a895d0dba 0x1de6223869d0da6 0x57c437c2c31115 0x2d8c4728b57064a)))) (q (q (q (w 0x1ac4938ca10212 0x1de4471c8e31926 0x1de65cb80ff0f7e 0x131c2a480c30dad) (w 0x29ac28d8937104e 0x1b5e19c89830dba 0x2bec0b2812d16a5 0x8745de88070322)) (q (w 0x1ac650881b06f6 0xce449386d71926 0x126427580ff0b12 0x2e5c3bc8565053a) (w 0xbac4678920825b 0x30c088875b174e 0x11343388549091e 0x32945378937104e))) (q (q (w 0x1a744c186dd0a36 0x18b2338c339088e 0x32c407583271676 0x64454486588daf) (w 0x8741de851b11be 0x206c1bd86d70212 0x19c4649806b1942 0x126407f85890672)) (q (w 0x15942758779025a 0x24a436e412d972e 0x3fc19c88e30da6 0x19665cb812d0ba6) (w 0x237c2a2837f0c2d 0x2b3c0b5821b0c0e 0x1d6c17782f505e6 0x131c5448549008e)))))) (q (q (q (q (q (w 0xe8c28d8937104e 0x2d4a338c3390dba 0x6441e181650056 0x1ac650881b100e) (w 0x1de610e8339124e 0x196424c85d30ce2 0x1dda096cb97025a 0x111c39f865991f2)) (q (w 0x1a2413e4671843a 0xc545af80eb12f6 0x1a44035821d0746 0x4b436a872f0ce2) (w 0x111c32c4671972e 0x28844de4659843a 0x1b0413e46898fe6 0xc545af8b6f0f7f))) (q (q (w 0xf0c34886d71122 0x1ac0c881270d12 0x19c424c86590e7e 0x2e5c09686d5043a) (w 0x2a82096c56509d6 0xa3a275c5d31876 0xff4260467181b6 0xda462743fd8a92)) (q (w 0x1ddc379846f0e0a 0x1a26223857b0ba6 0xc3c0e3802b1595 0x13dc15f896b12de) (w 0x1b5e2238a810eee 0x1c163cb80bd18cd 0x1acc5b98bbf0cce 0x1a323cbc6b10522)))) (q (q (q (w 0x2f0a467c0ff149e 0x1ac43cb88e38606 0x188631086a48f2f 0x22f2472c067138d) (w 0x2b0a45ec3d9018e 0x257644e87730682 0xbec1eb82ad196d 0x1c2f286230c6a)) (q (w 0x32c1a08404855b 0x2b5c1bc82ac92f7 0x16f423e8475117a 0x28c2156c72d05d6) (w 0x1e144ae48bd87b2 0x12443aa872d055a 0x25ec45e83870dee 0xab663784911966))) (q (q (w 0x92611880b30491 0x1834124838712b9 0x22743b9834102d6 0xab2124c4910eaa) (w 0x146442e85cf089a 0x1cb42bd8c6f0492 0x1b04665424985d6 0x3343a182ad81ce)) (q (w 0xa1c0bb86668f0b 0xa4411c86b31066 0x1b9434687850dee 0x61417587550492) (w 0x3fc396857b0922 0x2fec3c2868c8493 0x1af2333c0ff0922 0x1b9235ec339124e))))) (q (q (q (q (w 0x199c37b88cf0f2e 0x3352124c0ff0492 0x1e1434c46678ba6 0x4b424b82490cce) (w 0x1a22333c4910eaa 0x124435e48cf848e 0x100c3b586988d7b 0x1af23b5c0cb0682)) (q (w 0x614467876b070e 0x125c12486670922 0x44433a4387825a 0x2bec5088be7062a) (w 0x111c3bb82bf0b12 0x194a33ac62101fe 0x1acc5b98c6d0e0a 0x19d438186f10522))) (q (q (w 0xbac3338621070e 0xe1e09684970492 0x91c52786890d31 0xe1c09684970492) (w 0x245c3a186d68ccf 0x19d415686988ceb 0x3343a1827b02ce 0x111c4c487768ceb)) (q (w 0x1af666f86528d13 0x107c57480bd0282 0xa443598311057e 0x1a2436387030de2) (w 0x9241c386670cea 0x92624b812d030a 0xafc2e9878716c5 0x1c8c22387370eee)))) (q (q (q (w 0x1e1437c438781fe 0x248464b868f03d6 0x14541c683870dce 0x2a042e9877703ca) (w 0x1c8c35a8737088e 0x92609680ff0492 0x6141c3c13b0d1d 0x199e124812d106a)) (q (w 0x265c4718b870519 0x199c37389f50d66 0x2d3441a86b50df2 0x92609681850492) (w 0x146c3ad83fd0f49 0x185c28188de87fb 0x5ac56786070436 0x209c263804702d7))) (q (q (w 0x146c54483390746 0x140e59482f505de 0x12640c2813b0d19 0xab4346466781fe) (w 0x1d0c41581670ceb 0x1a2619c80ff019a 0x1bda36bca111739 0x1b9435886d70d12)) (q (w 0x1bda344c0ff0cce 0x1cb45a686d78f2e 0x3fc33386e50d12 0xf5c1d28c048ccf) (w 0x17843ab88270172 0xce40668be50e86 0x8bc0d84689924e 0xd7c305899c8363)))))))))) (q (q (q (q (q (q (w 0x28ec22f83c30c9a 0x290c2a783d7098a 0x422305c3390eae 0x126409d80ff0d12) (w 0x1a260968249030a 0x1c16191806706b9 0x2b3432a830b16d5 0x237a32ac1b10bd2)) (q (w 0x195410d82cb1792 0x130c2a885490eb6 0x195628d81b102d6 0x9442fe82a501dd) (w 0xc11880b3013e 0x8546258bce8007 0x3be32a809f835e 0x1dfc19f83f90006))) (q (q (w 0x61424c813b104e 0x146c5448c2d14da 0x2a2419f80ee8007 0xbd40b540ef8a36) (w 0x152461f875b08b6 0x6c407784c70982 0x30b45448003018e 0x16243448a6d0a36)) (q (w 0x4b41248499030a 0x192438285e28007 0xf5c1d2845f1476 0x1d0c2f08827080a) (w 0x3be4938339019a 0x209c28f851d0c15 0x1b04435416b8672 0x6be303860d0bc6)))) (q (q (q (w 0x18845e242a599b6 0xa4415f831105d6 0x22ac64043f9973a 0x1c0c15285d308de) (w 0x32c08483f90d4a 0x3bc57d816b0186 0x3fc2c48339124e 0x4263338447030a)) (q (w 0xc0848b4d0a05 0xe0968249030a 0x4b40c28b9b1215 0x236c37d41098006) (w 0xc392873f0212 0x13ac63b410981fe 0x325c3ea86fb03d6 0x13dc08486e90d22))) (q (q (w 0x1cfc54085d30eee 0x111c35c812d030a 0xc39780ff0e4a 0xbd40658c7c8213) (w 0x293c05b82cd110a 0xc084872f0d22 0x3f407c81328493 0x179422c83830c6a)) (q (w 0x2c403081df0bd6 0x3e607380eb0042 0x3f639783a30d22 0x2f40a08cdf0cc5) (w 0x216c3ea8c6715d2 0x33437d86b30522 0x3f4099c6b90186 0x4b408482490dd2))))) (q (q (q (q (w 0x4ec34840fd8006 0x4b424c81850213 0xab20efc00301fa 0xa96066824998c6) (w 0x325c3ea86fb03d6 0x1ddc0ef86e90d22 0x111c35c873f0ba6 0xc09680ff0e4a)) (q (w 0xab43b08bc087f3 0x18454586fb05e6 0x1a4407380eb015e 0xfe40ef86e90266) (w 0xe001812d01fa 0x3f626a889309ad 0x39c63c89990d81 0x4b636880cd0d1a))) (q (q (w 0x1012099c1590005 0xbcc38d41df9992 0x221c06580ea87f3 0x140e5158c1289d7) (w 0x1a6228fc8890db9 0x17ac56d43ad875a 0x39c05880b51332 0xeb6223851f075a)) (q (w 0x1b7428fc127168d 0xeb415f877704de 0xfe41d6cb8b088e 0xc138829b019a) (w 0x15942768b970266 0x1b742e98b7c8bfb 0x269a305c69d0d96 0x182c10e806b11f2)))) (q (q (q (w 0x4cc22380030aca 0x17aa32ac5fd172e 0x2eca333c6c110d6 0x199c1c1827d05ea) (w 0x1a0c07c80cb018e 0x1c42344c6d30746 0xbbc06189cb0b5e 0x4c418781eb1826)) (q (w 0x2d5c10e83a30faa 0x1ac275868f0d02 0x1a1a359c239057e 0xafc03586b309d6) (w 0x13ac28f895289d7 0x15942fe86550d12 0x94a275c1330006 0x1b2c333823902fe))) (q (q (w 0xfc0738be5018e 0x22440578a2d0d06 0xc2758253815e 0x5fc33844eb8266) (w 0x195606d89188bfb 0x4c092863d0d49 0x33412486988ce3 0x9242bd8a9e8493)) (q (w 0xc44344c2eb05e2 0x1a245d946b3857e 0x111c35987770492 0x86c3084689972e) (w 0x5b415f860714ce 0x8ac11981f7033a 0x9ec13b8ab90096 0x1a241fc82f31646)))))) (w 0x4cc00184bd019a 0xcec4eb030a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,139103656943703),(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(15,32987295203333),(26,98967322140813),(27,13221855373),(39,1044962122310688903),(45,1040449722765156487),(47,572012681570361364),(49,26391030841351),(66,8301967182756507205777),(70,1139537711398051893),(71,101167352012950),(73,7674566190327542120583),(75,7674633757517434462344),(79,38387970060745696898301999),(84,18135842856281024290144260),(85,100067639189659),(103,47832917008403),(104,47834259185671),(105,5639193238710747512046143391571986),(119,567510184340676663),(124,4685927906118581067798),(126,8781695141208057888974),(127,8120967255),(132,1035883996099551272),(138,8560329705974331129990),(139,990910125454401606),(140,59928753053766),(141,16913375373),(142,1148554809748234424),(150,1008898681950887991),(152,55528558764037),(153,139100301500503),(156,10773132750418941878276),(157,54979138486301),(158,10773348927599102173188),(159,10773348927599370608644),(167,8707908163811694452869),(169,810742502202318980),(170,631425893781140035533712720034),(171,1548329),(172,139103724535895),(175,31131979875570177766735876),(181,38084963779533399778459670),(182,10847144907794660253702),(183,10847144912192706764806),(184,10847144912193109417990),(192,70126220951332925597876358),(193,1035923583082487942),(195,572016533216993321),(196,8523233532201361793186),(198,88255274414892394825711620),(206,9335079403384054931511),(215,162179911401478),(216,3689614556259667820550),(217,220455974060076),(221,1040433780048076967),(225,102266259734690),(239,454915245249576964),(240,574474000446768720772995268740),(250,30239925592079),(252,30240126828564),(255,860289795288826018),(258,8191183131675536392342),(261,571991240690941966),(265,217707195015209),(274,97318457376933),(275,11879645328),(276,1148557009912176828),(283,14905230450026009223186),(290,1121499673590669476),(292,1143983580423577646),(297,1040431031000408151),(300,572025879535558743),(314,33539064520742),(318,222105442828317),(319,9187550532977523703905),(320,1148554809681158351),(338,47832447172637),(342,247723270219153414),(344,130304812941467),(348,16846266557),(349,124258908332187),(366,37478951172067865758367772),(370,16912982196),(372,59380406312996),(383,1148522920622260386),(384,140200551743650),(386,633902378470018916152197423266),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(408,125358017388676),(419,8191322758109539254407),(422,1153058409375260853),(423,126457663250566),(424,126458200121478),(434,1576329145255452749),(435,224306412503116),(437,923326993851793540),(439,932334193106534532),(441,4021845121114304888878),(442,986377388634980484),(443,137452779569315),(449,27113021500),(451,125351036887080),(453,1044961022799651021),(465,8523538511),(467,224854020571180),(468,56630687957000),(469,123159329734855),(470,42041521160445042961052267535627902998),(475,16040902799),(486,139104998924305),(487,77379554490089513927573649),(494,1801492083522560018),(498,1017933926738911410),(508,1044962115666501687),(510,572013783363862551),(519,14966907031),(527,846777347407683732),(549,68727664844892),(560,12913288357382778961998),(561,9408956494009484279928),(563,16039903312),(565,1148557008704381135),(585,224307217989731),(587,15436906723),(589,4501496501875354673202),(594,1121523313090568342),(616,68727664451629),(621,8560329651540653170743),(629,1139536061325582423),(631,222109872152620),(632,6375989316),(633,68727664918605),(634,13221224527),(641,69822218392812764749922344),(649,138554371768524),(650,130307430383788),(651,138554371571884),(655,1351721),(658,38387896242240906133602348),(664,140204511453359),(665,139654017630382),(666,131407076245678),(667,139654017433774),(673,486432743375577096),(686,124809335308436),(706,4698177577),(707,1144052860663316666),(715,1139547059999326328),(719,636377653311096785366513262761),(720,27112489013),(730,824256599484235796),(739,47834124582919),(746,90713736257556),(751,213856219611140),(752,47834259308599),(753,216055242866692),(754,218254266122244),(755,1237012),(756,213858904293420),(757,222652312633348),(758,224851335888900),(759,7748447747163028619411),(761,3252501),(762,1918587496001439842308),(763,3350805),(764,3252503),(765,3173083187703512612868),(766,1040435979809603719),(768,27113021493),(770,3350821),(772,3252519),(773,5132021626032217198904881237639208),(775,3350823),(776,216057927548972),(777,213861052039244),(778,217707194990636),(779,216060075294796),(780,222105241501740),(781,77380587498732848208527522),(782,191870819483724),(783,69825498669085),(784,1139534411722637366),(786,30829748429675369062522886),(788,3252549),(789,3318085),(791,3318087),(792,222657145061452),(793,1787978535861379090),(794,217709342736460),(795,3187055),(796,3285359),(797,3318109),(798,70126220951341721758015622),(799,756685010740740136),(803,1026900988382969956),(807,1134987379439861884),(809,1143994578694602878),(810,1040432131384615047),(811,3285357),(812,140204712927273),(814,963850593599782998),(816,819735405523927094),(817,1035908187637710950),(818,38085258954455229361668140),(819,222653050929158),(820,810728206269186100),(821,8523251547150365327510),(823,15906668685),(824,8560329699374241439798),(826,8264573720825763643398),(831,1121500773102297223),(841,69825901150270),(845,56631359103017),(847,1148555906038276244),(849,1148557009911996511),(851,671095724884533289),(852,30829305680793252013326340),(853,68726255394893),(855,77078356174451172697350306),(859,68726255132717),(861,1024045),(862,5152187656576683996151812799365246),(864,222653050953734),(866,727939572700690847966047551493),(870,1117012568181407864),(875,9335061407130708607030),(880,8560329705973257527465),(885,69825901084731),(889,1153061709319733421),(894,55617339886204343890264127),(899,454892702778163205),(900,77075810226508334890238102),(901,8389435409),(902,1035926876180766772),(903,1116972980930379896),(905,507921),(915,162181857787948),(920,67627347927078),(924,8389115949),(928,309514329703916443748513726508),(929,56630687752199),(930,47832446869511),(934,56631157776466),(935,136347495407669),(936,855785096552554646),(937,69827377741886),(938,56631426015279),(939,56631157776406),(940,1071984270166614182),(941,69827176489022),(942,347130055902229480764601887776532185030818),(943,180241),(944,67624126308374),(945,7382630445),(946,1139536614974398628),(947,32988906012701),(948,3691421725),(950,100616454447133),(951,1148557009912430812),(952,71334740735372763992096820),(953,60480052568134),(954,4649007398023202455628),(955,1148557008301686972),(956,56631560429609),(957,1148519072331514006),(958,1148519072331612310),(960,5838807047),(961,1153061709319864508),(964,9335178504564478967856),(965,3320765255823988736044),(966,103366442524819),(967,896315842521899142),(968,1564720),(969,69825498636368),(970,8781695141206178586793),(972,1148557009912398008),(973,1153058409375244457),(974,69825498669118),(975,950360688727212182),(976,9335052421375286984858),(977,140204712927420),(978,69825901346878),(979,70126220762169645747732615),(980,563017030140600349),(981,38387158363448765780926484),(982,68726255484988),(983,32989040254996),(984,9371909852130196578344),(985,507945),(986,8523276329),(987,1450044),(988,69827377725500),(989,8523276336),(990,77075920906969478210011286),(991,274744867983368198),(992,563000534983155741),(993,794718),(994,8523620439),(995,68727664771125),(996,8389001245),(997,9298019301845659697300),(998,12080619581),(999,1153061709319880926),(1000,1153061709319749822),(1001,9298203974172413624516),(1002,1139514621721690274),(1003,77682818845547915690410132),(1004,75264155684703895750516887),(1005,14429200425),(1006,626453277144609765429198618758),(1007,51683154124822),(1008,3557007368),(1009,68725986951197),(1010,68727664902197),(1011,574474002032855403502871437362),(1012,9298203974172413624453),(1013,68726255386665),(1014,32989040255012),(1015,68726255222820),(1016,828762948898160788),(1017,7248412713),(1018,56627600588807),(1019,9335097462319832735908),(1020,828761849185075261),(1021,6789226077373598974100),(1022,1126024165750956215),(1023,75262642858011976906588310),(1024,1026920778988101686),(1025,794716),(1026,1237000),(1027,3221561382),(1028,8389115957),(1029,1148555905367113890),(1030,8389042224),(1031,8389042217),(1032,2751774728),(1033,60480052420678),(1034,391851654179504150),(1035,6510133256),(1036,6510133289),(1037,5369282601),(1038,335894),(1039,3557138452),(1040,30240126844950),(1041,47832447229990),(1042,8389607469),(1043,495452589698629654),(1044,4686036011750017957937),(1045,47833453879334),(1046,563017029805252677),(1047,828761849184362517),(1048,1564849),(1049,137454121574547),(1050,69825901404247),(1051,846777897297813668),(1052,810716658913746996),(1053,1044961022799282309),(1054,981897982156111924),(1055,1121496924677243028),(1056,6510133316),(1057,56628540219439),(1058,563009333827764284),(1059,9482747975546707083364),(1060,1122324),(1061,1121499673590669445),(1062,828761849185280148),(1063,1121500773102297238),(1064,9335097462319832473764),(1065,32989308690452),(1066,250091091644622525645348741157),(1067,3691053063),(1068,1220630),(1070,1153061709319880894),(1071,117661570228358),(1072,139654017376430),(1073,4697759752),(1074,47832447205414),(1075,633901772789628503022449770646),(1076,3556835333),(1078,1148555359906676919),(1079,3959758877),(1080,8389042193),(1081,1564732),(1082,491537),(1083,563000534983155732),(1084,100063947530294),(1085,68723033915421),(1086,563003283762225181),(1087,68723168157725),(1088,4827785482278566801817606686490711),(1089,14831853648),(1090,3557007382),(1093,491561),(1094,69827176489054),(1095,1044962122512515238),(1096,335892),(1098,1121523316177813670),(1099,631419243840446821342454792354),(1100,1153061707440439475),(1101,126457663250575),(1102,60480052568102),(1103,614075085788296581294037450872),(1104,68726255165481),(1105,47831507435527),(1106,8781695141208258961583),(1107,69825901404198),(1108,619042261483807790925434208406),(1110,6375989296),(1111,69827377872990),(1112,68727664844860),(1113,1071983720075149383),(1114,486444290529329161),(1115,828762948696850452),(1116,1040432681274720431),(1117,1153060608667295932),(1118,6308945939),(1119,68726255288373),(1120,69827377815646),(1121,1022420481855627428),(1122,990907376675192840),(1123,1022418282630906004),(1124,130303671771268),(1125,69827377856604),(1126,60480052453414),(1128,138551150108844),(1129,8449437547608159715461),(1130,1076461478293684399),(1131,828762948898250902),(1132,69825900970001),(1133,140204712927415),(1134,12349530153),(1135,69826236964912),(1136,6493974569610130817105),(1138,6778568709),(1139,76472675504764283349876816),(1140,62870636653088117823225992),(1141,1153058409375260841),(1142,633901773084767401552370876584),(1143,69827377872958),(1144,138550679412790),(1145,138553900974141),(1146,1130533264211607716),(1147,9445881505701738938530),(1148,1548336),(1149,846777897163571333),(1150,563009333827960868),(1151,6510116872),(1152,130307430383781),(1153,968389381894357087),(1154,633901773084911518939671339176),(1155,218256749289476),(1156,224306882363473),(1158,60479918178381),(1159,1946222597),(1160,283757016315666440),(1161,1153061709117513823),(1162,626467786025566774630070681732),(1163,4161200147),(1164,1040432131384615062),(1165,130307430523052),(1166,16039673904),(1167,391851654649405462),(1169,140204711878697),(1170,5839044627),(1171,6912925715),(1172,69825901404230),(1173,3726602628795891785736),(1174,6778789929),(1175,69822679752751),(1176,8560050449808729014292),(1177,15905701968),(1178,9371972879435973804068),(1179,60480052543575),(1180,59380003897423),(1181,76774722469722402436710526),(1182,68726255534148),(1183,441397847553171511),(1184,68725651243067),(1185,68725651234845),(1186,68727664812061),(1187,963839046244343894),(1188,1026938369294909481),(1189,125350835830825),(1190,1117010915222388856),(1191,69827176046639),(1192,1220616),(1193,9150431836806961201300),(1194,1153061709319749815),(1195,1139542110049312935),(1196,9298127387684947132540),(1197,30239858483222),(1199,68725651243053),(1200,8389361723),(1201,47832446959624),(1202,9150431836806961070117),(1203,88859848212345678522023959),(1204,56631627227183),(1205,59380540940324),(1206,56631426277455),(1207,59380540940356),(1208,1783495277937410077),(1209,55531578957860),(1210,307037240588845604124800106500),(1211,968378385771675814),(1212,77380587498732848476881044),(1214,4649007399672469897292),(1215,55531914666061),(1216,56631627014151),(1218,120960709066900),(1219,120960708673605),(1220,1548350),(1221,1564861),(1222,1026940575633997924),(1223,8523849787),(1224,53331616120840),(1225,1148557008368713906),(1226,6510116881),(1228,3691323399),(1229,22542538678277),(1231,77078319285482020820205758),(1232,9297974246605583335548),(1233,57430728741749063760027656),(1234,90712930852872),(1236,8523251546600273789063),(1237,614075085677548489732463435784),(1238,1139532215585505332),(1239,572024229395554366),(1240,69826370846779),(1241,16644751457),(1242,117656133484592),(1243,38386604776471821335707652),(1244,981902380337037398),(1245,4648863265240792809516),(1247,3691372585),(1248,8389091383),(1249,122060220711062),(1250,8523309085),(1252,56631627382820),(1254,9408915964911775596741),(1255,238717171281338376),(1256,69827377741879),(1257,13221019656),(1258,68725987065885),(1259,1824027674583752780),(1260,1783495277937418316),(1261,6510329935),(1262,1148557009912430780),(1263,14966071376),(1264,9408965499558397796542),(1265,103366442377268),(1266,999917328869679127),(1267,99515802632220),(1268,8389115933),(1269,8389001261),(1270,9445881521098660233422),(1271,1144052860663341242),(1272,9371914346387263750270),(1273,6510207044),(1275,15089670863666976956420),(1276,756673463385301032),(1277,712711),(1278,819723858168487990),(1279,56631627333679),(1280,68726255534157),(1281,130307430326404),(1282,572025878461669447),(1283,56631426293839),(1284,5132071145447509560596825059434644),(1285,56628540227631),(1286,255033179546539802133392408580),(1287,56631426162767),(1289,88859811120683203371794438),(1290,68725651431484),(1291,131407277514886),(1292,8744788136213368578196),(1293,828762947890700311),(1294,68726859538480),(1295,68726255484981),(1297,6913015887),(1298,9335178527112722612397),(1299,69827377799260),(1300,1121526065091354820),(1301,824251100920053800),(1302,815243901531111464),(1303,9187519006128649724039),(1305,855785096552300583),(1306,1153058409308528824),(1307,68726724984891),(1308,3468393257657849970692),(1309,4649011904371877331020),(1310,68725987041367),(1311,8389402701),(1312,8389361709),(1313,56630687973398),(1314,1126026915805282482),(1315,91812912341014),(1316,69827377725469),(1317,1067452079008948356),(1318,1787976885586771972),(1320,1148557009912316094),(1321,68723033915428),(1322,130307430326444),(1323,69827377815607),(1324,1040453574143393927),(1325,119859250946183),(1326,71637304344289428509073540),(1327,47832917008437),(1328,5838921736),(1329,6778798157),(1330,1040457421158686884),(1331,69823015346224),(1332,69822679760918),(1335,901137),(1336,138554371571901),(1337,7382630441),(1338,69823915520293541906776200),(1339,224308761469022),(1340,1148518522240155798),(1341,9445746397716004733009),(1342,574474002033251765351130742806),(1343,1148557009039925468),(1345,8523224525002509721750),(1346,30829748465705265861550086),(1347,104465954168995),(1348,69826371084375),(1349,1031424932129874068),(1350,1044961022799282325),(1351,69825095983126),(1352,139654017433777),(1353,1837528577726980174),(1354,1062975421308764293),(1355,88859848212345678522023942),(1356,1040457421293019305),(1357,68727664648262),(1358,99516138307731),(1362,77380587633858430155210914),(1363,8560068465856640852101),(1364,8449626711987856973988),(1365,9335097462319832539309),(1366,3557105685),(1367,10847144930335655264275),(1368,10773348927599706152964),(1369,9482775003198496850098),(1370,1148555359436914863),(1371,1148557009912447198),(1372,572017629976780822),(1373,38386900045993434027507756),(1374,10847144912193042309126),(1375,11275468849),(1376,2140029502323630850052),(1378,71939646596753318401589398),(1379,1071983720276615337),(1380,75566055071195379098886291),(1383,17531416839961858464342022),(1384,125908712800453),(1385,572017631654699070),(1386,7382769712),(1387,1008926177124515936),(1388,3320765255821304053764),(1390,8560118009301034123397),(1391,3542193746400837730332),(1392,69827176529999),(1393,12685050031),(1394,55531847393350),(1395,55528894382125),(1396,846777347407683748),(1397,8560329705974398263431),(1398,1783478785128718412),(1399,77078245444448234050519202),(1400,990907379897245829),(1401,69827377815614),(1402,68726724976693),(1403,454892702644117512),(1404,8523317303),(1406,117661570228361),(1407,137454121533589),(1408,1071984270166999175),(1409,47832447131668),(1410,572025879065829424),(1411,29139474292756),(1412,4612176960270029504558),(1413,463901001746030614),(1414,69827377856572),(1415,218256749289481),(1416,454892702174257172),(1417,2089231806845364757556692634476548),(1418,722987208006830026910370938884),(1419,14610393313013899149353),(1420,32946733884750297332498436),(1421,51682885427219),(1422,1826913),(1423,1810529),(1424,69825498636343),(1425,47833453936695),(1426,8389492795),(1427,8560329705973257527431),(1429,3320765255824324354092),(1430,9408843893572164288564),(1431,855785096552554662),(1432,10773132750418941878293),(1433,68723637919792),(1434,3691151379),(1435,26391030702085),(1436,74960411403112167836532886),(1437,224855966539780),(1438,3221561380),(1439,98412129607718),(1440,126457663250599),(1441,4095641104608263618604),(1442,1148557009912389839),(1443,335908),(1444,1121523316176986153),(1445,572013783363928119),(1446,69825901289527),(1447,7248404551),(1448,3320765255823988760622),(1450,25993897608793307228454916),(1452,6510190600),(1453,8523726907),(1454,5838635027),(1455,8523210793),(1456,143617668984422448746939432964),(1458,13429788191944442880044),(1459,11073355817),(1460,68726725271643),(1462,8486529150700084412457),(1464,9408979015306290380975),(1465,855785096552456327),(1466,222105577119788),(1467,250091091976681944363867111428),(1468,574474000446768720773330813060),(1469,1747451636101980164),(1471,68726725247029),(1472,67623992074276),(1473,222105442885678),(1474,92367365840936),(1476,8389115963),(1477,101167217795220),(1478,633902377325933420680353079318),(1479,68726255288356),(1480,1040457421158785193),(1481,1148519072331612183),(1482,69217755492009345446109236),(1483,15033376855),(1484,14315123785353289572356),(1486,1031427681043259561),(1487,105015642783906),(1488,88859848225856477404135430),(1489,76775239046120354976940086),(1490,1044962122512277637),(1492,9445881522747994521775),(1493,77380587633858429484122274),(1494,101166009729078),(1495,9445881522746182525024),(1496,77682892871240829436764310),(1497,507951),(1498,450607),(1499,10847144917140509089798),(1500,8523251547150365376681),(1501,47832447229981),(1503,1008906931979452512),(1504,69827176153135),(1507,9371986446864738533545),(1509,222109872660533),(1510,69827176136751),(1512,162184005533772),(1513,51132458647620),(1514,1116993323036344440),(1515,75264155684703894810968198),(1516,9371990951566763212966),(1517,950363987329343654),(1518,54432134520902),(1519,1153058409308160169),(1520,9335097462319832473769),(1521,9150598490336890331256),(1522,5838921748),(1523,9408979013657022922912),(1524,122602459422802),(1525,9408961000907847622825),(1526,76170886956420411942076580),(1527,9408979025202096079020),(1528,70126220762169095992148113),(1529,69827176529967),(1530,9408979025202364457129),(1531,6936804533563708219540),(1532,463924093772226582),(1533,56631425949743),(1534,7248404528),(1535,9408915964910768808070),(1536,77078245408419437501218966),(1537,136349106503689),(1539,137454121869490),(1540,9187302802008508219542),(1541,636378257774015576790543966358),(1542,828762948898046100),(1543,1135007721545826428),(1544,572013784035156050),(1545,1040432131183337622),(1546,756652569845473320),(1547,1153058409173942441),(1548,3800466180580663803944),(1549,9335183032362221281449),(1550,5132068674705365723200650558799992),(1551,837764099563724943),(1552,837766848812695697),(1553,633902378470208087127621992610),(1554,77078356174456123116920994),(1555,32988905766917),(1556,633901773822614611312606175319),(1557,8523669521),(1558,60480052453383),(1559,38385719305739084297986054),(1560,1153061709319626942),(1561,8117513256118170828932),(1562,8560329705973257265287),(1563,631419546256495266526410383522),(1564,8560329707621518287023),(1565,9445881522747256332450),(1566,76473782489603825087250604),(1567,69825901387870),(1568,9445881522747927412910),(1569,91816133959767),(1570,1062977070777999524),(1571,2250741493062791380996),(1572,9408843893572164190248),(1573,307042379224654327991964663852),(1574,5192923325111004867343428904968340),(1576,572009384847597616),(1577,1220649),(1578,9408884439714383716527),(1579,5838921769),(1580,163857),(1581,1130507972356915350),(1582,136350717116436),(1583,238718270792957957),(1584,56628540153864),(1585,47832446976007),(1586,27448000561),(1587,76471347307691621823561876),(1588,1040432131384614935),(1589,5172640921855099355761744724811831),(1590,1144014920800567422),(1592,631419546256301607894142754978),(1593,631419546256306113692793381026),(1594,139649252048916),(1596,222105040134173),(1597,29139474219027),(1599,222109872128044),(1601,6752319061932744146996),(1602,9445881522744772534352),(1603,137997233012798),(1604,9408979024649319809120),(1605,136900472733736),(1606,463918595073040425),(1607,136901278040116),(1608,1139532215585407016),(1609,56630687752233),(1610,31133455808770098820333572),(1612,131398552559703),(1613,98966181159044),(1614,6510190621),(1615,1130507972356784167),(1616,56630687858729),(1617,1144031964371361832),(1618,69825901346903),(1619,8523251547150365376647),(1620,4649079440771954163756),(1621,27112472631),(1622,4575211414528572620828),(1623,1842020079101992969),(1624,2751700997),(1625,56631627538511),(1626,3020234781),(1628,178671847522308),(1629,53332421566493),(1630,9408979012556504359093),(1631,65894242622850079749456004),(1632,224306882396189),(1633,69825901322327),(1634,27112431645),(1635,405366852517552157),(1637,222105040175133),(1638,1459221260218761286),(1639,495452590235639891),(1640,3320765255823787466798),(1641,436898647113130013),(1643,37480759128648367764783132),(1644,224853684822022),(1646,26297198970336995530817540),(1648,8560320698775747829966),(1649,1144013269854617629),(1650,12684615735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ea2115c291165d 0x1f5411587030ba6 0xb8416f81bb0c42 0x1c0a310c2bf10e6) (w 0x1a263108777083e 0x32c359c0c70ccd 0x1a1c1d180f90706 0x2e2c5cf47058df2)) (q (w 0x6ec38282910456 0x1c4615f82e105be 0x199c13e84ef1765 0xb4407c80cb018e) (w 0x1be41d187050d0e 0x6743448711083e 0x4cc5cb84470006 0x31a438140f989d6))) (q (q (w 0x676310877701ce 0x9f2115c1790455 0xfc310c0e70d66 0x8ac33086870e0a) (w 0x1862115c2eb05ea 0x31c16882150cce 0x271418883130196 0x1954343468981ce)) (q (w 0x674115868913ce 0x2bc05e80bf17ca 0x2e5c223800301f2 0x16a207cc4eb0266) (w 0x6762ad85611432 0x8ae2d484b104d9 0x304c50987d512c9 0x2c406180cb035e)))) (q (q (q (w 0x12f42b2889101d6 0x1bdc346823900d6 0x1ac4001806b14c2 0x314c07f86d10266) (w 0x1b5a258c0ff0da2 0x12d43ae872d07f2 0x2f8409981491722 0x3fc35884b109c2)) (q (w 0x12c600180f9092a 0x6764a9819d04d1 0xa6c0668af90759 0x4cc001856504e2) (w 0xa6c0ce82bf0962 0x4cc223856504e2 0x1b020cec0f90962 0xe0c2da83ad93f6))) (q (q (w 0x182c365823902fa 0xc22381570d06 0x4cc3ea82bf033a 0x54454a44eb8962) (w 0x1b2c11c85028b6b 0x20cc4d4831a8a07 0x15fc17e87fd1456 0x1b2c28182390386)) (q (w 0x2d1c00180f9092a 0x254c093814d02a2 0x4cc2b2819d09d6 0x2bc5f2419d81f2) (w 0x4cc129819c89d7 0x2ac418a419d8006 0x199c15f8a130c06 0x32c066826d035e))))) (q (q (q (q (w 0x32c407580af0162 0x1a7403586811122 0x12f40ce8123023e 0x3e409982470932) (w 0x8040d3419d8006 0x6ec0e1804f0eb2 0x13841fc824884a7 0xeb41c1424983d6)) (q (w 0x92434387031262 0xafc16f87d50376 0x52424a84e117c2 0x8ec12983168493) (w 0x9241154253847a 0x111c1fb8a8b1412 0x94c25884b50eba 0x2f8409981491722))) (q (q (w 0x12540ce84e1174a 0x158a115c00301f2 0x2e4412984b50b36 0x12542708be10292) (w 0xbd431089308493 0x13ac34387030d12 0xfc0bd8249173a 0x2bc05e83ed062e)) (q (w 0x2f845d2875d0456 0x12540a484b51722 0x3e40ce813309c2 0x11ac1bb422b8006) (w 0x19c41fc86c70af6 0x1d9427083f70456 0x67409984950292 0xe00180f90962)))) (q (q (q (w 0x1b543d88ca50db9 0x222a07cc3f70da2 0x324c5b641338e9e 0x1b220cecc15045a) (w 0x6760ce86e91926 0x3212115c4551949 0x94e3658249878e 0xa621bbc0030265)) (q (w 0x94c1bb87990492 0x1a32124c19d09d2 0x1b4403582538fc2 0x17a124c2490533) (w 0x1a6c397873f155a 0x17e124829901f2 0x3e2124c8190db1 0xce412485d11032))) (q (q (w 0x1eaa14cc05f0006 0x1b542e8873f155a 0xc14c873b0e5e 0x1cb214cc05f033a) (w 0x1ca42e88377906a 0x17c14c87250e46 0x1a8c378405f8006 0x1b7c1e387c5090a)) (q (w 0x67402f86ed0dca 0x20d43a4405f8006 0xa6620b86d8833b 0x324c37f88db0339) (w 0x105c00187330006 0xeb602f80030532 0xc1d684170e75 0x30a437f405f80be)))))) (q (q (q (q (q (w 0x1b641e38c8d090a 0xeb619c80030e52 0x2adc5218519199d 0xfe60668405089a) (w 0x11ae19c80f90d96 0x11ac64688190ded 0x17c27483ad069a 0x92439443ad8672)) (q (w 0x1c8a124c0030672 0x174407c869b06ee 0x1bea07cc3ad0492 0x1ac274834d14c2) (w 0x1b54001873b00be 0x8e43fc424981f2 0x1bec44580af0526 0x174439f8b211122))) (q (q (w 0x1cec39286d50492 0x17e02f800301f2 0x19ec40d811114f5 0x1d2465288d9089a) (w 0x324c37f821d11b6 0xc36c873b0672 0x17c20b805f088e 0x1ccc0ce873a81f3)) (q (w 0x17c07c85d70ba6 0x277c3e8405f8006 0x1f143a440f98f22 0xc1e3821d01f2) (w 0x3e600186d90e52 0x113455a87d50f11 0x8741e386bf090a 0x1ca400187490af6)))) (q (q (q (w 0x176a0cec0030db2 0x1bb20cec19d0b5a 0x1b6402f819d0266 0xc4207cc0f90006) (w 0x13bc5af819d84fa 0xeec1e0861f0c62 0x3343438cb50f26 0x24ac47f4249903a)) (q (w 0x1cdc1bbc3c7043a 0x315c1bb86f8875b 0x1ad40aa43bb80d6 0x1ac1dd83ad06ee) (w 0x2d14648437782b2 0xf063798c228777 0xddc34e86dd0776 0xdde02f80f902b2))) (q (q (w 0x5541e08c6b0ded 0x5641bb86b10e5a 0x31321bbc05f01f2 0x2414476844907e2) (w 0xf0645c87d48777 0xeea1bbc7c506ed 0x1bdc14982390782 0x1ac40ac806b14c2)) (q (w 0x17c07c83770da2 0x5f43ea884a86ef 0xbac1448287177e 0x1bdc14982390626) (w 0x1b4410e8159025a 0x4b607c805f0d62 0x5f43ee881d1459 0xa2433f82870186))))) (q (q (q (q (w 0xeee0ac82930472 0x1b2a124c2490759 0x9221d6c6dd05e6 0xbac1dd83ad00d6) (w 0x1ecc651424980be 0x4b42e8824907ee 0x105c07cc0f906ee 0x5f43ea889e825b)) (q (w 0xbac3a88287194e 0x92611c86bf0626 0x1ac47c89ab18b9 0x56400186d9043a) (w 0x14d202fc05f025a 0x104410384d30762 0x172c2e6855918b6 0xa545d8856c86ef))) (q (q (w 0x2fc46943ad89c6 0x8a425689008777 0xd34182824513ba 0x11ae0ae8b608783) (w 0x12c6507839b17b9 0xd7a281c4350f59 0x2d52305c0eb13ca 0x9440208067045a)) (q (w 0x109a310c0e701da 0xf842d385a30562 0x2312158c4410afa 0x19dc03480ed015e) (w 0x19561dc844107c2 0x1840b982ad0de9 0x146436780eb041a 0x14fc3f980c3041e)))) (q (q (q (w 0xc44175810d062a 0x12341dc86550106 0x168c27b85a7057e 0x12362be844103d6) (w 0x123408888750ced 0x169c35687d5057e 0xc345857d0882 0x158a158c4130562)) (q (w 0xac2220c123024a 0x2dc34542b188ca 0x123639885b288cb 0x125426e81210311) (w 0x115c29085b68313 0xd4620583508cab 0x19c6295834509a9 0x1a26075802101cd))) (q (q (w 0x27aa09ac1350945 0x2f541474217842e 0xb1455d46a38472 0x258430a46b385a6) (w 0x15ec2ed46d79482 0x20ea2d5c5ab0b52 0xb9a382c151118e 0xd9a078ca9d01e2)) (q (w 0x11426247118856 0x1c6e4c080eb0086 0x2b02397c95b0625 0x1a2407582330086) (w 0x245c397827704f6 0xe9c32d85088e63 0xf161e2890c8a13 0x2b1232dc4df096d))))))) (q (q (q (q (q (q (w 0x6d40be866b0412 0x15d42b98b088cd7 0x209c48984048ebb 0x30c0578c0c8ed7) (w 0x1b3a3bbc0eb01da 0x49426c477f9296 0xc37147858242 0x1e2628d86628f0f)) (q (w 0x1e5e092812109b9 0x11023d5c2f30b65 0x174462047ad87be 0x1f76218858e8f63) (w 0x1eb23f0c21d0c7d 0x4c08a47ad8af6 0xffa08ac1250242 0x2f4a3fcc3d70836))) (q (q (w 0x14f4666485b8702 0xbcc55c486b89f2 0x221e10e8a1c90e7 0x2226092811f0969) (w 0x131a449c50b0971 0x1f8a0b4c169067a 0xd3c208489f878e 0x192460c84609157)) (q (w 0x198c29a83970c2e 0x14fc34e838509c2 0x200c3e1841b14e6 0x6f4009800d002e) (w 0x2772324c3c70a32 0x13e436187b11316 0x191c1e381bd0a7e 0x1454009800d002e)))) (q (q (q (w 0x138c29a853306d2 0x1a740de81b709ca 0x14ce28c83c714e6 0x26c41d38a93090d) (w 0x14fc10d851b0f4a 0xf1c28d82f315aa 0x115c61f8a228f4b 0x146c56a82150f4a)) (q (w 0x17742bd85ce8f4b 0x16bc36388b98b9a 0x2316175844d0a32 0x1974467c7ad0d8d) (w 0x5c006800311b3 0x275c27748e38026 0xc7c278878a91db 0x222432484b905da))) (q (q (w 0x177427c85cd0d6a 0x23b436388e30d86 0x86c10a84f7070a 0xbac4628ad50a7e) (w 0xf1c23f8125023e 0x200c3e1841b089a 0x4c00b800d0e1e 0x163449c878a8c93)) (q (w 0x106c1888b890862 0x1ad618982150436 0x1a1c0738b0f01d9 0x1a841368ae9015e) (w 0x18c431a8b8304fa 0x222615f811f0246 0x1b1a462c457119d 0x1eb428c87970f12))))) (q (q (q (q (w 0x10cc42d8cd70666 0xc32e88c51112 0x85434e86b50d86 0x200c20d8313043a) (w 0x3400b83110f86 0x2b5235ac3c70026 0x23c14a87898fc2 0x5c3d2866101be)) (q (w 0x198a047c013001a 0x14cc06681151486 0x2554220866107aa 0x1b1c2bd85d1156e) (w 0x3400b83f708aa 0x23641eac44d0026 0x3400b86b50d7e 0x146c04745338026))) (q (q (w 0xf5432e86630a66 0x5c00686b50d7e 0x206431f408f8026 0x135c26e84e30666) (w 0x484009800d002e 0x138c3c44533824a 0x1e26009800d002e 0x21842bd84070881)) (q (w 0x14cc28c87890f0a 0x5c1ea865d011e 0x1afc0de8013001a 0x1eb432e408f8d6a) (w 0xf1c047848487ab 0x101e17389e2811f 0x1a02299cc930c7d 0x23c3618803086a)))) (q (q (q (w 0xbcc4bb8660811f 0x4c0068123002e 0x192235ac2eb0242 0x191a3c2c08f082a) (w 0x2f5c26f863f125a 0x5c35c8785022a 0x4940908013001a 0x1982092c08f0c92)) (q (w 0x5c14982970a66 0x1a842038013001a 0x3342299c1c1036e 0xbc40668a3d17f2) (w 0x1ec43618533147e 0xbac324822b0d8e 0x6f409284bd011e 0x198414a8a868a67))) (q (q (w 0xce440c869d0a66 0xbac009800d002e 0x14ce092808f0c92 0x11042b787a90d01) (w 0x1b1c3d886c307be 0x34299865d0d6a 0xbac3248013002e 0x6f409284bd011e)) (q (w 0x6dc14b84068883 0x12f417587b10382 0x110435081bd024a 0x23c32486b50d8e) (w 0x5c00685330cba 0x87448841258026 0x49431f81bd80d6 0x23c0098017001a)))))) (q (q (q (q (q (w 0x19841498a86824b 0x192422086a1024a 0x3400b808f05d6 0x119c26e408f8026) (w 0xbde17b89b0824b 0x5c33082911759 0x1c1a203c013001a 0x4de05c813705d2)) (q (w 0x1ac2174c2d50d01 0x1daa220c08f082e 0x22c2299c339019a 0x104c35846498ade) (w 0xc047c65d011e 0x5c00684410e1e 0x70417386b58026 0x101c34e41b7836e))) (q (q (w 0xc5406180cd043a 0x2bc00d82d501ce 0x6dc08f812304da 0x5c00686b50d86) (w 0x5c009808f0026 0x20a4533411f801a 0x1a02091c57105e6 0xc361866110fe)) (q (w 0x6de00680170026 0x6dc090876d0d01 0x1104387811f0cd2 0x23c0098017001a) (w 0x23e0098017001a 0x39c3e180c31205 0xc6418b8985015e 0x200c214808f0636)))) (q (q (q (w 0xdac1b7841315ae 0x78208fc08f06ea 0x81c29b412189c6 0x19320dbc4d909aa) (w 0x279c1fa41e18c72 0x158a103c429086a 0x2cfc55944078472 0x6dc2b6866102b6)) (q (w 0x4845eb84e309aa 0xa5c18d8319063a 0xdac1b7811f1372 0x200a220c08f06ea) (w 0x47456b8207840e 0xdbc14b831b062e 0x193c047837506d6 0x3343a18c94823b))) (q (q (w 0x124425083250642 0x474272864709f2 0x47c4dc84410cc6 0x23c1ba836b06de) (w 0x13943e9411d8c9e 0x194c28d88268c73 0x11043318339023a 0xdbc08f89b9019a)) (q (w 0x476047837506d6 0x15ec2e8844d13d9 0x2b5c11586530eae 0x198c066811d082e) (w 0xdbc08f89b90882 0x476047837506d6 0x264c103c2070c9d 0x198c18e822b0ca6))))) (q (q (q (q (w 0x26e418b831b0882 0xdd41b5836f023e 0x4743308239011e 0x110620b8ad6823b) (w 0xdd41b5836f023a 0x2984330411d811e 0x26e408e863f00d6 0xdd41b5836f023e)) (q (w 0x137c0db464d811e 0x1934103805f197a 0xc6c08e8319063a 0x2b5c08f89b9062e) (w 0xdd41b5836f082e 0xea43314207811e 0x105c56b83c7040e 0xdbc08f89b900d6))) (q (q (w 0x18fc047837506d6 0x56c411411d823a 0x26e40908bd70cc2 0x19a41ba836f023e) (w 0xc74047836b023a 0xa54621877a840f 0x30c33180cd0cc2 0x26e410386631486)) (q (w 0x191c1ba836f023e 0xc5c1b585890c72 0x198a1d4c31d011e 0xea43298835040e) (w 0xc742c486390c8e 0xdbc08f89b9062e 0x81e047837506d6 0x15ec2e88be913d9)))) (q (q (q (w 0x105c56b8c110ca6 0x26e408e81590cc6 0xdd41b5836f023e 0x81e103864f011e) (w 0x2bb42f2806116ed 0xc841eb83d908a6 0x1d5c2a784a1064a 0x12121d4c3c709f2)) (q (w 0x26e41d483fb87f6 0x105c56b83c7023e 0x193c18e86390c8e 0xdac1b78317040e) (w 0x21921d4c08f06ea 0x4845eb866102b6 0x26e418e83a90cc6 0xdd41b5836f023e))) (q (q (w 0x4861038553011e 0x27b422683fb0ead 0x8ac329857b0ba2 0x5643318207078e) (w 0x47c4dc811d0242 0x23c1ba836b06de 0xdac1b783750882 0x1a9c3344121811e)) (q (w 0x81e090863f023a 0x81c1fa842911f9 0x4bc047831b062e 0x48431f811d0cd2) (w 0x1a6c331412f89f2 0x26343e9820789be 0xc5c18e8589025e 0x47c4dc841715ae)))))))) (q (q (q (q (q (q (q (w 0xdbc1b581210c7e 0x2452097c08f06ea 0x4bc327805f040e 0x48431f841715ae) (w 0x26e418b831d023a 0xdd41b5836f023e 0x47c20c411d811e 0xb643e04121823a)) (q (w 0x24da097c4290036 0x4bc61942078a36 0xc6c18b8247025f 0x47c4dc80030c9e) (w 0x23c1ba836b06de 0xa321d4c11d0e1e 0x56c17586610522 0x131c5798b4b0186))) (q (q (w 0x146c4468ccf1486 0xc32785710672 0x47c4dc811d0e1e 0x23c1ba836b06de) (w 0xb6c5f9878a87f7 0xb2621b842f0592 0x22c421483f513ce 0x2e44323844b09f2)) (q (w 0x15c41d183fb0cc6 0xc327831b062e 0xdac1b7811f1372 0x474387808f06ea) (w 0xfd416a89e687f7 0xc6c22588b10852 0x47c4dc80030c9e 0x1c3c1ba836b06de)))) (q (q (q (w 0xc5c5c88647023a 0x2f440b64441811e 0x178413c81f3066a 0x1984066876101a2) (w 0x152c2b984071402 0x11042a6856f0a92 0xc743318b910c8e 0xc327831b062e)) (q (w 0xdac1b7811f1372 0x474387808f06ea 0x11fc077431d8c7e 0x26e45c9816a880f) (w 0xdd41b5836f023e 0xa443308653011e 0xc7420386610472 0x18fc1d4866907f6))) (q (q (w 0xdac1b7811f1372 0x48423f808f06ea 0xc1c402828e8243 0x1ac10e880702b6) (w 0x19a20b5c1210472 0x315c330816b025e 0xc327831b062e 0xdac1b7811f1372)) (q (w 0x474387808f06ea 0x10a4524412f8242 0x6c62983f502d7 0x194c090831b062e) (w 0x1c3c001864f025e 0xdbc08f89b9023a 0x6e047837506d6 0x137426a817909d9))))) (q (q (q (q (w 0xf5c5b483fe823b 0x4be2a584028243 0xd142b184250031 0x29c44a9431d892a) (w 0x125454581510b6a 0x97c15c84b886eb 0x15641f08c1c8573 0x98c12f859707ea)) (q (w 0xf8c15d43a982b2 0x2b441d443fb953a 0x15f40e181890a5e 0x176a220c6bf0afe) (w 0x16a42d2852b088e 0x136425784ad0752 0x20cc387817f09ba 0x5340a884950882))) (q (q (w 0xea60a4829b04be 0x110635f8b9f0d45 0x12860a8870f02fe 0x4fa256c581180d) (w 0x17ac2ff860d157a 0x9c06680c70bbe 0x64407680eb008e 0x9e10e806b100e)) (q (w 0xe9c58482db0b21 0x2b8416488b0895f 0xb2627c85711196 0xc32276c0b30bc5) (w 0xc36248875512d2 0x15660678a5f0be9 0x1786248875513fd 0x332a2f1c0b116b9)))) (q (q (q (w 0x18fe06286398cce 0x1d2a323cc6d0515 0x2f94390464d913e 0x298c64a464f882a) (w 0x3ac01080cd0922 0x1cdc066864f0e86 0x3022010c4150e42 0x193e38186c718da)) (q (w 0x216463340218042 0x6ac11085d90cc3 0x33420b82970d8e 0x1762331c4150e42) (w 0x2984390468198ce 0x1a9e03687a68d47 0x5d4331805d0d45 0x105c36382650d02))) (q (q (w 0x138c14b8bdf082a 0x198a340c67d0e92 0x1e34329806d02f6 0x2f7c0a3867d0d02) (w 0x1d7c3a484e3052e 0x8439f864f019a 0x51c0a084150e42 0x863a486f10292)) (q (w 0x1054327cc570e41 0x1b72331c6dd0e92 0x1b1c3fd80c3103a 0x198c381825f04ca) (w 0x158c2b7894484cb 0x53407c84970e96 0x194c34c867f173e 0x212c134878d07d6)))))) (q (q (q (q (q (w 0x323438182390526 0x1cb436384bd0672 0x1b7420a8721082e 0xfae5f2870281f3) (w 0x191c1f5466382fe 0x98c12e86530cc6 0x1c8405780bd017e 0x2984381425d882a)) (q (w 0xfae035829304c7 0xfac134823904c5 0x1b7403584150e42 0x3e607c873f04ba) (w 0x1cfa12ec431090d 0xb5434c42639392 0x191e10e8ad487d7 0x3e2331c6c118f1))) (q (q (w 0x1d24378802104ca 0x2dc16685d48043 0x2c1c34c40f98d32 0x175616787ec84cb) (w 0x27c2340c4530809 0x3e401046a381ae 0x2bc0a48c748043 0x3e413286f081f3)) (q (w 0x210207cc0af024e 0xc7c20882658666 0x1ad61ef84130e5a 0x104c35a8b1d0e59) (w 0x2b62ad80ac8d6b 0x11e030804701d5 0x3e435a8b1f1309 0x182a07cc4130e5a)))) (q (q (q (w 0xf1c22686b580d6 0x1ae627087c30dba 0x1c0c3788b0b0db9 0x1a8c06f81510296) (w 0x36449d47078186 0x1c1e38380f88eab 0x2e8c3788a4709b1 0x102c061814909c2)) (q (w 0x1c1c39f849501f2 0x1ae461a81808f0b 0x37c24a872d07be 0x102c383873f0f0a) (w 0x252a07cc41301f2 0x60607c86dd07ee 0x60435cc4130e59 0x25408280988303))) (q (q (w 0x66e0cd81b68e0f 0x1c1c0cf819509b1 0x1cfc13284110336 0x265424784910cfa) (w 0xc7c1ef8127094e 0x1db434c41958e5a 0x6520cfc6f10337 0xda41c783890d46)) (q (w 0xec39b84130662 0x65613187368077 0xee07c803b0301 0x121454b860f1525) (w 0x281c1ac8355090e 0x3ac04e85fa84c7 0x1c6c192826301da 0x1cfc0ca849112d6))))) (q (q (q (q (w 0x277c30542638e6e 0x2462132c35506a6 0x5e40cf81470eaa 0xfdc093827104c6) (w 0x604209872d030a 0x338c34c419f81f2 0xcc658f872c84c7 0x3164329805b0cf9)) (q (w 0xcc44c280af017a 0x74c0e5831480b7 0xd6420e84868663 0x3141ed80eb0aaa) (w 0xe2631885eb046a 0x24fc00383dd0f85 0x18645ba8311122e 0xc8419283310712))) (q (q (w 0x17844b58a070e36 0x16c39f81950922 0xfdc0938263028e 0xec39b84130e5a) (w 0x67c38180f90302 0xee0308856800f 0x193a02dc2db12bd 0x13e439b40f9800e)) (q (w 0x16343f686f10292 0x1b74001874b024e 0x15240a489348303 0x49c3f685910de2) (w 0xc3a5818107d6 0x52437841818dba 0x49c47e8b7f0e6e 0xd542fa8962833f)))) (q (q (q (w 0x2c8c067827b0096 0x249c5574263819a 0x184401d85eb0c0e 0xc9413182f116ea) (w 0xbc43938bb684c7 0x153c13b827901a2 0x65425384bd0aa2 0xb5413140d18e6e)) (q (w 0x1d8419a8b2a832b 0x28542c984030ae6 0x141c28280d1032a 0x49c12381490e6e) (w 0x6040cf8961019a 0xc3a580f90dba 0x1bc401080070e42 0x1c84001874b0baa))) (q (q (w 0x3460938021000e 0x18443038c63176d 0x9dc17882ed04f2 0x2f435e40f9819a) (w 0x1d2a0c0c2910d8e 0x1c390800309f2 0x7cc4dd41958042 0x49c0c583130552)) (q (w 0x62e19880d1043a 0xc5418881ef1375 0x1bc4167822f0662 0x1cdc0c586dd0292) (w 0x1c84001874b032a 0x62e0688021000e 0x15340c583eb0b21 0x1c39080030e96))))))) (q (q (q (q (q (q (w 0xfac3a5418b8042 0x8400387210006 0x1f2434c4195862a 0x8be10e86dc833f) (w 0x31b432980f1083d 0x5040a38b730302 0xc44175822f0522 0x1bc40ca869905aa)) (q (w 0x344381818b14a6 0x1c84001874b024e 0xc9a003c021000e 0x125432d402186f6) (w 0x3c62398ad081a3 0xe601c80a50631 0x1ec01b83930975 0x1a0c5ce88f080f7))) (q (q (w 0xafc2c4868f0f9a 0x60620986e2814b 0x15c40c5c7cd1161 0x334386876a832b) (w 0x12f437785d10af6 0x98e0ac86e8845f 0x1b7a117c6ef045e 0x101406180cd0ffe)) (q (w 0x1bcc09681590e1a 0x2944618844d135a 0x1b8c37785d10d42 0x1a8461d412d882a) (w 0x11f464c8ab685b7 0x56437482db135a 0x1bbc20a86e30ba2 0x1b7a096c12d0dce)))) (q (q (q (w 0x8bc37142db860e 0xc1c618422f882a 0x2cb21bdc5d1135a 0x142c17f8a511862) (w 0x1b7c1bd87710de6 0x1a842b2812d045e 0x4b637785d10b5a 0x4b4378822b04c5)) (q (w 0x1054371412d8dde 0x2184562412d825a 0x9d2117c40b0cd6 0x2406042638d52) (w 0x4b60968c8e86f7 0xe2610e87c90d09 0x13f446f81c712d5 0xf76119846a87b7))) (q (q (w 0x14fa10cc2190a8d 0x2b421343eb878e 0xfbc568847301e6 0x23fa056c3df07e6) (w 0x1b24035881904ca 0x3ce20986e507be 0x5d41da847b0a6d 0x125420484d909aa)) (q (w 0x2ac213426589c2 0xde41f2883c883f 0x189c0dd8ccd0486 0x18428c85df09ae) (w 0x12641af853f00ce 0x514199809b078e 0x2b425984f714ca 0x35c1ef8411068a))))) (q (q (q (q (w 0x19a420986e504ca 0x138424a8aeb174a 0x37c20840ad81e6 0x19c03085e481e7) (w 0x9dc3038bb68487 0x33416d426584f2 0xd9c10d89f685b7 0x288c3f585470056)) (q (w 0x13e44b5896f1402 0x20e437243e58922 0x129e20986e488d7 0xd6c1b080450685) (w 0x90406c828a8a0b 0x16364ea86848a0f 0x18d21bdc01106f5 0x39c64e89f3120e))) (q (q (w 0x3cc36f86850c3e 0xd841ad80670666 0xd6e20986e507be 0x25c04c82bf0c35) (w 0x1a842ed83ab0706 0xeac04a40978b5a 0x3d40808c210c23 0x1ba41a2883d0f42)) (q (w 0x30401980971742 0x26c36f80f3130a 0x19cc48386ef064e 0x10d430486290bca) (w 0x1a403383550852 0x1044ec89d700ba 0x3b424384850d92 0x1a8444880e7193a)))) (q (q (q (w 0x104c372841507be 0xf1c342835b063e 0xc4a04bc4130dca 0xbcc3988af90392) (w 0xd564ec89708137 0x1a140588c9d0bca 0x25c34480eb00c2 0x205a1adc4130dca)) (q (w 0x2744ec85e50092 0x25c1ad80e316b2 0x261230dc4130dca 0x10a42f2804913a6) (w 0x104c372848312e2 0x2bc05a861b0c9f 0x25c1ad80e3013a 0x8dc24d40978d0a))) (q (q (w 0x8de2b889431196 0x8dc37784491309 0xd74240831f064e 0x241c02489d706be) (w 0x179403080eb0c9e 0x187c1aa86290c66 0x2bc34280b1016a 0xde420986e507ee)) (q (w 0x90c0764049812e 0xde420986e513b2 0x90c4b84237812e 0x1b94076823706b7) (w 0xd5211bc0490826 0x104c372809706f2 0xd3c1bd89848937 0x11241b480ad0652)))))) (q (q (q (q (q (w 0x26140b586ee8c37 0xdec37383290c36 0xda4374834f1742 0x1f4105416b8666) (w 0x219c2f8827d05d6 0x275c21486170706 0x1f0c40186ef08ae 0x5bc37385db0592)) (q (w 0x5ac25e80ad02f2 0x31436f861f01e6 0x126c30480e70186 0x1b240768061046e) (w 0x1b942d683df1122 0x25c1bc84150826 0x12634280490112 0x121c21489871329))) (q (q (w 0x1a41e480ed015e 0x104c37280490ce6 0x104c1e386e48093 0x1b94024844d090a) (w 0x119c2e740498826 0x226197898480fb 0x25e024847b0de1 0x172c55282090f9d)) (q (w 0x334c656416b8af6 0x14fc17f83a50dbe 0xafc2d484f70a22 0x10a435082eb0622) (w 0x106c1e3857b06f2 0x69a0b7c6ef0f86 0x285c45484d30072 0x1044571837b0a6a)))) (q (q (q (w 0x261405780e70186 0x16ac4be84f1063e 0x14fc2a284f7041e 0x1b240b785cf0a32) (w 0x1f0c305805d00d6 0xfdc350847f078e 0xda404b842907be 0x124378857b06f2)) (q (w 0x174c372812d0dde 0x1bc435086ef02d6 0x11ac04b84290092 0x3741a340398826) (w 0x5be1fb877481bb 0x78c04a81010131 0x13dc07a85ab05c6 0xf4c29f820f084e))) (q (q (w 0xe5c1d288ad107a 0x182c339805d02de 0x15ec1e387c3079a 0x10d421684330dde) (w 0x12437883df0dca 0xe42148097082a 0x173a01cc4130d0a 0x146c24640978812)) (q (w 0x5be104853681eb 0x12c2105c0b909d9 0x7640ff42378732 0xabe0d181ff855e) (w 0xd1e05c802303f1 0x153c4b3439990d2 0x27821e4c40507fe 0xe521d7c85f075e))))) (q (q (q (q (w 0x2c4203bc32b00ee 0xa0c2f743cd816e 0xa3a141c23904d2 0x5f445284278412) (w 0x11ae06c885e88cf 0x136426b828f0762 0xf8c2b182b70022 0xa0a246c4950472)) (q (w 0xaec159848d017a 0x8e424a83e30ac6 0xaee05e826c8507 0x70c0a684b503ca) (w 0x5c11c849502fa 0x170c0b7448d8506 0x284053828f0ac6 0x135c26c83b10472))) (q (q (w 0x9b2050c495091a 0x29e0a684b503ca 0x29c0e1846b08cd 0x136426b83b10142) (w 0x4400b8283091a 0xc5a050c239092a 0x544141c4b71076 0x135c26a817f0632)) (q (w 0x11ae08a80a1092a 0xa0c246c1510035 0x29c1f684b68507 0x170c17f8563029a) (w 0x15c233828f10c2 0x1254141817f09b2 0x11ac08a80a10472 0x12540508282814f)))) (q (q (q (w 0xd2c59340a1811e 0x28624a80a70142 0x143c28582ff0b0d 0x224a053c36d056e) (w 0x4560a8800f065a 0x184c59d83d70805 0xf0c1de86270c5a 0x2cf440d802b0042)) (q (w 0x1b3a1f6c21d0b0a 0x35418c44678b0a 0x2e7c147805708d7 0x126e11c8151029a) (w 0x3dc08581110831 0xecc106822701aa 0x103c02b885f06e2 0x8e40df8303051e))) (q (q (w 0x133426484e109be 0xdd423540f78142 0x98402b885f06d2 0x137c11c8287051e) (w 0x23c07b87d5099a 0x27a4341410b8142 0xbac187821d0db6 0xafc07b87d50216)) (q (w 0x3de050808f09c2 0x9c418889e90149 0x29600186db0932 0x1841ec83971631) (w 0x1a2442f85930b22 0x15c09780eb0806 0xc2c14788810186 0xc36d80a505d6))))))))) (q (q (q (q (q (q (q (q (w 0x8e424a821d0db2 0x132419984e109be 0x3372052c0a1099a 0x39c201868900c2) (w 0xbac14780c301d6 0x91c36d83130f92 0xfb400183330472 0x133419984e10932)) (q (w 0x126a052c0a50142 0x42e050808f099a 0x42c113c95104d9 0x3dc05286d900d6) (w 0x28427084df0472 0x14a40e68382814b 0x18142a0813f03ee 0x18b431584f70c6e))) (q (q (w 0xef401084b90c4e 0x2cf440d81270056 0x119c10e831f100e 0x12f424c80a50d9e) (w 0xccc2708247092a 0x126c25c40a58142 0x108c1c8800e81ef 0x3da085c0890b6a)) (q (w 0xa3c18e8329014e 0x42c18c80d9153a 0xd141ef878f0ac6 0x125426680a50696) (w 0x296050808f0472 0xfd4224847b0b0d 0x29e21283df0652 0x109405384790031)))) (q (q (q (w 0x36454e83fb0822 0x8e41ef8563014a 0xe4453840a7892a 0x5442da826d0b32) (w 0x17040b740f78112 0x104426e828f076a 0x3da085c0e102fe 0x2f405340f7817e)) (q (w 0x158c08580f7023e 0x29411c849507be 0x534170826c814f 0x6240be842681ef) (w 0x29404782390386 0x26455f83148217 0x17342ee84890916 0x2b44183852b08fa))) (q (q (w 0x7640f180730972 0x9b42c382bf03ca 0x1094085814d01ee 0x137c11c8a9d07f6) (w 0x4400580a109c2 0x2e24a8833017a 0xacc0e188d50311 0x2e06a800a80e7)) (q (w 0x14da0f1c583112d 0x2732181c58706e2 0x5fc26e83030b02 0x79415c85b5062e) (w 0x6d40dc814d04da 0x2940478239092a 0x36c18b42b98016 0x27bc1b683f506ea))))) (q (q (q (q (w 0x2c047810b0b0e 0x137c24a82390ac6 0x36c1b743178142 0x14dc136828f02a2) (w 0xc5c0df82b3056e 0x29404784dd03c6 0x125411c85630016 0xacc246826c856f)) (q (w 0xadc265817f0312 0x2c05280a10572 0xade24a82390ac6 0x2b444dc844907e9) (w 0xc0c481c30a5e 0xadc2be857f01ee 0x158c05380a5011e 0x1b3215bc4950472))) (q (q (w 0x6240e187650a5e 0x15f42bf80f70752 0x2940478239092a 0x28426f80a70e3a) (w 0xdb41ba844081ef 0x70c265852d0b0e 0x137c052808f0312 0x128413643178142)) (q (w 0x3dc15c83170566 0x2c05084df056e 0x3de24a82390ac6 0x3dc426807304d1) (w 0x23c11c84950ac6 0x1d9465f4073814a 0x23c12f82e7022a 0x36c18d40f787c2)))) (q (q (q (w 0x14bc07b826d02a2 0x62408581c311aa 0x2940478239092a 0x1a5207bc0730016) (w 0x1b6408ac21d0f92 0x62605084df09c2 0x6243a383a90ec9 0x28426f84950e3a)) (q (w 0x1b6a0c4c0a7014a 0xef43f94027804e 0x8444dd425f95be 0x97c3e489e9196a) (w 0x85410d89ba84bf 0x97c34187c913d2 0x2c342ca8591083a 0x13dc20c847f004e))) (q (q (w 0x126413684b9057e 0xa7c1238495097a 0x97e001832906f2 0x97c159c8110d9d) (w 0x174138828f02b6 0x13840a88393007a 0xc6c2da80a709be 0x1cc00582390bfa)) (q (w 0x2841948495011e 0xade0a68aa884bf 0xae629b82ff0bf9 0x23c11c817f09ba) (w 0x3dc0df8369014a 0xc5e24a8329056e 0xf412f805d1009 0x234c1c98189173e)))))) (q (q (q (q (q (w 0xc5c18d81510b6a 0x23c11c807301ee 0x125419482b70016 0x8e40df82b8807b) (w 0x36c0854073811e 0xdac0bf84dd00e6 0x294047803d017e 0xca415b83690016)) (q (w 0x12b40b7403d892a 0x67c3a54073802a 0x1b74001821d0217 0x9c38f41898e42) (w 0xaca013c18911de 0x1ac04f860902e2 0x9c00186cf162e 0x23bc5ad85b30aee))) (q (q (w 0x1f5411340278312 0x29411c82490752 0x1ac053871d011e 0x137c27086d9043a) (w 0x23bc3a3409f8142 0x14ac0138749013e 0xbac1048073072e 0x91c25e849904e2)) (q (w 0xfc01e84e10472 0x12540bf84dd0a32 0x28426f80a7014a 0x52013c2390bfa) (w 0x3da039c52b095a 0xdd4136850d05be 0x6c05f81510b6a 0x8e424a803d004e)))) (q (q (q (w 0x2e00580a109be 0x122453c83071131 0xa32013c445072a 0xf7c20885c5053a) (w 0x137444a80270832 0x125425c803502fe 0x545688a990016 0x17f2013c01b01b6)) (q (w 0x143c0e182ff047e 0x125426e852d004e 0x23c00d801502fe 0xd656884b2804f) (w 0x31540a287bd0385 0x1dea01ec4e114ca 0x2c568803d053a 0x23c20b817f00ae))) (q (q (w 0x28a201ec01b004e 0x129456880d11496 0xd2c005803d0832 0x9e00d802700ae) (w 0x2b4401a8a5d01a1 0x28a201ec4df092a 0xa3a04fc393071e 0xdfc3c540a19672)) (q (w 0xc54188859503de 0x1bba052ca4112c2 0x30da053c6e7127a 0x49207bc5570b06) (w 0x123c201833306a6 0x49625484a30a9e 0xf520a8c2e90621 0x4c00680170006))))) (q (q (q (q (w 0x340a886c2801b 0x12c2ac400d85d6 0x2c8c5f2827b0d12 0x2edc13c4013819a) (w 0x174c0b5401784ee 0x62624788b282a3 0xb4c18781cb0b21 0x232c1bf8118833f)) (q (w 0x1114366411990b6 0x15c1a84227887e 0x21608880848493 0xf0212fc0bf0e09) (w 0x155c0f142b38ba2 0xade19a868083c7 0x1cba15cc0b318f5 0x3417f42df85e2))) (q (q (w 0x440048026801b 0xdb41b484950c7a 0x3e007801a85d3 0x2c24257843b1195) (w 0x184c32083670ae2 0xc660da88d0862f 0xc762b9841b0b25 0x2bba1a8c1c70945)) (q (w 0xdae0dc81bf0a6a 0xdbe00880d91155 0xa8e15182a104ed 0x1b6a1b8c39f1409) (w 0x7ec26343758006 0x841ae437f83e6 0x327c436402186be 0x1c7a1c7c519098a)))) (q (q (q (w 0xa4c60643918826 0xc4c0e483108727 0x138424a87e68753 0xebe1d78896876b) (w 0xf062c084750b95 0x331a1eac22b0e79 0x121c229844f0866 0x33021f6c3c70f86)) (q (w 0x17942f683fb95da 0x8e4145441d8bea 0x10963608b348847 0xbcc3ce865519a5) (w 0x10fe1cc8c46884f 0x121a220c4270d2d 0x18bc1a1890910b6 0x181c306860f0c2e))) (q (q (w 0xa9c13a89af02da 0x7243ce8b2105ba 0x24bc04d80c9087e 0x2be417989170f76) (w 0x1f7204dc4bd084e 0xb144d7878b1612 0x1e74497809b0ae2 0x2be43dd81c905e6)) (q (w 0x26c21386908137 0x39c65780ec8137 0xd9c484825c82db 0x72653b8453089e) (w 0x10dc16a86310705 0x24b4253425d885e 0x1bbc09686ed0f0e 0x7ec42a84a2854f))))))) (q (q (q (q (q (q (w 0x22c418785490ae6 0x87450e839d146e 0x1f3427c87f30d56 0xd4c1ff42a7854e) (w 0xd0e02486e2861f 0xd4e19086ab06c1 0x1b9a1cec3351321 0x1aec3c542a7854e)) (q (w 0xbb417888030862 0x119e41c8486887f 0x2a62245c2d50a05 0x3aa1d6c3ad0816) (w 0x114c4ed448d8486 0xf1c233812c8937 0xc42096c4170dca 0x1e044db44678f9a))) (q (q (w 0x128634287cd1962 0x4645448b5b0f15 0x2f1c5ca851903d6 0x20940ca86e7158e) (w 0x56437783a30ae2 0x128437741198de2 0x46436486f102b2 0x1bba08cc6f10686)) (q (w 0x1dec08c41958b1a 0xc40a7434382f2 0x29d411181db00e2 0x15c6398145034a) (w 0x1c60bc8a9909c2 0x1bc0a7c75f0ce5 0x53a250c3430186 0x30c0bc81a30446)))) (q (q (q (w 0x1284641414f8686 0x53e1a1814f009a 0x1e1c09284f90ddd 0x49609686ed0dc6) (w 0x49428380e1023d 0x53c09381430186 0xd0c03886e702f2 0x173a038c6a10232)) (q (w 0x70c44b852d081e 0x2ee42ad855f047e 0x464350807105fe 0x29e2038c34302f2) (w 0x200c372411f81aa 0xa840e889ba829f 0x21d4045831303f6 0xf2c034821f14de))) (q (q (w 0xe4209814e80d3 0x151c0e688b48117 0x53e10d84fd062a 0x19cc6108145034d) (w 0x1cc537823f18e2 0xba431e8519009e 0x1a8424a8ac709c2 0x74608c81790116)) (q (w 0x14fc0d383b911d1 0x1b8428c804f00a6 0x5e42af87590c7a 0x49c092421f8446) (w 0x13c14781a705b6 0x1b8c31e86e100ae 0x1a4339821f0446 0x74437384f90b5a))))) (q (q (q (q (w 0x1bb43c386ef04e2 0x4640bc808b025a 0x1b408f866885d3 0x123c2518127034e) (w 0x2a9c111821f05d2 0x22c3c386ef09f2 0x1b9c034867302f2 0x9c408c85ad03a2)) (q (w 0x28ea08fc12d0dda 0x267c03e847f077a 0xc940ef844d16d2 0x4b42d68a01014e) (w 0x1f637786e709f2 0x1f42a7848f14f9 0xbfc638828f0186 0x1e1c350811f01ee))) (q (q (w 0x4640bc808b0dc6 0x29e0e8812d0dda 0x267c279847f15bd 0xccc08e81e30a32) (w 0x106c16a844d09e2 0x112c45884010806 0xbfc2a4854f093a 0x834043885e81ef)) (q (w 0x78c40584c900ae 0x1f424780f6810f 0xa3c0618125010e 0x22c3c386ef0dc6) (w 0x1b9c034867302f2 0x1bb413885ad03a2 0x1c405381a1025a 0x1f608c86a105fe)))) (q (q (q (w 0x70c040852d0419 0x156c2af823f075e 0x22c35082ff00fa 0x16b4034867302f2) (w 0x29c0d082710232 0xbec233406980e2 0x150410a81b30c46 0x1c60e285ad0a32)) (q (w 0x173c2e4846f0bb9 0x13e4592806900e2 0x1e1c37781d10dce 0x464045812d0dda) (w 0x15bc0c5406984e2 0x1bbc0e886e700d2 0x22c09686ed0f0e 0x1ff2034c119060e))) (q (q (w 0x1b22038c1c31016 0x1e1c37780690712 0xa9a03ec12d0dda 0x1f403486c9015a) (w 0x1f609f87f480d3 0xbd40e58abb0a49 0x15c423387c905de 0x1ee4586842f086e)) (q (w 0x1a4374868505aa 0x1243c386ef0dc6 0x121a040c12d0dda 0x21e21a82d5014a) (w 0x1b9437180391005 0xd7c1218aec814b 0x1bbc40183c70862 0x2940018339124e)))))) (q (q (q (q (q (w 0x4b437686e50f86 0x3332053c0690dd2 0xf9403380611972 0x106c51d40ad86be) (w 0x3dc11b80ac81ef 0x29c23f8081124e 0x216c3c386ef0836 0x1bb401c86e30672)) (q (w 0xe603486e9025a 0x1d72056c44702a1 0x165410a85491446 0xd9207bc3150b26) (w 0x8543c583a70ca2 0x15041e18b428233 0x162c51181190a8e 0x60208cc5490ae6))) (q (q (w 0x26ec1bf811d8e1a 0x1bbc520896104e2 0x1bc4053844d015a 0x1a437486a10102) (w 0x18a436b411f8072 0x47c189821510d6 0x3dc08c858f09fe 0x1bbc520896108fe)) (q (w 0xe437486a1015a 0x1bc4053844d023a 0x131a01cc0690102 0xc4c056c1ed03e2) (w 0x104c05340f786fe 0xb6c1c789368233 0x1d343ab854f0186 0x1b8c03486e90672)))) (q (q (q (w 0x46404086f10072 0x29c04086f108de 0x1a63c381948073 0x642040c2f10bd1) (w 0x862012c0250056 0x306c2d440a78a02 0x1bb41fb80688233 0x1a63728453025a)) (q (w 0x1a144ea844f010d 0x1bb41fb87870dde 0x29403486e5025a 0x2960f388c880d3) (w 0x1b7c374840700d1 0x1e1a08ec0390dc6 0x53c37340498092 0x8d449280f9076a))) (q (q (w 0xab436485f51636 0x1a2401d82df00d6 0x1b7c06680e701d6 0xf0c51d40f98072) (w 0x4bc2a38b4f0802 0x140410d854b0ae6 0x3bc07c411f904a 0x1a423f86e3023a)) (q (w 0x1a604580390dbe 0x1bba00bc235002d 0x4b437680690092 0x1243e681228093) (w 0xe603480390dbe 0x20b2024c3b31135 0x2f44d040698702 0x3e60628a0c8117))))) (q (q (q (q (w 0x17d208ec5e5162d 0x16042e541259336 0x230c546826e825b 0x53e34f8038827f) (w 0x7f20a8c23507b9 0x7d429381671086 0xb1c4a0418185f2 0x38406c801a8317)) (q (w 0x68606a801a832b 0x1c62012c02502bd 0xc38a41b38006 0x78e001871683a3) (w 0x1bda0f3c3f301a1 0x1c0420b81ed90f2 0x1bd40f3814902b2 0x12545f680d083cf))) (q (q (w 0x54e0a981f189be 0x1a1a0fac2590e05 0x2d2436541fd8f92 0x1e4c3814219852e) (w 0xf1c10c8799043f 0x137c20a86f502b2 0x8d620b86f68433 0x15c08642198432)) (q (w 0x8640fa8700846f 0x125411a827f0a32 0x7d620a86f509be 0x2aca153c9fd0b29) (w 0xd41f783e9083e 0xb3c15384f70966 0xa0410c87010072 0x125413f85b90b7a)))) (q (q (q (w 0xb6e11a81f509be 0x2fdc25a81e503e1 0x7d45f582db0292 0x137c24a856903ce) (w 0xa9a0f2c4150432 0x13dc3808039059e 0x1cc15a83c083cf 0x5412c8703186e)) (q (w 0x64c44a8bd70762 0x12cc25a8329028a 0x79451a879b03ce 0x1c0435284150dea) (w 0x8d413f85190432 0x1bd2039c4df092a 0x2d2411a4193882a 0x1b3a039c0730d96))) (q (q (w 0x1f6425241e59692 0xa0401e801883cf 0x125441983030b02 0x2c0a981b9036a) (w 0x11d42b4812c807b 0x218401383070ef6 0x5fc517834900ae 0x54c0da803d0036)) (q (w 0x125413f800b03ce 0x172a01ec41509be 0x2d2436d412d8ad2 0x3440a58abf101a) (w 0xf4196800b0072 0x414096877c82a7 0x54c04c80950206 0x202c17f82250ac2)))))))) (q (q (q (q (q (q (w 0x13640db817d00e2 0x52c017841510be 0x338451480d10a1e 0x12541b4809f065a) (w 0x24047847f09be 0x137c24a87e9007a 0xeb4117402f807a 0xa540bc8a9903ce)) (q (w 0x79401ec4df092a 0x1054005802f02b2 0x5642ec402f80e6 0x15343f2409f8e2a) (w 0x8743e4868c8207 0x4b620b872a820b 0xe20a9c4170e29 0x2c368806b04a6))) (q (q (w 0xf40178073082e 0x102c0f3402f80e6 0xa1c01ec55f0dc2 0x5e414a8c0b0b7e) (w 0xa32039c4e311d6 0x5e414a8287007a 0x2b5404f403d89c6 0xfc40eb8c3c813f)) (q (w 0x176404f8c6704ce 0x7fc20b820f011e 0x14644758295011e 0x157c2ab816f06d2) (w 0xf410488610dc2 0x1054271802f00e6 0x6ac0268b78813f 0x5e4047809f15ba)))) (q (q (q (w 0x2184370855f1506 0x138c039803d0412 0x20c401e4073852a 0xf456e846a807b) (w 0x138c0bc8295011e 0x1cc3ca8ac500ae 0xf6271829502f2 0x1ce37c848b0d0d)) (q (w 0x27e37b8701005e 0x27a0b7cb3b0391 0x2fd410f409f807a 0xf41e384e302b2) (w 0x5fe4eb860082fb 0x1bdc04f817d0325 0x7f201ec417007a 0xf4365809f843a))) (q (q (w 0x105402f86f482fb 0xf4017817d0e02 0x64e16983a682fb 0x1f22081c10304a1) (w 0x24b439a41b7843a 0x5644a441b9901e 0xa4c0dcc0390372 0x2dda0ebc02f02fa)) (q (w 0x2cc07241e7873a 0x4dc1e381e7018e 0x39650f842b09f2 0x38c12182b70c69) (w 0x5bc07341e78166 0x3940f384f9026e 0x1b6c50f8a3f0856 0x1b4c072c6cf011a))))) (q (q (q (q (w 0xe401e802f03ae 0x72209bc17d0526 0x105409b416d82da 0x1b6c2458682826f) (w 0x91c20a81b882df 0x91c07241b9805e 0xbc0dc86d3082a 0x5540b740e5807a)) (q (w 0x55604786d31946 0x8e4448882f1115 0x39401c815502df 0xf40178137082a) (w 0x5bc36840e582fa 0xe41e6868c826f 0xbc391817d026e 0xf420b80e50da2))) (q (q (w 0x55620a8714826f 0xe4450872b02b2 0x1c8c36881370526 0xf40be841701ca) (w 0x13c329402f805e 0x39618e8086807b 0x1eba09bc23d0575 0x174075416f859e)) (q (w 0xb3c3db81ad02fb 0x33412381590e96 0xf6018803c8373 0x6a40d681d90375) (w 0x9bc11d823d007a 0x6e401c88c704d6 0x138c003802f0ad2 0x6ee16787b6807b)))) (q (q (q (w 0x9e40ad817d034d 0x564116874b0376 0x33401e879b0072 0xbc00386dd09c6) (w 0xf61f984150e42 0x1c840ddcc57005d 0x1f7a01ec03d082a 0x17c08541d7889e)) (q (w 0x2caa085c185043a 0x28f42188a5f15ce 0x8b43a58a1f056e 0xe40ac872d019a) (w 0x1b74271879b082e 0x34439b802f0216 0x1c82085c007007a 0x2212085c10b082a))) (q (q (w 0x315c36e41598186 0x79e20a8721005e 0xe42ec84eb0fad 0x159c003803d0372) (w 0x1c8420b810b0ad2 0xf60f3802f082a 0x3441948a71027d 0x3aa068c495096a)) (q (w 0x2cc06686a90086 0x297c17881850172 0x12f411680cd04f2 0xbc06680e7005e) (w 0x3460a480d08087 0x27040e48bb5074d 0x9a2085c6bb005e 0x2fd45f583190abe)))))) (q (w 0x32aa0dcc29709c6 0x6e43608bf7057e 0x39c07580af00c2 0x42c34b8297005e) (w 0x138c021803917ea 0x10e01e802f019a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979533911),(3,17047003262),(5,127008962437301),(6,1148522920622260345),(7,981897982155833478),(9,47832917008412),(10,119860593524871),(11,88859811125186252303917062),(12,119860593524883),(13,9798992004),(15,32987295203333),(16,1459221259547115524),(18,255036504203215198506912636946),(19,631419243951217368773113823364),(23,16711999542),(26,8707908163813708087502),(27,13221855373),(28,1474612),(29,450567),(30,139654688727166),(33,9187518973138468347991),(35,319495),(36,15436669071),(39,1044962122310688903),(45,68725651120157),(47,139103523110999),(49,26391030841351),(52,68727664648261),(56,77077359874610465344946338),(57,1026920778988003382),(59,8707854109071897665669),(61,8560320669084906791044),(62,722988116472100183356878151684),(64,1751934893556162604),(66,1013423728363749521),(67,563003285775695901),(68,1031445275376517253),(69,1135006621899997308),(70,1139537711398051893),(71,163),(73,7674566190327542120583),(75,9408965508355027689662),(77,572013234279079976),(79,100063947178025),(80,9150440845105727586454),(82,15905955972),(83,68724845813801),(84,18135842856281024290144260),(85,100067639189659),(86,56629546852399),(103,47832917008403),(104,623997043992432376836869497001),(105,5639193238710747512046143391571986),(110,999917328870793351),(114,4612122919823280144413),(119,567510184340676663),(120,1031446924644434117),(121,999917328870719671),(122,69825901084710),(123,6912786479),(124,255033179546539802133392449540),(126,8781695141208057888974),(127,8120967255),(129,563009331076177940),(130,123153691705385),(132,1035883996099551272),(138,136347831435305),(139,990910125454401606),(140,626468995062080377695061254313),(141,16913375373),(142,314463973687381225799082360836),(143,4649142509310625292310),(144,563009333156831302),(145,69827377463351),(146,15717548459156403866714118),(150,138555176222816),(151,67625804152854),(152,55528558764037),(153,136347495342121),(154,486444291670253573),(155,103366241058963),(156,10773132750418941878276),(157,54979138486301),(158,10773348927599102173188),(159,8560320677882342318244),(167,1148555906038005812),(168,2029371555881054167044),(169,136903559741526),(170,136904230830166),(171,1548329),(172,10133872669),(175,31131979875570177766735876),(180,60480052191239),(181,9445881522747390787746),(182,563003285574066196),(183,68723168157716),(184,10847144912193109417990),(190,1122326),(191,572010485365964853),(192,572013781216280623),(193,1035923583082487942),(195,572016533216993321),(196,1071983716048068679),(197,68725651234869),(198,88255274414892394825711620),(201,1842040971165384750),(202,118209782145156),(205,1144014921807151157),(206,222105509937181),(207,68727664525357),(208,100615448477828),(215,162179911401478),(216,3689614556259667820550),(217,1139537163924217958),(219,8388943901),(221,136904700518441),(222,4228309033),(225,102266259734690),(228,224308761469015),(232,1139533865389334624),(235,53332421566486),(239,454915245249576964),(240,3006815),(241,1139536064412590180),(242,75264155698214693625405526),(246,123157517148214),(252,30240126828564),(255,105016045478050),(258,8191183131675536392342),(259,69825901379671),(261,216057591799814),(265,217707195015209),(267,8388976681),(275,1117016417478754424),(276,1148557009912176828),(277,69825901371479),(283,8191250689517230866567),(289,26642366473),(290,1121499673590669476),(292,15436669079),(302,572025878394552349),(303,1044961019980849285),(305,2068956826090948387987620001529860),(306,118478493705750165850341382),(314,33539064520742),(318,222105442828317),(321,70126147164347283568476294),(332,123706333397032),(337,33539064520726),(338,47832447172637),(342,247723270219153414),(343,472950223541155074972583215240),(344,1153060607929049209),(345,77078356174431381488050338),(347,53332153065494),(348,3557064723),(356,69827377799197),(366,37478951172067865758367772),(367,3691372566),(370,16912982196),(379,69826370822199),(383,1148522920622260386),(384,140200551743650),(386,633902378470018916152197423266),(390,56631627317295),(391,423386199232225349),(395,314474552452529775990838607918),(396,16912982191),(397,950348591616016516),(398,68725852823612),(408,892973),(419,30240126607365),(422,1153058409375260853),(423,126457663250566),(424,486444291670286381),(425,68726255362056),(426,1783495277937262621),(429,4685909895565073858569),(435,224306412503116),(437,631424986385772040807891001506),(439,69521425950599287018021011),(440,69827377619015),(441,4021845121114304888878),(442,756672915240050728),(443,77380661294731186580938902),(445,12080816263),(449,27113021500),(451,125351036887080),(453,1044961022799651021),(456,138553565610070),(457,1121496924677128340),(460,3691421701),(465,8523538511),(467,224854020571180),(468,507949),(469,123159329734855),(475,16040902799),(477,1031425481885761669),(480,140754602909886),(482,60479918317645),(484,88859848194340626935234600),(487,77379554490089513927573649),(490,9298194910891219886167),(493,69825901404205),(501,7382859873),(502,53332152868893),(508,77078356174386844823765047),(509,15054326642931585875997),(510,572013783363862551),(515,1013379192303837239),(526,240186664562079689445535170564),(529,828762948898177174),(530,1823988087601127430),(531,69825498374173),(543,4612122917074501099575),(544,1134976933408022583),(560,12913288357382778961998),(561,9408956494009484279928),(562,117653515968533),(581,68726255525917),(582,26642399250),(585,224307217989731),(587,15436906723),(589,6510272591),(616,68727664451629),(621,8560329651540653170743),(629,9999933495),(631,222109872152620),(632,6375989316),(633,68727664918605),(634,13221224527),(642,12027736550504988786756),(643,968375087236694163),(644,37480722248663321169739820),(649,138554371768524),(650,130307430383788),(651,138554371571884),(655,1351721),(664,140204511453359),(665,9445881521090136301623),(666,131407076245678),(673,486432743375577096),(686,124809335308436),(715,1139547059999326328),(719,636377653311096785366513262761),(720,27112489013),(725,9335169523762027266236),(739,47834124582919),(746,68723168157732),(751,213856219611140),(752,6913040431),(753,5838708755),(754,218254266122244),(755,1237012),(756,213858904293420),(757,222652312633348),(758,224851335888900),(761,3252501),(762,1918587496001439842308),(763,3350805),(764,3252503),(765,3173083187703512612868),(766,1040435979809603719),(768,27113021493),(770,3350821),(772,3252519),(773,999917328869752840),(776,554658800159247563837660037256),(777,213861052039244),(778,217707194990636),(780,222105241501740),(782,191870819483724),(783,69825498669085),(784,47283026960404),(786,30829748429675369062522886),(789,3318085),(791,3318087),(792,222657145061452),(794,217709342736460),(796,247723270219120646),(797,3318109),(799,247723270219161606),(803,7382769705),(804,137997098721340),(806,1144052852273717277),(810,69825498570814),(811,3285357),(812,140204712927273),(814,963850593599782998),(816,76471347307691621823561750),(817,247720521440075782),(818,38085258954455229361668140),(819,222653050929158),(823,15906668685),(824,9408884439714182652111),(826,8264573720825763643398),(831,1121500773102297223),(836,180229),(841,69825901150270),(845,56631359103017),(851,70126220762169645747806343),(852,30829305680793252013326340),(855,77078356174451172697350306),(857,38388006886672702141603886),(858,999917328869752873),(859,68726255132717),(860,139652406165600),(864,222653050953734),(866,727939572700690847966047551493),(870,1117012568181407864),(885,69825901084731),(889,1153061709319733421),(894,55617339886204343890264127),(900,77075810226508334890238102),(901,8389435409),(903,1116972980930379896),(904,15053106167432971141196),(905,507921),(909,56631627628551),(920,34088551809046),(924,8389115949),(928,309514329703916443748513726508),(929,56630687752199),(930,47832446869511),(934,56631157776466),(935,136347495407669),(936,855785096552554646),(937,69827377741886),(939,56631157776406),(941,69827176489022),(943,180241),(945,7382630445),(946,1139536614974398628),(947,32988906012701),(948,3691421725),(950,100616454447133),(951,1148557009912430812),(953,60480052568134),(954,4649007398023202455628),(955,101167352160264),(956,56631560429609),(957,1148519072331514006),(958,1148519072331612310),(959,1026938374059728982),(960,5838807047),(961,1153061709319864508),(965,3320765255823988736044),(966,103366442524819),(967,896315842521899142),(968,1564720),(972,1148557009912398008),(973,1153058409375244457),(974,69825498669118),(975,950360688727212182),(976,9335052421375286984858),(977,140204712927420),(981,69827176546359),(983,32989040254996),(984,9408979025202230313134),(985,507945),(986,8523276329),(988,69827377725500),(989,8523276336),(991,274744867983368198),(992,563000534983155741),(993,794718),(994,8523620439),(995,68727664771125),(996,8389001245),(997,9298019301845659697300),(1000,1153061709319749822),(1002,1139514621721690274),(1005,14429200425),(1009,68725986951197),(1010,68727664902197),(1014,32989040255012),(1015,68726255222820),(1016,828762948898160788),(1017,7248412713),(1019,9335097462319832735908),(1020,51133398310982),(1024,1026920778988101686),(1025,794716),(1026,1237000),(1027,3221561382),(1028,8389115957),(1030,8389042224),(1033,60480052420678),(1034,391851654179504150),(1035,6510133256),(1036,6510133289),(1037,5369282601),(1038,335894),(1039,3557138452),(1040,30240126844950),(1042,8389607469),(1043,495452589698629654),(1045,47833453879334),(1049,137454121574547),(1050,69825901404247),(1051,846777897297813668),(1053,1044961022799282309),(1055,1121496924677243028),(1056,6510133316),(1057,56628540219439),(1058,563009333827764284),(1059,9482747975546707083364),(1060,1122324),(1061,1121499673590669445),(1063,1121500773102297238),(1064,9335097462319832473764),(1065,32989308690452),(1068,1220630),(1069,6241755206),(1070,1153061709319880894),(1071,117661570228358),(1073,4697759752),(1077,11954053169645695320113),(1078,1148555359906676919),(1079,3959758877),(1080,8389042193),(1081,69826370789398),(1082,491537),(1083,563000534983155732),(1084,100063947530294),(1085,68723033915421),(1086,563003283762225181),(1089,14831853648),(1090,3557007382),(1091,68726859538473),(1093,491561),(1095,1044962122512515238),(1096,335892),(1102,60480052568102),(1103,8389402653),(1104,68726255165481),(1105,47831507435527),(1107,69825901404198),(1110,6375989296),(1111,69827377872990),(1112,68727664844860),(1115,828762948696850452),(1116,9408956501156377116862),(1117,1153060608667295932),(1118,6308945939),(1119,68726255288373),(1120,69827377815646),(1121,1022420481855627428),(1123,1022418282630906004),(1125,69827377856604),(1126,60480052453414),(1131,828762948898250902),(1133,140204712927415),(1134,12349530153),(1135,69826236964912),(1136,6493974569610130817105),(1138,6778568709),(1139,76472675504764283349876816),(1141,1153058409375260841),(1143,69827377872958),(1144,138550679412790),(1145,138553900974141),(1146,1130533264211607716),(1147,9445881505701738938530),(1148,1548336),(1149,846777897163571333),(1151,6510116872),(1155,218256749289476),(1156,224306882363473),(1159,1946222597),(1163,4161200147),(1165,130307430523052),(1166,16039673904),(1167,391851654649405462),(1169,140204711878697),(1171,6912925715),(1172,69825901404230),(1174,6778789929),(1175,69822679752751),(1177,15905701968),(1187,963839046244343894),(1189,125350835830825),(1190,1117010915222388856),(1191,69827176046639),(1195,1139542110049312935),(1196,9298127387684947132540),(1200,8389361723),(1201,47832446959624),(1206,56631426277455),(1209,55531578957860),(1210,307037240588845604124800106500),(1212,77380587498732848476881044),(1215,55531914666061),(1218,120960709066900),(1220,1548350),(1223,8523849787),(1228,3691323399),(1231,77078319285482020820205758),(1233,57430728741749063760027656),(1234,90712930852872),(1240,69826370846779),(1241,16644751457),(1242,117656133484592),(1245,4648863265240792809516),(1247,3691372585),(1248,8389091383),(1249,122060220711062),(1255,238717171281338376),(1256,69827377741879),(1258,68725987065885),(1259,1824027674583752780),(1261,6510329935),(1263,14966071376),(1268,8389115933),(1276,756673463385301032),(1277,712711),(1278,819723858168487990),(1280,68726255534157),(1281,130307430326404),(1285,56628540227631),(1286,255033179546539802133392408580),(1290,68725651431484),(1293,828762947890700311),(1297,6913015887),(1298,9335178527112722612397),(1299,69827377799260),(1301,824251100920053800),(1302,815243901531111464),(1305,855785096552300583),(1307,68726724984891),(1308,3468393257657849970692),(1309,4649011904371877331020),(1310,68725987041367),(1311,8389402701),(1313,56630687973398),(1314,1126026915805282482),(1318,1787976885586771972),(1320,1148557009912316094),(1322,130307430326444),(1323,69827377815607),(1324,1040453574143393927),(1325,119859250946183),(1328,5838921736),(1331,69823015346224),(1332,69822679760918),(1336,138554371571901),(1337,7382630441),(1343,1148557009039925468),(1346,30829748465705265861550086),(1348,69826371084375),(1351,69825095983126),(1352,139654017433777),(1353,1837528577726980174),(1355,88859848212345678522023942),(1357,68727664648262),(1362,77380587633858430155210914),(1365,9335097462319832539309),(1367,10847144930335655264275),(1373,38386900045993434027507756),(1380,75566055071195379098886291),(1383,17531416839961858464342022),(1384,125908712800453),(1385,572017631654699070),(1386,7382769712),(1387,1008926177124515936),(1388,3320765255821304053764),(1391,3542193746400837730332),(1393,12685050031),(1394,55531847393350),(1398,1783478785128718412),(1400,990907379897245829),(1401,69827377815614),(1402,68726724976693),(1403,454892702644117512),(1404,8523317303),(1406,117661570228361),(1407,137454121533589),(1408,1071984270166999175),(1409,47832447131668),(1410,572025879065829424),(1412,4612176960270029504558),(1414,69827377856572),(1417,2089231806845364757556692634476548),(1418,722987208006830026910370938884),(1423,1810529),(1424,69825498636343),(1425,47833453936695),(1426,8389492795),(1432,10773132750418941878293),(1433,68723637919792),(1435,26391030702085),(1437,224855966539780),(1438,3221561380),(1440,126457663250599),(1441,4095641104608263618604),(1446,69825901289527),(1448,3320765255823988760622),(1453,8523726907),(1455,8523210793),(1458,13429788191944442880044),(1459,11073355817),(1460,68726725271643),(1464,9408979015306290380975),(1466,222105577119788),(1469,1747451636101980164),(1471,68726725247029),(1472,67623992074276),(1473,222105442885678),(1474,92367365840936),(1478,633902377325933420680353079318),(1479,68726255288356),(1484,14315123785353289572356),(1486,1031427681043259561),(1487,105015642783906),(1493,77380587633858429484122274),(1495,9445881522746182525024),(1498,450607),(1501,47832447229981),(1503,1008906931979452512),(1504,69827176153135),(1509,222109872660533),(1510,69827176136751),(1514,1116993323036344440),(1516,9371990951566763212966),(1517,950363987329343654),(1521,9150598490336890331256),(1522,5838921748),(1523,9408979013657022922912),(1527,9408979025202096079020),(1528,70126220762169095992148113),(1529,69827176529967),(1530,9408979025202364457129),(1533,56631425949743),(1534,7248404528),(1535,9408915964910768808070),(1536,77078245408419437501218966),(1537,136349106503689),(1540,9187302802008508219542),(1542,828762948898046100),(1543,1135007721545826428),(1547,1153058409173942441),(1551,837764099563724943),(1554,77078356174456123116920994),(1555,32988905766917),(1557,8523669521),(1558,60480052453383),(1559,38385719305739084297986054),(1560,1153061709319626942),(1564,8560329707621518287023),(1570,1062977070777999524),(1572,9408843893572164190248),(1573,307042379224654327991964663852),(1576,572009384847597616),(1577,1220649),(1578,9408884439714383716527),(1579,5838921769),(1580,163857),(1581,1130507972356915350),(1583,238718270792957957),(1584,56628540153864),(1586,27448000561),(1587,76471347307691621823561876),(1596,222105040134173),(1599,222109872128044),(1603,137997233012798),(1604,9408979024649319809120),(1605,136900472733736),(1609,56630687752233),(1613,98966181159044),(1614,6510190621),(1616,56630687858729),(1617,1144031964371361832),(1618,69825901346903),(1620,4649079440771954163756),(1621,27112472631),(1622,4575211414528572620828),(1624,2751700997),(1625,56631627538511),(1626,3020234781),(1628,178671847522308),(1629,53332421566493),(1633,69825901322327),(1634,27112431645),(1635,405366852517552157),(1637,222105040175133),(1638,1459221260218761286),(1641,436898647113130013),(1644,224853684822022),(1650,12684615735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42e13b815104f5 0xd20a8c4df00bd 0x17440b541b98a16 0x7c65c286da83cf) (w 0x3e00c8015001d 0x1fdc61883c115ad 0x1eec09382eb007a 0x87424a81910626)) (q (w 0x15ac368805f00d6 0x1c5401c82970ad2 0x560178417082a 0xc5409382bf027d) (w 0x544035821d0322 0x105438a86d100be 0x6620b8039002a 0x2f620a8c4950b3d))) (q (q (w 0x2f4461801b02f6 0x2fc463387d5017e 0x7f6110866083eb 0x1a9c00d89890f19) (w 0x19e40fa814703fa 0x2fd401e82f30ebe 0xe400a801909c6 0x105438a80cd0d62)) (q (w 0x1c8a00ac02f082e 0xa9438a40198fde 0xbc420b802f082a 0x4b4017868d13d2) (w 0x1a2a00ac417002a 0x2abc24641f5913e 0xbc06684bd03fb 0x32ec64e86350c12)))) (q (q (q (w 0x3340dd8683056e 0x1dfa0ddc015005e 0x105400a81bb03ca 0x185412183608377) (w 0x86c10a82c30642 0x245c3dd8311198e 0xbcc1e3879d0caa 0x1a2a0f2c4db0e2e)) (q (w 0xbc20a81e509b6 0xf40dd84e3002a 0x5423f85d902a2 0x138c01c879b052e) (w 0xa5c068403d8376 0x1c5a068c4e30072 0x1c7c0a8c68b0916 0x2fd402180d1082a))) (q (q (w 0x6ec271803d0b5a 0x2c2200ac0150072 0xbac528403d8a42 0x10840074043889a) (w 0x15ec2e882290b4e 0x6ee3b4868a81a3 0x7962218449001d 0x52104c7690d19)) (q (w 0x1054345802f0ed2 0x18410582648433 0x33411680eb01ce 0x86425e8c570417) (w 0x2dea00ac015005e 0xa5c01c402f8c26 0x87e1a08c2e8433 0x1b6a040c2ed0101))))) (q (q (q (q (w 0x11f4624422593f2 0x8d647d8038845f 0xc4418980ad04f9 0xe41668620815b) (w 0x1a7408b80af0f1e 0xd2c1fb83330852 0x27e41ba42538d06 0x5436c82530d9e)) (q (w 0xb3405b862084a7 0x94e129880284b3 0xbac36e89d70159 0x18fc36580a1060e) (w 0x1e3c07b80e700b2 0x10a44c2840b015e 0x1a740308359090e 0xccc12986d50aca))) (q (q (w 0x1a0c12c8039193a 0x205c18f83750d9e 0x1f0c19988410666 0x1644fc880280b3) (w 0x185430481fc80b3 0x5420c847f023e 0xbb436780cd097a 0x1b42050c2f105e6)) (q (w 0xf5c4b68407087e 0xce452184050a9e 0x1b3c06680a10daa 0x12043e340a185e6) (w 0x21c09784050176 0x11407380050bee 0x28f407589091676 0x60658001077e)))) (q (q (q (w 0xbac33f84eb0d95 0x1b3c5c28a2d0622 0xe4c36540458072 0xe2056c0c3019a) (w 0x21f402240bb909e 0x1b6c20a8b850d06 0x3de11e8038808b 0x1a0c11281f10f81)) (q (w 0x420e411f8db6 0x2c405a8487193a 0x47c01c80ad01ce 0x105436782250d06) (w 0xe2000c6db008a 0x253c2a240459096 0x314418940ad8a46 0x7f605b881e823f))) (q (q (w 0xc543f281c71701 0xd82112c2cb0662 0xe2034c0690786 0x99c01c41418282) (w 0x94e1358038847b 0xe212cc7510071 0xa4c01c426584d2 0x9a6136803884cf)) (q (w 0x302135c26f0071 0x2f401c40c1848e 0x9861308038817b 0xe205fc0bf0071) (w 0xa4401c4147828e 0x8e611c803884db 0xe2137c24705c5 0x96c01c425784ae)))))) (q (q (q (q (q (w 0x8ee11d803884b7 0xe20a4c1490071 0x91c14e414d829a 0x9fe12382e484f3) (w 0xe2140c2e10071 0x91401c4291906e 0xa4e6068038848b 0x2aa14bc83f0071)) (q (w 0xd3401c40ab848e 0xa963e58038853b 0xe2153c7d50071 0x235c01c42b5860a) (w 0xb0e46380388577 0xe216dc9790071 0x19fc01c42e192ae 0xb96357803885c7))) (q (q (w 0xe2174c7f10071 0x2bc401c42f98f1e 0xc0e1238ae285f7 0xe2182cb9d0071) (w 0x2aac01c4325984a 0x236123808c865b 0xe21a0cc670071 0x97c01c43438eee)) (q (w 0xace159803884bf 0x326a1a4cbab0071 0x1e3401c434d848e 0x2e005803886b3) (w 0xdea141c2830071 0xeec01c4247848e 0xdee211803886cb 0xe209fc13f0071)))) (q (q (q (w 0x22c01c4137826e 0x1eec497819c8073 0x4a412a408b85e6 0x36c06a865c8253) (w 0x36e05c8c5e81ab 0x1e2c033832311fd 0x8b448b82f7141a 0x146c2db845108ae)) (q (w 0x146c0c08ad50436 0x158a0cec22d05e6 0x12da17bc5830476 0xb140c943238586) (w 0xb3405b81028327 0x72e0e5835086ff 0x164a1a8c3910e55 0xe261678571128e))) (q (q (w 0x29ca1c7c0811731 0x21721c8c3c70a36 0xa421c9c5d1060e 0x114c072439d854e) (w 0x1b440f886830906 0x111c0e840e58d9e 0xebe21a8694875b 0x1d1a1d9c2cf0205)) (q (w 0xb6434a43b5822a 0xcfc40983fe8773 0x3b219fc4530a3a 0x2dc34a43bb80ca) (w 0xf064428694877f 0x17a072c0e50db5 0xbac18882cd064a 0xc36c869d14a2))))) (q (q (q (q (w 0xc9459086dc864b 0x99c15943258d96 0x8a413782e48797 0x8bc0da81bf0892) (w 0xdd436c8a510f62 0x1b3c183869d0b12 0x1b6c21a80e4837f 0x540df40e588fe)) (q (w 0x1b3c2c483750db2 0x249c65c886a837f 0x2c36a8c2d0672 0x22c429d801f0da6) (w 0x15d451b82ab086e 0x85418889bb12c2 0x9c413c83150436 0x7e16a84130d9e))) (q (q (w 0x8e412c83651455 0xaa4458887b0da6 0x85418889bb0aea 0xb5400f83150436) (w 0x1b6c2d6830704e2 0x1ee200fc68311b6 0x7c36e83a304ba 0xc442b280a10d96)) (q (w 0x7c420986cf06ea 0x104c36780030d06 0xfdc0728682803f 0x28600f86d10006) (w 0x121c043839b13a9 0x7c421a85930ae6 0x162400f86d10d06 0x25d427a83f4810f)))) (q (q (q (w 0x19c03080e7015e 0x11344e1860b0186 0x1642148433085a 0xf7c1e388030f86) (w 0x1a0c04380a10d9e 0x1b6200fc01f0da2 0xa6202cc01f082a 0x6fc1924087803e)) (q (w 0x1b3c00f86d90002 0x328c04386d100b2 0x1a0c04386d100b2 0x21c224822e810f) (w 0x1b741158c8a8143 0x5436a80590d9e 0x8ba072c01f0db2 0x394050876f0a16))) (q (q (w 0x17c043801f0db2 0x322a02cc0590d9e 0x7c36c80590002 0x93c0e785408003) (w 0x2b3a00fc2cb0436 0x53412240598096 0x99c15d82a70386 0x21e1de853e80bf)) (q (w 0xf3a045c6670115 0x216416d40a188da 0x9dc2a884a3024e 0x334399874905e6) (w 0x245c04540e58006 0x1a2c045c2f30076 0x13dc072814d8e42 0x105c22388bb0f46))))))) (q (q (q (q (q (q (w 0x9ec02382ac81cb 0xbcc06687bb042a 0x53400187490d2a 0x39607285d70ba6) (w 0x2f9a0a6caf90e91 0x53443a867b0222 0xafc0018447082e 0x314333414d81ca)) (q (w 0x7ac01d8cab055a 0x534356868b054e 0xf02062c0e5057e 0x6ec20b80e5819a) (w 0x6ec062414d818a 0x169a062c14d0006 0x1c3a0a6c5a51236 0x244000806f00da))) (q (q (w 0xa1a048c20f043a 0xbd455d41bf855e 0x2bcc46084f316b6 0x73e2b888250a36) (w 0x17fa0f8c3050001 0x103414742298102 0x135c5ff84d8845f 0x5407a8718849f)) (q (w 0x241c1aa40f585e6 0x3b40738c9d00ce 0x6ee0dd86f484bb 0x1c6428d86470001) (w 0x24741c9426f802a 0x1c84000821d078e 0x79a137c15304de 0x3d439086ad08de)))) (q (q (q (w 0x400a871902c6 0x9de223826f0dea 0xf1c18980430909 0x58c07a8721043a) (w 0x1bd400080150e32 0x10e13b871504de 0x34400a83030f61 0x3462e88c3114a2)) (q (w 0x1ab418484471549 0x3d62bd80d10ba2 0x3d4137c8030e29 0x3441848aa50852) (w 0x3462e8857b0d5a 0x79428c89330edd 0x15ec61880f58b92 0x305c0628715078e))) (q (q (w 0x86415986f50ba2 0x9de02180d10d5a 0xc241a483f10681 0x1744068821904ee) (w 0x34602186ad0af6 0x9be214841704dd 0x13dc20b83eb0e29 0x1c8428d826f0b46)) (q (w 0x9de00a871901a2 0x1c64068875b0e41 0x9dc2b782eb002a 0x5cc0cb839c84ef) (w 0x8644758239050e 0x115c2198b50832f 0x15dc2bc880315aa 0x7ac3d582f30b6e))))) (q (q (q (q (w 0x65c37a851b054e 0x34439086ad04ee 0x1c5400a87190d16 0x169a0f5c043082e) (w 0x1c8428d826f190e 0x7ac00a871901a2 0x9dc0cb86f505e6 0x10c06887210d5a)) (q (w 0x2ec02280d4832f 0x7ae17582f30dea 0x68617181a10175 0x1140a0826f973e) (w 0x11635686f5048a 0x8642728149027d 0x6041b983ea84ef 0x1e744d886550a9a))) (q (q (w 0x1c640f5851b0b66 0x11413b8717002a 0x1c5402180d10e42 0xaea022c1970bae) (w 0x1c8457c86f501aa 0x1bd20c0c2bf0432 0x6020cbc29715f2 0x33940224181828e)) (q (w 0x6fa0f5c0d10e42 0x1bd40b9826f005a 0x6040cb825b03d6 0x11415f8281054e) (w 0x1c8402186ad0432 0x179c604402d81a2 0x1c5a0c0c0b7008b 0x6b40ad84e5113a)))) (q (q (q (w 0x5438c851b0346 0x19dc0c082231092 0x2dc15f86ad10ea 0x1ab40c081dd052a) (w 0x1c84021868b0376 0x4620c0c02d01a2 0x1ab402241198a1a 0xb40ce86f508ca)) (q (w 0x34400a87190e42 0x311408c40458086 0x1394022850d028a 0x5fa021c0430302) (w 0xf1c47383eb09f6 0x10c38b8b1f0a36 0x5438c80d10e42 0xb60a9802d0302))) (q (q (w 0x2021c1ad0001 0x6a400040458292 0xccc0ad881481a3 0x46606684d509ae) (w 0x52623c847315ad 0xc440fe81ef0151 0x3b407383150082 0x221a020c0b7059a)) (q (w 0xc34541539952 0x65e00186f48303 0x6762388477001d 0x3520d4c8f50b51) (w 0x11a40a440d581be 0x6b600a87b08293 0xdba050c1110141 0x544cf41bb87ce)))))) (q (q (q (q (q (w 0x7760478282837f 0x22e20e0c1c106d5 0x148c01e41eb802a 0x7f62b88bcc807b) (w 0x1c6a12dc4ff10d5 0x88c000426f8922 0x50e0a180008447 0x20a0c1410001)) (q (w 0x1384000427789ca 0xa5614a80008507 0x2110c2210001 0x1b4000406f80de) (w 0x51e0a3800080db 0x2136c26d0001 0x5d4000417382e6 0x5ee0bd800082eb))) (q (q (w 0x20bcc1790001 0x52c0004145828a 0x6660cc80008297 0x20bbc1770001) (w 0x69400042198432 0x68e0d18000834b 0x20d5c1ab0001 0x6140c14001834e)) (q (w 0x69e0c2829a8307 0x9e214cc18509d1 0x11ec4e14185830a 0xa6e02284b684f3) (w 0x21da154c17909b1 0x1ac1a142ab859e 0x51400042af84ce 0x88c03780988567)))) (q (q (q (w 0x309c020409980ea 0x7aa020c0b7059a 0x1e2a0f5c3090a5a 0x10c422b8481015a) (w 0x300c43140ad8ae2 0xc165f182e58cf6 0xc9639d833905c9 0x17b41a0c62d0041)) (q (w 0xfc07680b50162 0x314c1fa83e30636 0x1ac19c86bf0932 0xca4209871d0e76) (w 0x1dc34a8417088a 0xfe1e88417088a 0x105c01f850b0769 0xfc192871c807f))) (q (q (w 0x95201fc4170826 0x49c02282cf077e 0x1bfc136828880ef 0x39c2af80c3019a) (w 0xb54057831105d6 0x41c15e8c1e8513 0x28c37f8111173e 0x3041a6827f17ca)) (q (w 0x19ec03c86950512 0x1574057803318b2 0x1dc25c88f50abe 0x104c01f871d0d7e) (w 0x105c3a384450652 0x90c48786948067 0xd9c31a80c71676 0x32941bc845b08b2))))) (q (q (q (q (w 0x29fc3a4851b104e 0xce418283950066 0xca4209871d0e76 0xce1b68417088a) (w 0x2bd417381f10dfd 0x1de3a3829f05da 0x1dc3c58b43010d 0x1f24188821b042a)) (q (w 0x1de3a3869505aa 0x1da03cc51d010d 0x1a5416a8595085e 0xef466640778e8e) (w 0x90c2f686350c5a 0x1da043c06700c2 0x13dc285850f082e 0xfc39d83790066))) (q (q (w 0x2f541464033882e 0x21c433d403f82ee 0x217c0288053012a 0xa0c24a83690552) (w 0x2a443cf807080a7 0x217c02b8c390332 0x5e4154805301fa 0x143c3a380e50dfe)) (q (w 0xa6c25b850b0236 0xda414180350716 0x104c24a871d0d7e 0xca420b803306da) (w 0x49c3b283b4806b 0xd4035821d0322 0xce20b8033092a 0xa0c24a814b1075)))) (q (q (q (w 0x14e0fb8624806b 0x8fc14681730385 0x6a02bc70905fe 0x1df43bd824102ee) (w 0x28e1be8a3a80ef 0x30628d8c4b11bd 0x3f628d86fd0d25 0x7e2083c04505d1)) (q (w 0x214a014c02b0052 0xe7c2004199858e 0x199429f41f78806 0xa0c44740a7814e) (w 0x2e7c12c41f982f2 0x1ac40a38141177e 0x96605e801a847f 0x2efc12282bb054d))) (q (q (w 0xa5a122c6b1047e 0x8fe11f8245017e 0x174402b83f10de5 0x221406180fd0e5a) (w 0x1c9419c86b10d1a 0xfd211fc23f002a 0x1124195817317b6 0x17441838baf035a)) (q (w 0x12ec2ce855c835b 0x9dc41d832f0ada 0x6b611f81ac848b 0x20d4391814b0489) (w 0x1c9411f81ad0e5a 0x2efc07e414b802a 0x2efc03b40fd8672 0x3f439641ad8296)))))))) (q (q (q (q (q (q (q (w 0x54392814b035a 0xa1c0ff81a481fb 0x1405980a88297 0x2a614a80fc800b) (w 0x270a07ec1430001 0x14400041a5869e 0x1cf46498700835b 0xf5c06d8a38847f)) (q (w 0x12d206dc74d0aa6 0xa420a2c50d028a 0x51c12942458282 0x5dc03681a28513) (w 0xaa62f585a0853f 0x9b40bb80e106f5 0x9b4140824481c3 0x9140f8814c848b))) (q (q (w 0x37c1bb414d856a 0x53215ac47b060e 0x536136808f0af6 0x139a15dcc6506cd) (w 0x6ae0d181ab008a 0x1dca15ec9170551 0xe14284878b073e 0x173c28c853f0ec6)) (q (w 0x113417582ed05e2 0x207c07c42c78836 0xb9e0e58b7481f3 0x1a5a174c3150622) (w 0xd1c47f43058082 0x86c58940298052 0xc4418a87af05da 0xc6e1cc8bb5045a)))) (q (q (q (w 0xa9a192c1f708bd 0x654143823502e6 0x9b41228709001a 0x7fc0d1432b8472) (w 0xb7c1564285850a 0xd1e06687430687 0x340388561045d 0x223c62a8495028a)) (q (w 0x2c020a2c1790506 0x14640c4422f8a5a 0x6261e2885b12fe 0x179215cc49f0571) (w 0x11821a6c609155e 0x7861d2852903c2 0x150429f820f11c1 0x20c110820c86ab))) (q (q (w 0x20e29681750612 0x5d630a89070559 0x18a106c38d14e1 0x177415a406382ca) (w 0xad62858a7e82cb 0xef41af83a114e5 0x150c053436b80d6 0x7cc4438b14814f)) (q (w 0x18140c98b3703f6 0xc540e4816d05a6 0x10020b6c21d0626 0x1fcc5fe85950146) (w 0x2094280854b0ae6 0x258a051c21d05a6 0x42a032c065166e 0x8740518065037a))))) (q (q (q (q (w 0x2cc15440a3819a 0x30c2e780e705d6 0xccc29f89c30a32 0x19c030885b070a) (w 0x2d92085c3df0c16 0x191424883310cae 0x32b421e8a2300f2 0x1f0c226841b0216)) (q (w 0x1bec1e388030082 0x6f62bd85890dee 0x22b4320821b0101 0x42c15e8cad087a) (w 0x121c20d87690076 0xa42bd85890f86 0x3e40734081878e 0x82207cc22d1416))) (q (q (w 0x2060de847b0102 0x6ac24782570ac5 0x16ac3ba82e11446 0x14fc10784f7070a) (w 0xf1c2b2851915aa 0x1dd2085c41b0852 0x13dc248807912fe 0xa0451285ab0df2)) (q (w 0x17408585cf0602 0x10a420d844d0c16 0x1bec1e388030f86 0xfdc2d685650dee) (w 0x2042bd808f07be 0x216c25f82748217 0x14fc6698cad05ba 0x8542d584f700f2)))) (q (q (q (w 0xc441d48313057e 0x121c214841b058e 0x15ec2c485650f86 0x241c00b4079878e) (w 0x2dd430a85eb0c12 0xbc42e785190ec6 0x186200bc2eb05da 0xea42f5821504c6)) (q (w 0x5c48b83110626 0x1e4305806100ce 0x1e62bd83df078e 0xccc1ab88051385) (w 0x42c04080788357 0x20623d85650bba 0x14643b181750d19 0xbac17682f10b9e))) (q (q (w 0x1a320dec47b0af6 0xc4c2f582151996 0x18403381bd122e 0x6f623d83df0c16) (w 0x131c34682730559 0x173c28c816903f7 0x11ec2bd82eb05e2 0x32431c868c82d3)) (q (w 0xea41898731042a 0x6f40d58169122e 0x20439280c988f6 0x2062b285dd0216) (w 0x5a6036806f0035 0x200c08589fd0e01 0x2dd400285ea8217 0x146456a801f0616)))))) (q (q (q (q (q (w 0xaf45da82eb0b9a 0x7e3e1844d045a 0x288c19b84911999 0xe145ba87750c56) (w 0x173428c853f0ec6 0x113420d85ad05d6 0xb141b1843c837b 0x192c30a8ccb08c2)) (q (w 0x90c2f582150c86 0x245c18883130752 0x1843e1841b0b5a 0x18ac666425780ce) (w 0x1dd45ba84f9073e 0x146451f88250a7e 0x172c2e6873d0ade 0x1e412b82eb037a))) (q (q (w 0x184033810b003e 0x1f0c20d844d0c16 0xfdc2d68803078e 0x19d203cc08107be) (w 0x42e3058067120e 0x185408581ab03f5 0x17342b78519104a 0xf7c17582ed0b96)) (q (w 0x1cac01d8bb508f6 0x42e37b87250192 0x1cac08589e90d19 0x1bdc39280810192) (w 0x82437b407980f2 0x69412381168103 0xccc1d881e50193 0xf7c06f80f310da)))) (q (q (q (w 0x1e4047832b0af6 0x11ec03c856502ca 0x6ae020868c8217 0x15940b2808f0656) (w 0x3e203cc10b00f2 0x3e61cc87af0582 0x1565a080550821 0x65411c826d0511)) (q (w 0x1e620980788217 0x6f60248237069d 0xafc09380450031 0x2f407b835904a6) (w 0xccc17c81168033 0x5c15e4117811e 0x5e01483c70076 0x12f400b80410d0d))) (q (q (w 0x5e04080790af6 0x26ec00288b10361 0x85403080670ade 0xc54112860b037e) (w 0xf1c40482cf05d6 0x1e41ef85ad0e02 0xec00f4005802e 0x7e2b285dd0052)) (q (w 0xa60df8649071d 0x1600b801f0009 0x71440482eb0051 0x5bc05c81eb11ee) (w 0x1bdc39585d5059e 0x5c2ee8079000a 0x3a002c08f0aca 0x291405587a10372))))) (q (q (q (q (w 0x5e24a857b03ca 0x6a002c4130009 0x1044147834b0482 0x59200fc179032a) (w 0x3a014c5650b12 0x280c28889851592 0xc4400d82bf0b56 0x104417582ff0696)) (q (w 0xf7c2b28195003e 0x79403c81450af6 0xae42ef4081811e 0x146432084f10a7e) (w 0x184436843d0eea 0x1f0c30581890836 0x7434783c71006 0xf7c2d6876d0102))) (q (q (w 0x5142bd83f702f2 0x2060478079000a 0x5e4040876d0d19 0x15940b2800500f2) (w 0xa40024081800a 0x83c02e81a28053 0x2041a280f28157 0x1403c83df0052)) (q (w 0x8540f040058826 0x1f0c1e385470a7e 0x40404a40299006 0xbec00d40818132) (w 0x104427880d7063e 0x106c1c281170eea 0x200c3e180290852 0x1425e85ad07ee)))) (q (q (q (w 0xa603c83df14b2 0x2ed404cc63f0559 0x1bdc34680d78076 0x2fc08540298052) (w 0x384283837b0036 0xa2080c17904da 0x1e400281010826 0xd3c52d810e800b)) (q (w 0x2082014c0490492 0x10943334079920e 0x2562085c03b0203 0xe41498253028e) (w 0x43e070826d0472 0x141ef83c70d69 0x1ac4e78890822f 0x1a340858c78828b))) (q (q (w 0x45e08b80050dee 0x2cdc04e80470bf5 0x87444880eb100e 0x1408b806b04e2) (w 0x2612002c41307ee 0x11ec002411795a2 0x7cc0af8a84800b 0xc4c59b82a1039a)) (q (w 0x8744458807167a 0x19c400b415f9122 0x137200bc283092a 0x16f4147855f0812) (w 0x7e0bc801f032a 0xc0c1b685150b55 0x14d40e08029036a 0x15ec43683b1060e))))))) (q (q (q (q (q (q (w 0x1bc11180fc82cb 0x7c26484cf00e2 0x21b40b281790106 0x1da437f80f3060e) (w 0x21d433d857b08fe 0x1a5423d816b059a 0x5640644083811e 0x12143ba839f072e)) (q (w 0xfdc34a83c708f6 0x20c23d80170e92 0x184200bc3df0e92 0x242d5836d014a) (w 0xc0c110802902d2 0x14d40e081bb034a 0xec418380df0092 0x7a004c57b10da))) (q (q (w 0x3cc1838009006a 0x11ec0b58083002e 0xb3423f88750cf6 0x23c3a483df0d2a) (w 0x240bf87c28013 0x10a434a8433085a 0xa0c25a4009882a 0x241d78746802f)) (q (w 0x7e13b856c8013 0x3c2004c4150011 0x4cc004402988f2 0x20e23d81ea8013) (w 0x1ca2004c4150011 0x105400480c98826 0x3c616b81288013 0x6a079c02b064d)))) (q (q (q (w 0x3f61ef8a59006a 0x2639480091005 0xbfa094c08f0385 0x23c1534133811e) (w 0x5960478b9e82b3 0xd220b5c08f0795 0x23c180416f811e 0x65604781fe8313)) (q (w 0x79a038c08f00e1 0x23c02f41b1811e 0x6e6047828480bf 0x15a0a5c08f0295) (w 0x104c0044057811e 0x23e28681888013 0x1c92004c4150011 0x116c45741bb8826))) (q (q (w 0x10bc34a41bf8a42 0x116c30e84388383 0xce4652885b0836 0x23439d871d0456) (w 0x1d24004871d0e8e 0x7361c287e48387 0x7320f0c6310c01 0x7040f041cd8ae2)) (q (w 0x6fc3a481c3039a 0x2438e87490386 0x1d3c3b386948383 0xce428d84c10aa2) (w 0x1d243a3808d0e76 0x1ee40e1c0090e3a 0x70a0e0c1c10e92 0x171a0e0c1c10772))))) (q (q (q (q (w 0xd9c0598cd90486 0xf1c15b8aed17ca 0x70e2278431019a 0x1bfa0e6ccd901cd) (w 0x396004871d01ca 0x5a0f2c85b1959 0xebc4014017892a 0x1c74046874703cf)) (q (w 0xfea046c73b0012 0x3b403382431676 0x2dc4428433018e 0x113c22981e480cf) (w 0xce41e38067090a 0x79640180090e3a 0xd7c1b380610399 0x73619c8a3d056e))) (q (q (w 0xd9c1218cd901d9 0x121451e845315da 0x28fc0e680cb018e 0x2438e83c703ca) (w 0x394644808d811a 0xa0c26b41e58382 0x201a0f5c49502f2 0x7e410e81851466)) (q (w 0x214086807f10be 0x2443a867b0222 0xc1c0f28747059e 0x1ca40e0846f01ca) (w 0x13e41d9410d811a 0xfd418f8844830b 0x14ac1138185015e 0xa3c62d856110da)))) (q (q (q (w 0x1ccc45084f902f2 0x30c183846f021a 0x23439481c10782 0x7943a382cf01ca) (w 0xcc366410d8e76 0x4440428c010b02 0xc1c1e080c308de 0xce417281c101ca)) (q (w 0x2408684bd0e3a 0x1a52019c08d0e52 0xcc39984f906fe 0x3b2019c1e50e8e) (w 0x31c05b845506b6 0xda429a4085910a 0x1cf4115874a811b 0x1a62072c0150e3e))) (q (q (w 0x1c82086c6910456 0x2eec38141858712 0x1bda042c10d010a 0x1cb40e0c725169a) (w 0x54004802d010a 0x222c05440858066 0x275408641e5859a 0xcc00a8009030a)) (q (w 0x19e033880283f7 0x240168015021a 0x79404241ff8066 0x2401681ff0d1a) (w 0x61438f40858066 0x11540fd83d4830b 0x240c28033002a 0x240c2810d0c9a)))))) (q (q (q (q (q (w 0x1bda086c033002a 0x214086418583ca 0x15440d78a96821b 0x31c06583c314e6) (w 0x2eec44281e110f6 0x116c22c83390a36 0x4b400a8725194a 0x43439687150d1a)) (q (w 0x2160198009010a 0x277c1e388830361 0x4360428033078e 0x54392833907f1) (w 0xb4086868d030a 0x43604280330012 0x19c004889f0e3d 0x70c2434067821a))) (q (q (w 0x1a4406683c70eae 0xcfc56c4185802a 0x31c0658077003a 0x28fc14a81cd0186) (w 0xce41e38a3d1032 0x61434380150d22 0x1a5c01980090d16 0x19e086808500ce)) (q (w 0x21b413b808d0a25 0x1d42ad804303d2 0x6d4111814300de 0xa5402b80770efa) (w 0x30c33c888b002a 0x113413f888518b2 0x2eec37b82d9016e 0x1c54346810d025a)))) (q (q (q (w 0x19c01980850012 0x6bc03583c88087 0x2dc4fd85e301da 0x2eec00a87250672) (w 0x2438a868d0086 0xca004c0670066 0x1c7a004c009082e 0x10c43a0402d805a)) (q (w 0x185431280788067 0x7bc176803b0087 0xc543f68311038e 0x2ed402140578732) (w 0x15c16582c10076 0x2e0c18d40438732 0x2e4059803b0bd6 0x10c11680f91416))) (q (q (w 0x148422b85b08087 0x18bc1c0850480af 0x1f0c300817f08ae 0x19e1e388030f8a) (w 0x1cfc38181790335 0x5fa021c04300ce 0x200c3e183eb070a 0x10434c40678a36)) (q (w 0x1a32021c04300ce 0x10c0d540678592 0x10c10e81448087 0x1be0d9873c8087) (w 0x106203ac1810d2d 0x242b28043000a 0xcd41de881a8087 0x1e6209804280ef))))) (q (q (q (q (w 0x10603c80410d15 0xe9c1b88a93115d 0x1ee4315825b0a76 0x1f94406898f03fa) (w 0x15c426882cf1796 0x130402c84c280f3 0x216043835e80b3 0x2402080030609)) (q (w 0x182436285e4810f 0x3e6001874a811b 0x2a24121853906c1 0x18ec30a80f30876) (w 0xb3c5e581fd0c56 0x3ce27f84f90a02 0x3cc39f80170e6d 0x13e411881270276))) (q (q (w 0xaac128825509ee 0x66423f82cf0766 0x201c0f98b3281e7 0x31c04686150426) (w 0x3c458188a301d2 0x2360cc80f300d6 0x288c1038a3b0e99 0x13fc3fc85510aa6)) (q (w 0xb3c1d982ab04a2 0x11fc043808d0672 0x1a5a046c0410086 0x10404680b70006) (w 0x38c1a040098012 0x18d4526835c81c7 0x1a6034802f805e 0x2b7c19a83bd06bd)))) (q (q (q (w 0x13fc05340e986a6 0x1a401785750786 0x190a017c07700d6 0x15cc21d80e90486) (w 0x13e4458832116fe 0x1a62034c2cf117e 0x23400480b700f2 0x1bec00b86f88013)) (q (w 0x42400b838680f3 0x49c458859109ee 0xb3c12882550a9a 0x1c411182b2811b) (w 0x2bf4008802707c2 0x7e41278c550a56 0x125401a828303d6 0x234043401182f2))) (q (q (w 0xb3c43a866c804f 0x236105868680e3 0x1a4400880690d1d 0x2cc038808d07ee) (w 0x10c23f8027016e 0x4604380410012 0x10042aa8b3b0925 0xbc2b983d7063a)) (q (w 0x2cf457b824d0496 0x87405980b900d6 0x242d680111122 0x2b7a008c0870082) (w 0x13fc3fc85511446 0xce41d982ab04a2 0x2a6c56f4027859e 0x4bc18e8a150a3a))))))))) (q (q (q (q (q (q (q (q (w 0xce43ab8a43104e 0x40c27c813a805f 0x2e40714071816e 0x32c034802719b2) (w 0x249c1678071005e 0x104021847f0672 0x2332013c011010e 0x14e429e818b004a)) (q (w 0x15cc09087f909a2 0x206c1e180db1476 0x249c0138ca100ee 0x16b404380110672) (w 0x10c23f80410012 0x4652c801a8013 0x9637a80050e05 0x9e3a580050e3d))) (q (q (w 0x1cb2017c0050d31 0x1a32020c715000a 0x9bc01040438826 0x18ac2f58243067a) (w 0x1a2a034c6190c2a 0xc395402f805e 0x1de0cb870080e3 0x177c31580610041)) (q (w 0x18c2010c5ff0c06 0x327430f89d713b6 0x1cdc002871680c3 0xf405688ca810f) (w 0xf647787530f3a 0x1c62046c4310e21 0x227c01740a78376 0x2ce2208026815b)))) (q (q (q (w 0x1842fd860300f9 0x27434b8cb1196a 0x43c035889101d6 0x2cc380800b0e7a) (w 0x2438f80270932 0x26c37582dc80fb 0x24179842715f2 0x1df41b28c0e8167)) (q (w 0x1f205bc0090472 0x1d203ec35101fe 0x205cc3f7068e 0x4dc0ee817b009e) (w 0xe3428b8a7103b6 0x125414180170536 0xfdc02280b900de 0x472027c00900fa))) (q (q (w 0x9ec29082a30096 0x299c5478b23122e 0x19406682f310e6 0x20740274065843a) (w 0x286a027c07d019a 0xe418880e702ee 0x7c408382bf015e 0xfdc027807704da)) (q (w 0x1bc3bc800900fa 0xfdc02780770016 0x13e004849900fa 0x3dc09b859b1489) (w 0xea442180b280fb 0x10c179809b0626 0x2403e40b98116 0x33343158cca80fb))))) (q (q (q (q (w 0x331c456839f042a 0x106c01780cb993a 0xc40183c70f86 0x1424c80b90d72) (w 0xd9412c40b9809e 0x8e413680e1020e 0x9f41c140db8012 0x47c343821500c2)) (q (w 0x1bda071c3c7090a 0xc01280e30826 0x13c05c80db01d3 0x106c065868a8173) (w 0xc1e38803090a 0x3c604581808197 0x21d400780a10ced 0x174c15a82bf0562))) (q (q (w 0xeb407887210f46 0xc24c80cb0e2a 0x39a050c0b9009e 0x2bc0b983111436) (w 0x7c408382bf02b2 0x2e4050807704da 0x42050c009009e 0x461ef832f0052)) (q (w 0x31fa014c0950225 0x2d7c0308cb504fa 0x2563ed80a080c3 0x104c045c08b0d19) (w 0x21bc03440b9812a 0x2d7c6588725013a 0x2c209889101d6 0x2403580e9196a)))) (q (q (q (w 0x28404a80b90086 0x104c0204043809e 0x13c00180950086 0xc030868a8087) (w 0x186021804f0142 0xb441788cb102e9 0x2664189868b0542 0x1a6001821d1116)) (q (w 0x18400189230e41 0x186021804f0142 0x1c8204ac7b50141 0x18438a80950cb2) (w 0x284021804f0006 0x2c4031815e80c3 0x1bc345821d1122 0x10c03080770016))) (q (q (w 0x2402780030142 0x10c20a87468087 0x2458f82da809f 0x184057825c80c3) (w 0x16b42ed869519ca 0x36c20a86ff08fe 0x24021804f008a 0x1f44047878280c3)) (q (w 0x8040d6827880c7 0x12ac4a6870f00aa 0x261404485310b9e 0x14342ce81290312) (w 0x15ec20a804507be 0xfbc2d540558012 0x67403180550972 0x9a42af823b0eca)))))) (q (q (q (q (q (w 0x1054022813708fe 0x80401440558012 0x1441d581bd0a6a 0x2940c480970092) (w 0x6a451282790a16 0xfcc1f8894d01ba 0x15405f870f08f6 0x11fc02283df026e)) (q (w 0x13c03087490af6 0x1260048043082a 0x30040d280510051 0xdc4a683d304f2) (w 0x45c4c2808906da 0x173c1db84150086 0x19ea014c47b0312 0x21d438781a300da))) (q (q (w 0xa405e80bf04c2 0x173c2cb82e10402 0x56423d81890a62 0x11402482bf0502) (w 0x1843a4857b08fe 0x2402784150086 0x4a4117870e8053 0xd417b885100fa)) (q (w 0xa424a8283002e 0xf7c02180610e92 0x2420a8045009e 0xa602184150192) (w 0x2c01bc7bb0dfd 0x2410e83910e76 0x1460358c608093 0x8e428f815704d1)))) (q (q (q (w 0x224405780510dfe 0x9aa028c0090e76 0x56202ac009134a 0x224405780550106) (w 0x1d24028800b034e 0x13c23f821d0092 0x24014804300d6 0xa620a80430192)) (q (w 0x2c14184db0dfd 0x126004822b0e76 0xd940ac8bd50409 0x8e413681f10222) (w 0x2d3433d844d0dfe 0x2439d8c2b194a 0x1c3c2448092809f 0x11409b82db02d2))) (q (q (w 0x33940048111088e 0x1bfc01a804500f6 0x1254141832d0016 0x1fc04840518012) (w 0x2f4189807b0e1e 0xcb401a804500a2 0x19ec08884950506 0x2c37f82f30ebe)) (q (w 0x2c37f80cd0012 0x1c740248729009e 0x2402187470052 0x12601489b2806b) (w 0x33439d83391719 0x53423186ff16e2 0x1e8c2e982b502b2 0x1d240248729088e))))) (q (q (q (q (w 0x1d1c014871d006a 0x222a01ac0090086 0x11642a080c103a6 0x2c39d8ca50a36) (w 0x241d1821d0932 0x39c3df8314809f 0x26fc403869502c2 0x1c7402786ff019a)) (q (w 0x10c01a821d0052 0x13c32c8748809f 0x1d1c01a80490e52 0x5dc01c40358086) (w 0x8e40f881070296 0x2413b8219008a 0x56c02e80d08087 0xce4024c82b06be))) (q (q (w 0x4b400a873d078e 0x2413b8219008a 0xa401680430e02 0x16b40724043806a) (w 0x13e01a812d0052 0xb411f8267016d 0x10c01a80150052 0x13c3a540438012)) (q (w 0x80c0a540438086 0x8e40f881a102b2 0x2413b8219008a 0x13c3e281c0809f) (w 0x5410c827704be 0xd420b8029005a 0x17a028c0090086 0xd945df80bb05fa)))) (q (q (q (w 0x324c37b823904ce 0x5402887c50e4a 0xd420b8029005a 0x122028c0090086) (w 0x11410c8277078e 0x12600483391926 0x97c3cc804f0e05 0x2064004821904ee)) (q (w 0x10c02883390092 0x12601a8029005a 0x324c00fc219003d 0x1cb42e8816b0dee) (w 0x10c02884170092 0x2401a8029005a 0x2074004801e8093 0x17440b586fb019a))) (q (q (w 0x10c02880490e7e 0xa401a8015005a 0x83425b401f8012 0x7c2c48283002e) (w 0x42014c009008a 0x2f41294011826e 0x4414d403581ee 0x1a4424a82830052)) (q (w 0x1141e387e314ae 0x3f2008c009003e 0xa6c1c681370292 0x125414180170052) (w 0x1140088a570e4a 0x1c52008c009003e 0x4600f801103ea 0x7c00880ad0081))))))) (q (q (q (q (q (q (w 0x18c40c98caa8023 0x17d41ec81f70392 0x28fc07586890e8a 0x75c44f80e7176a) (w 0x7c021c009019a 0x1b0465540498022 0x1a345f282d50076 0x46024801f0022)) (q (w 0x9ec119833b00a5 0x1eac534891f033e 0x3342b88b4d05e6 0x13dc00b88f28093) (w 0x1484328845d16d2 0x1eac5798bc10326 0x15c4179812313a2 0x2400f80450b12))) (q (q (w 0xb540858caa809f 0x7c027802f00a3 0x5a41aa404f88fe 0x13dc08d8519026e) (w 0xa0c00b81190052 0x19b43488111092a 0x3bc066875f0b12 0x13c00f8049008a)) (q (w 0x7c028800908fe 0x13e34a80118022 0x4400f81e70e51 0x146008871d0826) (w 0x1a5201ac0090069 0x752029c31105aa 0x86c02d850101f6 0x1b043018619027a)))) (q (q (q (w 0x13c16a8be5016a 0x1d0c19c882b02ce 0x444e084990e76 0x460048051003e) (w 0x7740bd817d0001 0xe3428b813703b6 0xa0c00b80290536 0x7c2c48011092a)) (q (w 0x2402880cd008a 0x1f243dd802e8003 0x46000801f043a 0x4200bc0650145) (w 0x232a008c00118ae 0x492014c4ff086e 0x4434a404f8012 0x156301818c80a3))) (q (q (w 0x324028889f003d 0x2008c0110e3a 0x7a000c01118ae 0x4600086f710f2) (w 0x400884130de9 0x1ee4217831680a3 0x1f244788215131e 0xe8c34380290b12)) (q (w 0x14f4042405b803e 0x25845928a9b085e 0xce449389bb0aea 0x1f2410a821b13d2) (w 0x13dc59289ba80bb 0x86c10a805d00f2 0x16c34387c913d2 0x7c022847f0932))))) (q (q (q (q (w 0x4400080510012 0x44000809e8023 0x5dc45b4011803e 0xd9402280350036) (w 0x9b408380af0472 0x2ac07640518012 0x16e004826d0f92 0x2742f985f901a5)) (q (w 0x2d7c4c780eb0c2a 0x240358891042e 0x840c6405d805e 0x29c2fd8047067a) (w 0x27402e889f1962 0x24035889101d6 0x144005801f0932 0x8600480010022))) (q (q (w 0x1b04108817100a9 0x1a4418a81af1962 0x3ac3bc80c711e6 0x1ac2c488910f02) (w 0x7c24c80210012 0x400880510016 0x65414f40118012 0x1c3c19c82e5007e)) (q (w 0x7c401a83650e3a 0x8e4022826d01b6 0x437f800b0e76 0x7a000c0090022) (w 0x60088001022a 0x29c425a400b882a 0x162419182c30652 0x7a008c009003e)))) (q (q (q (w 0x420b871503ea 0x2164008400b8016 0x11409f800b019a 0x24000821904ee) (w 0x400f841703da 0x2c066881d0023 0x2340c983148017 0x44005809e8043)) (q (w 0x24157400b803e 0x600580510002 0x94a005c0090479 0x2413240118012) (w 0xfe0048268803f 0x2f2022c00904d5 0x2405f40478012 0x156004813880a3))) (q (q (w 0x8ea02ec0090471 0x24148405f8012 0x18e004829280c3 0xa72036c009052d) (w 0x2415240798012 0x1f6004815880f7 0xb7203fc009029d 0x242fa40858012)) (q (w 0x23600482e28113 0x5aa047c0090469 0x240b740918012 0x25600483588127) (w 0xe204bc0090839 0x2413340398012 0x27e0048218813b 0x9b2050c009028d)))))) (q (q (q (q (q (w 0x240a040a38012 0x29e0048244814b 0x382055c0091661 0x240b640ad8012) (w 0x2600480188163 0x1d1a00cc127007d 0x10439440b5825a 0x2e618c8182816f)) (q (w 0x6a045c08b0ded 0x6a047c095011e 0x4205dc04700a2 0x23a05ec0510142) (w 0xa340b9817700fa 0x28c02e80a702ca 0x11c06c8062817f 0x28c05680bd0036))) (q (q (w 0x2c9401e404780ba 0x26a01ec4f90e72 0x85407180b314ae 0xf1c3e1811f0436) (w 0x22e04580011296 0x1ac06f82eb1345 0x874023805d0626 0xca04dc08b008e)) (q (w 0x20944c7805705ea 0x1c7c2b8803d144e 0x28c05e80d5017e 0x26c38b87151296) (w 0xce000808b00ba 0x6c02880a10089 0x5dc05d403d812a 0xf2028c0630516)))) (q (q (q (w 0x28c0b9817700fa 0x2f45ea80be807b 0x1bfa02bc0a300ba 0x294022408b80ee) (w 0x1ccc0f18734812b 0x1f14019409b8002 0x2b604680ba8143 0x1ca400a8b4d0e49)) (q (w 0x2ce050803300e2 0x1bdc04e88dd0151 0xcc03887290166 0x2072019c0a10e56) (w 0x13c1dd40a9818e 0x14602e8050809f 0x28439180670065 0x19e20980338002))) (q (q (w 0x1bfa050c4170065 0xbcc02940b3818a 0x2a402785e480a7 0x13e3c08615150a) (w 0x31200cc2bf0031 0x2e404740a98002 0x17400a808d050e 0x2d6c02c408d813a)) (q (w 0x146c24885e107b6 0xcc054871e80b3 0x2ac076408f80ce 0x25cc2ff80550046) (w 0xb14169878b0bd2 0x2c3420d85230a42 0xbcc3a988ef1196 0x19c38b808f09f2))))) (q (q (q (q (w 0x19c37a87b50002 0xafc42c801e8047 0xa2c17580c30622 0x1c6400fc179050e) (w 0x9c4033871700b2 0x401180a300ba 0x2143608890811f 0xf6c44e804b09de)) (q (w 0xc5428d84910982 0x1c5c18982ef16be 0x4047821d00ce 0x2ec5b3803e810b) (w 0xbac04287190bfa 0x17418a82bf0626 0x19c047821d0046 0x87403389b48047))) (q (q (w 0x152011c023011e 0xae01585e90bfe 0x8c43982f307f9 0xdcc0c340678a36) (w 0x1646598cc316b6 0x146c2b2809b0bc2 0x16601183f700ce 0x19e011852115a5)) (q (w 0x189435483730269 0x12c29185510466 0x2a3c4398a6904f6 0x33c02c80cd1646) (w 0x8c1fb809b00ce 0x8c03282f30aca 0x174051801e8097 0x164037804b00ee)))) (q (q (q (w 0x57a00fc02307ee 0x1e042a085af117a 0x8c025821d0626 0x22f42f5404b803e) (w 0x13f427d84ef1576 0xa8409887810096 0x2d7c10e888b0626 0x159401183f70136)) (q (w 0x124011401f803e 0x12617987b3003e 0x12440088f11619 0x126000801f0b12) (w 0xa43dc842f0575 0x263c0df82d50f92 0x400f80230d1e 0xc2c18785468053))) (q (q (w 0x25cc2a786b30ea6 0x15c45f98b8f0946 0x12e011801f09f2 0xafc025812700c1) (w 0xa427c88cb161a 0xa6024801f0146 0xb145af81cf009d 0x87410b831505aa)) (q (w 0x8c02482710052 0x105c399401f803e 0xa6000801f0066 0xfdc01984170165) (w 0x126000801f0046 0x12405a80530dfd 0x12e019847f003e 0xbcc52b88f30621)))))))) (q (q (q (q (q (q (w 0xcc23f801f016a 0x24a410f8af2809f 0x13c37d88a7160a 0x12405a804b002a) (w 0x7c011803308fe 0x105c01b40298052 0xa410e8033003e 0x11fc05a80570053)) (q (w 0x17f2019c01f0066 0x20d439940378f22 0x8e0008023003e 0xde014805d006d) (w 0x2ec0ab89a5007d 0x1ac011873b006e 0xa402e8033043a 0x2f540284023803e))) (q (q (w 0x28c00f805d017a 0x6dc01140298052 0x28400f86950052 0x444f868e803f) (w 0x404380ef0047 0x1cdc002809b003e 0x7c00087330df2 0x40413e82e88053)) (q (w 0x12442f0826f005e 0xce00f8025003e 0x2394572809701cd 0x33419c80ef124e) (w 0xcc1fb808b0e86 0x262019c01f0052 0x124434a803b17f6 0xce01986ff0052)))) (q (q (q (w 0xde66286c117c9 0x1f2408582e713d1 0xa42488025005e 0x79c024c01f0066) (w 0x104c05b404b8066 0x12438e804b009f 0x10c0774049803e 0x15d44584043803e)) (q (w 0x27a418681cb1376 0x10c34388f10f92 0xa401985890922 0x20ca014c01f0092) (w 0xa1a019c01b00fe 0x1c84053803d0266 0x7c051805d004e 0x18c0bb8038807b))) (q (q (w 0x303c051805d0516 0x2f4023803d0006 0xe014805d0146 0x16a019c0bb0065) (w 0x2bc05d869902ee 0x28c02e80070022 0x216403d4039803e 0x5dc14582870186)) (q (w 0xc2c480390066 0x17425e8497017a 0xe00080290146 0x4cc05281b900c1) (w 0x5dc1458287009a 0x28c02e80bd0066 0xa400187490067 0x400f84bd092e))))) (q (q (q (q (w 0x7c06b802e8007 0xbe00f87030053 0x1a64066803b0685 0xbe00f8703005e) (w 0x1fbc015c02b1089 0x13e416a86b7042a 0x1bd201cc7c91382 0xa601780050052)) (q (w 0x18541e385290ec5 0x1a24176834d0cbe 0xec24d801305be 0xc92009c01f019a) (w 0x77c1ec864b16d2 0x2f943448089069a 0x7c27c80cd0076 0xc00980750d1e))) (q (q (w 0x4014802f000a 0xb7c3a280988027 0xa4066801301d6 0xaa014c6870027) (w 0x7bc40087ef164a 0x1f2416a89e90d6e 0x4c37c808b0052 0x4e000802f000a)) (q (w 0x19ec02a82290e25 0xf4c3d080810952 0x76c00e8031001e 0x280c1c68397038a) (w 0x13dc337831f14aa 0x10b42d483f5198e 0x15ec39984290866 0x296405d808300fa)))) (q (q (q (w 0x104c05b847b07be 0x1d2437f86950e8e 0x4c38e80030e76 0x2dc401801f0002) (w 0x7c009871d0826 0x3c0f3804e801f 0x3e00f80130e3a 0x3c00ec3ed0d29)) (q (w 0x1a52014c0130dfe 0xfdc06287470072 0x1bfc0148729001e 0x3e00080130e66) (w 0x7c24b80330e7d 0xafc01f40138002 0x39c1888007015e 0xa2c14382eb0186))) (q (q (w 0x4c051805d02f2 0xa600f800f0006 0x440dc804d0175 0xa400680a50016) (w 0x4c0bc828b050e 0x3c051805d0006 0x6c02681b8801b 0x28c02e80350016)) (q (w 0x5e418382868027 0x28c00687490e76 0x7c001800f00ba 0x27c04a8bee8007) (w 0x14c407a400d8002 0x3e2e8857b0612 0x1f404983f10019 0xaec010400d801e)))))) (q (q (q (q (q (w 0x6e20a8002801f 0x4a402f88f90015 0x68c10782210446 0x20ac33e815b02d2) (w 0x1c8406683390ebe 0x1cfc00380350036 0xc04f80150e06 0x884094400b803e)) (q (w 0x1140d1805f03b2 0x1a5a008c09f0022 0x5439e8743006e 0xc3808415005a) (w 0x15ec2e8800c8043 0xc00583c70042 0x1bdc2998724801b 0x105c2bd85d10e2a))) (q (q (w 0x54006812d082a 0x544005c0030016 0x200a006c0010036 0x20ac0b389c1001e) (w 0xadc24883391402 0x1a4400580cd147a 0xc00a80230916 0x2c039800d0016)) (q (w 0x2bc008400d8002 0x1fbc5f28169024e 0x56c34682d50012 0xce4385882b0cf2) (w 0x1c9439184150e2a 0x5400684170dee 0x40058003013e 0x1b400980ac8013)))) (q (q (q (w 0x27c0038051017a 0x7c001800900ba 0xc00a84970066 0x2f92001c0010012) (w 0xc38086970cc6 0xc62b894a800f 0x1e0400340098002 0x144a580690162)) (q (w 0x1c2003c0030002 0xc0038041002e 0x2c40124007803e 0x1400386f700ee) (w 0x3e2003c01f0006 0xc00f894b0162 0x252c020400b8002 0x3600f80030002))) (q (q (w 0x2c410b81530e45 0x87418982a104e2 0x7c001800d1116 0x5c343400d8002) (w 0x40438732801f 0x2c3a44011803e 0x252a005c01f0e5a 0x1c39486ff003a)) (q (w 0x4e00080030016 0xc000894b02a9 0x1c941f68690802f 0x1bea00dc0031926) (w 0x6c37b801d8d36 0xc0098015002e 0x7c4a580b68027 0xa00bc0030002))))) (q (w 0x744394401b925a 0xfdc04d801b0e56 0x2443954017802e 0x15b4423801b0e5a) (w 0x5c00a809d0532 0xc000801f0026 0x27 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,40),(2,17114521721),(3,140202766418041),(4,794679),(5,17047683296),(6,123157584257145),(7,6715177845566095040540),(8,16643817558),(9,1835132),(10,2040039),(12,97866467483685),(13,827489),(14,8486321982370728034345),(15,127),(18,819724409534857270),(19,1134976383652405334),(46,1499315),(59,963870384137904182),(60,140754200363191),(61,1135012121807306900),(69,1117010367546884150),(70,1135044008047206441),(76,30239657009158),(78,16711622839),(98,1139536065151549495),(130,123153691705385),(138,136347831435305),(219,8388943901),(332,128108541542441),(437,647209),(587,15436906723),(818,38085258954455229361668140),(1091,68726859538473),(1096,335892),(1189,125350835830825),(1328,5838921736),(1407,137454121533589),(1426,8389492795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x4394801b0e65 0x5c0068006802f 0x72003c0130016 0x4001894b0012) (w 0x260018015020a 0x2342dd8aff00f5 0x17404e80790bb2 0x5424b82990012)) (q (w 0xc0098589000e 0x57404c40078002 0x1c0c0c7869902c2 0x7c001806b043a) (w 0x1dc06280268013 0x600f8001000a 0x2400084130e39 0xfdc530808a8003))) (q (q (w 0x6001806b0002 0x2c941b58665110d 0x63c095816302ba 0x1ac10e80250322) (w 0x454001801f09f2 0x1600180010022 0xc23f81b7001d 0x60038001000a)) (q (w 0xc540c880af0031 0x874001806b1122 0x6001800100ba 0x8417000d) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h33 h36 h44 h52 h53 h56 h58 h59 h64 h78 h79 h96 h106 h108 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u120 := (R u56 Z2859 56)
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
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1159 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3491⟩,⟨Z332,Z1372,Z2437,(R Z3942 u78 78)⟩,⟨(R u79 Z752 79),(R u79 Z1595 79),(R u56 Z2768 56),Z4063⟩,⟨Z983,(R u37 Z1910 37),(R u121 Z3143 121),Z983⟩⟩,⟨⟨(R u1 Z37 1),Z1214,(R u101 Z2304 101),Z3608⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3984⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1724 36),(R u56 Z2814 56),Z4132⟩,⟨Z1033,(R u37 Z1970 37),Z3200,Z1033⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1277 121),Z2358,Z3742⟩,⟨(R (R Z506 u76 76) u78 78),(R u32 Z1501 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4013⟩,⟨Z920,Z1785,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4157⟩,⟨(R u85 Z1069 85),(R u36 Z2022 36),Z3251,(R u85 Z1069 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1326,(R Z2408 u15 15),Z3822⟩,⟨Z558,Z1544,Z2677,Z4037⟩,⟨Z944,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z2944 121),Z944⟩,⟨(R u85 Z1109 85),(R u121 (R u106 Z2096 106) 121),Z3318,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),(R u108 Z2201 108),Z3501⟩,⟨Z353,(R Z1390 u123 123),(R u108 Z2478 108),(R Z3948 u78 78)⟩,⟨(R u79 Z773 79),(R u79 Z1599 79),(R Z2778 u53 53),Z4088⟩,⟨Z1001,(R u101 Z1932 101),Z3158,Z1001⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1234 u96 96) u120 120),Z2329,Z3635⟩,⟨(R u65 Z447 65),(R u21 Z1458 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3992⟩,⟨Z894,(R u106 Z1755 106),(R Z2832 u53 53),Z4138⟩,⟨Z1039,(R Z1983 u167 167),(R Z3209 u122 122),Z1039⟩⟩,⟨⟨(R u1 Z103 1),Z1293,(R u106 Z2372 106),Z3752⟩,⟨(R u12 Z520 12),Z1510,Z2626,Z4017⟩,⟨Z924,Z1810,(R u57 Z2923 57),Z4166⟩,⟨(R u21 Z1078 21),(R u36 Z2029 36),(R Z3259 u123 123),(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R Z1337 u122 122),(R u79 Z2415 79),Z3866⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1552 u78 78) u96 96),(R (R Z2696 u100 100) u120 120),Z4043⟩,⟨Z956,(R u101 Z1889 101),(R u108 Z3097 108),Z956⟩,⟨Z1128,(R u108 (R u106 Z2145 106) 108),Z3323,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),(R Z2222 u123 123),Z3517⟩,⟨Z400,Z1422,(R u57 Z2490 57),(R Z3954 u78 78)⟩,⟨(R u79 Z812 79),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2799,Z4100⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1245 57),Z2343,Z3661⟩,⟨(R u12 Z460 12),(R u85 Z1481 85),Z2586,Z4000⟩,⟨Z899,(R Z1761 u100 100),Z2852,Z4143⟩,⟨(R u21 Z1046 21),(R u101 Z1996 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2385,Z3757⟩,⟨Z532,(R u32 Z1514 32),Z2636,Z4025⟩,⟨Z929,(R Z1815 u100 100),(R u57 Z2927 57),Z929⟩,⟨(R u21 Z1084 21),Z2052,Z3291,(R u21 Z1084 21)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1341,Z2420,Z3900⟩,⟨(R u79 Z656 79),(R u32 Z1558 32),(R u101 (R u85 Z2742 85) 101),Z4049⟩,⟨Z962,(R u101 Z1895 101),(R u57 Z3106 57),Z962⟩,⟨(R u21 Z1133 21),(R u108 (R u106 Z2156 106) 108),Z3384,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z1195 56),(R u108 (R (R Z2274 u76 76) u100 100) 108),Z3524⟩,⟨Z405,(R (R Z1441 u76 76) u96 96),Z2541,(R Z3960 u78 78)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2806,Z4126⟩,⟨Z1026,(R u37 Z1959 37),Z3192,Z1026⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1265 121),(R Z2350 u42 42),Z3668⟩,⟨(R u12 Z473 12),(R u85 Z1490 85),(R Z2592 u122 122),Z4004⟩,⟨Z904,(R u36 Z1773 36),(R u56 Z2862 56),Z4149⟩,⟨(R u85 Z1062 85),Z2011,Z3239,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1317,Z2394,Z3816⟩,⟨Z554,Z1519,(R Z2644 u123 123),Z4031⟩,⟨Z934,(R u36 Z1831 36),(R u121 Z2940 121),Z934⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),(R (R Z3314 u96 96) u120 120),(R u85 Z1104 85)⟩⟩,⟨⟨Z289,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2426 79),Z3909⟩,⟨Z688,Z1571,(R u56 Z2764 56),Z4057⟩,⟨Z971,Z1905,(R u57 Z3118 57),Z971⟩,⟨(R u21 Z1143 21),Z2181,Z3425,(R u21 Z1143 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1166 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3495⟩,⟨(R u79 Z334 79),Z1375,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R Z3943 u78 78)⟩,⟨(R u79 Z755 79),(R u79 Z1596 79),(R u56 Z2769 56),Z4064⟩,⟨Z985,(R u37 Z1911 37),(R u121 Z3144 121),Z985⟩⟩,⟨⟨(R u1 Z38 1),Z1220,(R u101 Z2310 101),Z3610⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3985⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1725 36),(R u56 Z2815 56),Z4133⟩,⟨Z1036,(R u37 Z1971 37),(R Z3205 u122 122),Z1036⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1280 121),(R u106 Z2361 106),Z3745⟩,⟨Z512,(R u32 Z1503 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4014⟩,⟨Z921,(R Z1791 u33 33),(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4159⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u56 (R u36 Z2023 36) 56),Z3252,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1328,Z2411,Z3823⟩,⟨(R u12 Z567 12),(R (R Z1547 u78 78) u96 96),Z2682,Z4040⟩,⟨Z945,(R u37 Z1873 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z945⟩,⟨(R u85 Z1110 85),(R u121 (R u106 Z2100 106) 121),Z3319,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),(R u108 Z2205 108),Z3503⟩,⟨(R (R Z379 u16 16) u136 136),(R Z1391 u123 123),(R u108 Z2480 108),(R Z3951 u78 78)⟩,⟨(R u79 Z774 79),(R u32 Z1608 32),Z2796,Z4090⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z3167,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),Z1235,Z2332,Z3639⟩,⟨(R u65 Z449 65),(R u21 Z1461 21),Z2579,Z3997⟩,⟨Z896,(R u106 Z1756 106),Z2849,Z4139⟩,⟨Z1040,(R u101 Z1985 101),(R Z3210 u122 122),Z1040⟩⟩,⟨⟨(R u1 Z104 1),Z1296,(R Z2379 u78 78),Z3753⟩,⟨(R u12 Z521 12),(R u32 Z1511 32),Z2627,Z4018⟩,⟨Z925,Z1811,(R u57 Z2924 57),Z4167⟩,⟨(R u21 Z1080 21),(R u56 (R u36 Z2030 36) 56),(R Z3260 u123 123),(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1338 u122 122),Z2416,Z3868⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1553,(R (R Z2698 u100 100) u120 120),Z4045⟩,⟨Z957,(R u101 Z1890 101),(R u108 Z3098 108),Z957⟩,⟨Z1129,(R u108 (R u106 Z2147 106) 108),Z3325,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1189 56),(R u108 (R u106 Z2250 106) 108),Z3519⟩,⟨Z401,Z1424,(R (R Z2511 u33 33) u53 53),(R Z3956 u78 78)⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R Z2800 u120 120),Z4102⟩,⟨Z1017,(R u101 Z1941 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1017⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1248 57),Z2344,Z3663⟩,⟨(R u12 Z462 12),(R u85 Z1482 85),(R Z2588 u122 122),Z4001⟩,⟨Z901,Z1765,(R Z2854 u120 120),Z4145⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1997 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2387,Z3774⟩,⟨(R Z538 u15 15),(R u32 Z1515 32),Z2639,Z4026⟩,⟨Z930,(R u36 Z1819 36),(R u57 Z2928 57),Z930⟩,⟨(R u21 Z1085 21),(R (R Z2058 u100 100) u120 120),Z3293,(R u21 Z1085 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1358,(R u79 Z2421 79),Z3901⟩,⟨(R u79 Z657 79),(R u32 Z1560 32),(R u101 (R u85 Z2745 85) 101),Z4052⟩,⟨Z967,(R u101 Z1896 101),(R u57 Z3111 57),Z967⟩,⟨(R u21 Z1140 21),(R u108 (R u106 Z2158 106) 108),Z3415,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 (R u32 Z1197 32) 56),(R u37 Z2278 37),Z3525⟩,⟨Z406,(R (R Z1445 u76 76) u96 96),Z2547,Z3981⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),(R u56 Z2811 56),Z4128⟩,⟨Z1028,(R u37 Z1960 37),Z3193,Z1028⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),(R Z2351 u42 42),Z3670⟩,⟨(R Z484 u42 42),(R u85 Z1493 85),(R Z2593 u122 122),Z4006⟩,⟨Z906,(R u36 Z1774 36),(R u56 Z2863 56),Z4151⟩,⟨(R u85 Z1064 85),(R u36 Z2016 36),Z3241,(R u85 Z1064 85)⟩⟩,⟨⟨Z139,Z1320,Z2399,Z3817⟩,⟨(R u79 Z555 79),Z1520,(R Z2645 u123 123),Z4032⟩,⟨Z936,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u121 Z2941 121),Z936⟩,⟨(R u85 Z1106 85),(R u57 Z2083 57),(R (R Z3315 u96 96) u120 120),(R u85 Z1106 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2427 79),Z3915⟩,⟨Z689,(R Z1579 u15 15),(R u56 Z2765 56),Z4058⟩,⟨Z972,(R u37 Z1906 37),(R u121 Z3132 121),Z972⟩,⟨(R u21 Z1144 21),Z2183,Z3427,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1167 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3496⟩,⟨(R u79 Z335 79),Z1384,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3944 u78 78)⟩,⟨(R u79 Z759 79),Z1597,Z2770,Z4084⟩,⟨Z989,(R u37 Z1913 37),(R u121 Z3150 121),Z989⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1230 u96 96) u120 120),(R u101 Z2322 101),Z3613⟩,⟨(R u65 Z440 65),(R u21 Z1455 21),(R (R Z2564 u52 52) u178 178),Z3986⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1728 36),Z2823,Z4134⟩,⟨Z1037,(R u37 Z1972 37),(R Z3206 u122 122),Z1037⟩⟩,⟨⟨(R u1 Z92 1),Z1282,(R u106 Z2366 106),Z3746⟩,⟨(R u12 Z515 12),(R u32 Z1504 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4015⟩,⟨Z922,Z1808,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4161⟩,⟨Z1076,(R u56 Z2025 56),Z3257,Z1076⟩⟩,⟨⟨(R u12 Z155 12),Z1331,(R u79 Z2412 79),Z3825⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),(R (R Z1549 u78 78) u96 96),Z2688,Z4041⟩,⟨Z946,(R u37 Z1875 37),Z3052,Z946⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),Z3321,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1180,Z2211,Z3505⟩,⟨Z381,(R Z1392 u123 123),Z2485,(R Z3952 u78 78)⟩,⟨(R u79 Z775 79),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2797,Z4094⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z3178,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1239 57),Z2333,Z3641⟩,⟨Z455,(R u21 Z1462 21),Z2580,Z3998⟩,⟨Z897,Z1757,Z2850,Z4140⟩,⟨Z1041,(R u101 Z1987 101),Z3211,Z1041⟩⟩,⟨⟨(R u65 Z116 65),Z1305,Z2382,Z3754⟩,⟨(R u12 Z522 12),(R u32 Z1512 32),Z2630,Z4021⟩,⟨Z927,(R Z1813 u100 100),(R u57 Z2925 57),Z927⟩,⟨(R u21 Z1081 21),(R u56 Z2031 56),(R Z3262 u123 123),(R u21 Z1081 21)⟩⟩,⟨⟨Z173,(R Z1339 u122 122),(R u79 Z2417 79),(R Z3896 u78 78)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u32 Z1554 32),(R (R Z2699 u100 100) u120 120),Z4047⟩,⟨Z959,(R u101 Z1891 101),(R (R Z3100 u122 122) u123 123),Z959⟩,⟨(R u21 Z1130 21),(R u106 Z2152 106),Z3327,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 (R u32 Z1191 32) 56),(R u108 (R u106 Z2252 106) 108),Z3521⟩,⟨Z402,Z1429,(R u121 Z2516 121),(R Z3958 u78 78)⟩,⟨Z830,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R Z2802 u120 120),Z4124⟩,⟨Z1018,Z1957,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1018⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1251 57),Z2345,Z3665⟩,⟨(R u12 Z470 12),(R u85 Z1484 85),(R Z2589 u122 122),Z4002⟩,⟨Z902,(R u36 Z1770 36),(R Z2855 u120 120),Z4146⟩,⟨(R u85 Z1060 85),(R u101 Z1998 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2388,Z3810⟩,⟨(R u79 Z550 79),(R u32 Z1516 32),(R Z2641 u123 123),Z4027⟩,⟨Z932,(R u36 Z1822 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z932⟩,⟨(R Z1102 u150 150),Z2064,Z3296,(R Z1102 u150 150)⟩⟩,⟨⟨Z285,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3902⟩,⟨(R u79 Z660 79),(R u32 Z1562 32),(R u101 (R u85 Z2746 85) 101),Z4055⟩,⟨Z969,(R u101 Z1898 101),(R u57 Z3112 57),Z969⟩,⟨(R u21 Z1141 21),(R (R u106 Z2168 106) u122 122),Z3417,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨Z35,(R u56 (R u32 Z1200 32) 56),(R u37 Z2284 37),Z3560⟩,⟨(R u1 Z408 1),(R (R Z1446 u76 76) u96 96),Z2551,Z3982⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),(R u56 Z2812 56),Z4130⟩,⟨Z1030,(R u37 Z1961 37),Z3198,Z1030⟩⟩,⟨⟨Z87,(R u121 Z1271 121),(R Z2354 u42 42),Z3701⟩,⟨(R u106 Z495 106),Z1496,Z2594,Z4008⟩,⟨Z907,(R u36 Z1775 36),(R u56 Z2875 56),Z4152⟩,⟨(R u85 Z1065 85),(R u56 (R u36 Z2017 36) 56),Z3245,(R u85 Z1065 85)⟩⟩,⟨⟨Z141,Z1322,(R Z2404 u15 15),Z3818⟩,⟨(R u79 Z556 79),Z1525,(R Z2646 u123 123),Z4033⟩,⟨Z941,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z2942 121),Z941⟩,⟨(R u85 Z1107 85),(R (R Z2086 u33 33) u42 42),(R (R Z3316 u96 96) u120 120),(R u85 Z1107 85)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1368,(R u79 Z2428 79),Z3917⟩,⟨Z690,(R u79 Z1591 79),(R u56 Z2766 56),Z4060⟩,⟨Z980,(R u37 Z1907 37),(R u121 Z3137 121),Z980⟩,⟨(R Z1154 u151 151),Z2188,Z3441,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1168 85),(R u108 Z2198 108),Z3500⟩,⟨Z336,(R Z1389 u123 123),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R Z3945 u78 78)⟩,⟨(R u79 Z771 79),(R u79 Z1598 79),Z2771,Z4086⟩,⟨Z990,(R Z1931 u166 166),Z3155,Z990⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1233 u96 96) u120 120),Z2325,Z3632⟩,⟨(R u65 Z441 65),(R u21 Z1456 21),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3990⟩,⟨Z883,(R (R Z1737 u33 33) u42 42),Z2824,Z4136⟩,⟨Z1038,(R u37 Z1974 37),(R Z3207 u122 122),Z1038⟩⟩,⟨⟨(R u1 Z102 1),Z1288,(R u106 Z2367 106),Z3747⟩,⟨(R u12 Z516 12),Z1507,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4016⟩,⟨Z923,Z1809,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4165⟩,⟨(R u21 Z1077 21),(R u56 (R u36 Z2028 36) 56),(R Z3258 u123 123),(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1336 u122 122),Z2414,Z3854⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R Z1550 u78 78) u96 96),(R (R Z2694 u100 100) u120 120),Z4042⟩,⟨Z954,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u108 Z3095 108),Z954⟩,⟨(R u85 Z1112 85),(R u121 Z2106 121),Z3322,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,Z2214,Z3506⟩,⟨Z387,(R Z1393 u123 123),Z2488,(R Z3953 u78 78)⟩,⟨(R u79 Z776 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2798,Z4098⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2339,Z3649⟩,⟨Z459,(R u85 Z1475 85),Z2583,Z3999⟩,⟨Z898,(R u106 Z1758 106),Z2851,Z4141⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),Z3231,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2383,Z3756⟩,⟨Z528,(R u32 Z1513 32),Z2632,Z4024⟩,⟨Z928,(R Z1814 u100 100),(R u57 Z2926 57),Z928⟩,⟨(R u21 Z1083 21),Z2046,(R Z3263 u123 123),(R u21 Z1083 21)⟩⟩,⟨⟨Z179,(R Z1340 u122 122),(R u79 Z2418 79),Z3898⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1557 32),(R u101 (R u85 Z2736 85) 101),Z4048⟩,⟨Z960,(R u101 Z1894 101),Z3105,Z960⟩,⟨(R u21 Z1131 21),(R u108 (R u106 Z2154 106) 108),Z3328,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1193 32),(R u108 (R u106 Z2261 106) 108),Z3522⟩,⟨Z404,Z1435,Z2537,(R Z3959 u78 78)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),(R Z2803 u120 120),Z4125⟩,⟨Z1019,Z1958,Z3187,Z1019⟩⟩,⟨⟨(R u65 Z68 65),Z1256,Z2349,Z3666⟩,⟨(R u12 Z471 12),(R u85 Z1488 85),(R Z2591 u122 122),Z4003⟩,⟨Z903,(R u36 Z1771 36),(R Z2856 u120 120),Z4147⟩,⟨(R u85 Z1061 85),(R u101 Z2000 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1315,Z2390,Z3814⟩,⟨(R u79 Z551 79),Z1518,(R Z2642 u123 123),Z4029⟩,⟨Z933,(R u36 Z1825 36),(R u121 Z2939 121),Z933⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),Z3302,(R u85 Z1103 85)⟩⟩,⟨⟨Z286,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2425,Z3908⟩,⟨(R (R Z669 u69 69) u78 78),Z1566,Z2753,Z4056⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),(R u57 Z3117 57),Z970⟩,⟨(R u21 Z1142 21),Z2170,Z3420,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 (R u32 Z1202 32) 56),(R u37 Z2287 37),Z3602⟩,⟨(R Z429 u137 137),Z1447,Z2560,Z3983⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,(R u56 Z2813 56),Z4131⟩,⟨Z1031,(R u37 Z1969 37),Z3199,Z1031⟩⟩,⟨⟨Z88,(R u121 Z1274 121),(R u106 Z2356 106),Z3703⟩,⟨(R u106 Z505 106),Z1500,Z2613,Z4012⟩,⟨Z908,Z1782,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4153⟩,⟨(R u85 Z1066 85),(R u56 Z2019 56),Z3246,(R u85 Z1066 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1325,(R Z2406 u15 15),Z3821⟩,⟨(R u79 Z557 79),Z1533,Z2675,Z4034⟩,⟨Z943,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z2943 121),Z943⟩,⟨(R u85 Z1108 85),(R u121 (R u106 Z2093 106) 121),Z3317,(R u85 Z1108 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1369,Z2435,(R Z3941 u78 78)⟩,⟨(R (R Z692 u16 16) u142 142),Z1592,(R u56 Z2767 56),Z4062⟩,⟨Z982,(R u37 Z1908 37),(R u121 Z3138 121),Z982⟩,⟨(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3488,(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
