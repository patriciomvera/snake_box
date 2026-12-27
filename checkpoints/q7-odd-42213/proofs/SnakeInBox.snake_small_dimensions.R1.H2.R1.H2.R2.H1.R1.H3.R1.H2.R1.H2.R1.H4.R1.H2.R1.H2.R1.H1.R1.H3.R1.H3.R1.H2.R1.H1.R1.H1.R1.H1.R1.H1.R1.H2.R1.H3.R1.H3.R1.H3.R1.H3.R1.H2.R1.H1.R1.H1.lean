import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2596664 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532077) (lf 6107603027) (lf 68727732019293)) (node (lf 1155085) (lf 483379) (lf 1810525) (lf 3326245)) (node (lf 1677910023) (lf 16980091067) (lf 129757943185572) (lf 92368640737296)) (node (lf 417827) (lf 745549) (lf 13503521126143666798638) (lf 12080144436))) (node (node (lf 2483101701) (lf 12685025453) (lf 50583239688212) (lf 17249034479)) (node (lf 11745222791) (lf 101716973740181) (lf 16980353243) (lf 3350935)) (node (lf 17593863929864) (lf 4161241120) (lf 131407143526599) (lf 12080021528)) (node (lf 12148088997) (lf 7315529805) (lf 508967238012370992) (lf 15033983072))) (node (node (lf 1105927) (lf 7449600047) (lf 47834259308566) (lf 3162371)) (node (lf 3422724115) (lf 4161060886) (lf 1576312652513853518) (lf 3277149)) (node (lf 846764701211852940) (lf 11953868503918561476612) (lf 7584161833) (lf 1597475)) (node (lf 127004935774343) (lf 5436465223) (lf 1859795) (lf 15772319828))) (node (node (lf 1122313) (lf 3288703017) (lf 136904298930389) (lf 3277077)) (node (lf 46732801155093) (lf 12819325107) (lf 123709622460577) (lf 3342701)) (node (lf 104464343318670) (lf 127008023109831) (lf 1941613) (lf 16643981347)) (node (lf 128104984289445) (lf 62128917192783) (lf 1153058410315186360) (lf 138553498501216)))) (node (node (node (lf 1106053) (lf 1925295) (lf 14430150867) (lf 68727664902236)) (node (lf 95117487743109) (lf 12550824083) (lf 53332555767885) (lf 3309863)) (node (lf 5838659591) (lf 16980091053) (lf 1892455) (lf 116557896908816)) (node (lf 1466531) (lf 1695949) (lf 131407143362735) (lf 123157382692916))) (node (node (lf 4630683653) (lf 15906218149) (lf 121510330671253) (lf 16846282943)) (node (lf 1187857) (lf 101716973625493) (lf 139103322218701) (lf 3342661)) (node (lf 1269907) (lf 565315) (lf 9076870068535266394278) (lf 14362001432)) (node (lf 12148056197) (lf 7315496973) (lf 1007667) (lf 1925187))) (node (node (lf 2617434119) (lf 11879702671) (lf 135804250415303) (lf 3252619)) (node (lf 10134659219) (lf 16644513960) (lf 53332690051105) (lf 3244383)) (node (lf 990895282450497676) (lf 14295801989) (lf 136904835915945) (lf 14228414548)) (node (lf 1384489) (lf 7449731143) (lf 2040055) (lf 123159664394326))) (node (node (lf 2751537159) (lf 7583703081) (lf 136354476007636) (lf 3277079)) (node (lf 10182981059645083369476) (lf 9224227824150620029082) (lf 1153045214430691488) (lf 3260783)) (node (lf 2214797329) (lf 963883583311200390) (lf 13429734148749316948012) (lf 98967321215016)) (node (lf 6789194545579406164104) (lf 7584096337) (lf 2056315) (lf 136354877866086)))) (node (node (node (lf 1204359) (lf 1417261) (lf 14430134419) (lf 139105067180253)) (node (lf 11610988677) (lf 29140480991253) (lf 12839366271999406669900) (lf 3244331)) (node (lf 117657878806662) (lf 516143) (lf 61029808136231) (lf 9664552976)) (node (lf 29139809902597) (lf 1695939) (lf 62129856946225) (lf 12080513076))) (node (node (lf 11074084997) (lf 1433647) (lf 990909030104334484) (lf 140754267521214)) (node (lf 6493974569610265067656) (lf 846776247694688404) (lf 14832804045) (lf 3195211)) (node (lf 10805797013) (lf 1614019) (lf 66528037642343) (lf 1925144)) (node (lf 2751782919) (lf 14027432077) (lf 67076786634802) (lf 16643981379))) (node (node (lf 11208302727) (lf 16040452263) (lf 972895731106496662) (lf 3326211)) (node (lf 14161240211) (lf 4094124059) (lf 53332622934048) (lf 3342687)) (node (lf 10805764239) (lf 6912860231) (lf 893035) (lf 15033720928)) (node (lf 468400752277372964) (lf 14027448463) (lf 2023639) (lf 14362214486))) (node (node (lf 22541666230281) (lf 97318524493969) (lf 6241869851) (lf 3211553)) (node (lf 12147925125) (lf 68723570860085) (lf 1859683) (lf 3252619)) (node (lf 1297089471455625232) (lf 5436399625) (lf 15906480301) (lf 117659019165736)) (node (lf 8560118009301034123400) (lf 101553901350691461298487312) (lf 13946297033705294348346) (lf 16643981419)))) (node (node (node (lf 1597587) (lf 4094009381) (lf 51132995510293) (lf 1153060609606910140)) (node (lf 96216999387271) (lf 29140413874196) (lf 139103322218715) (lf 3178801)) (node (lf 18143619751945) (lf 4228358177) (lf 495453140528185382) (lf 138548129792016)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 508967238281003088) (lf 14228676692))) (node (node (lf 11074183301) (lf 4228243495) (lf 47834326425623) (lf 17249050849)) (node (lf 7674638256168252850312) (lf 4228177943) (lf 53332690034775) (lf 3342667)) (node (lf 12684845197) (lf 1613893) (lf 66527500754985) (lf 11274616867)) (node (lf 6912532487) (lf 15906611405) (lf 2023603) (lf 117661971955796))) (node (node (lf 11208417415) (lf 1450033) (lf 1108003719927611542) (lf 3178765)) (node (lf 46730922074131) (lf 4501284810151336230938) (lf 141302345474265) (lf 3178861)) (node (lf 12819062927) (lf 56630687948871) (lf 1941739) (lf 1335403)) (node (lf 101716168335525) (lf 1071971074416623758) (lf 141303956185273) (lf 15033262176))) (node (node (lf 79790579942186610048679940) (lf 1466419) (lf 16846135515) (lf 3195173)) (node (lf 954862087049461892) (lf 68723570810925) (lf 15906709701) (lf 3342715)) (node (lf 15100813457) (lf 57179302821896) (lf 62129856897103) (lf 15771959336)) (node (lf 876603) (lf 123159329751184) (lf 2056411) (lf 16643981424))))) (node (node (node (node (lf 155653) (lf 1925293) (lf 5704933395) (lf 68727732019261)) (node (lf 1207006484530069517) (lf 417811) (lf 53332555817045) (lf 3162407)) (node (lf 47830433718279) (lf 12685058221) (lf 127558517031076) (lf 98965710602256)) (node (lf 811043) (lf 745551) (lf 13503516619794991923246) (lf 13087703092))) (node (node (lf 4630585349) (lf 15906250925) (lf 117112149942421) (lf 17249034431)) (node (lf 13892706439) (lf 99517816152213) (lf 123709890928845) (lf 3178821)) (node (lf 1269787) (lf 4161142816) (lf 127008828350631) (lf 548888)) (node (lf 11342749829) (lf 6241755205) (lf 508966138500743216) (lf 15435874371))) (node (node (lf 1543577607) (lf 4058562945784431820814) (lf 51682885550102) (lf 3187075)) (node (lf 5570207763) (lf 136901614280873) (lf 1576312102422495310) (lf 3293533)) (node (lf 990879889287708812) (lf 14295867589) (lf 8121032745) (lf 1335363)) (node (lf 127005338427527) (lf 6376005711) (lf 1859763) (lf 14227996756))) (node (node (lf 1140924423) (lf 62125695672361) (lf 123159866687700) (lf 3293461)) (node (lf 46732801122309) (lf 12819325083) (lf 141302345441441) (lf 3162479)) (node (lf 104464343285902) (lf 118211393151111) (lf 68727060930637) (lf 16644333688)) (node (lf 101716168319113) (lf 6510223437) (lf 1153058410315055288) (lf 15435915366)))) (node (node (node (lf 1204357) (lf 1532067) (lf 14698586323) (lf 68727664902204)) (node (lf 112709673787525) (lf 837768498751226002) (lf 68725987057749) (lf 3326247)) (node (lf 10256777027746147745798) (lf 1135011022429913260) (lf 61029808365639) (lf 117657408552976)) (node (lf 1859747) (lf 1679555) (lf 16040714415) (lf 126455917625396))) (node (node (lf 4630814725) (lf 15906349229) (lf 990910679573217476) (lf 140754267586798)) (node (lf 2951695242168969035784) (lf 846777897163571364) (lf 15101305037) (lf 3211591)) (node (lf 1532059) (lf 581699) (lf 9076843046387410583718) (lf 15033171992)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 811091) (lf 1597547))) (node (node (lf 4764917767) (lf 16040468655) (lf 119311441649815) (lf 3260675)) (node (lf 10403094675) (lf 1531963) (lf 53332689952801) (lf 3277151)) (node (lf 990895282853150860) (lf 954875284410613892) (lf 16712016041) (lf 14362001443)) (node (lf 26940786663461) (lf 7449862223) (lf 16712130791) (lf 126458199326806))) (node (node (lf 22541666164741) (lf 62125695639569) (lf 1794139) (lf 3293463)) (node (lf 12147925139) (lf 1548349) (lf 1153045214430625952) (lf 3285391)) (node (lf 53328528744465) (lf 1035941177349128326) (lf 13429788191944845393964) (lf 11274838056)) (node (lf 8560118009301034123428) (lf 6510223377) (lf 8389615707) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 3288703013) (lf 14698569875) (lf 141304224653533)) (node (lf 13758734477) (lf 33538661720085) (lf 12839492374438441861196) (lf 3260715)) (node (lf 18143619768341) (lf 1564859) (lf 495453140528414790) (lf 15771762704)) (node (lf 10773132750418941878306) (lf 1794255) (lf 62129856716849) (lf 136351522422836))) (node (node (lf 13221568645) (lf 3288719399) (lf 990910679573102740) (lf 140753999085758)) (node (lf 7674566190327676371080) (lf 846777897163456660) (lf 16980353237) (lf 3244363)) (node (lf 10403094669) (lf 1630403) (lf 7584161895) (lf 917528)) (node (lf 6912548903) (lf 14832738501) (lf 2056439) (lf 16644595832))) (node (node (lf 13355786375) (lf 16040583343) (lf 1108004270019068054) (lf 3350935)) (node (lf 7748434236364146507923) (lf 8254890043) (lf 53332622835744) (lf 3228003)) (node (lf 12819112087) (lf 6912925767) (lf 909419) (lf 15435874339)) (node (lf 468396903785332744) (lf 16040714439) (lf 16577781975) (lf 136353804124246))) (node (node (lf 1677860873) (lf 97318390276241) (lf 6376087635) (lf 3244321)) (node (lf 14295408773) (lf 4094074925) (lf 13060772241828601151522) (lf 3187075)) (node (lf 1319057) (lf 5436383241) (lf 139104127393965) (lf 123156577386536)) (node (lf 8560118009301034107016) (lf 123709085573265) (lf 2072827) (lf 16644923512)))) (node (node (node (lf 873787397950718084) (lf 7315234853) (lf 50583239802948) (lf 1153060609606779068)) (node (lf 113809185431687) (lf 32988905898004) (lf 15101305051) (lf 3211569)) (node (lf 17593863946260) (lf 4228259873) (lf 135805726957799) (lf 286744)) (node (lf 95119098552453) (lf 1679437) (lf 508967238281003056) (lf 14362001475))) (node (node (lf 13221666949) (lf 3154436111) (lf 52232641372183) (lf 17249018081)) (node (lf 7674638256168252833928) (lf 4161159206) (lf 53332690001999) (lf 3178833)) (node (lf 14832328845) (lf 5704884293) (lf 7047274537) (lf 11275624488)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 2056419) (lf 123159530176596))) (node (node (lf 13355901063) (lf 3288719401) (lf 123709622509781) (lf 3293453)) (node (lf 46732801122323) (lf 12819341499) (lf 123709890961569) (lf 3195245)) (node (lf 12819030159) (lf 56630151012359) (lf 1958123) (lf 1925283)) (node (lf 101716705222823) (lf 1712209) (lf 141303956054201) (lf 15772418144))) (node (node (lf 92918464454791) (lf 434227) (lf 14832853147) (lf 3227941)) (node (lf 1237015) (lf 11658900734477227950124) (lf 15906709669) (lf 9663873040)) (node (lf 1335331) (lf 57179973926920) (lf 62129856897071) (lf 11275206696)) (node (lf 10994736881380318609442) (lf 123159329734800) (lf 2056379) (lf 16912449648))))) (node (node (node (node (lf 155655) (lf 1433763) (lf 6107619411) (lf 68727731888189)) (node (lf 1207006484530044932) (lf 12550840499) (lf 68725987057755) (lf 3211559)) (node (lf 5838675991) (lf 139100905971885) (lf 129757540286628) (lf 9664225296)) (node (lf 1351843) (lf 876635) (lf 16040911055) (lf 116560312827956))) (node (node (lf 1409392645) (lf 12684992677) (lf 121510599237829) (lf 17249001711)) (node (lf 13892968591) (lf 103916265447589) (lf 139103322218709) (lf 3227973)) (node (lf 155037179535378) (lf 4026925088) (lf 131407143297191) (lf 1597464)) (node (lf 99517413499013) (lf 7315497029) (lf 1007715) (lf 15436636262))) (node (node (lf 2617319431) (lf 11879702695) (lf 119311441748167) (lf 3195139)) (node (lf 3422740499) (lf 12416614568) (lf 1843297) (lf 3342685)) (node (lf 990895282853200020) (lf 117111747289221) (lf 16712016103) (lf 1597603)) (node (lf 783718705347707014) (lf 7449747535) (lf 1728691) (lf 136353669906516))) (node (node (lf 22541666164743) (lf 7583703085) (lf 136354006221012) (lf 3326229)) (node (lf 10182836929063844724740) (lf 12550824091) (lf 1153045214430691536) (lf 3211631)) (node (lf 104463940632718) (lf 127007486173319) (lf 68727060930605) (lf 16912449571)) (node (lf 128105521225897) (lf 7583965261) (lf 1121531562716496056) (lf 15772467302)))) (node (node (node (lf 1335429) (lf 1925307) (lf 14295916691) (lf 68727664771132)) (node (lf 11611021453) (lf 1482805) (lf 68725987057741) (lf 3162411)) (node (lf 14429642899) (lf 1564735) (lf 61029808365607) (lf 123154966773776)) (node (lf 1351717) (lf 1794253) (lf 1076488969238724782) (lf 12080472116))) (node (node (lf 2508919334607006007301) (lf 15906218125) (lf 990910679573217428) (lf 1153058960071049406)) (node (lf 97316511015053) (lf 846777897163571348) (lf 16980386013) (lf 3342663)) (node (lf 1794203) (lf 680003) (lf 9076870067985174806694) (lf 15435874328)) (node (lf 1368103) (lf 14832771277) (lf 811059) (lf 917571))) (node (node (lf 4765048839) (lf 12819226791) (lf 118211661586583) (lf 3293443)) (node (lf 12013723795) (lf 4228358203) (lf 53332555735073) (lf 3293535)) (node (lf 10805797015) (lf 1630279) (lf 136355080093864) (lf 14362632278)) (node (lf 22542605918217) (lf 14027448519) (lf 16712130775) (lf 14362173526))) (node (node (lf 1677795333) (lf 7583703057) (lf 6376104027) (lf 3277083)) (node (lf 14295408787) (lf 4094124085) (lf 1153045214162190496) (lf 3309935)) (node (lf 6509830169) (lf 5436399685) (lf 16980484301) (lf 13087604776)) (node (lf 8560081976655523119240) (lf 7583965201) (lf 8389615675) (lf 917611)))) (node (node (node (lf 1597575) (lf 4094042157) (lf 8043744303020015894674) (lf 141304224653501)) (node (lf 918828891648401540) (lf 32988906012708) (lf 12839492372788973043788) (lf 3309867)) (node (lf 13745439023113) (lf 1564847) (lf 495453140528414758) (lf 9664593936)) (node (lf 10773096719422698307588) (lf 1925327) (lf 62129722695729) (lf 138550545711156))) (node (node (lf 11074117765) (lf 4228259887) (lf 1761367) (lf 137455464202430)) (node (lf 7674638247921714299016) (lf 4228276263) (lf 16980353229) (lf 3260747)) (node (lf 12684845205) (lf 1728707) (lf 62129454243881) (lf 16643981336)) (node (lf 56627600613383) (lf 15906480325) (lf 2023651) (lf 16912449603))) (node (node (lf 10134610055) (lf 16040452239) (lf 9076770979996205891734) (lf 3211529)) (node (lf 1220629) (lf 4228341787) (lf 53332488618016) (lf 3309923)) (node (lf 10403111055) (lf 5839052807) (lf 876643) (lf 15436374118)) (node (lf 468400752277372936) (lf 13893165199) (lf 2039929) (lf 138552827412566))) (node (node (lf 2751602697) (lf 97318457409704) (lf 8255168603) (lf 3293473)) (node (lf 14295670933) (lf 8389107765) (lf 1892579) (lf 3219847)) (node (lf 1843361) (lf 57179973926980) (lf 1135037413930401964) (lf 126455112319016)) (node (lf 483373) (lf 123709085556881) (lf 16980599003) (lf 16912449643)))) (node (node (node (lf 1089541) (lf 7315365933) (lf 50583239802900) (lf 1139548160517701820)) (node (lf 11745239183) (lf 103916265447603) (lf 139103053766869) (lf 3326257)) (node (lf 13745371906056) (lf 4094042145) (lf 131407277777095) (lf 1335320)) (node (lf 11611218085) (lf 5436448837) (lf 4169459615997977296944) (lf 14362894422))) (node (node (lf 13221798021) (lf 7449468967) (lf 51682885648454) (lf 141304224751841)) (node (lf 1204243) (lf 4161159190) (lf 12913153249393756520526) (lf 3178845)) (node (lf 14832607387) (lf 5167947781) (lf 8121098345) (lf 12080021539)) (node (lf 96218610196615) (lf 8707854109071898083468) (lf 2056403) (lf 126458065109076))) (node (node (lf 13356032135) (lf 62125695688745) (lf 136903762043093) (lf 3178773)) (node (lf 29138736029701) (lf 12685107355) (lf 141302345474257) (lf 3244397)) (node (lf 87971266216078) (lf 56630687883271) (lf 1925347) (lf 917539)) (node (lf 101716168335497) (lf 6510223439) (lf 136904835801273) (lf 15033303136))) (node (node (lf 92918464454789) (lf 3959857203) (lf 14698569883) (lf 3260709)) (node (lf 1677910035) (lf 12685107381) (lf 15906414757) (lf 9663963152)) (node (lf 303139) (lf 57179973910536) (lf 62129856700463) (lf 136350717116456)) (node (lf 1433773) (lf 1728595) (lf 16846119099) (lf 138555109113976))))) (node (node (node (node (lf 9518817198302440767492) (lf 1532079) (lf 5839151123) (lf 68726792364093)) (node (lf 9731940485) (lf 12148170899) (lf 68725718605909) (lf 3227943)) (node (lf 5838659603) (lf 16980091061) (lf 129757942939812) (lf 13087408144)) (node (lf 1368227) (lf 12175328519692063703106) (lf 16040911023) (lf 117659824472116))) (node (node (lf 2483200005) (lf 11611185293) (lf 119311307415701) (lf 17248936127)) (node (lf 927837190414786694) (lf 103916265447573) (lf 15101305045) (lf 3293509)) (node (lf 155037179789339) (lf 1597507) (lf 9076870068535266394310) (lf 14227767320)) (node (lf 12148121765) (lf 7315628109) (lf 1007699) (lf 876611))) (node (node (lf 4764803079) (lf 12819243183) (lf 119311441748119) (lf 3227907)) (node (lf 3025491222364862709779) (lf 16644513972) (lf 53332690051153) (lf 3211615)) (node (lf 990895282853200012) (lf 13758931077) (lf 15638257833) (lf 14227767331)) (node (lf 1035923583082487970) (lf 6375989319) (lf 1126035161941164210) (lf 138552693194836))) (node (node (lf 1677795335) (lf 3288670225) (lf 136354476007638) (lf 3211543)) (node (lf 10182981044251920580612) (lf 16845856923) (lf 1013430876934635680) (lf 3244399)) (node (lf 1318945) (lf 127008023044231) (lf 68726792233005) (lf 16912769148)) (node (lf 128105521160329) (lf 62128917192781) (lf 1153058409375531192) (lf 15435956326)))) (node (node (node (lf 1597573) (lf 1053944579064430754) (lf 14698602707) (lf 68726725247036)) (node (lf 13758505101) (lf 33538661834789) (lf 68725718556749) (lf 3195179)) (node (lf 14429642887) (lf 516155) (lf 56631493189671) (lf 126453501706256)) (node (lf 29140078370853) (lf 1925325) (lf 62129856946257) (lf 15772057652))) (node (node (lf 10000343173) (lf 8707709976289488437388) (lf 972894631594852500) (lf 140754267586750)) (node (lf 114908697059465) (lf 828761849185206420) (lf 139103053717709) (lf 3162443)) (node (lf 14698111123) (lf 811075) (lf 1908841) (lf 876568)) (node (lf 3154452519) (lf 15906513101) (lf 679987) (lf 1597552))) (node (node (lf 10134560903) (lf 11745419407) (lf 1108004270019068102) (lf 3318163)) (node (lf 12013756563) (lf 4094124083) (lf 53332622934096) (lf 3318163)) (node (lf 12819112091) (lf 5839118407) (lf 1925227) (lf 15033172003)) (node (lf 216195324652584968) (lf 16040730831) (lf 2023655) (lf 15772336214))) (node (node (lf 2751537157) (lf 91882494582086001678942224) (lf 8255152219) (lf 3326235)) (node (lf 117110136283283) (lf 8389107771) (lf 9445746396616225063072) (lf 3342703)) (node (lf 6509830161) (lf 4765294601) (lf 16980484269) (lf 116559507521576)) (node (lf 8560118005452542083208) (lf 62128917192721) (lf 8255135803) (lf 1925232)))) (node (node (node (lf 1335443) (lf 7315267629) (lf 1744981) (lf 1153060609606910172)) (node (lf 9731956871) (lf 32988906012692) (lf 123709890978005) (lf 3326251)) (node (lf 18143619768329) (lf 4228358193) (lf 468430992672604198) (lf 136349106503696)) (node (lf 10773132750418740527108) (lf 1794243) (lf 62129722499121) (lf 14227767363))) (node (node (lf 13221601413) (lf 7449485359) (lf 52232641470535) (lf 17249050873)) (node (lf 7674638256168252850316) (lf 3422871575) (lf 9298167940976811344076) (lf 3293515)) (node (lf 14832328853) (lf 1859779) (lf 8121032807) (lf 16912449560)) (node (lf 6912598055) (lf 13758931085) (lf 2023635) (lf 16913031292))) (node (node (lf 13355835527) (lf 8781505959783715618958) (lf 1108004270018969750) (lf 3293449)) (node (lf 29138736029715) (lf 8254906427) (lf 123709890961617) (lf 3342691)) (node (lf 12819062935) (lf 6912794631) (lf 1007723) (lf 1925155)) (node (lf 468400752277356552) (lf 16040714383) (lf 141303956185305) (lf 126458870415456))) (node (node (lf 2751668233) (lf 97318457409680) (lf 4501428942933745877018) (lf 3178789)) (node (lf 117110136283269) (lf 8389107757) (lf 15906660517) (lf 3309947)) (node (lf 15100813457) (lf 43985163288584) (lf 1957999) (lf 11275165736)) (node (lf 483375) (lf 123159329751244) (lf 16980598971) (lf 16913358972)))) (node (node (node (lf 1409359877) (lf 11879686309) (lf 46734747664404) (lf 1153060608667254972)) (node (lf 13892722831) (lf 101716973740197) (lf 14832853205) (lf 3277117)) (node (lf 17593863946248) (lf 4161241136) (lf 128108608413863) (lf 11274616856)) (node (lf 99517145063557) (lf 6241787981) (lf 508967238280806448) (lf 15033172035))) (node (node (lf 7231862348606289805445) (lf 4228243471) (lf 51682885648406) (lf 141304157634784)) (node (lf 1543675923) (lf 3355754518) (lf 1576312652513886286) (lf 3244381)) (node (lf 12684894357) (lf 5704818693) (lf 66528037642281) (lf 12080930868)) (node (lf 127005338443943) (lf 1695823) (lf 2056371) (lf 14227955796))) (node (node (lf 7305658333200028598407) (lf 7583703087) (lf 136904298930391) (lf 3227925)) (node (lf 46730922074117) (lf 16845873339) (lf 141302345441489) (lf 3309933)) (node (lf 104464343318678) (lf 98531217821735768159698950) (lf 2056427) (lf 1335408)) (node (lf 101716705222821) (lf 7583965263) (lf 1153058410315186392) (lf 136354475212896))) (node (node (lf 92368171745412) (lf 3557187603) (lf 1126020867820241050) (lf 3309861)) (node (lf 47830433718291) (lf 139100906021045) (lf 129757943185604) (lf 10939924496)) (node (lf 319523) (lf 647245) (lf 13503521126143666995278) (lf 138549740404776)) (node (lf 1417379) (lf 5839167571) (lf 2072701) (lf 1417379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f22f8c5570be1 0x12ec21e47ff86a6 0x12cc30e480186b2 0x2016070811a9007) (w 0x3c40d283030565 0x3c40cf82b2900f 0x202e1ff843e9013 0x203630485a70835)) (q (w 0x9ec407c0e1052d 0x204e2e8844e9023 0x205628b85ad057d 0x1a40bc3530885) (w 0x29a40cc06500d6 0x170c294481b84aa 0x41408d481d8b72 0x20860d082b0903f))) (q (q (w 0x18aa411c5c50846 0x47a412c5b70b7a 0x16a415e482780e6 0x20ae2d7843e9053) (w 0x10b401d80ed0035 0x16f4216482d8856 0x9ec15e482f8c2e 0x20ce2f986169063)) (q (w 0x114a41ac3ff0839 0x3ac0a048378ba2 0x16dc22b48398252 0x18dc419445188a2) (w 0x20ee3c9879508af 0x186a41ec6f50d61 0xffc21e483f8be6 0x17cc182861a9083)))) (q (q (q (w 0x18dc2ef48438c72 0x211e29885a0908b 0x17a424c5f30c31 0x18e441f484b8382) (w 0x213e2dc82ac909b 0x8ee11f823b0575 0x187211fc27b0531 0x19aa428c4810ac2)) (q (w 0x1b3c35b466b8c9e 0x214e0fd83870d2a 0xab242ac5cd0bc5 0x3bc00d4857850e) (w 0x1204175861a90b3 0x7ec329869690b7 0x2176204842c8d2f 0xc8a42fc3070c35))) (q (q (w 0x12cc2164861861a 0x127c258839890c7 0x219e10f820e90cb 0x1ece3b187b30035) (w 0x217a434c3ff083d 0x1782435c4b30be6 0x158430f486d8586 0x21c62fa847e90df)) (q (w 0x7ea439c5af083d 0x84432786958d2a 0x21d62e485e28c9f 0x217a43bc4a51099) (w 0x4b40ae4879895a 0x104c097847e90f7 0x2196432882c8827 0x140242cc0f710b1))))) (q (q (q (q (w 0xd24217487d8ac2 0x2206204845290ff 0x220e1d583af09fd 0xed42ba488587ee) (w 0x17f62fe85c6910f 0xaec444c30d0c69 0x223617a860c9117 0x20b424084b30e6e)) (q (w 0x61c19985bd0bd2 0x1b92416c72100ba 0x2192447c387107a 0xccc1b488658812) (w 0xaea448c05d030e 0x9ec4454893861a 0x14940d68721105a 0x634280482d8b96))) (q (q (w 0x15d42a0826903a2 0x224439987310712 0x177c39881ad0c6e 0xb0c0e281fd0e3e) (w 0x20b402e81870bca 0x20b6291851f0b96 0x1c8444ac27b0575 0x9340e282c3112f)) (q (w 0x61c2e58633061a 0x17cc3154899835a 0x22662ed88989137 0x1a4444ec6f10c8d) (w 0xce427f489f800e 0xd02451c5611143 0xe1c35786430d46 0x15d2453c485114b)))) (q (q (q (w 0x22a627f85030452 0x15d4111822903e5 0xc16182820e9157 0xc12456c5610b45) (w 0x2274359430585fe 0x182a44ec387000e 0xbd430548af8ac2 0x22ce0d682be9163)) (q (w 0xa5245ac3491151 0x17ec44548b784f6 0x674390820f04f6 0xdda445c7310342) (w 0x140445588b980c2 0x6b40c381bf1116 0xfa439888a90672 0x15041ba488b8e66))) (q (q (w 0x222c45ec71f1177 0x147c1a688a90672 0xfa439885230a4a 0x1bc4359488b8e66) (w 0x230618b82ba917f 0x22642f086371115 0x20b422e83690712 0x147c02e85cb0666)) (q (w 0xce420d482d8a4a 0x1cdc24587311152 0x18dc39383ff0e4e 0xccc21a83690712) (w 0x20b4291851f00ba 0x2266096847e9117 0x17d409684a108fd 0xccc1cc88c3881e)))))) (q (q (q (q (q (w 0x222c39483610e62 0x231e142820e918b 0x232619c856d09fd 0x764465c56d0a01) (w 0x11142f288bb0e3e 0x148c28f85cb069a 0xa242fb85c69177 0x67400d820f119b)) (q (w 0x15b427f8501068e 0x61c2e58333037e 0x147c291873100ba 0x231446488bb117a) (w 0x1ca4291851f069a 0x22ee39983e91116 0x22f61808309041d 0x1942462c1a10a01))) (q (q (w 0x88c44346518ca6 0x68428081f30a06 0x17e42e346538586 0x2c2ba82010516) (w 0xe64454840f0696 0x35421048878ca6 0xa242e382e701a6 0x232600d84450896)) (q (w 0x140c0ec81a30bca 0x221c2b883b5041e 0x233e02e81870666 0x68c2f288c9041d) (w 0x233c28081d9033a 0x1cc402e81870666 0x232639387370916 0x232243ec87d0c11)))) (q (q (q (w 0x182245cc34d1172 0xa24464c5c70bd2 0x1794107801b088a 0x7640ce81a30ac2) (w 0x22e419c850309fe 0x1cc402e81870666 0x22e639387370916 0x22e4467c3e90e65)) (q (w 0x148c28f85cb037e 0x22e6416872906c2 0x174468c1870389 0xeb4017814a91a7) (w 0x20e405880b70036 0x5bc39086fb011e 0xc8c17582f502ce 0xc643064839863e))) (q (q (w 0x17e41cc883909aa 0xccc13486350bd2 0x1ccc1f487370e62 0x172c127824d048a) (w 0xd84292805d030e 0x1c9c39b848b0e52 0x22ec45c871f105a 0x228420d48399116)) (q (w 0x61c41c81c491ab 0x222c45d88b900ba 0x215e07588569073 0x133a445c8090036) (w 0x17d42e348b987d2 0x235e23185de9177 0xc9246cc3e909a5 0x17a430648db84d2))))) (q (q (q (q (w 0xb0c39082f50c56 0x149441687270916 0x20e428f85cb0bc2 0x7141268632905b) (w 0x20b446ec05d030e 0x1cdc41c85cb0a4a 0x14942e588391136 0x20e61998368905b)) (q (w 0xb0246fc3e909a9 0x11742ef48e1820a 0x23960b6832091c7 0xbd419048e785ea) (w 0x9140ed81c491d3 0x23ae2fd820e83b7 0x5b4476c2f50649 0x150413481d491df))) (q (q (w 0xdea479c07711e3 0x23d603b854107d2 0x41422148f7869a 0x23ee13d82be91f3) (w 0x75247ec5650c15 0x3ec08f48ff8a82 0x240e17a88109203 0x24163248647000d)) (q (w 0xa6c2d4818d10f9 0x147c24582f5052e 0x21f641680e10a46 0x2032483c16d0241) (w 0x140428185610672 0x242e095815e9213 0x46a2fec40f0bf9 0xe94304490d81f6)))) (q (q (q (w 0x190c36c8568921f 0x6a488c3870d5e 0x244e1568809050e 0x8fa48ac1bf041d) (w 0x227c0fd491781c2 0x246603b837a913f 0x140c01983b50695 0x246e0d086530a02)) (q (w 0x23c438a8267039d 0x237c3bd491d80ee 0x2d40b6891d123f 0x17ec107824f048a) (w 0xe3c1d583b70b8e 0xd2c03f8411050e 0x6340d081a70036 0xccc27f8501007a))) (q (q (w 0x247602e81ad030e 0x6c20882871191 0x1740c383330352 0xfac26a48c98ac2) (w 0x7140fe85749243 0x246c4648503076a 0x61c199891d0ab2 0xa5a464c5ff00ba)) (q (w 0xbd4070891b8b52 0x248e3b4891d911a 0xbd4492c27b052d 0x17ec14485c6924f) (w 0x6c10784111253 0x2472495c1a3033a 0x237c3c8492d8916 0x122c496892f82da))))))) (q (q (q (q (q (q (w 0x148c28f85cb1192 0x23262458417105a 0x7ea498c3e906e9 0x16b415d49338d22) (w 0x10742d38608926b 0x1ace3598386926f 0x24e618182fd041d 0x1832489c2c31226)) (q (w 0x24f620d893b8b4e 0x226249fc6370ff5 0x15c428049418bf2 0x7641cc820f1287) (w 0x18ac0e285f90bf6 0xccc2f08633049a 0x221a4a2c05d030e 0x7742808503076a))) (q (q (w 0x221a4a3c18703b2 0x140c1da834b0066 0x24a410748878a02 0x221c0d1819d0036) (w 0x24a64a385e5088a 0x24fc479877f037e 0x172c19987f7128a 0x147c02e81ad030e)) (q (w 0x24fe1b085230a4a 0x24fc44d84170c6e 0x24fe20b85250b96 0x2ea4a3c0e10241) (w 0xc403f494982e6 0x253613683229297 0x232641688c9127d 0xa6249fc2250559)))) (q (q (q (w 0x33c145494f81c2 0x25460b684d2819f 0x254e03b80730e01 0x106a4aac56f0a01) (w 0x190400349578912 0xb0c44546418c86 0x222e08284408c87 0x222a4acc4630bc9)) (q (w 0x1f541ff882d069a 0x38441a495b9192 0xffc445495d8916 0x23ae2af88ea92bf) (w 0x257a4b0c48b09a1 0x6044a74963869a 0xb0c4ac496582fa 0x105c28f84c50b96))) (q (q (w 0x256c4b1887d0f0e 0x20624acc82d1192 0x191c08d812101fa 0xbbc0fd86910c92) (w 0x1f44134832505ee 0x5b43e6874b0f36 0x25640e287710462 0x256c4b1805d030e)) (q (w 0x7124acc82d1192 0x2352489c1871226 0x183c30685610b4e 0x259e080811e91ab) (w 0x19243238819000e 0xbdc17781fb0d22 0x1d2c3cd848b11aa 0x6fc3b8816d0f9a))))) (q (q (q (q (w 0x36406f89130462 0x21f43c3895901aa 0x17419989630f9e 0x232441685230a3e) (w 0x5b440f464792b6 0xe62348c0e10c93 0x23cc3b84819825a 0x191e31b864690fb)) (q (w 0x76a46ac5f30c59 0xc3416041db830e 0x232432388d692b3 0x147c26285cb082e) (w 0x232606e81208c8f 0x18dc2e585251135 0x354240842c91af 0x21f643e87d092b7))) (q (q (w 0x22424b1c16d11b1 0x41415f489188ba 0xda41ca891292d3 0x6fc16185e508ba) (w 0x17442c851f0b96 0xafa42cc333030e 0xd34489c4410b5e 0x414489496b820a)) (q (w 0x25be1a4850292db 0x21f24b8c5af0881 0x20b40d6834d12da 0x1174432497390b2) (w 0x61c199897306c2 0x21640e2820900ba 0x190a42cc05d030e 0x190e0c381bf1272)))) (q (q (q (w 0x190c3b788f30f85 0x20b402e81ad0666 0x190e32388590f82 0x25aa42cc26911d9) (w 0x22ba432c82d035a 0x23dc3e148af85ea 0x24a24b5c647105a 0x1f0402e81870666)) (q (w 0xd844b5876f037e 0x147c2e588650f72 0x191e46b86470a46 0x512432c05d1071) (w 0x9b419249298252 0x25ce04680b692d7 0x25d614b85a90c19 0x1402432c89110c9))) (q (q (w 0xda422e85e503b2 0x15640e2805d0666 0x61c2e588650412 0xda6291851f00ba) (w 0x6fc35b864f11d5 0x1d2c3e6887d070e 0x1234242896d0f36 0xc3c31a85e90c1a)) (q (w 0xd3444a830d0622 0x14940d681870b96 0xd841df82f5105a 0x21921b4c64706d2) (w 0x235c3fb864706c2 0x193c4b687d48c9f 0x20b40d6834d06d2 0xfac269436991ae)))))) (q (q (q (q (q (w 0x21f61a484308c9f 0x10c246bc3490865 0x4a4069497781aa 0x25ee189863492f3) (w 0x6b41b4896d0f0d 0xd84321882d069a 0xda43c78864905b 0xda6323882d0c86)) (q (w 0x2c405c808f07ed 0x191e31b889a8c87 0x1072416c12d0289 0xb942e3486581aa) (w 0xbe430542e785ce 0x20f4363497d8aca 0xc2a41ec4c3070e 0x17ec4bd497f85ba))) (q (q (w 0x260624588de92f7 0xaba4c1c48b09a9 0x25b43e449858352 0x238444b49878e56) (w 0x225c44a8786912f 0x21b40d68633061a 0x14942e5851f11ba 0x18ac2af8944912f)) (q (w 0x147c2e5889706c2 0xa6a44bc5250a46 0xf5440c48dd831a 0x2066199816302be) (w 0x140247fc07711fd 0x26262818945876a 0x139a4c5c3390865 0x1dc0ea498d879a)))) (q (q (q (w 0x168a4c8c269131f 0x23cc3ee499387da 0x18ec1b481ad0e56 0x10242174995912e) (w 0xd340d68986932f 0x261e1b488970c76 0x18dc3ed892b110d 0xccc0c388910c76)) (q (w 0x172c31d87db00ba 0x1dcc0df85230a3e 0x18ec4c38361132a 0x179228fc369112e) (w 0x16ac289452388ba 0x2152448c441110f 0xfb41bd485588be 0x24ae04e80b8912f))) (q (q (w 0x14aa4c3c4610bc5 0x26562e5854509ea 0x83a4ccc08d0295 0x103c227499b8b0e) (w 0x267e2a285e0933b 0x267a4d0c3390a09 0x89c0a5499f8b96 0x26962d585169347)) (q (w 0x13a24d3c1b30a31 0xd3429649a98936 0x26b61ed84ee9357 0x17924d7c4810865) (w 0xdf24d8c5cb0a8a 0x26d603a89b387da 0x26de0d6834d0a55 0xba24dcc9a50881))))) (q (q (q (q (w 0x116c44049bb8256 0x26fe0958144937b 0x7124e0c5610a09 0x1f2a0e2c24d00b2) (w 0x1f424e1c7bd07fe 0x91c43349c586a6 0x271e029852a90cf 0x18b24e4c4f50a59)) (q (w 0x170c15549cb8b76 0x273e19c837c939b 0x1a4e8c5c3055d 0x88c28246518ca2) (w 0x275603a837c93a7 0x14624ebc3530881 0x24fc15749d986a6 0x276e2bb8634927f))) (q (q (w 0x10b24eec3ed0df5 0x92c47549df894a 0x278e27c861693c3 0xaf44f2c30d0c5d) (w 0x1a924f3c5a90bd2 0x141245fc387117e 0xc4c31749e98b76 0x18ca4f5c8eb041e)) (q (w 0x206a318c6310b66 0x61c0e2463387ae 0x71e0c381c6838b 0x1632145c1890515) (w 0xccc1b5458d8ab6 0x105619a841486d7 0x15d21a5c3310695 0x6140d545758ab2)))) (q (q (q (w 0x206e2e688e28357 0x148a067c2e5019d 0x61443342e58b9a 0x15ae2a8856a8a47) (w 0x6ea2b4c5510ad1 0xca41a041bb82fe 0xd7e195835e8683 0x160a2c0c5530b01)) (q (w 0x154c2bf45838aa6 0x13ce2aa84f28aff 0x65a0cac17d0329 0x5f40c9419782fa) (w 0x219e2ac88aa8327 0x1a40cc1751031 0x1914003464d8c9a 0x1e32580068c8b))) (q (q (w 0x7ea325c68d03f5 0x1a4c0fd468d8d1e 0x1a3e357838683f7 0xe1a349c6b1070d) (w 0x1adc1c346af8d6a 0xe1e35c83868d63 0x13ca35ac6d309e5 0x1b5427946b78dae)) (q (w 0x1ae637c85f089e7 0x1a0a2f8c6f70be1 0x1bcc37146838de6 0x192e379864a8da7) (w 0x19e2347c6f30d1d 0x1bd436d46798dea 0x191637a86448dab 0x1a4a346c6f50d19)))))))) (q (q (q (q (q (q (q (w 0x1bc432f46938dea 0x19ee378867a8cbf 0x1a92343c6f10d0d 0x1bc435a46a58de2) (w 0x19f6375867c8d6b 0x1a36bc6eb0dd1 0x1bac0fd40078dd6 0x1abe37586ae83f7)) (q (w 0x196a32bc6cf0cad 0x1b3c331465b8d9e 0x19d636786748cc7 0x1b0a353c6cf0d4d) (w 0x1b3c36646c38d9e 0x1936367864c8d9b 0x1a02358c6cf0d61 0x1a8433746818d42))) (q (q (w 0x1a2e350868a8cdf 0x1a72332c6a10cc9 0xe4400d469d8d42 0xcd619a801a8723) (w 0x6a198c3310035 0x1eac00d46a18e82 0xc9e193801a8d9f 0x6a199c3330035)) (q (w 0xe2c00d4337866e 0xe5e1cb801a8717 0x6a36dc76d0035 0x1edc00d46e38f32) (w 0x1bae3d7801a8dd3 0x6a378c79d0035 0x1c9400d46f38f4a 0x1bde3d0801a8deb)))) (q (q (q (w 0x6a37cc7830035 0x641cc401b8e0e 0x1c1e3a283988033 0xe62007c00f0731) (w 0x1d6c3834015802a 0x33e0c480ce8733 0x1b3a350c17b0d41 0x1d0c19346cf8eb2)) (q (w 0xcde0c58336864f 0x13ca35bc1830d6d 0x60c35a44f38306 0x1b6e39d86da8d6b) (w 0x1ba2371c7490dc5 0x1d7c37546e98ece 0x1bc63a686f08dd7 0x1bd2379c7550de5))) (q (q (w 0x1d4437b46f58e3a 0x1be639f86f88def 0x26d200dc6ff0035 0x152c32946ff8a82) (w 0x9fc13e889e8ca7 0xa6c14b81910e0f 0x5400c87b28e4b 0x186a3a0c7f3001e)) (q (w 0xa1c15747458456 0xd4c3c5476d8342 0x101c1aa89048f07 0x264a3ccc43f0886) (w 0x1c40eb479d8a7a 0x1e9611089e08f43 0x10c23d0c26b0f41 0x9e415e47ab8672))))) (q (q (q (q (w 0x1ede0b688de8f5f 0x227620184011139 0xa5a455c3e906f9 0x17cc317487390e6) (w 0x264e0d681d091c7 0xe1a4dac0fd1209 0x168a1f0c3e107ce 0x26ea428c4d510a2)) (q (w 0xae40ea49bb850a 0x166a4f6c11f13c3 0x7424f7c5510aa6 0x34a4f8c17f02fa) (w 0x4a41438411021a 0x1ebc15849f381d6 0x27de06a811313eb 0x1b7e35886df0ad5))) (q (q (w 0x3f44fcc2830579 0x27f62e888e293f7 0x186a4ffc5af0579 0x7ec34f4a018bee) (w 0x1c33042fb85f6 0x280e0d985168d3f 0x12cc502c0f50859 0x28261dc861a940f)) (q (w 0xafa505c0870175 0x15842cc4a0d8362 0x284604680b0941f 0xf9c26a4a13812e) (w 0x285e1e58598942b 0x47a4dac1011369 0x182c3fa4a1980ee 0x10b250dc5510aae)))) (q (q (q (w 0x155c3044a1d81aa 0x288614085b0943f 0x19fa511c5ed0c19 0x18d2512c1970c9a) (w 0x6bc0ea4a278ba2 0x43408787b29453 0xcb4194841a9457 0x28be16482b2945b)) (q (w 0x145a35dc68f0d75 0x8cc1604a318b5a 0x174422c4a33846a 0x28de11a82ba946b) (w 0x74a50fc551143d 0x183a51cc17f02fa 0xbbc5114a3b842a 0x1a7e34f80e8947b))) (q (q (w 0x48251fc04b0a2d 0x144a520c06b01be 0x28fa521c3c70796 0x36424a4a3f8092) (w 0x1acc35789050d82 0x291e2048430948b 0x292620480f50f55 0x1a7a525c3dd06f5)) (q (w 0xf41984a4d817e 0x294603b8120949f 0x259a529c3eb06f9 0x9c0e94a5580ca) (w 0x28ee10b8a3a94af 0x10c252cc63f0c5d 0x293a52dc40901ea 0x3ec2284a4f830a)))))) (q (q (q (q (q (w 0x297e2f4863494bb 0x2032530c36107b1 0x11621d0c39d0742 0xbdc44f4a63838a) (w 0x299e2f5860c94cb 0x29a612d82610d29 0x6400780150de1 0xc441914a6b8f9e)) (q (w 0x29be2dd863494db 0x106a538c40908b1 0x12843a04a738802 0x17dc30e4a75896a) (w 0x2ec0a880b494ef 0x29e61a6845082a3 0xde253dc087016d 0x16ec2934a7d8672))) (q (q (w 0x11b42614a7f8c56 0x102422e842c8987 0x2a0e31b88489503 0xfda542c5830b35) (w 0x6141554a87879a 0x16fc1574a898312 0x3ec1a684589517 0x6400a86ea951b)) (q (w 0x3bc1994a8f8fde 0x2a4e17b83249523 0x234254ac2850561 0x2a5e295852704a2) (w 0x2a660c681b303a1 0x226c54dc2530b19 0x28245414a9d93fa 0x2a7e240885e9413)))) (q (q (q (w 0x52a550c4110669 0x25c0584aa3811e 0x2a9e09d80b2954b 0x294a554c1b30b05) (w 0xf1c2694a5380e6 0x1e5a555c3dd06ea 0x6dc15d4aad945a 0x6e415f4aaf8622)) (q (w 0x1a54499864d136a 0xf141e085129563 0x2ad613c85b09567 0x2ade195832906e9) (w 0x1724293851f0a51 0x2ae61e9836a8a3f 0x21d255dc63d0bc5 0x10542e348758c76))) (q (q (w 0x2afe2528432957b 0x271a560c5610a0d 0xfbc2d1405180a2 0x15e41a88512938f) (w 0x2b1629b87749587 0x1ffa563c40b0861 0x14f43bd4ac9934a 0x2b362e585e09597)) (q (w 0x171430e84fd0861 0x14a2567c2ad0b7e 0x14021b4c52706d2 0xffc3ff4ad189ea) (w 0x2b5627a84fe95a7 0x102422a4ad78a8a 0x2b6e07586da95b3 0x172c2a284f506d1))))) (q (q (q (q (w 0x3fc081865095bb 0x1e6635983870f32 0x238a56fc0830059 0x3c44c24ae18b92) (w 0x217622d885c95c7 0x187a4d9c0731365 0x3c456d4ae5894a 0x121425c84d095b7)) (q (w 0x2ba624688de95cf 0x28ee17b8a3b0649 0x2bae23684730839 0x2bb60bf81810575) (w 0x2bbe196832b1115 0xca419680e1083d 0x2bce27a85c695e3 0x10b257ac4f50f45))) (q (q (w 0x1eda57bc42b0076 0x122c5164af98916 0x2bf60b6811a95f7 0x16c257fc41f0f2d) (w 0x9540b14b0184f6 0x6a41934b038c62 0x2c1615682b3050e 0x116c583caef0f35)) (q (w 0x2c2e445879a9613 0xca4195853d1261 0x32c0798326961b 0xf6c29e8ab6961f) (w 0x2c4e0d089f49623 0x1eb258ac17709cd 0x6a41584b17961a 0x2c6e0d082b29633)))) (q (q (q (w 0x1e7a58ec2d31441 0xcac2204b1f962e 0x14f43d64b21865a 0x2c962408a2c9647) (w 0x2c9659284a70f2d 0xcac593c54306f1 0x174c22a4b298652 0x2cae11481aa88ab)) (q (w 0x2cb6197832b1405 0xc9a594c0771651 0x652597c0cb01e2 0x1edc3d64b318cf6) (w 0x116c240879f1667 0x2cd61a4842f148e 0xc9259bc7230812 0x1e8c08c85130b26))) (q (q (w 0x151c55b83790f5a 0x16c428186050a5e 0xcb419582790b86 0x2bd259cc32f0652) (w 0x79c1bc85030a6e 0xac409c803f00c2 0xca41958b39130a 0x4e6594876b0352)) (q (w 0xf6c03980b30e09 0xca41958ab706f2 0x3c49c80a51646 0xcc01b83470296) (w 0x12043d487430272 0x107c57d879f02ea 0xc9c59b8797155a 0x1e6c194832d0252))))))) (q (q (q (q (q (q (w 0x4e6597872315de 0x2c3c0948b35064d 0x1e0457887970812 0x1c8c577879b0272) (w 0x21f209cc7b5025a 0x1024583487d961e 0xc9c252887d15eb 0x2cbe256884c90fb)) (q (w 0x2bc43c08b35860e 0x1c8c43e87230f2e 0x4e658f81290272 0x2c3c2598a811615) (w 0x2bf243ec32d0656 0x21f43914b3781aa 0x2ce62b6861c90fb 0x2c6618380f11631))) (q (q (w 0xcbc19685e90b61 0x4e431b87b09677 0x2cf459d861a967b 0x15b40074b3b84f6) (w 0xc5430b88d50b16 0x18dc3d485c90be6 0x1e0459d88bd0902 0x1d0c51684811632)) (q (w 0x21f43cb83270f52 0x21f609681390f62 0x17242f983150c5d 0x117c5834b198c7a) (w 0x2cee31e8878960f 0x1daa59ec3e90f59 0xddc297807710da 0xca41958b3d06ea)))) (q (q (q (w 0x2cf659d879f0e46 0x1402582c0f11609 0x184c582829f0bb2 0x16fc59e83070b86) (w 0x5342294b3f8b72 0x176428180370296 0x1e6c582829f0bb6 0x2cf407885c315de)) (q (w 0xc1c59f85b90b8a 0x21f406787230b7e 0x21f619381390f62 0x114a582c3f309d9) (w 0x2b8259ec5cd08ba 0x172c2ef4ae18c6e 0x277e23089de967f 0x10ba43ec12910f9))) (q (q (w 0x21fa5a0c42d0766 0x1c8c57a8327161e 0x2bd61b0881290ff 0x1c8c43f845d1615) (w 0x4e43d8832d0656 0x14ec596487f8252 0x2bee57d879e9617 0x21f43da887f0f2e)) (q (w 0x21fe2bb851290fb 0x177a587c545167d 0x12042734b438a8a 0x2d1e2a0876a968b) (w 0x2d2631d85c90bbd 0x2d2e09c87b110fa 0x14bc2a58b2d0ed5 0x2d2c596c5450f46))))) (q (q (q (q (w 0x1ec443e8723160e 0x5dc27641398272 0x113c02d845290fb 0x2d2e25584e8960f) (w 0x2d36194832b1261 0x2d3e087836308a1 0x1e0420f80e10e45 0x18dc194832d10da)) (q (w 0x11745834b518b9a 0x1daa5a9c5cd0812 0x2d4c3cb8b511616 0x2bee22f8afa9617) (w 0x18ec3cf848b1559 0x1ed457d85cd0bbe 0x2bee5a987971616 0x4e2585caf10f01))) (q (q (w 0x2d1a57dcb2d15f6 0xd9c4ca4b478382 0x11625a3c7ad168e 0x117c2284b51821e) (w 0x17341b3852b00b2 0x1e7c5a687ac96ab 0x1e8c5a384f516aa 0x2bee09c8b2d15f6)) (q (w 0x172c5a1c63b1685 0x2d362b881aa968f 0x1e6c5aacaef0e45 0x5d42744afb95f6) (w 0x2d662dd851e96af 0x10f25adc88b0e45 0x177a5aec32d0656 0x2afc5afc5b709f2)))) (q (q (q (w 0x18ba4efc9df105e 0x172454dc62b1536 0x2bec58b87b0957f 0x2d861b18458962f) (w 0x2c1a5b1c0a302c5 0x2ada5b2c5b30b7a 0x83a5b3c3db1646 0x2cc05c808d04e2)) (q (w 0x1840398705012e 0x1dac5b38b2306f2 0x1ea43a1832b1652 0x4ac591c1750652) (w 0x2c5c3cf81390e46 0x57a09ccafb0f62 0xc8408f830d01f6 0x21c382816900e6))) (q (q (w 0xbf44f98b23064e 0x5d40a2814305d6 0x4e609c8aef0f36 0x1c1606a80f515fd) (w 0x1e04194832d0272 0x2c94584879715e2 0x103421641398e46 0x2bfe116857495f7)) (q (w 0x10b2584c4f50a05 0x2c8e2048b17894e 0x2c8c55681751689 0x4e4577879b16ce) (w 0xcac1bc4aad8e46 0x1c145564aef8652 0x139a382c329065a 0x2bc43914aad9622)))))) (q (q (q (q (q (w 0x1c1638287970f02 0x1c1425381391559 0x11fa09cc7ad02ea 0x152c2ef47058bf2) (w 0x23f617b88fc955b 0x139a578c19703ad 0x2c8e2558b1182ea 0x2c9613683ed0b41)) (q (w 0x15d2594c17509d9 0x18ec5944b458456 0x11fa5b3c1390f62 0xcac1bb4b698936) (w 0x2d9c1ed80770652 0x2dae2078b0696cf 0x2bca5b3cb670e45 0x15242f24b6d8b96))) (q (q (w 0x1ec431d8aac96df 0x17245b3876b0272 0x2ab25b3c1390f62 0x2d6c3cd4b718b92) (w 0x4e43d88b6708be 0x2ada09cc32d0656 0x1682195c3e90a82 0x2d9e2bb8b5b84d2)) (q (w 0xcae09c832b0f3d 0xcac3b5886d1615 0x173440d87970e46 0xcae5968b550f36) (w 0x1c8a585c2f50529 0x2cb622e879715f2 0x2a0457b80c9064d 0x2ccc2408453160e)))) (q (q (q (w 0x2be43cb84090b9a 0x1e7c5aa879b165a 0xaca391c7230272 0x232c1a586150076) (w 0x68417285030a02 0x18dc3da4b2d8586 0xaf2195c32b0e46 0xcac3d6472381f6)) (q (w 0x2cce17583208657 0x2c7a5aac0d51249 0x4e619587b10272 0x106a195c36b089d) (w 0x103c2294b1f8916 0x140c59584fe96e7 0x22b430e4b2b8b82 0x2dd60b78324915b))) (q (q (w 0x178a5bbc3db09d5 0x129421545e38c6e 0x2dee31c883296f3 0x89c0d54b7d894a) (w 0x2e0629b851296ff 0x140a5c1c3070561 0x38440f4b85884e 0x2e2641582be970f)) (q (w 0x5400780190dc5 0xc4c4dd4b8b8f82 0x114c1b38aa09377 0x212a550c5d308a2) (w 0x50a425c367012e 0x227a5c6c4ab011e 0x2abc15f830f017e 0xffc220489f8576))))) (q (q (q (q (w 0x2e462e78526971f 0x2e4e1d3846d070d 0x202a5cac4610bbd 0xf40d54b97820a) (w 0x18241d183749733 0x134a5cdc56307ca 0xaba5cec37b022e 0x14cc5614b9f81ea)) (q (w 0x83c45e8a769587 0x36c071865094ef 0xc5431b862e9743 0x122c49e4ba38be6) (w 0x5400c86f4974b 0x18ba5d3c731001e 0x2ea62de85b70c72 0x2eae29b853d0fcd))) (q (q (w 0x2eb6082882b0579 0x185c11582db041d 0x12cc3e142db8c36 0x3c5474baf81c2) (w 0x19445c94a8f8fde 0x183414b860b004e 0x127c5474bb1852a 0x1c1c14b4bb38962)) (q (w 0x26762e8899c8e0f 0x24925dac36d099d 0x9cc0f64bb78832 0x14125dcc07d0336) (w 0x28340ca4bbb8ae2 0x24cc326867b0212 0x86c3074bbd8d2a 0x9541eb858c977f)))) (q (q (q (w 0xbe45df829484ab 0x7f4103830a977f 0xafc02684409783 0x6045854bc38212) (w 0x5fc15f4bc582fa 0x2f1439e4bc78302 0x2161d48084978b 0x28e21d4c0f10d41)) (q (w 0x5b450c4a3980ee 0x27c613489f09793 0x2f2e0cf802f03dd 0x27c2038c0710241) (w 0xc344fe4bcd8a7e 0x17141574bcf95da 0x1d8429e875c97a3 0x2f565e6875c97a7))) (q (q (w 0x2f3c15f81050e95 0x18e45e7c18102fe 0x17cc59d4bd78e36 0x2f66007834a9677) (w 0x25a25edc1a712a9 0x1d824b4c18102fe 0x2f3c38d4bd597aa 0x1584175861c979f)) (q (w 0x13542d183250902 0x2f7613683ef02de 0xacc1568199118d 0xba2463c75702f6) (w 0xa8c350820f0196 0x1d5c0bd819f0332 0x14742928bca8547 0x171414384590d42))))))))) (q (q (q (q (q (q (q (q (w 0xa8e46382a30556 0xa8a425c07b1095 0x1d4c2c3884b060a 0x174431a85770a2a) (w 0x5fc38d81050e96 0x3ec0c1875702f6 0x2f3439c830d178e 0x1d845ee86fd15da)) (q (w 0x2f3c2f9875d0c6e 0x1162151cbd70e9e 0xea2463c5c70a42 0xea615088c70822) (w 0x231c0cf84110d41 0x14945dc48c78562 0x1164350820f0a3a 0x231c2e28287050a))) (q (q (w 0x161c42583050752 0x18d42bb85150ea6 0x1c6c082874b0ba2 0x1ce45ee86fd0546) (w 0x3ec5768bcd061a 0x18dc3ae8761178e 0x1d5c0bd817f0be6 0x2f3c5eb874f0306)) (q (w 0xea64b4871a8547 0x2f3c151863717a5 0x117c2e68b428547 0x145c07d8a788d43) (w 0x60c0c0817f057e 0x1d4c31d85df0a5e 0x1bf62e6845f0d42 0x9a42a089ed0645)))) (q (q (q (w 0x1d3c0b680770eba 0xb0c39c871b0dfa 0x212e4f8875c8dfb 0x1d1a463c54b0bc9) (w 0x1d942a582e515f2 0x1c6c3ae86fd0546 0xd2a425c84b0e72 0x140c0198969876a)) (q (w 0x68427a86530a02 0x150429987390ea6 0x1d5c29782e50eba 0x212e42586fd0546) (w 0x18d44f8c5bd08b1 0x21d25a1c34d14f3 0x212c3a74bc788be 0x28e237ec6fd178e))) (q (q (w 0xea43a5484b8a82 0x18ec2f046fd8dfa 0x122c41a4a398b92 0x2f362b4860a9797) (w 0x2d0a5e9c6fd17a9 0x14c428a85170aee 0x1d840c1817f0eba 0x2f620c1c5d10dfa)) (q (w 0x6842818501076a 0x116c1b08b438a8e 0x16f42fc845308b2 0x2f562e887570b76) (w 0xed41078bb90695 0x68428182e70a02 0x14940b1815f0c66 0x116c29083670a3a))))) (q (q (q (q (w 0x5ec229845909c6 0x103c5a1417b8eae 0x16143ab85c10812 0xb9c0bd862e85cf) (w 0x17445ea86350b0e 0x2f4c39c81830ea6 0xdd20bdc3a90e96 0x14f41f484811492)) (q (w 0x11641a684690f6e 0x18fc31785bd08a6 0x1d2c2e882a30eba 0xc340bd874f0752) (w 0xafc07d871b15da 0x1bf43b0818102fe 0x60e447858082f7 0x14a4151c3d31071))) (q (q (w 0x14860bd8bc485cf 0x18ce0bd89650e79 0x285237ec2eb10dd 0xd4c47c47538912) (w 0x21be1a988f48eaf 0x12524b2c5bd0861 0x14843b24a15873e 0x212e425875c9493)) (q (w 0x1d2c40d86371491 0x212c39c854b0752 0x18cc3a343a98e36 0x185a1d4c71b0752) (w 0xf41a54633896a 0x14845e78764807b 0xc5c18c88508e37 0xa5417585f3112a)))) (q (q (q (w 0x5fc3ae853d07d2 0xea43b0817d0302 0x5ee3a7817b0e7a 0x5f638d86391491) (w 0x5f4290817b0ec9 0x5f619784f282f7 0x1ada0bfc32f0d69 0xeec57f4181865e)) (q (w 0xeee2048b3c8753 0xda2279c5c90bc5 0x17445d143698b96 0x178e0bc8b8c8a43) (w 0x282235ac5511725 0x154436f46b78be6 0x1c6e2e88a9c8dbf 0x2cb239cc2651525))) (q (q (w 0xe241fc473d8a96 0x18dc35b43f987f6 0xe8624783a087f7 0x1ade2418489070d) (w 0x16c23a3c5431589 0x18e444d474b8302 0x17d4250885e8e9f 0x41403b811c8ebb)) (q (w 0x101c07f84408ec3 0x13a2425c3530ecb 0xb3c15d4a0988ca 0x24d428a4a49859a) (w 0x2a4e11b8235126b 0x1eaa54ec3530a25 0x41408e47ab87fa 0x2bb62d5841c958b)))))) (q (q (q (q (q (w 0x12fa57fc0ff087d 0x2cf63498b2d8d8e 0x1162548c0f71521 0x2e362e88b43881e) (w 0x2e4e0838283057d 0x2e8e247890f0835 0x106c306802914c9 0x160a532c17b083a)) (q (w 0x19740724bb9847a 0xdea5e2c17b0c82 0x21061a788410786 0x28925e7c213032d) (w 0x84c06f80e101b2 0x1dc0ea81d3023a 0x18842e34a2582f6 0x161c31a46218c4a))) (q (q (w 0x14b42ad899a8c4b 0x4245e2499b8b9e 0x22725e9c105020e 0x158c20e8421067e) (w 0x18725eac17b0c0e 0x8f42d04bd7895a 0x85c36f4bd98466 0x18325efc5990b42)) (q (w 0x1240854be185ee 0x5725f1c2bd0576 0x9f44074be582ee 0xfd41f9800e901f) (w 0x134c1cf84d097cf 0x1c960bd872497d3 0x1a320c17b0c81 0x5ec322400782f6)))) (q (q (q (w 0x22760bd889c8c8b 0x2412328c17b0ca1 0x5ec326490582f6 0x1a560bd86948c9b) (w 0x24ca34bc17b0d2d 0x5ec325493382f6 0x1a360bd868c8c97 0x214a0fdc17b03f5)) (q (w 0x5ec534485382f6 0xbee0bd82fa94d3 0x1a7a522c17b1489 0x5ec526469f82f6) (w 0x26d60bd89b4949b 0x1e62558c17b1561 0x5ec44f479982f6 0x1c1e0bd8706913f))) (q (q (w 0x2e825d8c17b1761 0x5ec5de4ba182f6 0x2ef61ee885282f7 0x1ca25f5c0ed0db5) (w 0x6ea5f6c73508ba 0x1b025f7c64d0d12 0x2fce50a8bf18d5e 0x1c9a5fac64d0d29)) (q (w 0x19fa5f6c5d517da 0x191a5fbc1950c9a 0x117c55d4bf98b92 0x2fee1f485a09577) (w 0x6400780150ded 0x19441c34bfd8fb6 0xc941878a6897ff 0xd3c1ba4c018642))))) (q (q (q (q (w 0x2702602c3dd1807 0x27743994c078b86 0x8b4115814a93bb 0x24560c389149813) (w 0x302e34786bd0921 0x3036550836b08a1 0xa5414b802717ed 0xd545d0818097ef)) (q (w 0xd9c2954c0f86a6 0x2f12608c5d30382 0x12e43594c13817e 0xcec5ff4c158976) (w 0x16ec2e182e8982f 0x26ae0d689aa85d3 0x306613d81050579 0x306e2ac855f0c31))) (q (q (w 0x13fc01ec03d0a01 0x30762ae8559071e 0x1a8a60fc1ad0a59 0x1742934c218c96) (w 0x26b41ba4c238a52 0x30960bf86b2935b 0xaea5a8c36716a1 0x18aa613c27b0366)) (q (w 0x30a62ad855f0ba2 0x2682615c1b311fd 0x15640eb837d031a 0x38408e49a18aba) (w 0x30be1728c1c985b 0x17345a984090655 0x30ce2ad86309863 0x15742ac854d0a01)))) (q (q (q (w 0x30de2b28852986b 0x41461cc1b311f5 0x30f60d981d49877 0xce43e7835306e9) (w 0x15642a584ff185e 0x173c3164c2f8aba 0x30fe0828b888c5b 0x2682553caa709d5)) (q (w 0x200c3fb49a180ee 0x310e01d834a9883 0x15641c782b30a0a 0x16bc4454c458aba) (w 0x157c30b4c47857e 0x2e6427f4c498ab2 0x15641018b998a02 0x5fc2d84c4b8aba))) (q (q (w 0x313e06185b0989b 0x13aa628c107087d 0x80c13a4c53894e 0x15644624c558412) (w 0x5b439848c58aba 0x18d4186832318af 0x156c2af87db0b9e 0x27fc4454c5984b2)) (q (w 0x231462a49ff820a 0xbd45eb87f698b7 0x15642af831f05d6 0x173c31a4c5d84b2) (w 0x317e2ad855f061a 0x316462d8c5d0f1d 0x315662a854718be 0x310262cc45f1071))))))) (q (q (q (q (q (q (w 0x15642af82eb05ea 0x14040c688b69883 0x307262dc55d0ab2 0x18d262dcc5b1882) (w 0x222262ec55b0abe 0x1e3a630c55b0abe 0x318262dcc5b118a 0xbd418f4c638ba2)) (q (w 0x319e0b6832298cb 0x31a629c80771879 0x31ae2ae85590a01 0x26e2564c3531591) (w 0x9d24dcc35d0212 0x316e104820318b6 0x133c61484b90f9d 0x158c30382ef10a6))) (q (q (w 0x168c2bd87f7043a 0xfa45fd85791836 0xc3418f82eb0fde 0x9643d4854f1866) (w 0x316c2978c550fca 0x31be12c832298db 0x2e3c17588030f81 0x18d42e4863f064a)) (q (w 0x318c3e7810506a6 0x15642ad855f0e62 0x131462a87e504b2 0x31b462b8c6f061a) (w 0x31b633d893298af 0x31be2f584870c11 0xbac2dc8889063d 0xec6228889855e)))) (q (q (q (w 0x9642ad855f0692 0x31c62ae85590a0a 0x156c2af88890565 0xd2c07a888984b2) (w 0x15641c7850518e2 0x4641bc4c738aba 0x1f3c19c8353124a 0x157c31a85d10a0a)) (q (w 0x1f942ae85590ab6 0xc343988c7598aa 0x1e3c17a8325063e 0x1fdc0f081e518e6) (w 0x824101863904ea 0x1f6c62d852f04b2 0x109c4d64c7398ae 0x14141a583390852))) (q (q (w 0x354493878f18e2 0xd4c2ae8559071e 0x30a43e78c550fca 0xc7c1868c748853) (w 0x22243c782f5064a 0x185a214c2590852 0x22262ac855f095a 0x22243fb81790851)) (q (w 0x7840f282770e62 0x316c29782090406 0x78662b87db18e6 0x156c104c30d0c61) (w 0x6cc51882ba84ef 0x9dc62a87e50853 0x1f9461487cf06a6 0x14bc0f0877918aa))))) (q (q (q (q (w 0xaaa0f0cc7318b6 0x1dc0eb48898b72 0x1bba518c18d135b 0x63414a4c558d2e) (w 0x316e2bd885298af 0x2fe2638c2930649 0x9a46334c738ab6 0x157c2e4862a98eb)) (q (w 0x2e742214c778ab6 0x2e761f483530a66 0xc7c46282690ef1 0xfa41a9891898f3) (w 0x14d439882e50f9e 0x1f944628779183a 0x1fbc2ae855b0a3e 0x307663b863b0fb6))) (q (q (w 0xfa42998c2f1895 0x156c28f87e5183a 0x1fbc31d87db0aba 0x9a46154c1d98ee) (w 0x1cc41618779185f 0x156c28f87e5183a 0x22da60ec7ef0aba 0x30743c78c4b85ea)) (q (w 0x31cc3fb8c6b031a 0x27660d989d8983b 0x1de2635c0e110e5 0x75a639cc1d0a96) (w 0x14bc4d04c7b831a 0xfa46398269183a 0x1f3a60ec7310fde 0x18ec63b4c73972e)))) (q (q (q (w 0xc9260ecc1d0fb6 0x15c1b54c7782da 0x31fe134831e98fb 0x26d2640c0290d3d) (w 0x35c5584c8380da 0x321e0c68504990b 0x133a644c9b51265 0x3f408d4c8b890a)) (q (w 0x323e13e8294991b 0x139a648c2810575 0x32562538c9388b6 0x1b6264bc48714e5) (w 0x1aec1f84c998c96 0xdf41d184d487e3 0x191434d46bb87c6 0x1a6e137806d00ce))) (q (q (w 0x15642af830717ad 0x4640708af097af 0x29cc57586770052 0x1ea42a788530c96) (w 0x326e03b837c95e3 0x24125ebcbd70f1d 0x31fa64ec9330362 0x306c1758c33061a)) (q (w 0x306e3bc87ef0c72 0x3112619c5d118e5 0xbd43c782c91462 0x3174186831f05d6) (w 0x14fc39884171866 0x1fbc60d87f70ef2 0x1de41348c1d0fe6 0xd4c4454c338fde)))))) (q (q (q (q (q (w 0xffc2e787e5188b 0x2bc45ec82c098e7 0xf2c2b18565020a 0xc7c17786070b42) (w 0x1de43f7853f061a 0xc8c60e87f30e62 0x157c6398635061a 0x28a264fc7310ab6)) (q (w 0xbbc41a8af10232 0xc34191831f0c0e 0x327c1e18c730c6a 0x158c2b2855b0abe) (w 0x1fbc3bc853f0e62 0x1fdc6198c1d0fe6 0x6bc5784a299836 0xbbc4d083c311fe))) (q (q (w 0xc34191831f0c0e 0x28a43e785d118ba 0x14fc39885630aca 0x30cc60e87f30ef2) (w 0x9a43f78c1b0fee 0x2e22514c7ef0ef2 0x173c3f281050366 0x174462e4af198c2)) (q (w 0xc3457887cf18bb 0x3d45188a2e95e3 0xbac620878f18c3 0x2a6461a4c41863e) (w 0x1de460e85cf0fca 0x18d41868c409533 0x1f042ad855f1532 0x1de429f87311452)))) (q (q (q (w 0x9a460e87f30fde 0x1cc2514c7ef0ef2 0x318254cc77915e2 0x1cc43bc87ef0a7e) (w 0x1f02578cc1d0fe6 0xbd43c78af11866 0x1fdc54c831f05d6 0x1de413487db1836)) (q (w 0x23f44994a998fde 0x2e4c15f89050b52 0x4140d9806b00ca 0x1f3c3f2830f187a) (w 0x90431a85d10b9e 0x153c2ad855f061a 0x14fc398859b0f52 0x306c3fb8a290ef2))) (q (q (w 0x30743f987ef0fb6 0x17ac23686089867 0x1a4c1d087c0986b 0x12fc3c786c715e2) (w 0x153c18f82eb05ea 0xf2c2d18c350f52 0x28a43bc853f0b36 0x1fcc3f78c1b0fee)) (q (w 0x30cc3ed8a99183a 0x28a63bc87ef04d2 0x14fc51483e91341 0x1fcc39887ef0ef2) (w 0x12141f049a1983a 0x1942514c4d109a6 0x182a54cc0ff0206 0x2682578c5ed05e2))))) (q (q (q (q (w 0x1de63f7877904d2 0x1cc213bc63904ed 0x129462449a1975a 0x1fdc13b89a09837) (w 0x1f3c31c8c2884ef 0x1fdc3ed82771343 0x166c2b1885284ef 0x1f94298851106b2)) (q (w 0x169c2028c5f11fa 0x2e241888443087e 0x1ea42a78105061e 0x30743f987310fde) (w 0x7c4824c3384ee 0x46c499804d080e 0x2e24221843f023e 0x97c18d8105061e))) (q (q (w 0x1ea42a78c3304ca 0x1cc45d687310fde 0x2e2463187ce9713 0x1e3c2a38c789867) (w 0x1cc43f787791022 0x1e3c2a388c49883 0x31063bc8c4105ea 0x3ec15e82790b8d)) (q (w 0x15742af8409137a 0x50c0ac80b09893 0xd2c01b803b0066 0x12040d087130a0a) (w 0x18343c7816702d2 0x15641c788110642 0x1cc43bc81e10aba 0x55c22847138f82)))) (q (q (q (w 0x52c0a0836b09b2 0xd2c01b803b0012 0x31746148395071e 0x684282438f82ea) (w 0xbd43c7838f072b 0x15742ac871305d6 0x31243e08c410ef2 0xc7a1c7c5d118ba)) (q (w 0x30a617b871384ca 0xac48b83950f1d 0x2ac406f841f0672 0x16a42d385ed155e) (w 0x1ea42ae85590a9e 0x30a41c787310ef2 0x31243e08c410fca 0x1f6c1c7c9fb0ba2))) (q (q (w 0x2e243e787ef04ee 0x166213bcc330e62 0x30ce2d08b89842e 0x9dc3f789630e61) (w 0x2f5e0708bd684ef 0x1abe35786c10925 0x1aba360c3551209 0x20d41e38c418746)) (q (w 0x2f5c5c78aeb10d2 0x1fdc13b87a90a9e 0x2f5e39881050fb6 0x2f5c3e086391835) (w 0x1fdc4d087db0fee 0x122426a49a18fb6 0x37c023890497af 0x207c445811f01b2)))))))) (q (q (q (q (q (q (q (w 0x153c1ff8c15020a 0x306e39882770f52 0x1874624c4810f6d 0xc8417585590abe) (w 0x1cc40b687ef18c6 0x306c630c7cf18bb 0x1fbc398816d0ea6 0x311a60dc9a10fee)) (q (w 0x311e0828047008a 0x1ea42a78a450f6d 0x12e425d87ef0e62 0x1872639c01f04ee) (w 0xf9c26a8481060e 0x31ca63cc5590abe 0x41408d811f188e 0x2684398816d18f2))) (q (q (w 0x1fdc63087ef0fee 0x119c4314c619342 0xc3406a86350b6e 0x1f3c0828c190236) (w 0x3074262855b0abe 0x31743c7873102da 0x268460d87c118c2 0x153c59e47f78fee)) (q (w 0xce41ca49a18f52 0x15742ac846d14e6 0x2f0a1cac2770ef2 0x1b1c5d186450b52) (w 0x1fdc3d484bf1342 0x9dc1ff888b078e 0xe5439880df01b2 0x49e16a81268ab3)))) (q (q (q (w 0x19444fd8283018e 0x311c01183870cde 0x21a441a8ac5091e 0x41444583c70ab2) (w 0xffc13b87a90a9e 0x1cc43e787f7072a 0x1a3434242d58f1e 0x27fc18d85a0872b)) (q (w 0x15661e183c70796 0x183c539c39f0b45 0x306e2b183190636 0x183417583191625) (w 0x9dc3bc85eb08da 0xc745394b138fee 0x306c414860b0c12 0x3d458989a10ac6))) (q (q (w 0x1fdc08282770ab2 0x1f92589c7310fde 0x11cc462854713ae 0x2242239c2770ef2) (w 0x26843f283c70796 0x27ec34f48c598be 0x1b1c42586449343 0x23143f2837f097e)) (q (w 0x311c23989a118be 0x41408d811f003e 0x2c4c39882770f52 0x1f3c16a878f0f82) (w 0x6e42f58bb085ab 0x306c06b87e5118a 0x156449282bf18be 0xbd413d81051832))))) (q (q (q (q (w 0x1f3c13b87a90a9e 0xb543f787f70e62 0x18241cf859888e7 0x315c0f445598ac6) (w 0x6b403082c705ea 0x9ec08282bf023e 0x1f3c16a828d08e6 0x1fdc3bc873103c2)) (q (w 0x318c1c741e1983a 0x1f6c3f787f70e62 0xf1c1ba41e183c2 0xe540dd42d58786) (w 0xe562ac8852871f 0xc34239c63f0c61 0x1fdc26285ff0ab6 0xe523bcc1e1183a))) (q (q (w 0x1f9428881b711fa 0xd3414081ad1336 0x27fc41482bd0582 0x12ec25c81050ef2) (w 0x153c106875b0406 0x78413b87a90aba 0x80e3f787f70e62 0x1f3c2e8863f0c55)) (q (w 0x17fc2ad855f0406 0x30743fb81e1098a 0x30743f987ef0a7a 0x424010890483c3) (w 0x80e5c981d103aa 0x1c92106c3ff1745 0x235a13bc29b031e 0x12b4274439581e6)))) (q (q (q (w 0x156e10982948a9f 0x2e4a2aec5a50a29 0x12145de455f8366 0x12341f184d48e4b) (w 0x1d6e18788528e63 0x24123bcc2410b41 0xc3c499478f8212 0x1f0659889328f53)) (q (w 0x14523e7c1b91371 0xa5228ac2390482 0x9ec18f88950396 0x2f8c00386688fb7) (w 0x1f96245860c8cd3 0x106a3f7c33f0841 0xd9c29647f386de 0x231624084d48fef))) (q (q (w 0x7524d0c0e31209 0xf0c2d04b13809a 0x5a44a64b318796 0x2f8e0258c12977b) (w 0x4e41ff880b087a 0x307631c88e29837 0x194462ec35d0881 0x10c5c74c5f9532)) (q (w 0x6d60da835d03aa 0x124a630c46f0b61 0x1945894c638706 0x2c4e54c86510882) (w 0x52a639c48714cd 0x2a6435b4c798956 0x107426484bb0236 0x1340e94c9f87fe)))))) (q (q (q (q (q (w 0x40c03284411943 0x329635e84929947 0x214c36c85ed1799 0x182a36cc4870d1e) (w 0x1b646524bcd8bda 0x16643f646d98d1e 0x329e1d2841a994b 0x1adc20d839d09a9)) (q (w 0x19445e78ca29953 0x16c2589c6811626 0x6341574ca38be2 0x9e41408a6903ae) (w 0xd540c0864d0b62 0xe1423a807706a6 0x3542ea82c9097e 0x1b445cb8441078e))) (q (q (w 0x3640828b211626 0xffc146876101be 0x752655c1051792 0x472656c1d3179e) (w 0x482657c44106de 0x107464f84c90046 0x32ba64fc3ff083e 0x32c61ff841f020a)) (q (w 0x32be1ff8caf083d 0x24e43bf823114c9 0x9e414082ad060e 0x5f41c384750b62) (w 0xd4c1aa864d0ca2 0x1dac1ff85d50592 0x7841e3873b0eee 0xf1c3228b2c9967)))) (q (q (q (w 0x202c19d8cb2965b 0x168a659c3ff0882 0x10646594cb584da 0x32c406c80df01aa) (w 0x1942659ccab020a 0x1ddc3b5838706aa 0x32de2368441078e 0x28400a83f307b1)) (q (w 0x166436d820f0aee 0x4b4094812b012a 0x5d40a2814b0ef6 0xc1c51781a9034e) (w 0x123c1cf83a70efe 0x106c2408cb70736 0x1cec2ea87731966 0x32c406c80df01aa))) (q (q (w 0x414220834d1016 0x2560f08cab07fe 0x11c3288ca9070d 0x2540b684b9023e) (w 0x36406f87770ed6 0xffc22083c71962 0x25665581051016 0x32a62a885571161)) (q (w 0x105c655c1751411 0x1e5425686390f12 0x3843c484350baa 0x29940d78a249967) (w 0x11b423a8a3d06aa 0x41444583c7097e 0x2c4c368878d1966 0x2540708781172e))))) (q (q (q (q (w 0x28961ff8cb101b2 0x37c659c33f083d 0x1352512ca2507fe 0x106c1ce8cb782da) (w 0x36458983870d6e 0x1e043c68c9f01be 0x2e5c25c84bb07fe 0x2e1a589ca25012a)) (q (w 0x2c4c070841d0992 0x28961ff8a25172e 0x1da4589c0e11961 0x1cda04ac095144a) (w 0x32e6390872b166a 0x173c2c3831511a9 0x16c415b8cac91ab 0xe1c0c0867f08de))) (q (q (w 0xd4c08386510c9a 0x4e41ff834f06de 0x202c19f804b0746 0x1b6265dc3ff087a) (w 0x1b66243885305de 0x2ffa65ec2ef1799 0x107a65fc33f069e 0x32ee1ff841d1976)) (q (w 0x27ba660c56b0b31 0x33163f68cc384d2 0xb4c2d84cbb9976 0x295e00f8a56998f) (w 0x332600f802703ad 0xfc61a783f106f9 0x332e183884d0fb9 0x33362ab85550b61)))) (q (q (q (w 0x1fec247848707e2 0x99c13482b71996 0x7c0138cc903a6 0x106424081391836) (w 0x2541ff843d1016 0xf242cc43f19976 0xa45f14ccf8782 0xffc405841b087a)) (q (w 0x32ec04a8be38272 0x63c179829a99a3 0x335609c8c1299a7 0x167202fc09700bd) (w 0x167612e81d5047a 0x124c35e834f0d1d 0xd4c6124cd78746 0x18142d88c25869e))) (q (q (w 0x328a66cc3a319ae 0x336e1a78c250d62 0x337650d82f50fe9 0x1aca66fc3a70ad5) (w 0x323a670c48f090e 0xfc43c84c8f85e2 0x318e1bf8c6287e3 0xe8c65f817d18c1)) (q (w 0x9ec666841d083e 0xdf2630c35307fe 0xc3c1cf8895039a 0x16c423786b90926) (w 0x1b1413d83ff181e 0x6bc4994ce38832 0x8ec1214ce583a2 0x5ec5348311035e))))))) (q (q (q (q (q (q (w 0x16c419d8cbf0bde 0x31846718c0f0836 0x33341a783530afe 0x1944377864d07fe) (w 0x227a11dc18f04f6 0xb4c35c42438366 0x64411f446f88de 0x1934630457f81c6)) (q (w 0xdbc4f045ef8afe 0x338c134841b063e 0x19441ff823b0526 0x41c08485ef0afe) (w 0xbb45348ce48477 0x278613d829505e6 0x33843078ca7070d 0x2784149823b18e6))) (q (q (w 0x19441ff827b199a 0x17bc2bf864d120a 0x8ee1a781070212 0x24ca2f7c1cd1129) (w 0x16c418f82d70622 0x90c0b8817d04ce 0x278417a818f1802 0x19cc13d8ccd0272)) (q (w 0x8ee09c823a981f 0x10f411d8c1b1975 0x3186405809507fe 0xfc2653c5a90c11) (w 0xa420d8cc904d2 0x10f411d8cbb18c2 0x336a11dc3ff1016 0x2edc14782ed199a)))) (q (q (q (w 0xcec0eb84cf0906 0x10f409c836f06da 0x331435b428f87fe 0xa3c20d841f1742) (w 0xd3c405804b0272 0x2eda147c3ff087a 0xfc61b684d3063a 0x107c5d087ed0d6d)) (q (w 0x12c09c83ff07e2 0x2ed420d43f1869e 0xffc13483f1176b 0x336c663829687e3) (w 0xffc6128cbf04fe 0x1adc5d0841f04ff 0xd3c1ff84830912 0x10f41f8828e98c3))) (q (q (w 0x2ed2147c3ff1016 0xffc21e828f0916 0xb4c600428f8476 0x309435884cd0b62) (w 0x33341a7837d19b6 0x9c0e9843d056e 0xffc4058c1b003e 0x122424180950272)) (q (w 0x32ec20c823b0916 0xa3c668423b851e 0x18e43ee423b8476 0x9fe1aa827e851f) (w 0x32fa169c2eb11b9 0x32821f8c33b06aa 0x10c0e944cd808e 0x133626684410092))))) (q (q (q (q (w 0x237635783a714e5 0x29ce282803516fd 0x2376598846d11b9 0x1af422081070c81) (w 0x124e1d1849319ae 0x11025bfc107018d 0x241413f8c1b820e 0x2bac1d18493182a)) (q (w 0x33342bf841d083e 0x9fe1ff827b1786 0xf0c18785ef06f5 0x1b4425f86b9078e) (w 0x90c0c085b108ea 0x2e8466689e1031e 0x9fc06d89050c9a 0x4e41ff827b1786))) (q (q (w 0xb5c35c42438afe 0x225428c81810b62 0x90c11d42d784f6 0x1adc19d841a8487) (w 0x333460a8ba10976 0x15fc13f80db120a 0x90c1ff827b1786 0x15a2121c23b0272)) (q (w 0xdea13fc3871662 0x124e0c08519039a 0x2efc30783a504fd 0xbd451e8a6918e6) (w 0x9fe37083ff199a 0x1b722f7c4750b61 0x16c4305856902fe 0xf2c32884928d73)))) (q (q (q (w 0x110459e81070786 0x123c3028cd90b62 0x8fc57582970916 0x33342bf841d083e) (w 0x124e1ff827b1786 0x2414326848b181d 0x9ec5e1849301b6 0x27862bf813907fe)) (q (w 0x19344f0827f0835 0x4e424980db1742 0x15fc121823b012a 0x90e1ff827b1786) (w 0xdea13fc26911b9 0xf0c22084938086 0x12422049e1878e 0x303e1aa8069195a))) (q (q (w 0x44f086b10cfe 0x32862dd84fe93c3 0x32ee2e785870e9d 0x186c3af87e7060a) (w 0xa3c3ee81e10be6 0x331c1348b30998f 0x331e1e383cb134e 0x331e6638cc51679)) (q (w 0x74a4fcc10713f1 0x2e4c328802b0046 0x2bac663872099a3 0x107420f83a30902) (w 0x1fea663c13907fe 0x2cf41e183cb16b6 0x2bac1d18cc70fea 0x4e41ff841d083e)))))) (q (q (q (q (q (w 0x9a46648bc4998f 0x303c3224cd78272 0x15bc0d54c0f8cf2 0x90c04a872099b3) (w 0x339613485a299c7 0x75c643c561190d 0x1f74673c2690b46 0xdbc59a87d709ea)) (q (w 0xffc21d836d13ae 0x224c3184ce98672 0x269c28b85770b5a 0x2f4c2204ceb8366) (w 0x4e41ff8ce919db 0x331c01482430476 0x338c04a823b0486 0x9fe661827e99d3))) (q (q (w 0x4e420d84811996 0x338c11d8ce907fe 0xdbc67387fa9997 0x338e27a833906da) (w 0x10ec67189d70fd5 0x335c3fd4ce387fe 0x338c2208109017e 0x90c6638ccb07fe)) (q (w 0x1fea663c0950476 0x332c663841b04fe 0x9fe11d813907fe 0x22d2107c1e1041d) (w 0x78432948b583c2 0x22f60f088bc8ca7 0x22a249cc1e11271 0x78440c48a983c2)))) (q (q (q (w 0x148e0f085229033 0x27aa182c1e10609 0x78400749eb83c2 0x560f08014801f) (w 0xb6a00cc1e10031 0x78453b42db83c2 0x2f9e0f08be694ef 0x9fa0f0c1e11229)) (q (w 0x2f1248ac1c90bfe 0x154c4ec4cc794ae 0x2e4c52b80e49997 0xa409c8bc499af) (w 0x338c19d89e099c7 0x289409c824307fe 0x24540e4823b0972 0xc3c19d8cda99cf))) (q (q (w 0x41c06089f90882 0x17fc09c83ff19ce 0x72411d89150972 0xc8c15a85b099cf) (w 0xad658e8a690be2 0x19940be8c0119ae 0x132424486b70d62 0x90c1ff8ce70836)) (q (w 0x12e425d8a250272 0x8ec2ff8915198a 0xad46684ce78392 0x1ac44f0817d1802) (w 0x107c26484890d6e 0xffc6628ce7083a 0x12ec2ff81390486 0x24540e4823b0972))))) (q (q (q (q (w 0x331e09c8cc6856b 0x12246688ccb070d 0x26e4663841d083e 0x12e415a81b31726) (w 0x8ec1ff89150976 0x72451281390486 0x245650f87f4856b 0x26e6330867d032d)) (q (w 0x168a50fc21b032d 0x331e2cc858304ba 0x392510c5ed1441 0xe1c33289d7017e) (w 0x2f3a665c0290272 0x198426681b50cfa 0x90c1ff80e5178a 0x6d60e48a250272))) (q (q (w 0x1be2330c13907e1 0x157c0da467d801e 0xb040d88ce2836b 0x287c307455f93f2) (w 0x29a41b782f703ae 0x305435888530cf6 0x2f3e51e84b90976 0xe9426a83190c1d)) (q (w 0x157c1888bcf073a 0x24540148bd30882 0x8ec1ff848b163e 0xad451281390486) (w 0x26e407249158392 0x2cf2266c005099a 0x2c7e22089b9878e 0x12fa5e7c2b903a1)))) (q (q (q (w 0x24cc365817f0bde 0x3045c981af03f6 0x11041e384cd178a 0x2cf2266c13917a6) (w 0xbdc639860f074a 0x6d451e8915099a 0xa45e98441078e 0x289409c82430836)) (q (w 0x6d60e4823b07fe 0x90c1ff8bd3163d 0x8ec23689150272 0x13360da848f0392) (w 0xbbc3028c4d1265 0x5c433a8a688bdf 0x17bc35c83210bda 0x110415bc2b70572))) (q (q (w 0x9a40d986d9078e 0x295c12d826104ce 0x6d424784cd1992 0x289409c823b07fe) (w 0x6d666289150392 0xbdc266c3110d29 0x5c45348c010646 0x19c40be80751442)) (q (w 0x2784607864d1082 0x41c1e589a70486 0x2bac59e83c70882 0x6d420e848f1796) (w 0x72411d8a250272 0x5ef87fe 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(30,8707908162163501007045),(40,9076843046387410083975),(47,7305658333200229924999),(56,184665178586120209),(66,1207024626471903236),(74,6198651001501764984857),(103,12081062043),(147,155037179830299),(156,67),(168,7674638251220450508936),(189,17614035677211269466238532514847277060),(190,27112816739),(191,26643054691),(192,27381252195),(193,277332120402534598015944507438),(201,1315079681447624741),(202,1315075283132653572),(203,1315079681447600132),(213,810742502202318980),(218,37783396443445195127988245),(221,10847144907794660253702),(226,105014636109975),(227,126455515512999),(237,101716705206406),(240,1040433780048076967),(253,1806001728584532012),(257,982955826473932651420346269719),(260,17181818943),(262,563017029469773901),(263,102266259734690),(285,50779349004306307181355049),(287,3557064724),(289,50779349004302458756177961),(298,16040902799),(315,262463237818372264576912883718),(319,415985334364876318851876954153),(325,102266662445202),(327,141304223629408),(337,131406002446470),(346,9334597494032388759593),(347,6277788372716923686767449841622802646019492034918868215586832),(361,103914922221588),(362,57180980633668),(363,8275530160668921674817338536796198),(365,77380587633858430155210914),(370,1121523864994226360),(371,609136625549358436973200851078),(372,1022421581635739802),(381,37480611392548597437677612),(386,1139514621721690274),(403,80273342496835),(405,74357424381469331744735366),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(416,1459212463857246212),(421,116561924366468),(431,12027736550504854511622),(436,9187550532977523703905),(437,126457663250566),(451,15053020595190753755202),(453,923326993851793540),(455,262474118076930293647676858374),(456,932334193106534532),(458,120960776315013),(459,986377388634980484),(460,119860593524899),(464,68725181653069),(468,16913375373),(477,136903627808918),(496,123314603042287727034376258),(504,262470492369558261266127536146),(508,15034097808),(509,139104932700348),(521,137453719216275),(522,981902380739747986),(532,468430990793490473),(552,118761685827734),(554,8523368657784919343254),(555,139104932954332),(567,1837536825943236669),(569,1135043461512954046),(585,468418346409451527),(609,1576312102623821902),(614,1819512527802286124),(633,139104932790456),(650,468430992672546863),(655,1121527164670107874),(656,139104932782255),(657,105015844151461),(679,1153060607929024672),(684,4612235519711716900941),(685,270245118056210477),(686,554003234286264358),(687,215422423093674995047918125077),(692,1639371844329504812),(693,1639378441399271468),(698,138554371571884),(703,46732801286149),(704,1648379043718479918),(705,1648378493358686254),(710,131407076245678),(718,34156139369251540314693640),(753,1013422626436186257),(759,309521583738566577079447789572),(760,1819522427433730106),(766,9076816018191838306482),(784,1157556511042060466),(786,1126035162276544687),(790,1153058959534121150),(792,17181819070),(793,1153060609606910157),(800,1751936540138848260),(801,67707446749699107198189704),(802,1769950938648330244),(803,139104933036270),(804,53332152623124),(805,1751958533056086060),(806,1823994134176776196),(807,53332622442513),(808,1842008532686258180),(809,9298280533713791295624),(811,3318025),(813,3318029),(815,3252501),(816,32039855025580842439712786),(817,3318037),(818,3350805),(820,212945636320730506980732485636),(821,3318039),(823,3350811),(826,3318049),(828,3219749),(829,3252517),(830,65894058146388948185825332),(832,3350821),(833,3186983),(835,3252519),(837,3350823),(838,1769972931565568044),(839,14352044320389790793794),(840,436896998315434009),(841,14499618272979467206722),(842,1819512527466643500),(843,1842030525603495980),(845,18610530701354691351287750754771795977),(846,3350833),(847,25389877416323669033009156),(848,136904701649111),(850,3252549),(851,3318085),(855,307041169819187842248950251586),(856,14942340130748496445506),(857,14610298737421724516418),(858,15053034108739421585474),(859,123314344747336099095494722),(861,468427692728123400),(864,14647106646730057334788),(865,3318109),(870,3318111),(871,80273342496875),(873,3187055),(874,3219821),(875,3285359),(877,756685010740740136),(879,37480722203628425615786028),(881,954843394345042004),(884,1134987379439861884),(885,80273342496880),(888,963850593599782998),(889,1035908187637710950),(890,80273342496792),(891,1008886589873487968),(892,810728206269186100),(894,1153060607592603709),(895,62126970707985),(898,120960977617050),(899,2150098844208105591415719610859524),(905,62126568210477),(909,1153060608264560846),(913,10133946418),(914,20771337609745775726571586984662646828),(920,68725986926624),(924,68727060406304),(926,77682819084261787967070377),(928,1117012568181407864),(930,9445872513899875238061),(931,126455112474729),(933,1837535725022232626),(935,139104731644129),(937,508960089911697440),(939,56631157776409),(941,262470492037476332793527386156),(942,140754468692149),(944,47831507476500),(946,47833453633555),(950,828761848581095571),(956,4169432579004298559535),(961,1035926876180766772),(967,14647106643978392584196),(972,2150168177918503742550628370685956),(974,544997684566949905),(976,4169432557562009690129),(978,1130534910794539170),(980,1783483730783223852),(981,990909025942659141),(983,12012994582),(985,1116972980930379896),(987,62128917282841),(992,32038674249289998237212676),(999,57181517570055),(1005,34088887427113),(1010,563017030140862524),(1015,50583239294981),(1017,414377900465774601),(1019,74357719596934553157288071),(1023,56631157776466),(1024,463924093772251215),(1025,1139548160517644476),(1026,382835107532316694),(1027,101167217877125),(1028,846777897163497605),(1029,51682885672982),(1030,563009333223923780),(1031,382838957635182617),(1032,46733271146521),(1033,118761685926086),(1034,468430990793293846),(1035,56631157776406),(1036,1013422079700615318),(1037,1153058409375523029),(1038,1071984270166614182),(1039,47830903496724),(1040,846776247694729364),(1041,7859263343236157448361),(1042,17181819091),(1043,17593863946257),(1044,8254898198),(1045,51682885394454),(1046,990912327162527892),(1047,77380587570808037050065044),(1048,4161183766),(1049,140754468831452),(1050,50583374045204),(1051,118761685926038),(1052,117661570228358),(1053,8707854093673298853940),(1054,32040039506532928642973762),(1055,140754468700348),(1057,1139534415548293293),(1058,1139547611433074904),(1059,4464621033075656753200),(1060,140754468831420),(1061,56630687506451),(1062,139103322210492),(1063,1112492474403037332),(1064,5132068656567198261872026636910624),(1065,262470492037476332793191841836),(1066,1153058408905760952),(1067,103366442524819),(1068,563012079385387040),(1069,1153060609605738557),(1070,1013430876867567764),(1071,1153060609606779061),(1072,12818186272),(1073,1139529467276443796),(1074,81919790981202),(1075,76171071437359852419358856),(1076,47834460618772),(1077,140754468642997),(1078,9445854497302006636713),(1079,4169428084752130580505),(1080,1139531666702352538),(1081,382843355748802580),(1082,136904298922168),(1083,139103322153148),(1084,1153060609606820021),(1085,120407261888654),(1086,1153045214162190481),(1087,1076417492459208774),(1088,1108004270019092630),(1089,127558517137613),(1090,1044959373397991630),(1091,495453140528291910),(1092,1112492474403037348),(1093,47834259308569),(1094,68727664771125),(1095,13540387581146570522690),(1096,4058752127208035762198),(1097,12818202662),(1098,4161183782),(1099,508963937195270152),(1100,137453719216338),(1101,140754468913390),(1102,262468981064678267941168398340),(1103,2150190453584290749503065928286212),(1104,129757943185477),(1105,127558516318277),(1106,262470492258846274375257702404),(1107,20771337609745775837261064124471197700),(1108,1135034664614461636),(1109,508963939007627272),(1110,626473225859542464713911304240),(1111,130300517498933),(1112,68727664902197),(1113,11207589910),(1114,9298203972522273767557),(1115,4026966052),(1116,62128917299292),(1117,9335160511064878760114),(1118,139100905914530),(1119,11990861078954968186946),(1120,33538460491814),(1121,16980336855),(1122,121502545084448),(1123,1121531561642492073),(1124,238708374114467845),(1125,1139538264241840292),(1126,9335160511064274591891),(1127,6510223384),(1128,95668787273862),(1129,109413085282471),(1130,140754468790447),(1131,990910679572709509),(1132,62128917299232),(1133,62126433837088),(1134,2515298597342057203464388349542448),(1135,62128917282848),(1136,47832916869145),(1137,140754468913342),(1138,53330475188249),(1139,563003283896442905),(1140,68723637919776),(1141,138000387637410),(1142,68723033899040),(1143,563003283292422169),(1144,62125158744072),(1145,62125158744089),(1146,508960088904769561),(1147,896278454763593753),(1148,51682885550105),(1149,3557081110),(1150,68727664943149),(1151,508933148923707417),(1152,83015275585544),(1153,68725181423641),(1154,1787965337157812228),(1155,53327991832584),(1156,8560307153885360521301),(1157,104466155307158),(1158,83015275585556),(1159,563017029805252677),(1160,277331515939624790701357154348),(1161,47833453740054),(1163,46732801245209),(1164,468418346409599001),(1165,67623992074260),(1166,563000536660877337),(1167,756658069886533664),(1168,53332488224785),(1169,54407860551667615931891737),(1170,4026966036),(1171,8389042196),(1172,990895282853150867),(1173,7674638264415596716168),(1174,563003285439946777),(1175,810701265415077913),(1176,508963939007643716),(1177,1783483730447679532),(1178,495453140528119846),(1179,563009333223923732),(1180,103915996954786),(1181,68725651431484),(1182,563000536661000252),(1183,828761849185280148),(1184,14765744338),(1185,1044959372122628260),(1186,1044959372122824868),(1187,382835107532316680),(1188,936845489248239752),(1189,92370050818182),(1190,62126567981073),(1191,382835108740366361),(1192,53332622835737),(1193,92368640614409),(1194,1139538264241578148),(1195,436895898602676292),(1196,12818104342),(1197,972894631594008597),(1198,4612122915425703338009),(1199,47834460635161),(1200,563003286044188704),(1201,62128917299225),(1202,1130524467044843668),(1203,17593863831559),(1204,130306356584580),(1205,62126433763345),(1206,47833453740057),(1207,1044959372659425413),(1208,47833453846550),(1209,7674638263316085088398),(1210,563000534983155732),(1211,990909030104334357),(1212,945853788350218387),(1213,16510730427),(1214,563017031214342189),(1215,1135011022027194523),(1216,563012082338537504),(1217,563003285440167968),(1218,828761849185075333),(1219,9445854497301537136824),(1220,127558517104804),(1221,990910679572709445),(1222,8302025743848468701344),(1223,468400752277372953),(1224,508963935249285145),(1225,752158315597078564),(1226,136904701427878),(1227,972895731307806868),(1228,8117414164280642797713),(1229,69823804902881143901438114),(1230,120411020517574),(1231,140754200355000),(1232,119989023840511190087385094),(1233,8117414164280978440340),(1234,468430991665971238),(1235,495453140528185385),(1236,1153045214363582624),(1237,9076870067985173766183),(1238,468400752277356569),(1239,972894630654935133),(1240,136904701575352),(1241,508963937061117969),(1242,1787965337627713540),(1243,9076843046387409543207),(1244,32040076422541273087926338),(1245,137451571470517),(1246,1108009217821417622),(1247,990895284665188500),(1248,124257968619629),(1249,1035945576267300947),(1250,117655261208647),(1251,4169450606599229276177),(1252,1108016365720617126),(1253,1153056760510832830),(1254,1022420481855627428),(1255,108308875313160),(1256,1022418282630906004),(1257,1017921279804940452),(1258,468418346275381265),(1259,56630687973398),(1260,495453140528324649),(1261,137455463809135),(1262,9664339992),(1263,633901773859697305627943149716),(1264,144297005465474880265960826723456050864135),(1265,9445872513899606802629),(1266,140754267586623),(1267,140753998143510),(1268,138004548583588),(1269,1153056756215414946),(1270,31434395815928970195705864),(1271,62129588469808),(1272,1130538760830238870),(1273,14429888659),(1274,6936791013417231564822),(1275,56826191981866680032894997),(1276,5838979091),(1277,4160954387),(1278,140754468659390),(1279,47833453936665),(1280,1153060607593251003),(1281,468430992672604201),(1282,990910679573217461),(1283,1139529467276443829),(1284,77380403053827703919247520),(1285,7674638256168252801157),(1286,27490542338055),(1287,1067415241476603984),(1288,6494033124651959435400),(1289,6494033124651959386247),(1290,12839492372788973043793),(1291,4169450606599095320655),(1292,22542136057878),(1293,16912310332),(1294,990910679573217301),(1295,1315111018065862660),(1296,68726054076475),(1297,68725651243067),(1298,50779349004302458756079641),(1299,137454927143102),(1300,1010196855158174857030877593632),(1301,1117010915222388856),(1302,6174711875),(1303,9150431836806961201300),(1304,743151116342337561),(1305,3288719382),(1306,118211594469526),(1307,27491079413798),(1308,136904768757944),(1309,68725651120160),(1310,8389361723),(1311,468430992672219143),(1312,382828510462550021),(1313,468430992672809039),(1314,168797668150216573936684183442075429158916),(1315,990910129817288852),(1316,4094124070),(1317,468427692862652424),(1318,25389877416324768745963524),(1319,108312969494662),(1320,22542136057876),(1321,468427692124086289),(1322,22542136057863),(1323,468396903785209861),(1324,9298285049412409098430),(1325,990910129817288885),(1326,118761685827607),(1327,135255903682683),(1328,8781690628811129479310),(1329,74356870952116175569748135),(1330,170161456337568176345753891790966115942406),(1331,68725651497020),(1332,1819512527466668073),(1333,981902380337037398),(1334,3221610528),(1335,135255903985854),(1336,1108003720128938134),(1337,8707881124070914588813),(1338,1139547059999326328),(1339,9335115471767049961634),(1340,9076870059187202670742),(1341,7674638256168252850309),(1342,108308875231240),(1343,9445840982105078423750),(1344,1121517267924459668),(1345,139104932954300),(1346,906206264896267624863181963310),(1347,123159329734855),(1348,103366442524835),(1349,1130504673687797908),(1350,1108003719926571031),(1351,119860593524848),(1352,7859209291242790887558),(1353,468430989384081446),(1354,846779546430898324),(1355,74357498236005667501834374),(1356,15089828501747556081668),(1357,1153058960070983886),(1358,495453140528414807),(1359,1153060609606459485),(1360,8523368657781697724548),(1361,8117490733720645304465),(1362,6493974569610130817159),(1363,633893309866034219464864678024),(1364,13503516604398070734887),(1365,468427692862636064),(1366,1153058410315055273),(1367,6912622639),(1368,17614360195764927892965315670062546948),(1369,468430992672694351),(1370,98414478770258),(1371,6979977283),(1372,131407076188294),(1373,9335174032859279843512),(1374,619044376919506660841263349906),(1375,1153058960272310478),(1376,127556503502957),(1377,62129319985231),(1378,47830433693704),(1379,990912328840544404),(1380,468430992404308006),(1381,92367097765928),(1382,1153058409375654072),(1383,626464158657640977000998150292),(1384,129757943226532),(1385,56631157776469),(1386,129757943226564),(1387,136905037242564),(1388,9076770979996407218326),(1389,815243901531111464),(1390,136905171460193),(1391,5435873961217981460487413197504517),(1392,16980582590),(1393,101167217918085),(1394,9445872506202488479932),(1395,563003285842878496),(1396,563012082338471968),(1397,52232909922324),(1398,54432000286740),(1399,6979870728),(1400,68726724976693),(1401,1126035162276708530),(1402,1040450275608510671),(1403,990910679573217413),(1404,563012082338537497),(1405,990910679572709523),(1406,53327991848980),(1407,423386199231766547),(1408,67076786634805),(1409,1153025969956847766),(1410,9445746394416597434513),(1411,1108004270019068039),(1412,127558852575396),(1413,68723033915428),(1414,66528037576771),(1415,140754200355032),(1416,123709823844560),(1417,47834460495897),(1418,1013430876934635665),(1419,1013428677710069908),(1420,139104932864175),(1421,846777897163497620),(1422,53881573187643),(1424,5839020054),(1425,123709555343565),(1426,62129789796369),(1427,544974042382540808),(1428,140752589619408),(1429,8560239617486827618436),(1430,237713202851742585349885444100),(1431,16980385980),(1432,508963938873499696),(1433,12684083232),(1434,16980385973),(1435,81920126033942),(1436,1139548159443837116),(1437,139104932864181),(1438,32040076422541273222185026),(1439,1153058409375654104),(1440,972894631594926228),(1441,1108005919286411414),(1442,138554371571901),(1443,136904701649112),(1444,136904768757976),(1445,1153045214162165920),(1446,8744680027829260558468),(1447,118761685901447),(1448,1108012516356276359),(1449,136903627808903),(1450,9999712309),(1451,140752589652184),(1452,1130540411641463015),(1453,508967238012370985),(1454,6308945987),(1455,9445854492353130815685),(1456,9076766473647597731975),(1457,932349587208978567),(1458,138003206561927),(1459,1076422440328495145),(1460,1126023616599310490),(1461,1108005919353659527),(1462,1126036811544150194),(1463,9187586561223779877033),(1464,140754200232105),(1465,1108005919353659542),(1466,53330340872209),(1467,1153045214430232657),(1468,9335065929974743187652),(1469,139104060448988),(1470,139104060448981),(1471,3210102791484442050579),(1472,544996034964373574),(1473,1139510223473770644),(1474,8560307183028324827285),(1475,391859900382445593),(1476,4169459613797343174701),(1477,981901280825409620),(1478,120410953269398),(1479,47834460635158),(1480,1071984270166999238),(1481,5838782483),(1482,9445854497302006997205),(1483,51682885672985),(1484,8707908162161353261224),(1485,4612235519711314026566),(1486,4169428084752600719385),(1487,959367887847833764),(1488,15089819494550180372486),(1489,563017029335531597),(1490,563003285440069692),(1491,119860593524760),(1492,139103322136766),(1493,15436030057),(1494,51682885484569),(1495,9335047858390890127381),(1496,170161456337575601869779096912309474443270),(1497,121510330744944),(1498,3579091739247865643079),(1499,418881499220639797),(1500,1648378493358686247),(1501,1017926228882333860),(1502,62126567923729),(1503,563000534513369133),(1504,138551150149807),(1505,47834259144711),(1506,19949194593122984313012228),(1507,136904298913976),(1508,53329065615382),(1509,563003285574426644),(1510,68726724984891),(1511,3837206520499141902359),(1512,950360688592978068),(1513,3210030734989714432004),(1514,20771479616327491387610388546950692870),(1515,436895898468458528),(1516,508963937866604583),(1517,1139538264241643693),(1518,9335178463333262827537),(1519,2515298598550982996049172416266306),(1520,68727664771117),(1521,28413151353713248478363669),(1522,1013394588621217934),(1523,1013429776952729733),(1524,53332622811168),(1525,7859069662060277170216),(1526,1121515609998917656),(1527,252559716987521837668862312452),(1528,12876304794493026664514),(1529,2515281262251981731508037960171586),(1530,262463237744553761983627837444),(1531,163426221028544491710826299398),(1532,16980582638),(1533,508967238012510256),(1534,1008926177124515936),(1535,262470492037476332790507159556),(1536,1819512527600820256),(1537,468422195371696196),(1538,468427693399597124),(1539,107764153352301),(1540,1067474069577007252),(1541,262472305979671137239970709570),(1542,65289927286972264288927876),(1544,8560329705974398263431),(1545,19949194593124084025966596),(1546,119687567288493311217205314),(1547,2150158272886700103058918511525892),(1548,47832916992025),(1549,47834259308563),(1550,139104731537598),(1551,9076870067985174806567),(1552,1463728156904374316),(1553,9076870068535266394247),(1554,32040187080486067940941890),(1555,56629010014249),(1556,68727060545581),(1557,508963385963257881),(1558,382835107062530056),(1559,62129319518233),(1560,9187514495383337869518),(1561,508967238012370989),(1562,68726725271643),(1563,20771479616327491572077834781940203566),(1564,56628405936150),(1565,463918593932075033),(1566,468430989316923400),(1567,51682885287961),(1568,307041169819187842248950194242),(1569,116561924366485),(1570,56630687973401),(1571,47830433603591),(1572,121503618965529),(1573,8389042212),(1575,549493033964576787),(1576,51682885648403),(1577,1153045213960863904),(1578,1652879341253935148),(1579,90713736257586),(1580,9187491977934352736390),(1581,18777597050402363529304283675741339692),(1582,463918595878076423),(1583,1012666085185398941849200246788),(1584,20605184110272661463860075132604555270),(1585,1567320846489067599),(1586,68723637919792),(1587,53330475089945),(1588,544992182982221849),(1589,382843355748802585),(1590,1319612968828518444),(1591,68726725238869),(1592,238717171012993045),(1593,68725584339004),(1594,508960088367898649),(1595,53330340872217),(1596,8301958174457740820620),(1597,743151116342337544),(1598,126457663250575),(1599,62126568210473),(1600,25389988159855548705161222),(1601,1787965337627713545),(1602,144296838723706290206013813650359027146756),(1603,124257968168997),(1604,262463237744553761984097738756),(1605,563003286044237904),(1606,17593863929875),(1607,68723436593188),(1608,4161232934),(1609,8302025743299115614368),(1610,1013428127954239648),(1611,68725584339012),(1612,1643872141999194156),(1613,468418346275381273),(1614,2150098843603384418182525842767876),(1615,262472608284899506942170570772),(1616,138004548878532),(1617,122106083015010073623085106),(1618,495455339820154960),(1619,68726725247027),(1620,8389484597),(1621,9445849982156702138580),(1622,88255421988844984502124548),(1623,391859898503315476),(1624,47834460266516),(1625,46734747271173),(1626,508966138500743185),(1627,53332488618009),(1628,68176163799064),(1629,139103724904623),(1630,8389492795),(1631,17614096576441723279861470218716069894),(1632,901257829469624507428321722412),(1633,62129588469801),(1635,906206264896267624863316426793),(1636,468400752277233669),(1637,144296839210555929981677800876960987152405),(1638,7181320242),(1639,508966138500735047),(1640,1012666387416795298712412012550),(1641,29140078370836),(1642,1918569482702643314692),(1643,683374336966807570651482882069),(1644,9335119953376042066052),(1645,20605184092939687340627356206512947250),(1646,16912310325),(1647,1639378441399410732),(1648,119688268305299409180672066),(1650,508966138500743209),(1653,1152978686124277801),(1654,26297162157934534205808644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596664,get4 s2596664 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596664 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96c1308267056d 0xac01181d703a6 0x11044d38b5b0bde 0x2cf41e383c30796) (w 0x123c5e58aeb083e 0x8ec0da83ff083a 0x1cbc0e48a250272 0x336a0dac1c9144a)) (q (w 0xc3c22086610182 0x4e40148bd30abe 0xffc20e841b0fea 0xad413f823b0972) (w 0x7240da8a250486 0xade1ff841b0676 0x6cc5dc8bdf0ff5 0x157e3fa86b10dda))) (q (q (w 0x335c20f89e119a1 0x122435b86650abe 0x12ec25c82b7098e 0xad40da87f504fe) (w 0x4e4121823b07fe 0x7520dac1c9144a 0x64374423b8086 0xc3c0fd86ca8487)) (q (w 0x1bca0fdc4bf0622 0x9fe0078019002a 0x2560da80950e3d 0x2f0a15ac49b174d) (w 0x157e5d082b784f6 0x642f7c0150cf9 0x18e031837a8cc3 0x19f60c48185055d)))) (q (q (q (w 0x12fa35ccbbf17ed 0x1b6a36cc37f0702 0x2c6a420c00f0032 0x2c7248ac0d5060e) (w 0xc54107450d8a1a 0x21262b7884893c3 0x24122afc3ff0abd 0x3644da811f188e)) (q (w 0x28ca512c55f0e42 0x27e419189050212 0x28ec34a4b1b8622 0x30545128386963b) (w 0x12e425d839d0996 0x9ec35c4a258052 0x2c7e17a82b701b6 0x289465b87370e42))) (q (q (w 0xffc20d8835036a 0x28f458e4a25945a 0x16a462b8506963b 0x2f0e307860d0ac2) (w 0x6ea58dcb1b1639 0x27e45c983111996 0x197c34380e5000a 0xa425c84bb182a)) (q (w 0x303e043803e963b 0x20a2626c2f50c1d 0x836106860f0632 0x47c32880470881) (w 0xffc0b680d91532 0x12ec1c38b1d198b 0x106c0148a2d0972 0xe941064ccb87fe))))) (q (q (q (q (w 0xa52106c3ff0836 0x2f4c1064cd18b52 0xe7465b84d50e6e 0x28b40da828d1996) (w 0x20d41ff841b0052 0xe741c34a25944a 0xa45168cb7198a 0x28b641a83ff0836)) (q (w 0x332e1ff87f30881 0xb0266bc3c719d9 0x1974026864b0622 0x6025e2c0e5178a) (w 0x16c4188850f0d2e 0x336e06089f91726 0x83436486cd1635 0xdfc0148bd3097e))) (q (q (w 0x8361ff841b0702 0xffc20d802919ad 0xdb42d04b1b906a 0x299436e823d0ad2) (w 0xc74160804d120a 0x1b76665811f0632 0x2f4c2208cdb178a 0x11d461a8c7317c2)) (q (w 0x4e45128b1b167a 0xffc20d8029051a 0x1b72532ca3d106a 0x11d461a8c7317c2) (w 0x83453246dd967a 0x20d41468139144a 0x2c262a38b0894cb 0xce40d083530fd6)))) (q (q (q (w 0x1dfc39b888b0836 0x29961ff8a65036a 0x90e00780150485 0x2f161ff8b1f0839) (w 0x36444581050db9 0x106c01487211636 0x2f1451e83ff083a 0x299409c8a25036a)) (q (w 0xe94626820c8dbb 0x107409c8a250dba 0xc7a106c3ff0836 0x1b7614a8bf70426) (w 0x24cc2d881b702f9 0x1b7417682f30be2 0xf2c22082d70572 0x6d41ff8b3d078e))) (q (q (w 0x9ec36c864d120a 0x143c0dd42d78da2 0x10ec15e82bf0622 0x5c43ce85808be3) (w 0x86c15c83250a32 0xa545fb86dd0426 0xbcc34a4b1b84f6 0x2abc58d8bc585da)) (q (w 0x16c42f8844102fa 0x1a2416b838308ea 0x1bbc482864d0ce6 0x36c2af82b704f6) (w 0x6d4106879501c2 0x106c0148139144a 0x8361ff8a65083a 0xb5e39580e10f11)))))) (q (q (q (q (q (w 0x2e9a339ccd10c19 0x161c2c282db0952 0x1c742e7874f11c6 0x28b2344c6390be6) (w 0x168a512c4bb0972 0x9e41d282bd0636 0x2f4c18382b1163a 0xa340da88df0996)) (q (w 0x2540d08139041a 0x106c20e802901aa 0x17fc3998cb907fe 0x106a516c28d041a) (w 0x2ad2532c3ff07e2 0xd4c158864d02fa 0x11d40d0830706aa 0x222c53283ff1116))) (q (q (w 0xa406a8139041a 0xffc20d841d01b2 0x328a0bec095145a 0x27e422085f1061e) (w 0x3945e980050182 0xd5422040c18272 0x18c412a816281cb 0x27ac10785cf0626)) (q (w 0x28b618a8b028be3 0x1c842af833b070d 0x4e425d84b9144a 0x28961ff841d0836) (w 0x2ad639980e10f21 0x2c0e25686391955 0xb5c2ea8435082e 0xffc0be841d144a)))) (q (q (q (w 0xc54312417d841a 0x157c060420d8b9e 0x1ac41c3865f0d0e 0x12e425d83ff182a) (w 0x18962bb86308183 0x197e2cc825f0b05 0x3922f8ca2d0be1 0x22f441f40e58212)) (q (w 0x47c6238a44944b 0x37c6624b1b81be 0x328e00f88aa963b 0x6d458e87330182) (w 0x4e435b84890916 0x3060be84190976 0x2c7609c8c9f0e6d 0x160c190850d0575))) (q (q (w 0x1a5c2cc8281061e 0x187412f82650ac2 0x327c399830710a2 0x12041ff8b1d0be6) (w 0x1adc26484c70916 0x12ec09c86b10dda 0x3040be848908da 0x4e416a8b3c8183)) (q (w 0x5f420c848f08da 0x13c4561872c8a1b 0x68428385050a8e 0x222c39985990ac2) (w 0xf2c286841f0672 0xffc59e83c70786 0x123c04a813908da 0x197c46e409582fa))))) (q (q (q (q (w 0x1b4436b8c5f0ff6 0xe9c39b84bf0d96 0x36423686af073e 0x1abc1d1841f01be) (w 0x25439b895f078e 0x4e40be846d07fe 0x36462f8582812b 0x107c36b823701be)) (q (w 0x1b2c368859911ba 0x1abc25f839f0746 0xa3c4af8561078e 0xc1c42f8cb90c3a) (w 0x5f4236848107fe 0x4e42f985ff0182 0xc8204ac0c1012a 0x68458440c185de))) (q (q (w 0x122c2478b3c851f 0x257c1e3817d08da 0x122458d8c9e8a1b 0xf1c082846d0992) (w 0x5d43c4465f92be 0x1e04390850d0cbe 0x1e2431c8a0902fa 0x1c8428687950cbe)) (q (w 0x12042ea8435082e 0x25604a878102fa 0x2892286c09d0161 0x1e7c59e465f8c72) (w 0x5f4245846d091e 0xbd45db82d48d97 0x2540be86cb0daf 0x27e40938b7e8d97)))) (q (q (q (w 0xa6420f802b120a 0xffc15b827b0abe 0x305435b81278cde 0x11b425d84890272) (w 0x83a2afc09502fa 0x52c0a2808d0256 0x2e8420f466f917a 0x2cf425f83a30da2)) (q (w 0x49c35f46b788da 0x11b435b8c630d8a 0x4e4093c3ff056e 0x2540be86cb0abe) (w 0x1ade33b81948abf 0x2cf2362c0db17ed 0x5f4236848f0dae 0x25409c855f098a))) (q (q (w 0x157c262817d024e 0x2ed204ac0950272 0x2f8c20e412787fe 0x328c609417d87fe) (w 0xfc4434455f8832 0x5f424187330abe 0x202c08481070272 0x2541ff843d172e)) (q (w 0x49c2458c608abf 0x202c084843d0abe 0x49e04a83ff0272 0x11da2afc3d30c55) (w 0x9b437d44778bd6 0x139c1ed837c8d97 0x1064609801f08ca 0x1b5e20b848102ea))))))) (q (q (q (q (q (q (w 0x121c36b8cbf083d 0x175421a817d091e 0x202c08481070272 0x10f40938b970e56) (w 0x2e5c65c809507fe 0x1fea0bec127012a 0x28b432f46d78c72 0x2545cb872a91bb)) (q (w 0x13c0f44127824e 0x31cc09c8a649637 0xbac4264a6585ea 0x1cdc20e8481052e) (w 0x6542b28cce963b 0x299414a8ce10e66 0x2e5c13d81b505ea 0x38c3208677120a))) (q (q (w 0x4e41ff843d0096 0x2540be880b020e 0x18e425688dc8097 0x1c7407d804b0e6e) (w 0x2e5c405812702ea 0xbd458e404b812a 0x2e5c13d804b052e 0x49c0be809507fe)) (q (w 0x25665d865e8097 0x2252093cce10835 0x5f62c18bb90622 0x23761f983f50485) (w 0x2102532c4ad0129 0x15ec2d04841802a 0xc4412f8322963b 0x22f44df820e96ff)))) (q (q (q (w 0x2ed611c81ba937f 0x57a5dbcb9313f2 0x305a5f1c16100aa 0x37c3284c13867e) (w 0x24e41584c1781b2 0x318610d829498bf 0xa5c631c2190329 0xe7c1ba4c9f8532)) (q (w 0x2a7414787e29947 0x12c3bb85550aa6 0x2082655c339036a 0x8c596482181aa) (w 0x208420f811d188e 0x182c30482eb0916 0x4143d383850aa2 0x1ddc3c6872f12be))) (q (q (w 0x16c41418279036a 0x12c2aa83ff0aae 0x1e9e06a8b82870b 0x1fd43d38cab083d) (w 0x155c2d88279070a 0x1e340d0855507fe 0x6d602581b50eee 0x12c0da8b970e5d)) (q (w 0x155c1ff8b00836b 0x12e0da804b0aaa 0x15240dac2e70a55 0xe164eb878a85cf) (w 0xfa2abc54b1471 0x275a3d3c5070752 0x9540b0482187fe 0x246048814092bf))))) (q (q (q (q (w 0x20d241fc637107d 0x18f42314b018902 0x32ae245841c965b 0x44265fc19d12a9) (w 0xfd43a04cc5809e 0x23ac4dd4ccb87e6 0xf1c44549bb841e 0x5bc4904cd7967a)) (q (w 0x58c66281e899b7 0x18d412a82510496 0xabc2dc85bf041a 0x94618a81a10eda) (w 0x3c409a8be30f65 0x5d418a825101d6 0x94621a87631272 0x14240dd476d8fbe))) (q (q (w 0x24cc1df86870b1a 0x2f8e4dd821110a6 0x2841258b1b02c5 0x6b40ba863517c6) (w 0xafc186830f0622 0x16fc3d98041057a 0xaac40480eb04f2 0x121c3b682b31112)) (q (w 0x1d8c09c81c9091e 0x1db602587df0342 0x1db412888650565 0x12c3ef81a107fe) (w 0x1db6082873484a3 0x2962128c04b04a2 0x24e42dc85bf062a 0x107406a82b3055e)))) (q (q (q (w 0x17fc0d0876307fe 0x12c128848b098a 0x202603d8a1284a3 0x12c432cb350ff9) (w 0xc1c59b82b29113 0x1f7c02587350ffa 0x1db402581a11112 0x147a128c04b04a2)) (q (w 0x15d2444c5490b0e 0x29662808a13876a 0x305258dc9690a01 0x172c5b74b37920a) (w 0x140401d896896df 0x18408e49698a06 0x16e44b482ae97c7 0x155c2314cc58b6a))) (q (q (w 0x152c0d08cc50bca 0x9461288435082e 0x338e2e4863710d9 0xacc1428199041d) (w 0x2022673c939055a 0xd64221480984e6 0x4a40b04ce98976 0x30de2b18c3699db)) (q (w 0x33be24d84ab0031 0x122c678c3ff0835 0x12c2ab879299e7 0x414410455784a2) (w 0x118c2e485e499eb 0x10d420b854b0aae 0x946128804b0f26 0x166a2abcbd917dd)))))) (q (q (q (q (q (w 0x222a1e2c5a3078a 0xffc66b43f187e2 0x12c16187350272 0x1cd267bc487091e) (w 0xb0c67b804b172e 0x33e60b4811e99ef 0x33f638b8cfb80e6 0x335e3a0846b19ad)) (q (w 0x106c1f983f50676 0x1f7c1ff81690e2e 0xfd466b4cff8096 0xcec413871707e6) (w 0x5d42738cff0836 0x12c3ef810507fe 0x79c0f280b899af 0x15d418182b099ff))) (q (q (w 0x33fc28185070b86 0xfcc04f841b0672 0x6840b48cff8e2e 0x1f7c0ba80d50bfe) (w 0x209c67f4d018586 0x17fc0d081751a02 0x1d0406a82c30fbe 0xffc66b849b0956)) (q (w 0xb0c02587df020a 0x11940258735106a 0x4e420b82c3086a 0x1cd4082880b19ee) (w 0x304a405c04b0586 0x134425d841b01ca 0x209e06c83ff02da 0x122c5738cab9956)))) (q (q (q (w 0x4e41ff880b02da 0x202e02582c30e6a 0x219602588650fbd 0x2bf408280d513e9) (w 0x209a4fac1050342 0x1cd40b684d10972 0x219418389f4904f 0x27d602587350ffa)) (q (w 0x1d0466bc58b0c69 0x33de2dc85c51282 0xac467fc0d5103d 0x15bc2b689bb19ee) (w 0x1d8c24083070c3a 0x209a680c5f30342 0x5b46808afd0096 0xc340258735020a))) (q (q (w 0x202c3fe886513ea 0x12c12881390586 0xe1c1a7837884a3 0x202e1ff80e5182e) (w 0x305c1c3834f1115 0xffc20c880b00ce 0x21a2405c487091e 0x202c4fd83ff07e2)) (q (w 0xd2c45443f1890e 0x209e1fa8be71017 0x209c432ccfb0e05 0x5d427585bb0bf2) (w 0xc342e4863b0c5e 0x41420b85ff07e2 0x120402587930f12 0x191c12988bc87e3))))) (q (q (q (q (w 0x1cfc2e4884d15c2 0xfc43ca84810f12 0x1c8409c87930a96 0x2afa1f8c04b04a2) (w 0xfcc45485bb09ea 0x414432863b07ea 0xe12413c63b09d6 0x12ac454438589ea)) (q (w 0x17fc20d8339104e 0x209e2a583ff02ea 0x1d3c25682530cbd 0xe14413879511c6) (w 0x1c84082873f07fe 0x12c3c9863b0b92 0xe161f882510f12 0x2ab21f8c4ad16ad))) (q (q (w 0x172424587950c6e 0x12c1288793070a 0x18dc6558794904f 0x134425c854b0bbe) (w 0x209c2e4816d07fe 0xe14262813908c6 0x1e4c3908435082e 0x21b2128c04b04a2)) (q (w 0xe162a581a1198a 0x209e2c285cf0e9d 0xe12432c285041d 0x33bc2f743858586) (w 0x27d625585ef8936 0x1c0a556c07306f5 0x59c0bc811f00e6 0xbd448d88b09957)))) (q (q (q (w 0x3406033811c9237 0x1c5a681c3391581 0x95431a4d0582d2 0x2cc459e4d0782c6) (w 0x342e07087349a13 0x9ec17a804b052e 0xf7c6014d0d84a2 0x9445d08419070e)) (q (w 0xbd42478487052e 0x1ff2601c25104f6 0x21ca686c04b1a1a 0x304c20f48738056) (w 0x344631d8d0c9a1f 0xbd414682d7052d 0x9446888d1384f6 0x345e20a8b6c9a2b))) (q (q (w 0x34542458b1f12e9 0x7241ff82f50272 0x1a4439b4b1f84a2 0x34441288b1f0fc2) (w 0x34461d4814a963f 0x3456247848710a5 0x1cd264ccc990ad1 0xc4c4854d198096)) (q (w 0x25ae0b4896a9217 0x204440283191831 0x42460186b89a37 0x9ec17a81c91042) (w 0x1ae6128813901b6 0x140460485710569 0x147c4f58585033a 0x1ae439684f51112)))))))) (q (q (q (q (q (q (q (w 0x2c7c06a854b02ea 0x1c743998d0d0b92 0x94417a827b052e 0xad61288b130e6e) (w 0x1ae62e4854b0bc1 0x105c5b8c46316e1 0x2c7c6868c03886a 0x1a1c60a42b5856a)) (q (w 0xb9e2e582e6963f 0x253e13d818d129d 0x1c8a686c16f0c9d 0x5bc4a6472384f6) (w 0x347e31c87de9a3b 0x83a690c2b50096 0x1072691c27304e2 0x343a620c41f1882))) (q (q (w 0x942687c0ff07fe 0x348468c816d100a 0x34940818d0e9a4b 0x1ec469084bb0972) (w 0x94468c80e10096 0x2fd2687cd19172e 0x271a690c30f0622 0xc3c26649c784da)) (q (w 0x2c0658082da899b 0xfc232fc4ad0cbd 0x1f7c21a841708ca 0xad40828afd1a4b) (w 0x34640708d0f0096 0x18dc15a4d0f84a2 0xfac1bd4d199a1e 0x1abe1f286ae9a4f)))) (q (q (q (w 0x168a694c5ad193d 0x2c6432f4d2b863a 0x34be45e861a9a5b 0x2c6416b871d0cbd) (w 0x32ec24c82da9633 0x1c742f988e30d12 0x1724396872b0d13 0x1c74696872a9977)) (q (w 0x216e42d82969a63 0x346469884c51805 0x2af2601c2b51a1e 0x27aa698c0cf0252) (w 0x17cc45e86190ade 0xc3460c4d338e3a 0x34de2e488e31a6b 0x343c15a82511806))) (q (q (w 0x42462e42b59a32 0x216e42d88349807 0x144a62ec3cd09d5 0xa8c54b4d198b5a) (w 0x1c60b580708547 0x216a0b5c3291825 0x1dc616432984f6 0xc1442489ea90b7)) (q (w 0x83a424c8e3062a 0x33642814c138142 0x1642954cd989fe 0x34ee2c385289a73) (w 0x318e48b8c631021 0x173c10781e11a75 0x34f6250861a9a77 0x278269fc0090355))))) (q (q (q (q (w 0x62c55e49e18626 0x9d255ec0170312 0x92605d80b30492 0x24926a0c64d1789) (w 0x22f45414d4385d6 0xc546a2c9eb0ade 0x18ca6a3c5c915c2 0xd3454b46338ada)) (q (w 0x352e032811e9a93 0xa8a6a6c16d14a1 0x2d9c56e4d4f8012 0x351a6a8c3e90a82) (w 0x2d9c3234d538ebe 0x2d9e1f485410b92 0x1cec6a34d539aa6 0xd2c5954d479aa6))) (q (q (w 0x15140c4800d16da 0x22f469e8bfc9657 0x17cc3198b2b0cbe 0x13d428f85870b0a) (w 0x2cae6a384170a8a 0x191c57082531601 0x2c062e485f30ea2 0x94c1c98abd0cbd)) (q (w 0x2c043238ae1157e 0x17242f98435082e 0x2afc2c58d44957b 0x17242f987510c8e) (w 0x191c0708b188c8f 0x191e6a38b2b157a 0x9da55ec34b19b1 0x107a13bc64d178a)))) (q (q (q (w 0x15045fd4b0186da 0x191a595c2691633 0x97c5e246478c6e 0x2d9e5b3879099b3) (w 0x2d9c3c4873f1a59 0x2892323c6470ed2 0xc245cc4b67895a 0x15e462d43098c2a)) (q (w 0x316e0c782948c2b 0x35163be8d4d0e69 0x2cbc3ef4d478c8e 0x351e32382eb1a8e) (w 0x351c32389250f25 0x34423e84149a8f 0x11f603481d481a3 0x191c3c98d0b1a8d))) (q (q (w 0x2aee2e68aba9a8f 0x330a237c60508dd 0x5d464a46058a7e 0xcb6196889c992b) (w 0x30c244ec5391879 0x24e44dd4c3188ba 0x330e33e8ce69377 0x30da197c32f1849)) (q (w 0x154c30a4c258aa2 0x2a4e0db8a928c2b 0x1a225dbc005176d 0x16fc67b46898b9e) (w 0xacc2598ace986f 0x179a567c30701ea 0x11842db842b09f2 0x261c2d984a50c2e)))))) (q (q (q (q (q (w 0x5cc40445e78c7a 0xcbe2aa832e9013 0x30da344c6390d11 0x15445ea4987862a) (w 0x17cc54f883497ab 0x149a41ac6470c6e 0x1bc5ff4a9f879a 0x14ec3f34bff87ca)) (q (w 0x34dc3c44c378a82 0x197a324c6370c92 0x14cc3c584f51112 0xad4194873f0f22) (w 0xca6324863d0be6 0x192419487591a59 0x32ec29987328653 0x105c31b8b71098a))) (q (q (w 0xca4324c2b5086a 0x20d4194872f106a 0x5a403981208653 0x16c12981628cbf) (w 0x27417389950a52 0x5dc27a85cb037e 0x331459685e496e3 0xca416181a1070a)) (q (w 0x10d420b88350a96 0xe160968d308653 0x349241ac58b0e81 0x1cd419486911a3e) (w 0x1fe2348c3290f26 0xde2596c7e90a66 0x2ffe2a0837517fe 0x74265dc3290ff1)))) (q (q (q (w 0x2cd43ef4ce78a6a 0x33de62a8582966b 0x351268fc16b17fd 0xca43488b350652) (w 0x34ec17f8a94966b 0x13d44aa8969152b 0x14bc29987e90342 0x105c65d8b351a1e)) (q (w 0x1a4419487630fe2 0x1a46096815e8653 0x23c24aac1910531 0x1d7c4244b358366) (w 0x2b8265dc6370b92 0x32ec0b6826910c2 0x218438e884890c3 0x2122430c6370b92))) (q (q (w 0x351a65dc6370b92 0x21246a3486190c2 0x218439d86370b92 0xe6c53a898690c3) (w 0x305c31a83870b16 0xa14020820f062a 0xab425d84b90f66 0xb245cb884f10ae)) (q (w 0xc1c51781a70352 0x17cc19480d50e6a 0x1d8c3d887f11a8e 0xc5466b484f90c2) (w 0xd4c3b6844090c3 0x147a3b6c7e907fe 0x261e27a85450b0a 0x1f7c6a387511975))))) (q (q (q (q (w 0x15040eb484f909e 0x13aa5cbc07704d2 0xfcc2754cd782ea 0x213c59d86469a4b) (w 0x16fc16482ac8c8f 0x12b43c9830710be 0xca406a873501c2 0x213c31c8647109e)) (q (w 0x21162e488448c8f 0x105c21a854b08c6 0x2dc4381484f8c8e 0x2ad4299878b19f6) (w 0x944297810516ce 0x10d4070878d0e7e 0xca4427863d0c8e 0x191c3978648909f))) (q (q (w 0x24541944649909e 0x192632386490586 0x213e132825f0d2d 0x19241948d0b0f25) (w 0x217c0d08a9490bf 0x14cc3f484f5197e 0x1d8c19480d50ff2 0x1fc43238d0f0a5e)) (q (w 0x14e43bd43298c92 0x150c56546478a62 0x217e1d5834a8c93 0x245619486490095) (w 0x83a54ac5370f15 0x1c82500c3051402 0x2c240c6823f1962 0x2ad2565c8690672)))) (q (q (q (w 0x24540258acb0a7a 0x2eac0254acb8652 0x2b2e1948acb1677 0x2fda5b8c53d0f21) (w 0x1332658c1f505da 0x81c4dd4d0b8d4e 0x32fc29e875f1a76 0x14bc48a8acb09ea)) (q (w 0xca459d83290096 0x245620689788653 0x139a4bcc63d1729 0x10344314acb87e6) (w 0xe42194b3b81da 0x20ca687c34912de 0xc8a3a2c5f30e8a 0x52a419c32119b2))) (q (q (w 0x2ca66cc08701e6 0x556096815517ce 0x2e2a696c09f02c5 0x1412698c4990952) (w 0x5c269bc56d0686 0x91c10746758cea 0x13d40d1896e848f 0x21c0ba81549a8b)) (q (w 0xbac18e88ac82ab 0x351e13e8296915b 0xaf408d83191249 0x1e226a9c10504f6) (w 0x1cfc0828afd14ca 0x33343464d539aa6 0x6ec5f78685080e 0x846238219059a))))))) (q (q (q (q (q (q (w 0xafc56289250472 0x4e413d823f1832 0x3b437c4d55820a 0x24a607689289aaf) (w 0xc926acc3f31715 0x356e179829b0426 0x21da6aec461161d 0x357e194872705d6)) (q (w 0x12ec34b86ef02f9 0x22b42d188d904be 0xbb429e83e90b32 0xbac30e856105e6) (w 0x17cc39785090e66 0x1c9c25987350e56 0x1c844928d5f0652 0x134221417d9aa6))) (q (q (w 0x35726afc109057e 0x12cc6974d5d8c7a 0x1c746b0c8d51a5f 0x18dc2f983290e4e) (w 0x20e20becd5302fa 0x14f42cc4d53802a 0x14a41e98d529ac7 0x10c40f083430a56)) (q (w 0x16cc2de85f70bea 0xcc26a9c54709ea 0xd0c1cc80150032 0x1eac1bc4d658692) (w 0x359e08a8b208f57 0x47a6b4c067023d 0x4a43714d6b82ce 0x5160a2814b010e)))) (q (q (q (w 0x150445584671315 0xe741bc498b80ee 0x352e0818d4a9adb 0x22626b4c1031ad1) (w 0x35be25985f50816 0x75a6b8c18f02f5 0xce437f4c7198e2 0x34f669e8b8a9ae7)) (q (w 0x252512c8d51449 0x9ec6b84d758966 0xd543d54d718272 0xa546b88bef056e) (w 0x37406a81190632 0x41415f813901ae 0x3064188830f04f6 0x18e44f28c188f57))) (q (q (w 0x2fba4f2c5cf0be6 0xafc08f831100ee 0xff46bbc0e51832 0x119c29e88630f56) (w 0x12cc4f287df0fb2 0x37406a8509086a 0x9ec082817d01ae 0x2543ee47ab8272)) (q (w 0x5f43d5875f175e 0xfc631c83f0812b 0x10d404a8b030f75 0x17cc6b040958652) (w 0x279620980188f57 0x3502581c7510f55 0x75c0e880650472 0x311c5f740658526))))) (q (q (q (q (w 0x41413d8d76975f 0xff406b80dd02da 0x354262846710c6 0x95a6b0c4350272) (w 0x6fc138809d062a 0x35de0b9866f0b0e 0x5f404a85091ac1 0x35e61348c709ac3)) (q (w 0x9a419180650649 0x14fc06b80dd02da 0x35ee0b6811e80cb 0x2fba6bec105188e) (w 0xafc11c8d7d00ca 0x1f0c082827b1832 0x35843cb87bf0f8a 0x35c06e85090652))) (q (q (w 0x35e2032c09502fa 0x2562a0807702da 0x1cea6b0c58517f1 0x62c3af82e7012a) (w 0x10d43d58013030e 0x2566ae86371606 0x34bc0f0801305cd 0x2b745668587058a)) (q (w 0xc043a284f50a8a 0x17cc31b84b30c36 0x19404a817c8f57 0x22f41fd8d3c812b) (w 0x17cc3a488d51ac2 0x19419480950c6e 0x256257866080cb 0x2f743b48d770e05)))) (q (q (q (w 0x1e242f9853d1316 0x12cc3c8873f1aea 0x5f406a84350f26 0x262e03283290f0a) (w 0x2c0e39f874513d5 0x2354581849d0129 0x262c31b85cf1ac2 0x25619480650f0a)) (q (w 0x18a46ac21b0dbd 0x10fa031c17107da 0x19740734171880a 0xa524c5c1390c82) (w 0x3142581c98b004e 0x5cc3374c51880e 0x34be02488f08cdf 0x1a2269ec0bf1315))) (q (q (w 0x21846b24689812a 0x218c219866f0816 0x119c5ee86fb0966 0x1c9c38e84350a7a) (w 0x1cac2e785f30652 0x1a240be80d50e6a 0x1eaa0bec0950e66 0x5f46ae872b086a)) (q (w 0x5f604a83290e4e 0x1a26134826d0e01 0x28323d5c0970165 0x2c0c4924a0d8212) (w 0x102c2154b0384f6 0x16ac21e4d5d893a 0x35d603987169ac3 0xe646bbc40b0b8d)))))) (q (q (q (q (q (w 0xa2a6bcc1890316 0xc5416d4d7d8626 0x22cc2954d7f8be6 0x360e5f782be9b03) (w 0x25b26c2c28117e9 0x18926c3c1b306a6 0x27fc6c4c891061a 0x16f45bc4d8b820a)) (q (w 0x25e62d9897896f3 0x277e23084a513bd 0x278e2fa89e31ab9 0x2b9430d84f916f1) (w 0xe6419a44f9894a 0x186c27c897895cb 0x1dd227cc461094a 0x25e661b877b0a66))) (q (q (w 0x47a5bcc0d50239 0x15b45c54d8d820a 0x9042cd4d8f8c2e 0x262a36fc6df10a6) (w 0x283461d81b31726 0x6cc4928a5704f6 0x3646628898a9877 0x1cfa6c9c3eb0e29)) (q (w 0x30ec3964a899512 0x65a61dc72102fa 0x9942664d958042 0x12526cbc3250642) (w 0x1ac54c4bf197e2 0x366e03588c89b33 0x166a6cec6050fd9 0x13d42a64d9f93b6)))) (q (q (q (w 0x15840c685050a0e 0x27542d181d70672 0x1a8a4eac26b00ea 0x41421f4da18c82) (w 0x1ccc1ee8bf3080a 0x2fa419485ff0fda 0x236426984d116ba 0x35410689be96bb)) (q (w 0x2c408d8775011a 0xdd412c843b06a6 0xe9c1d180610b46 0x1b6c5f880970d76) (w 0x2cec1ca87b707d2 0x2f74380817308ce 0x1c7c2f984b30ef6 0x17fc3b5873b0eee))) (q (q (w 0x13142ea8329086a 0xe565ae84b90976 0x35421d8a7d0865 0x119c03b8a51023e) (w 0x1ccc26285d5086a 0x6cc5dc49bf8966 0x87437681d10b36 0xb3436f86b10432)) (q (w 0x17cc428813907ce 0x181446d832305d6 0x12e41ca89bf04d2 0xe562ff8b5d0976) (w 0x8c20380690c81 0x301435e843d06f6 0xf9e5f88495069e 0x1b5466f821b179d))))) (q (q (q (q (w 0x10fc3ff85830dca 0xc7c1c184050482 0x12041d388ad07ce 0xfa45fd84cf19ca) (w 0x9a409c83290bfe 0x1c7c39787330be6 0x25621f3c39502da 0x6cc4d246d5835a)) (q (w 0x30ea36fc35313ae 0x22b42b08803060e 0x12cc2f9873319ca 0x5b41f384cb0e3e) (w 0xe563248329072a 0x101454e85530305 0x2b243ff81b70b56 0xc941098bf68307))) (q (q (w 0x60a1f3c27b052a 0x9ec2ad418387ba 0x41c3c7455b84de 0x15442a98ca48f1f) (w 0xdd4011834092b3 0xc3c34649a586f6 0x26943528c14937f 0x13541ba83a3153b)) (q (w 0x2d762038c1a9593 0x2f3e1a987cf1316 0x1912040c0810295 0x2d7603c865516ba) (w 0x2fce1a6843b1b01 0xdd41bd802316b9 0x2d7609c83530f9e 0x365a60dc5bb0a59)))) (q (q (q (w 0x65261dc6b1178a 0xd4c6c54ca5804e 0x37406b865099bf 0x281c41184329b03) (w 0x368e23380f50966 0x142c28788c10b35 0x1254202843d0b62 0x1b0c2b0873308de)) (q (w 0xbcc5e288030d2e 0x2fa41f382eb05da 0xca42ff8c5109a2 0x17cc09c83950392) (w 0x1cb455787cf0e5e 0xf9e146817d04f6 0x11be1a981391591 0x1cb43978329119e))) (q (q (w 0xf9e1f3828d02fa 0x134421f84051429 0xfa4237450b89a6 0xd4c44885530b02) (w 0x1b9435e850b0976 0x311c5f786450c82 0xafc06e80d70622 0x41457e8c19023e)) (q (w 0x72419485ff07ce 0xf9e13d8139072a 0x2d741f183e90305 0x5bc1ca81c90272) (w 0x5f41f3816d0e5a 0x132c5ae4183851a 0x5b40b7872d0306 0x724146817d07ce))))))))) (q (q (q (q (q (q (q (q (w 0xc1c6d14183872a 0x10d4237c72107cf 0x60c1ca84c50baa 0x11040be87828a17) (w 0x7c34f840707ce 0x41457e811f188e 0x175419484350a16 0x60c09c8395098a)) (q (w 0xf9c0b6846e87cf 0x13142ea84350306 0xd4c5644183872a 0x283c27f43e787d2) (w 0x142e0be872c88df 0x60c460c5091755 0x283e5d58182919f 0x47a467c8cf0a15))) (q (q (w 0x35c18882bf175e 0x9ec6aa883101ba 0x4e43c58a15820a 0x72446780951182) (w 0x1cca04ac183072a 0x208c2e348c18a7a 0x173c69d82ff050a 0x14f43af82ff8be6)) (q (w 0x283c14784f517b6 0x2540c1852f072a 0x2540b688c0812b 0x60e39580958306) (w 0x2ea21cac17709d5 0x2502411c6391afe 0x1e0c6c548cf8816 0x2b260148378941f)))) (q (q (q (w 0x2f3a57fc40715fd 0x9ec4928295004e 0x1294194884d05d6 0x1462426cbab0306) (w 0x27725d4c8910572 0x15dc2cc83db072a 0x280439983150c62 0x2df431c88430ac2)) (q (w 0x60c390871d094a 0x32c20c1c537109a 0x1b41bc484384fa 0x2cf43638645067a) (w 0x10142a983cb097e 0x222c09c88910886 0x212c1a981050f9e 0x2eac0c18095067b))) (q (q (w 0x13ac1e7827e8307 0x35fc0ba89410c62 0x15b431c87551046 0x60c3eb84a516fa) (w 0x21360be8183812a 0x1874448c4fd0561 0x2ebe1648ace93bb 0xa3a5e7c84d0baa)) (q (w 0x151c65f884d05fe 0x13d404a8751179e 0x3543b040958306 0x207412581ec85ff) (w 0x32c60f0820f00a2 0xcc24eec30713b9 0x16e414382851962 0x10d46a989dc9963))))) (q (q (q (q (w 0xa3c6588095094a 0x351465f884d0342 0x60c27a8bcf0a8e 0x35e24eec84d01ea) (w 0x27742f985cf104e 0x213427a81a11a6e 0x2560c18095179e 0x60e137864b0d31)) (q (w 0x135c23dc47b096d 0x2ec0a58141075a 0x1fb41f48958909b 0x277622f8b4892b3) (w 0x113a5e7c3e90b31 0x472658c40908b6 0x149a69bc45901f6 0x154c5c04d538a8a))) (q (q (w 0x122c45c45558aaa 0x35fe612860a9703 0x262a64ec1af1939 0x362e09c890519c2) (w 0x35821d2c3a50ad1 0xafa559cab30786 0x35c06e8c9d136a 0x234c2934d6184f6)) (q (w 0x18e438d48d38a52 0x47c546837a9b47 0x5d44618a089b4b 0x28266b784990baa) (w 0x369e0c4818b0b8d 0x36a63c283290f0d 0x1b8a6d5c0730e11 0x4826d6c0950652)))) (q (q (q (w 0xca43a44daf92a6 0xca45c54db18e9a 0x17443a74b8b94d6 0xf3400a836a9b67) (w 0x233e24f88ce9b6b 0x36de2c283611721 0x46a6dcc56517ed 0x25b26ddc11f003e)) (q (w 0x24ca1aec1b906ba 0xc7a6deca3b147a 0x174460e4dbf899a 0x3706236883c983b) (w 0x354a6e1c5f30c39 0x316a6a9c5cb09ea 0x12141c34c5b85f2 0x217607a885c9b8b))) (q (q (w 0x2fd26e3ca330645 0x36ec08f8281008a 0x27ec6e382bd0582 0x16e42e2844e97eb) (w 0xccc19a844e9b93 0x122c52d86e29b97 0xfb44ea4dcd8902 0x1a5c370856a93ab)) (q (w 0x373e2a285028ad7 0x37462f685eb1849 0x141a433c03310cd 0xa5c0c685a9115e) (w 0x1eea457c2f50536 0x14aa6e9c329012a 0x36a26eac1870316 0x36c26d4c787012a)))))) (q (q (q (q (q (w 0x284a55dc5e71576 0x7fc2818501108a 0x1b6a509c18b030a 0x10246d34db184d2) (w 0x37661fa8b229baf 0xfa42cc8d0306e9 0x4c0da4d03830a 0x10f26edc18b030e)) (q (w 0x328a6eec40508da 0x165c4d24ca38746 0x375e2f98dd69bbf 0x35941a185f91af1) (w 0x9a42cd85610a0a 0x3400b85470db6 0x14bc0c581850026 0x146c2bb85850ebe))) (q (q (w 0x62c0c285008a37 0x37861a185749af3 0x14126ebc5d11bad 0x12d459c4de38ada) (w 0x36c07186689673 0xf5c53c466984f6 0xf5e0b185d107aa 0x14624d0c0db1341)) (q (w 0x107253cc1b906ae 0x152c39d4de58806 0x37a61e6836a9bcf 0x26226f5c93b0839) (w 0x130a4c4c18b030a 0x2f7c363848b07ce 0x1bcc2c683bf0d26 0x166439d83a70a8e)))) (q (q (q (w 0x1edc46c846d16b6 0x814009800d002e 0x14bc2bb87590e86 0x1d7c1f4871d02da) (w 0xfa45ad8de687cf 0x15d25efc5770a5e 0x2fe44c4c5011312 0x62c0c281ff0a96)) (q (w 0x62c0c289c09bcf 0x17cc51386f09bdb 0x15dc318863f1b5a 0x4c00b800d0f66) (w 0x1d0c41e4def861a 0x151c6814df18eb2 0x37c41df83c70b1a 0x8142f985d10c6a))) (q (q (w 0xc340b688d908da 0x16641d38b5b0e76 0x1c743db83e90a7a 0x5c0068dad0de2) (w 0xf9c6bc42058026 0x1584102863f0c62 0x13141868def0b32 0x343d9853d07d2)) (q (w 0x214a102c013002e 0x123430383e7942e 0xc843ac87430182 0x97c132846d02da) (w 0x4822c6c71d18ce 0x35450bc11b1906 0x1acc5e2873f0562 0x1d0c0c281890d62))))) (q (q (q (q (w 0x320e175871d0eb2 0xb542cc83391bd9 0x1b8a681c3e90796 0x340c64184891bae) (w 0x16343b38dad0de2 0x1edc2368c6704be 0x5c29e832111b2 0x5b41f48013001a)) (q (w 0x36c45fd458d8e3a 0x340e4eb86f29907 0xff45ef81051bb6 0x17242f98bf91b4e) (w 0x4c0068017086a 0x2f7c2814d798e3a 0xe241a5818b030a 0x18dc5fc8dd70e36))) (q (q (w 0x16343b18d790de2 0x1c6e009800d002e 0x15241a688f50db5 0x3400b85290a5a) (w 0x1c740c581870026 0x14bc2a48c8297bf 0x320e009800d002e 0x17cc42284451b4d)) (q (w 0x2f7c2bb8c831baa 0x35e437885cd0e36 0x1d8c009800d002e 0x6245cf44458b1a) (w 0x239c38e471b830a 0x1b6a5cfc4450ece 0xb0c3a68d799b0e 0x1cfc07a871b1502)))) (q (q (q (w 0x122c3718481173e 0x1d9c38e816d11be 0x4c00b800d088a 0x188238dc58d0ec6) (w 0x320c6ed881b0812 0x1d542e58bdf0aee 0x237c24586e30e36 0x16343b184450ece)) (q (w 0x4c0068189002e 0x111638e816d0316 0x7fc57085451311 0x1d54186818b030a) (w 0x376a2c6c445040a 0xb0c6bc471b8a8a 0x206e009800d002e 0x1cfc40d8cff055d))) (q (q (w 0x206e38e81850312 0x4145738ce91875 0x2ba43ac87430622 0x1d9c38e816d1036) (w 0x1114186820515c2 0x379c39d481b8b1a 0xd341e9837b00ee 0x11742048c31089e)) (q (w 0x1c741f4892d0dc6 0x173457087670a66 0x5c006881b0de2 0x111418682050026) (w 0x379a40dc58d0a12 0x4fc09a816104aa 0x6241618a89055e 0x1634284830d030a))))))) (q (q (q (q (q (q (w 0x1114102881b0e7e 0x1dc13489ec840b 0x1c740b682050db6 0x5c006858d0a66) (w 0x2622102c4450026 0x11160c5818503fe 0x35408c89cf148d 0xcec2b1880c8b1b)) (q (w 0x3845c1873e901b 0x206e0c2818901aa 0x262610286a10ea1 0x1c6e4c485cb0e35) (w 0xd2c1db83ab0175 0xea41d780ba9313 0x5e44c485050aea 0x1c6c61586f2939f))) (q (q (w 0x152c36d82690e3a 0x4c0068017088a 0x277c15384f88e37 0x152c50942a78c7a) (w 0xb14102875108c2 0x1d4438d8abb054e 0x5e427442a7840a 0x2aee32f801a9427)) (q (w 0x1c7440d84ad1426 0x1d2419486f108be 0x4c00b800d054e 0x1c6c10287510c7a) (w 0x1c6e2978444854f 0xb240f381e5139d 0x79e4b5801b03cb 0x6140ff84451512)))) (q (q (q (w 0xa3410287510316 0x5c00682a70bfe 0x97c644481b8026 0xc3418f8c29057a) (w 0x794157813502be 0x111c4b5833f0036 0x1d0c0c481751646 0x3415387490eb2)) (q (w 0x1d442228013002e 0x7fc2ba83af040a 0x61419c85050bfe 0x107c2e88da70316) (w 0x182c2d485e90b4e 0x111e3a4881b179a 0x1b403383df0659 0x28d41a6837906ea))) (q (q (w 0x193240dc3fd0eb2 0xaf402284cd00da 0x206c07d811d057e 0x100c2d787590e86) (w 0x15942828339083e 0x37ac24784470ac2 0x111e3a4818b030a 0x111c06a81e70cf9)) (q (w 0x62c0c281ff088a 0xa9c2ff82050ea2 0x79e0098017001a 0xac406a81e51575) (w 0x6240ff84451512 0x8143a8818b030a 0x3415385ff051a 0x79c1758013002e))))) (q (q (q (q (w 0x79e597876683cb 0x1d9c18382050ea2 0x14f43d941e583ca 0x4c00b800d054e) (w 0x111e253885c888b 0x8143a8844503ca 0x146c29641e58e3a 0x275c1a687551bb6)) (q (w 0x4140c581871116 0x1b0c24841878e9a 0x23f430584cd0ac6 0x169c202893b057a) (w 0x1d6408281870b5e 0x1b8c07a82b105d6 0x6140c4871b0096 0x7943a68dad0ece))) (q (q (w 0x5c38e82a70f66 0x6161028013001a 0x61419e85cf0ea9 0x7943a68dad0e36) (w 0xa9c3d982050e3a 0x6160098017001a 0x34b40a5808f0731 0x1b8c4678175094e)) (q (w 0x2494408830d01aa 0xbd421a81111832 0x5c0098dad0ece 0xbd44b5801b001a) (w 0x1c7410581ff0616 0x61437c8dad0ece 0x5c00682a70f66 0x6e10287510026)))) (q (q (q (w 0x79a0c3cc5d1071 0x38449282eb05ea 0x61437c87490e3a 0x1d440098017001a) (w 0x35458b4189840a 0x8143a8845b124a 0x375c3b382f50812 0x1be400d86f10312)) (q (w 0x5c0068013030a 0x173422f844e801b 0xe445328da28037 0x151c36d4185801a) (w 0x62e08e80770313 0x62c06f8c9d0311 0xc9c36783370a56 0xa040d6800d0666))) (q (q (w 0x1b406f802c8313 0x19340418193067e 0x192c34a86590cee 0x1bcc0dc81b70366) (w 0x9ec1408ba30312 0x27ec16082bd0b5e 0x174451a80fb1052 0xcd419983270d9e)) (q (w 0x1b8c0b48c29001a 0x614374845b0dea 0x3419a83331026 0x20e0b68ba6805b) (w 0xe441cb802d17fa 0x1b6a016c00d0716 0x214c0d083c91232 0x158c2c784870a0a)))))) (q (q (q (q (q (w 0x23f4305860d0ac2 0xcdc2bb86350bd2 0x3419883270d9e 0x214c243860c830b) (w 0xe841ef85651ba2 0x1be40c285a10b36 0xc44187853d1022 0x1b8c00d87b30dea)) (q (w 0x2ff460e8cb10dd2 0xc6418d85d10106 0xc9c367802d061a 0xe2c1c88333072e) (w 0x1332016c00d066a 0x1ba46cb808385ee 0x1934367830d183a 0x36406f811f00ce))) (q (q (w 0xcd451a80fb0236 0x32c437186f5005a 0xc9c2e8800d0666 0x2cbc17786e8830b) (w 0x99412f82eb1266 0x24140c283230642 0x36406f811f00ce 0x3ec37186f50236)) (q (w 0xc9c3678a351962 0xb400683350666 0x11a422741858ba2 0x312430d41898baa) (w 0xccc0c487410c6e 0x105c2f985d1066a 0xe2c1c8818517fa 0xbac37a800d072e)))) (q (q (q (w 0x11620c4c02d0642 0x291c06a811b01f6 0x3419a83330662 0x1744016818b9892) (w 0xe2c1c8818517fa 0x1bd40f2c00d072e 0xf820c4c1890dc6 0x134426a8597186a)) (q (w 0xbbc37c86971b9a 0xc8c132832105ea 0xcc419386cf16fe 0x6145fe800d005a) (w 0x341cb838b0722 0x1eda0c4c1890dd2 0x6145fe83311b9a 0x1bd41cb838b0722))) (q (q (w 0x14c437941e7801a 0x99410e899b0b36 0x193434a8d970422 0x47c0d6804501b2) (w 0xcdc15f8dbb15fa 0x3419983270d9e 0x7fc0c586e283ff 0x1ecc13c82850aee)) (q (w 0x17cc57085c70c6a 0x3ec37a81e70dd2 0xcdc188830f08b2 0x174401683350666) (w 0xe2c1c8818517fa 0x624186800d072e 0x62e2e88dca8313 0xb40f288050dc5))))) (q (q (q (q (w 0x116407d81890df2 0x342e883350666 0x123c406402d8dea 0x36406f864c8313) (w 0x79e253842a83cb 0x10ba0ffc45b085d 0xcdc454420588ba 0x116c215420b8662)) (q (w 0xe6614786da854f 0x502222c545152d 0x3544d7451b811a 0x15041cc86f28cfb) (w 0xe6600683310a66 0x152c006838b0415 0x1b8c1618acf0417 0xe6414686cf04a2))) (q (q (w 0xe2c1c8802d14d6 0x11121ccc00d072e 0xcdc6bc86f30b96 0x29ac37a83990666) (w 0xe5c1c58391005a 0x23d437a4399801a 0x4240838d1e888b 0x1be42f5888c8de3)) (q (w 0x29ac19486e90732 0xe2c1c88397005a 0x15e44d3471b801a 0xb4535853306a6) (w 0x341c58391072e 0x1b3c38d86f08e87 0x29ac3a18353064e 0xe5c1c8838b005a)))) (q (q (q (w 0x121c59e471b801a 0x1b3c3a1871b091e 0x29ac19486e9064e 0xe5c1c8838b005a) (w 0xd4c1ff843d001a 0xe2c1c8802d14d6 0x1b6a38dc00d072e 0x29ac367871b056a)) (q (w 0xe2c1c88533005a 0x268a15ac00d072e 0x1c6e6048505044a 0x22a42a586f10db5) (w 0xcc419386cf066e 0x1ffc25c84bb06a6 0xb453583ff0652 0x341cb838b0722))) (q (q (w 0x151445442b5856a 0xcc419b82b50de6 0xe440168a6b0652 0xad600683970716) (w 0x340a193c21f13a5 0xcc419b88a90a8a 0xb4535832907fe 0x341cb838b0722)) (q (w 0x18dc55f42b5856a 0xe64105817d0be6 0xe2c1c8802d14d6 0x79a105c00d072e) (w 0x3419a833108c2 0x11120f3c2b50dc6 0x22a42a286f306a6 0x2ff419883370bfe)))))))) (q (q (q (q (q (q (q (w 0x1b6c0168a6b03ce 0xe5c1c8838b0416 0x35f457041e7801a 0x79c37485f30b8e) (w 0xcd419b83990b92 0x312421541e7801a 0xcd41988bfd08ce 0x29ac29e804b0dc6)) (q (w 0xe5c1c58391005a 0x1bd40f387b3001a 0x6344e088b08417 0xbd414b829b0b52) (w 0xe66262833c856b 0x35407a82b50df1 0xcc419b84a70862 0x14f402586e3066a))) (q (q (w 0xb45358dad0dd2 0x341cb838b0722 0x79e10581e70f66 0x82e1f484b9099d) (w 0x110215ac6031a55 0x17e46bb43378b4e 0x11162a087f88717 0x1a7a367c0d70c89)) (q (w 0x1ba609c89f91832 0x3142378c63b16ad 0x20ba379cbb7163e 0x1d0e216843316be) (w 0x1ac23acc0771b19 0x123426a481b869e 0x2ec1e880b0905f 0x21761348ce687a3)))) (q (q (q (w 0x110a446c26918c9 0x102410249a38976 0x3594258842a840b 0x27061e98450935f) (w 0x104c09785bf01a5 0x19c024811e81a7 0x104e03b8da4825f 0x3a4e7cd39152d)) (q (w 0x113a4e9c4b1093e 0xdb46d24a8986c2 0x85c1924abb86de 0x19c4b34b1f843a) (w 0x2c8e1788c9c92cf 0x311c5628bb701d1 0x198c3428bb50002 0xc3c15f84cd0d1a))) (q (q (w 0x3a608282bd0622 0x252a5abc5431359 0x1b842b44b5f809e 0x50c4bf814a9707) (w 0xe761ce834092ff 0x22ba357c3df0d5d 0x21a429788af8672 0x13d46e74b9f8096)) (q (w 0x2f7e24f842c9747 0x10b2607c349181d 0x147a62ec40d01de 0x21d43f04c8389ea) (w 0x26dc221487589e6 0x19824dbc105187e 0x1e1261fc3f507e6 0x162c5fc4ce784a2))))) (q (q (q (q (w 0x18cc45e84a10cc2 0x1cfc2ea883b1506 0x18ce3ca86370be6 0x2b845fc825313d5) (w 0x18dc2e4873f0ade 0xb12319c6330f2a 0x4346e5483b8a96 0x2922541caa1021e)) (q (w 0xfa45ad4bf997de 0x20ee41d85de99ff 0x20ea681c45f161d 0x12045bb483b8b9a) (w 0x31f61ea8c7c96ef 0x117c2308ce70f0d 0xed44334ce78f1a 0x219e0d185010a06))) (q (q (w 0xda62e489cb06d1 0x5824e5c2811939 0x4b43304d1f825a 0x150413185a29a73) (w 0x14a402e818684c7 0x172c2a284f51aa6 0x14a402e81da830f 0x16f431741db8a4e)) (q (w 0x35e606484529aef 0x11e455080cd0b8d 0x174c2048d79085a 0x34c6b2447989ea) (w 0x34e2048427084a 0x2c1a6bcc00b08f1 0x2bda6bec5d30812 0x35e46be86f9093e)))) (q (q (q (w 0x19826bcc4090e7e 0x2a242048d79135e 0x2aea4d7c5d30812 0x174c03b88ab02da) (w 0x2dc4204876911ea 0x1c8422d87890f22 0x17f43304a89935e 0x7844d282890736)) (q (w 0x15dc32085290d46 0xdec6b1806d00ce 0xfa45b884170f02 0x6741a680bd0f22) (w 0x34c27f85611612 0x10242e9845906c2 0x1c8422d8789021a 0x26bc6088d450df2))) (q (q (w 0x34e544854709ea 0x7864ce8b6b06d5 0x24122fec10d0df1 0x1c824d7c06d00ce) (w 0x2aee3c48a8982da 0xf6c544ca8909a9 0x12b43c44b098902 0x34c25b4d639612)) (q (w 0x358c1d683f70726 0x17be57a85ee9af3 0x33e603980fb19f1 0x30fc1e6870308a2) (w 0x135c2f7840f0cc2 0x17be39083ad1af2 0x1e1c02584a70f09 0x1e222f7cb710bde)))))) (q (q (q (q (q (w 0x1e4424085ef0f6e 0x257c31a45ef8e42 0x35e604b815c92bf 0xf3c6bec8251025) (w 0x137424d86611b6a 0x204a2f7c5ef075a 0x2a1c1c984b70812 0x358c1d685ef07ee)) (q (w 0x135c54487888bdf 0x17be24083db0bde 0x1e1458484a70f11 0x2dc42f787870096) (w 0x2a2624d87888bdf 0x1c0c6b1c10519f5 0x1e243908a89187e 0xf3c1e68d7c9513))) (q (q (w 0x26745a38de89afb 0x1e1c6be866116d6 0x137426b85c91512 0x17bc3c983ad0f12) (w 0x13765878abe89af 0x173422e8409089d 0x135e58484d68bdf 0x2a1c1c985ef096d)) (q (w 0x33624cec3ad07ee 0x233c3c24a8985d6 0x2dae20789409613 0x255a6d3c25316cd) (w 0x1f450549578676 0x13d42a38c109417 0x13b426b84e89b5b 0x37c196841a9b63)))) (q (q (q (w 0x11561b384549b9b 0x355a6e7c34d06f1 0x3241994d5781e6 0xcce2f78b530776) (w 0x17f26eac4a30cc1 0x127c44c45fd821e 0xd3408784509133 0x8541914dd786ea)) (q (w 0x57c04f8d389bcf 0xe741bc4d3982c6 0x25c05b4ded86f6 0x37c62fc8a9a9bdf) (w 0x2fd26f9c349148d 0x94c44d4df5842a 0x37de2f9862f05b6 0x15842cc83cb17e1))) (q (q (w 0xc3447282eb0c3a 0xe6c240878d0f02 0x236423683e90be6 0x4d40af4df98f2a) (w 0x35408d80fb02e6 0x370416a8339148e 0x15dc2cc85611b86 0x23643818df90c6a)) (q (w 0x1e343c083e917ba 0x12042e88417086a 0x1e543c885f30736 0x18cc3c98b710e42) (w 0x37dc31c878902da 0x1744390873f0f2a 0x5cc0584dc18902 0x17ec69180d304aa))))) (q (q (q (q (w 0x18439f862f0c62 0x1c0c04780770ed2 0x1e441f48da500e6 0x17440b68b710812) (w 0x97c1f340d38e42 0xc8c0608c290c0e 0x2364069830d11ca 0x18fc0b6848507d2)) (q (w 0xe6c3c687810f12 0x2dc46e087910bfe 0x612069c7210f26 0x2c1c57b842d0192) (w 0x1744204845b106e 0x2bdc1998a808193 0x34a0c2c40908ba 0x12040c287910192))) (q (q (w 0x348c3b440d38e7e 0x37066f9802c87cf 0x10245b0c10f16c1 0x2f46e04df98ba2) (w 0x1e0407d811b0d3e 0x3694033806d082e 0x2dc4204879107d2 0x37e46ab85d102da)) (q (w 0x34c46786610f12 0x1cfc24081850f26 0x17fc31f4d578e42 0xf4c651862b17e2) (w 0x11b46ab8459069a 0x1e043c4816d11b2 0x174420484170f1a 0x1e4c3c8872116e2)))) (q (q (q (w 0xefc39f8481030a 0x355e06988cf0cc2 0x32c44c680fb1955 0x19846ab845b106e) (w 0x34c2e88409119e 0x23624c6c4810e42 0x1234242816d107a 0x19843ca8789077e)) (q (w 0x26342fc85f30192 0x10d43c687810f22 0x32606987210902 0x3752069c9af0d65) (w 0x18ec41d498d892e 0xb8c123483b978e 0x2f1e2248634848f 0x32fe27a8547197d))) (q (q (w 0xede01b83b70695 0x2aca367c0dd0d9d 0x16a462d43c18782 0x8411f4ab391fa) (w 0x27226abc8c901ba 0x164c1a681d5035a 0x1dc2a08c9b06f2 0x7542bb8c1e8b27)) (q (w 0xef24e4c26916b6 0x254c08e4a7394e6 0xd1404583bc983f 0x1ed404a87968117) (w 0x370615489689937 0xcc2006c00d0ebd 0x1baa3afc50312de 0x1d7c0d486eb83ce))))))) (q (w 0x2c9e03b8b268ebf 0x378a45dc40f1175 0x37560d4800f068e 0x14126f1c0f1007d) (w 0x2f926fcc1a9068e 0x17ec4cd4dfb825a 0x2eee0d38bba9bfb 0xe2e2c2838b0029)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(6,163),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1121520016703504582),(22,968354193227153521),(30,8707908162163501007045),(37,66527433515093),(40,9076843046387410083975),(47,7305658333200229924999),(49,713087618620138302997017067527),(50,9335092931772841107481),(56,436871705521192977),(64,990895282853150733),(65,1819522976048472125),(66,1207024626471903236),(69,71334740884036637108084869),(72,6936754982421592703109),(74,139102516093015),(96,68723637968928),(100,968391029953372212),(103,12081062043),(104,117661972979867),(105,262470492037476332790977019913),(114,5839142919),(116,2150187984052327146351727179268121),(147,980486293956976729561779175490),(151,21442624430087),(156,67),(162,544757697290703325330637111380),(168,7674638251220450508936),(170,8301732974134400450693),(181,32039855016569794759639046),(184,51683154124822),(189,17614035677211269466238532514847277060),(190,139103724535895),(191,26643054691),(192,27381252195),(193,277330607474187983474303238160),(194,1121517267924459682),(195,633900564528076345723970044064),(196,68727060734029),(197,7969961802832651796612),(201,1315079681447624741),(202,1315075283132653572),(203,1315079681447600132),(213,810742502202318980),(218,74357498236005668575559814),(221,10847144907794660253702),(226,105014636109975),(227,126455515512999),(237,74357719601440902302081201),(240,9076834032590415126734),(242,14942245541958624911366),(243,80273342496881),(253,32040076422541273222078508),(255,8302003224201265709204),(257,982955826473932651420346269719),(258,1121514519011033236),(260,17181818943),(261,508960090381574231),(262,16779108527),(263,102266259734690),(285,3837138962656239214599),(287,3557064724),(289,1135026966690889852),(291,860284847150874779),(292,62870489056614781230874760),(296,6235476935654773530676),(298,16040902799),(305,508966136889843753),(315,2150098842092227130141894210797572),(319,1035947774888738918),(325,102266662445202),(327,127006747828393),(337,609138741206458775317888958598),(339,8302025743299115630788),(346,37783470270963232125984801),(347,47834259169287),(361,103914922221588),(362,57180980633668),(363,1008905279020638229),(365,77380587633858430155210914),(370,1121523864994226360),(371,75264155684703894810968198),(372,1022421581635739802),(381,37480611392548597437677612),(383,81919455076377),(386,1139514621721690274),(388,77682819007700592556933288),(403,124257968726189),(404,16979255381),(405,74357424381469331744735366),(406,32039670540121858879045636),(407,445905846972022855),(408,887298196832829572),(409,9187446939736102576260),(410,950348591616016516),(411,67625804152854),(414,468430992538525721),(416,1459212463857246212),(421,116561924366468),(430,56630687506439),(431,12027736550504854511622),(436,77380440005869244704604257),(437,126457663250566),(450,75566940541929766276989083),(451,15053020595190753755202),(453,609138741169542762024836415623),(455,262474118076930293647676858374),(456,932334193106534532),(458,1153045214430625937),(459,986377388634980484),(460,1013367097675931673),(462,1459212464192790532),(464,68725181653069),(466,1639371844329447468),(468,16913375373),(475,14228693133),(477,136903627808918),(480,468430991934496847),(482,508966138500735024),(488,7637744768020833730696),(491,968387732090126486),(496,123314603042287727034376258),(499,56221692237172996280057896),(504,16980386008),(508,15034097808),(509,139104932700348),(521,609131486839312310870984622105),(522,981902380739747986),(532,468430990793490473),(546,136347495768105),(547,123709488275637),(552,118761685827734),(554,8523368657784918950023),(555,139104932954332),(567,70126036348737465604702288),(569,1135043461512954046),(571,4612109407376003186714),(572,571994494808431418821982707844),(573,9298167940976408625307),(574,468400752277372935),(585,468418346409451527),(609,1576312102623821902),(614,222108462866476),(619,121510062096436),(622,1153058960272195790),(633,139104932790456),(636,9445872513349314060476),(645,1139509668617052184),(646,6494042131851214160008),(650,468430992672546863),(653,6936754982421592703121),(655,1121527164670107874),(656,139104932782255),(657,105015844151461),(679,1153060607929024672),(682,66527634972742),(683,18777455063624665444250617059949461508),(684,4612235519711716900941),(685,752701396022308423322078347280),(686,554003234286264358),(687,1153058960070795463),(692,1639371844329504812),(693,37480722275684918933962796),(698,138554371571884),(703,46732801286149),(704,1648379043718479918),(705,1648378493358686254),(710,544758604907153001017950543893),(713,609138438937578895525428928537),(718,34156139369251540314693640),(753,1013422626436186257),(755,1139547610023633080),(759,136903627808966),(760,1153016073479782550),(766,968372886065676340),(770,66528037658665),(778,279808000370424893023302664236),(784,1157556511042060466),(786,17181425775),(790,1153058959534121150),(792,17181819070),(793,136901278269492),(800,1751936540138848260),(801,67707446749699107198189704),(802,1769950938648330244),(803,92367097765991),(804,11275280489),(805,1751958533056086060),(806,1823994134176776196),(807,53332622442513),(808,1842008532686258180),(809,9298280533713791295624),(811,3318025),(813,3318029),(815,1677885457),(816,981897982156111924),(817,3318037),(818,3350805),(820,212951378866001688197838577670),(821,3318039),(823,9335043388883439091857),(825,563000534983155748),(826,1824010627857973264),(828,3219749),(829,3252517),(830,972894630654484501),(832,3350821),(833,3186983),(835,3252519),(836,92368641335345),(837,3350823),(838,1769972931565568044),(839,14352044320389790793794),(840,120409275236502),(841,14499618272979467206722),(842,1819512527466643500),(843,1842030525603495980),(845,18610530701354691351287750754771795977),(846,3350833),(847,25389877416323669033009156),(848,136904701649111),(850,3252549),(851,3318085),(855,307043285808320561773151920194),(856,14942340130748496445506),(857,14610298737421724516418),(858,15053034108739421585474),(859,1747420847360221188),(860,140754199969961),(861,468427692728123400),(864,14647106646730057334788),(865,3318109),(866,1724168242531420530527227185635334),(869,79172420902936),(870,3318111),(871,14499438108649850052614),(873,3187055),(874,12819161110),(875,141302344679536),(876,192420978090061),(877,756685010740740136),(878,163426825749722230154764369926),(879,468430991934169110),(881,954843394345042004),(884,26297235908859489956184068),(885,9798992004),(888,136904298954968),(889,262474119515960996575674957843),(890,80273342496792),(891,1008886589873487968),(892,810728206269186100),(894,1153060607592603709),(895,62126970707985),(898,120960977617050),(899,2150098844208105591415719610859524),(905,62126568210477),(909,8338919220998489505940),(913,10133946421),(914,20771337609745775726571586984662646828),(920,68725986926624),(924,68727060406304),(926,77682819084261787967070377),(928,1117012568181407864),(929,77380587629354832205881492),(930,140754468700333),(931,126455112474729),(933,1837535725022232626),(935,139104731644129),(937,508960089911697440),(939,56631157776409),(940,47831507533849),(941,262470492037476332793527386156),(942,140754468692149),(943,70126036425336046155350150),(944,47831507476500),(946,47833453633555),(950,1117019159478853717),(956,4169432579004298559535),(961,1035926876180766772),(967,1787976885251268612),(972,2150168177918503742550628370685956),(974,544997684566949905),(976,4169432557562009690129),(978,1130534910794539170),(979,76170886807767536089759877),(980,1783483730783223852),(981,7674566190327542120583),(983,12012994582),(985,1116972980930379896),(987,62128917282841),(992,32038674249289998237212676),(999,57181517570055),(1005,34088887427113),(1010,563017030140862524),(1015,50583239294981),(1017,414377900465774601),(1019,74357719596934553157288071),(1023,56631157776466),(1024,463924093772251215),(1025,1139548160517644476),(1026,382835107532316694),(1027,101167217877125),(1028,95119098388615),(1029,9298203972522206658692),(1030,563012082002993229),(1031,382838957635182617),(1032,46733271146521),(1033,118761685926086),(1034,468430990793293846),(1035,56631157776406),(1036,1013422079700615318),(1037,122407650351096630683951170),(1038,1071984270166614182),(1039,47830903496724),(1040,56630687997974),(1041,1139534415548539042),(1042,17181819091),(1043,139103724904655),(1044,8254898198),(1045,51682885394454),(1046,990912327162527892),(1047,563003285104599072),(1048,4161183766),(1049,14905478176593488027680),(1050,9150661540731338219640),(1051,118761685926038),(1052,117661570228358),(1053,1121520016770654388),(1054,32040039506532928642973762),(1055,139104932823228),(1056,981897982156013608),(1057,2435235959247418310662),(1058,139104932921560),(1059,4464621033075656753200),(1060,1153060609338024098),(1061,56630687506451),(1062,41875083675052245073449614340533616776),(1063,1842034377115516977),(1064,5132068656567198261872026636910624),(1065,262470492037476332793191841836),(1066,1153058408905760952),(1067,103366442524819),(1068,563012079385387040),(1069,382835108136296470),(1070,508963385493471268),(1071,116562259910788),(1072,137455463948463),(1073,1139529467276443796),(1074,815249950523097250),(1075,9298203972520327323781),(1076,47834460618772),(1077,140754468642997),(1078,9445854497302006636713),(1079,4169428084752130580505),(1080,1139531666702352538),(1081,3136216737647807332357),(1082,1121515066820100192),(1083,139103322153148),(1084,1153060609606820021),(1085,120407261888654),(1086,1153045214162190481),(1087,1076417492459208774),(1088,1108004270019092630),(1089,127558517137613),(1090,1044959373397991630),(1091,495453140528291910),(1092,1121523315976298665),(1093,47834259308569),(1094,563012079989465129),(1095,13540387581146570522690),(1096,8744644003431160627348),(1097,12818202662),(1098,4161183782),(1099,508963937195270152),(1100,137453652058322),(1101,140754468913390),(1102,544992182982221832),(1103,2150190453584290749503065928286212),(1104,129757943185477),(1105,127558516318277),(1106,262470492258846274375257702404),(1107,20771337609745775837261064124471197700),(1108,1135034664614461636),(1109,508963939007627272),(1110,626473225859204689792445423649),(1111,1044903837657636884),(1112,68727664902197),(1113,11207589910),(1114,9298203972522273767557),(1115,4026966052),(1116,62128917299292),(1117,9335160511064878801074),(1118,139100905914530),(1119,11990861078954968186946),(1120,8121032728),(1121,16980336855),(1122,121502545084448),(1123,1121531561642492073),(1124,238708374114467845),(1125,1139538264241840292),(1126,9335160511064274591891),(1127,1794261),(1128,95668787273862),(1129,74357719601440902301991080),(1130,37480722203628425615786021),(1131,990910679572709509),(1132,62128917299232),(1133,62126433837088),(1134,9298172442926566744188),(1135,62128917282848),(1136,47832916869145),(1137,140754468913342),(1138,53330475188249),(1139,563003283896442905),(1140,68723637919776),(1141,138000387637410),(1142,68723033899040),(1143,563003283292422169),(1144,62125158744072),(1145,62125158744089),(1146,508960088904769561),(1147,896278454763593753),(1148,51682885550105),(1149,3557081110),(1150,68727664943149),(1151,508933148923707417),(1152,83015275585544),(1153,68725181423641),(1154,1787965337157812228),(1155,53327991832584),(1156,8560307153885360521301),(1157,12550668438),(1158,83015275585556),(1159,563017029805252677),(1160,277331515939624790701357154348),(1161,47833453740054),(1162,959364587232329875),(1163,46732801245209),(1164,468418346409599001),(1165,68726724927508),(1166,563000536660877337),(1167,756658069886533664),(1168,53332488224785),(1169,54407860551667615931891737),(1170,4026966036),(1171,8389042196),(1172,990909028627644563),(1173,7674638264415596716168),(1174,563003285439946777),(1175,810701265415077913),(1176,508963939007643716),(1177,1783483730447679532),(1178,495453140528119846),(1179,563009333223923732),(1180,103915996954786),(1181,68725651431484),(1182,563000536661000252),(1183,828761849185280148),(1184,14765744338),(1185,1044959372122628260),(1186,1044959372122824868),(1187,382835107532316680),(1188,936845489248239752),(1189,92370050818182),(1190,62126567981073),(1191,90715413979161),(1192,53332622835737),(1193,92368640614409),(1194,238718270792957957),(1195,53332018872397),(1196,7181500513),(1197,972894631594008597),(1198,4612122915425703338009),(1199,9224480048819698139290),(1200,563003286044188704),(1201,62128917299225),(1202,1130524467044843668),(1203,2147688455),(1204,1044959372592316565),(1205,62126433706001),(1206,47833453740057),(1207,1044959372659425413),(1208,47833453846550),(1209,7674638263316085088398),(1210,563000534983155732),(1211,990909030104334357),(1212,15436415081),(1213,16510730427),(1214,563017031214342189),(1215,76170444013856571874508940),(1216,563012082338537504),(1217,563003285440167968),(1218,828761849185075333),(1219,16711999695),(1220,64080337249461892902092932),(1221,3099161102320341663748),(1222,8302030245798761365556),(1223,468400752277372953),(1224,508963935249285145),(1225,752158315597078564),(1226,136904701427878),(1227,972895731307806868),(1228,8117414164280642797713),(1229,69823804902881143901438114),(1230,9298280532616964399313),(1231,140754200355000),(1232,14647097636781151133702),(1233,436896997912920086),(1234,11953958580309893677126),(1235,495453140528185385),(1236,1153045214363582624),(1237,9076870067985173766183),(1238,468400752277356569),(1239,1787965337627672585),(1240,136904701575352),(1241,508963937061117969),(1242,1787965337627713540),(1243,74357498236005660521848857),(1244,32040076422541273087926338),(1245,99517480665250),(1246,1108009217821417622),(1247,1769972931901112364),(1248,1076479072627450006),(1249,1035945576267300947),(1250,117655261208647),(1251,508966138500882449),(1252,4990044759108074997821702431645704),(1253,262463237486290336104581316612),(1254,1022420481855627428),(1255,74357498236005667501834391),(1256,1022418282630906004),(1257,121510330744965),(1258,9150341727426722471953),(1259,56630687973398),(1260,495453140528324649),(1261,137455463809135),(1262,136904768757975),(1263,9445872513349314060436),(1264,12819202210),(1265,77380587557297238369304789),(1266,1126020866947776659),(1267,140753998143510),(1268,138004548583588),(1269,1153056756215414946),(1270,31434395815928970195705864),(1271,62129588469808),(1272,1130538760830238870),(1273,14429888659),(1274,1013431426019131444),(1275,56826191981866680032894997),(1276,5838979091),(1277,4160954387),(1278,140754468659390),(1279,47833453936665),(1280,77380587498728999716487330),(1281,468430992672604201),(1282,990910679573217461),(1283,1139529467276443829),(1284,1153060607929049209),(1285,7674638261117061832837),(1286,47832111587335),(1287,633894819990038839453270048793),(1288,6494033124651959435400),(1289,1153045214430691473),(1290,30830818430908584566194201),(1291,1787965338097491988),(1292,22542136057878),(1293,16912310332),(1294,990910679573217301),(1295,1315111018065862660),(1296,68726054076475),(1297,68725651243067),(1298,1153060608331710626),(1299,137454927143102),(1300,1010196855158174857030877593632),(1301,1117010915222388856),(1302,140749233717398),(1303,9150431836806961201300),(1304,743151116342337561),(1305,3288719382),(1306,118211594469526),(1307,27491079413798),(1308,136904768757944),(1309,68725651120160),(1310,8389361723),(1311,468430992672219143),(1312,382828510462550021),(1313,468430992672809039),(1314,168797668150216573936684183442075429158916),(1315,990910129817288852),(1316,4094124070),(1317,468427692862652424),(1318,25389877416324768745963524),(1319,108312969494662),(1320,22542136057876),(1321,468427692124086289),(1322,22542136057863),(1323,468396903785209861),(1324,9298203972521199763620),(1325,990910129817288885),(1326,118761685827607),(1327,135255903682683),(1328,8781690628811129479310),(1329,74356870952116175569748135),(1330,139103724904610),(1331,68725651497020),(1332,1819512527466668073),(1333,981902380337037398),(1334,3221610528),(1335,135255903985854),(1336,1108003720128938134),(1337,584376010969011970168549965992),(1338,1139547059999326328),(1339,9335115471767049961634),(1340,60480119693319),(1341,7674638256168252850309),(1342,108308875231240),(1343,9445840982105078423750),(1344,1121517267924459668),(1345,9076838534540707512452),(1346,906206264896267624863181963310),(1347,123159329734855),(1348,8117526747123494723645),(1349,1130504673687797908),(1350,1108003719926571031),(1351,119860593524848),(1352,7859209291242790887558),(1353,57181517258799),(1354,1035926878462746676),(1355,74357498236005667501834374),(1356,15089828501747556081668),(1357,1153058960070983886),(1358,17614380554937997909390970015904743490),(1359,74357719601440902302277839),(1360,8523368657781697724548),(1361,8117490733720645304465),(1362,6493974569610130817159),(1363,633893309866034219464864678024),(1364,13503516604398070734887),(1365,468427692862636064),(1366,468418346409467921),(1367,6912622639),(1368,17614360195764927892965315670062546948),(1369,563012079385419817),(1370,98963563388949),(1371,6979977283),(1372,131407076188294),(1373,123157382332449),(1374,626467785914823264191076696196),(1375,1153058960272310478),(1376,127556503502957),(1377,62129319985231),(1378,47830433693704),(1379,990912328840544404),(1380,468412845562855429),(1381,8302025743848468381841),(1382,1153058409375654072),(1383,139102516609205),(1384,129757943226532),(1385,56631157776469),(1386,129757943226564),(1387,136905037242564),(1388,9076770979996407218326),(1389,815243901531111464),(1390,136905171460193),(1391,5435873961217981460487413197504517),(1392,16980582590),(1393,101167217918085),(1394,65894242622850078675615876),(1395,563003285842878496),(1396,563012082338471968),(1397,52232909922324),(1398,54432000286740),(1399,6979870728),(1400,68726724976693),(1401,1126035162276708530),(1402,1040450275608510671),(1403,990910679573217413),(1404,563012082338537497),(1405,990910679572709523),(1406,53327991848980),(1407,51682885181459),(1408,382851053739630612),(1409,3099323249499515797510),(1410,9445746394416597434513),(1411,1108004270019068039),(1412,120408603525172),(1413,68723033915428),(1414,66528037576771),(1415,140754200355032),(1416,123709823844560),(1417,47834460495897),(1418,1013430876934635665),(1419,1013428677710069908),(1420,508967237542346793),(1421,8560307180278472016004),(1422,4169432591649823129647),(1423,7315234848),(1424,5839020054),(1425,20771337532983820851159295846537904132),(1426,62129789796369),(1427,544974042382540825),(1428,140752589619408),(1429,62129789739049),(1430,136354877866089),(1431,16980385980),(1432,508963938873499696),(1433,12684083232),(1434,62129319518216),(1435,2150175607069896720337864199553028),(1436,139104999809212),(1437,139102718173331),(1438,32040076422541273222185026),(1439,1153058409375654104),(1440,972894631594926228),(1441,1108005919286411414),(1442,138554371571901),(1443,136904701649112),(1444,136904768757976),(1445,1153045214162165920),(1446,8744680027829260558468),(1447,118761685901447),(1448,1108012516356276359),(1449,136903627808903),(1450,9999712309),(1451,544961945942655001),(1452,1130540411641463015),(1453,508967238012370985),(1454,31435871731116693440888848),(1455,92370050932873),(1456,1108003719927685255),(1457,932349587208978567),(1458,138003206561927),(1459,1153060607928680610),(1460,1126023616599310490),(1461,14765744343),(1462,1126036811544150194),(1463,1121523315305283753),(1464,98964167532596),(1465,1108005919353659542),(1466,53330340872209),(1467,1153045210403151953),(1468,81915294171144),(1469,139104060448988),(1470,139104060448981),(1471,7583686688),(1472,563012082338611285),(1473,1837530227933806636),(1474,8560307183028324827285),(1475,391859900382445593),(1476,4169459613797343174701),(1477,9335034403677772824780),(1478,120410953269398),(1479,47834460635158),(1480,1071984270166999238),(1481,5838782483),(1482,9445854497302006997205),(1483,62125158727705),(1484,8707908162161353261224),(1485,4612235519711314026566),(1486,4169428084752600719385),(1487,4612231001816760229908),(1488,15089819494550180372486),(1489,136904701411492),(1490,563003285440069692),(1491,119860593524760),(1492,4058752127208035762239),(1493,15436030057),(1494,51682885484569),(1495,1139547059462250664),(1496,170161456337575601869779096912309474443270),(1497,121510330744944),(1498,10847144917140509089798),(1499,1324114371378741267),(1500,1648378493358686247),(1501,1017926228882399405),(1502,62126567923729),(1503,563000534513369133),(1504,138551150149807),(1505,8560172024453847810101),(1506,1819512527668027438),(1507,9224444012877531635902),(1508,53329065615382),(1509,563003285574426644),(1510,68726724984891),(1511,508967238281003105),(1512,950360688592978068),(1513,3210030734989714432004),(1514,2535581007851702181243768159764486),(1515,436895898468458528),(1516,508963937866604583),(1517,1139538264241643693),(1518,9335178463333262827537),(1519,986407079945846932),(1520,68727664771117),(1521,75318224404500),(1522,1013394588621217934),(1523,1013429776952729733),(1524,53332622811168),(1525,7859069662060277170216),(1526,1121515609998917656),(1527,252559716987521837668862312452),(1528,307041169708493863709275947074),(1529,609136625549358371544742027314),(1530,32038969469252771090997270),(1531,163426221028544491710826299398),(1532,2068969206095951725550273256538116),(1533,508967238012510256),(1534,1008926177124515936),(1535,18777495598732707489532599266479063046),(1536,1819512527600820256),(1537,56630687973383),(1538,468427693399597124),(1539,107764153352301),(1540,1067474069577007252),(1541,262472305979671137239970709570),(1542,65289927286972264288927876),(1543,7859051647112750104709),(1544,8560329705974398263431),(1545,837764099563708551),(1546,119687567288493311217205314),(1547,15089819494548301324294),(1548,47832916992025),(1549,9261373541367915528358),(1550,139103322169534),(1551,756683903913345044),(1552,1463728156904374316),(1553,9076870068535266394247),(1554,309519165997544756919495245870),(1555,56629010014249),(1556,68727060545581),(1557,508963385963257881),(1558,382835107062530056),(1559,62129319518233),(1560,1121522765482598606),(1561,508967238012370989),(1562,68726725271643),(1563,15435898921),(1564,56628405936150),(1565,2292174755704676234238832251617312),(1566,468430989316923400),(1567,8302016732799110881332),(1568,2515281263158676100723159224303636),(1569,116561924366485),(1570,56630687973401),(1571,47830433603591),(1572,121503618965529),(1573,8389042212),(1574,68726725247029),(1575,549493033964576787),(1576,6308945939),(1577,1153045213960863904),(1578,1652879341253935148),(1579,90713736257586),(1580,9187491977934352736390),(1581,562979093835259945),(1582,990910679572979859),(1583,6678523091085048430740),(1584,490925348289396781),(1585,10773281374154447331332),(1586,68723637919792),(1587,53330475089945),(1588,544992182982221849),(1589,382843355748802585),(1590,1319612968828518444),(1591,68726725238869),(1592,31434026881047496004640776),(1593,68725584339004),(1594,508960088367898649),(1595,53330340872217),(1596,8301958174457740820620),(1597,743151116342337544),(1598,15436669071),(1599,62126568210473),(1600,25389988159855548705161222),(1601,136905171468519),(1602,144296838723706290206013813650359027146756),(1603,124257968168997),(1604,262463237744553761984097738756),(1605,563003286044237904),(1606,17593863929875),(1607,68723436593188),(1608,4161232934),(1609,8302025743299115614368),(1610,123709488275664),(1611,68725584339012),(1612,33853944816841031409844268),(1613,558512880086581315),(1614,262463237744544753136515039236),(1615,10773137257317103992836),(1616,138004548878532),(1617,57180846399558),(1618,1315075283132653589),(1619,68726725247027),(1620,8389484597),(1621,8301845569616400818198),(1622,88255421988844984502124548),(1623,391859898503315476),(1624,1108009217821417670),(1625,46734747271173),(1626,508966138500743185),(1627,53332488618009),(1628,68176163799064),(1629,139104932503714),(1630,8389492795),(1631,139103724478633),(1632,901257829469624507428321722412),(1633,828761848916811924),(1634,9113736524086650511524),(1635,906206264896267624863316426793),(1636,468400752277233669),(1637,9150598490336890331256),(1638,7181320242),(1639,508966138500735047),(1640,67623992074276),(1641,29140078370836),(1642,1918569482702643314692),(1643,140752589652176),(1644,8117526762517664243845),(1645,6510313489),(1646,16912310325),(1647,1152978686124417049),(1648,119688268305299409180672066),(1649,1139547610493132969),(1650,508966138500743209),(1651,75263934283223921951834164),(1652,463924093772226582),(1653,1152978686124277801),(1654,104464343261326),(1655,123709890871443),(1656,50583374045252),(1657,563003285574426692),(1658,56630687997977),(1659,33551602663459632861003820),(1660,10133643281),(1661,1677901841),(1662,1116971880478351382),(1663,508967238012510249),(1664,13745371906055),(1665,1153058409308496087),(1666,1116971880478416921),(1667,9224480048819698139286),(1668,2292174759936580771258276510187568),(1669,178677753569324),(1670,6510329873),(1671,8560307184677793996933),(1672,9298226487220197654676),(1673,1008875042450874421),(1674,2535563671855448907461402672087084),(1675,619045283798338812550239895698),(1676,495453140528185395),(1677,391859900382388246),(1678,62128917037073),(1679,120409275236494),(1680,32038969473756369778688004),(1681,837766848812695697),(1682,9445746396615620690065),(1683,468427692258238472),(1684,10773344424549230477316),(1685,4169450606598088532001),(1686,932349587208978577),(1687,508929299424804871),(1688,9335065932723455115348),(1689,1153060609337966616),(1690,105009199357977),(1691,74356870952116164428464136),(1692,61662227373830001464057908),(1693,70126220951326327857029282),(1694,3099161103420054618116),(1695,810742502202318983),(1696,262463237855265752722788368388),(1697,12684009492),(1698,1044962121438535813),(1699,32989308690452),(1700,74357498236005665488289863),(1701,391835709717291015),(1702,53329065615380),(1703,609138741206458775317888958597),(1704,1121523308392357929),(1705,136905171460294),(1706,3763527633344072458260),(1707,29139205824517),(1708,68010121088617062100770900),(1709,29140078297108),(1710,1139531116745236676),(1711,51682885386247),(1712,8052379075887457743594241323638805),(1713,5838675985),(1714,119861063303365),(1715,391850002898657289),(1716,47830903496711),(1717,88512363937800),(1718,468418896635412488),(1719,16980336853),(1720,2150150837085292667578302660231172),(1721,108309478973457),(1722,1116971880478351369),(1723,140753998864574),(1724,720660612842135687),(1725,53327991848968),(1726,1153040266292764879),(1727,2535603291981519605144082547425326),(1728,15089733919008555704326),(1729,2068969202770926079232633208881156),(1730,262463237486299344951694114820),(1731,56630687637529),(1732,77375089842022193841037334),(1733,2535563671855190409825249164050436),(1734,47830903496712),(1735,633901773896568274677445279828),(1736,28412966872728175315566596),(1737,79172354187345),(1738,1315079681447600137),(1739,1819516378978680864),(1740,123615875086324775648419849),(1741,238713322386694149),(1742,8121049129),(1743,75566940379744647374503984),(1744,1463706163987136516),(1745,1139537164663185614),(1746,609131486839312310870380584968),(1747,9445872507851755741346),(1748,1139528365549494324),(1749,954842291477094409),(1750,127008022798471),(1751,756683904383131668),(1752,9445746394414785495092),(1753,139104194666711),(1754,1035947775090065607),(1755,1044962122311327951),(1756,20771479616315401206964439781539463174),(1757,17593863946245),(1758,14610384314611676856352),(1759,1819512527600877612),(1760,8560307180277666848917),(1761,139104060407996),(1762,1010196854899879905402200621122),(1763,34088014839830),(1764,118761685827763),(1765,74356907868102526896226436),(1766,2150163224646857276106315481128966),(1767,109408386842632),(1768,37783470270965980770877486),(1769,1139533859148005463),(1770,9335070434673412186245),(1771,7969961787986425806916),(1772,123709555318929),(1773,1108013067185864867),(1774,51133398310982),(1775,802219301633189160023335944241),(1776,1135037412521058476),(1777,7231938918596048126085),(1778,50583239294995),(1779,34088954470432),(1780,126457864577158),(1781,563000536660934676),(1782,11953958580309222031364),(1783,7674638256168252833927),(1784,1153056759973896398),(1785,990910129816895621),(1786,262463237892195271317433557014),(1787,1153060609338343586),(1788,1062973770632175749),(1789,1013430322749120654),(1790,75868618594502413506625698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596664 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37fe07580f10dd5 0x380639383290e51 0x380e3b783290ee1 0x1f82702c6e10749) (w 0x33fe3fd877f19fe 0x1df2703cd6509fd 0x1e1a222c649088a 0x38263c287930096)) (q (w 0x35947038b4d1745 0x11da5a6c54509ea 0x210223bc401090e 0x244a705c4970946) (w 0x32da489c047008a 0x15146414e0d86e2 0xab414381e69907 0x392707c2b30352))) (q (q (w 0x1343744e118b5e 0x27fc40f82c11b76 0x17444de46e9820a 0x134439284d2937b) (w 0x2ed415f472597d2 0x18e46fb4bb5857a 0x13d44e44e13895a 0x2d6c1a685110f16)) (q (w 0x9a44c7807706f6 0x164c288878a9393 0x1b4c2c145938aee 0x1bba0cbc1970cee) (w 0xae45dc811d182e 0x65c10c831f0362 0x13d4643859b047a 0x26b44c787810f16)))) (q (q (q (w 0xde419f833904d2 0x1dc29e837b07be 0x65e1348077113a 0xdb43c585d30b25) (w 0x8662cd85a30a22 0x14444e485d30f15 0x164e134898f0b1e 0x1a4c60b8401083d)) (q (w 0xd7a355c6ab0d5a 0xf7c1b686ab113a 0x8642c985a107ca 0x9a44c78197009a) (w 0x382402587810f1a 0x1dc2ea853d082e 0x373421041978e42 0xb4426084768433))) (q (q (w 0xb44557893285a3 0xfa42c785130b5a 0x159429e804b0f1a 0x97c58e42d198de) (w 0xdec08c8dbd06bf 0x17ac30682d108ef 0x241429e878d0706 0x3643c08c170da2)) (q (w 0xf7c23b42d181be 0x14f43c682d1070e 0x3644828c17101a 0x18d2168c78101be) (w 0xe0e2f485a510fe 0x34c223bc12b02c1 0x151c6a244c1894a 0x164e0bb8d2c8b1f))))) (q (q (q (q (w 0x13e2355c63d13bd 0x10240ff44f98c7a 0x1ab6205889883ff 0x15aa368c49d13c5) (w 0x3cc607456b8aa2 0x20362e98a828da7 0x17c243fc5bb1bf9 0x17cc59c45f1801a)) (q (w 0x268e1a789a29133 0x371a0a2c1730289 0x38c65949c98622 0x16562ca8dde93bf) (w 0x2752334c1390cd1 0x3843ca49d58392 0x10645e149e38e6e 0x25fa541c2f50672))) (q (q (w 0x49a58ec3a91812 0x14f43fd4127920a 0x2ce455a8b9e9673 0x11145d5828f16e2) (w 0x14f402583290baa 0xadc3624b9f8096 0x8441818b7104f6 0x52c17582dd1a76)) (q (w 0x21a406a81750286 0x1114006852f07fe 0x2eac27a85430baa 0xedc1d9804b0272) (w 0xb7620b8b9f0672 0x173c31886d50a51 0x5402b887a8d8b 0x3c462f46d59072)))) (q (q (q (w 0xaec3758b7104f2 0x5740d68129112a 0x16141ea83650a52 0x278418a819d0daa) (w 0x3ec0ba8819061a 0x173c27a834d171e 0x342228bab05ba 0x12c2ea84350a5e)) (q (w 0x206600786ea8dab 0x317a434c12d0252 0x2dc413c887b9bfe 0x57c18688950576) (w 0x242c69d819d10d2 0x1754222800d0a5e 0x21ea5cfcbab09ea 0x9e413d8b710342))) (q (q (w 0x2e7a43dc5d5088a 0x21ec15f817501f6 0x6b40e081bf0b0a 0xb7436a852b1722) (w 0x11145d584f50b9e 0x12c29785d5001a 0xa3c0d08b1a85bb 0x36409346d589ea)) (q (w 0x11b4306412781be 0x40460b487b8bd6 0x2f5a58dc121023e 0x291457e4b9187c6) (w 0x2c6c0368067136a 0x122c0b686b3070e 0x3232522c4890906 0x1b40338651182e)))))) (q (q (q (q (q (w 0x89401f4b1b9636 0xeb41d5897f0296 0x28de51b81d0875b 0xb3616782cd0579) (w 0x1bc2167cd870fad 0x2c1a5cfc4a708c2 0x3b457d4bc38ba2 0x2f5e2c389ba95f7)) (q (w 0x168a607c2c316dd 0xfd413f4b7796ee 0x26a458284ef182f 0x179a4d4c17908be) (w 0x1f2c19487bd058a 0x179e256863d1352 0x26a619480950f79 0x1662582c3f3182d))) (q (q (w 0x26bc4994c178ad6 0x321e31c84ea98bf 0x230c0bc84ad160a 0x32ce19487cb191b) (w 0x348c03d81bd03d9 0x185c18085e709fa 0xe5c27c8b670da2 0x2c1407985f51aba)) (q (w 0x13bc4358afb0e86 0x2543f4863d08c2 0x32cc3de8c8d0f96 0x6f6256875502f2) (w 0x1fa431e84610a9d 0x1f2c19487bd1352 0x1aac09f84f88603 0x1ef44d487e90602)))) (q (q (q (w 0x6a180c7cb0652 0xcaa00dcb6506d6 0x16f42d9838916ca 0x1f9c175896a872f) (w 0x1c3c25683af0c3e 0xfc439684df037a 0x9fc1e78db2837b 0xc044618301037a)) (q (w 0x5d431c84ad09d6 0x9fe45e8802837b 0x81e100820704e9 0x9d63bf80950edd) (w 0xc0611c82410a31 0x13b21f8c1a3007d 0x16f400d44ed9afa 0x18ec22f8b0f09ba))) (q (q (w 0x103c0a687048037 0x35f42e6824316e6 0x53631d845f09ca 0x2ca200dc3890035) (w 0x126c12184dd9afa 0x13a2277c63b08be 0x18ec22f84ef029a 0x41439b401b8036)) (q (w 0x152451c414d8faa 0x1f1c3bf88210fd6 0x21d20a6c7d5029a 0x536262814d08c2) (w 0x5342e6845f118d 0x278c657414d8efe 0x1f5439b81050586 0x5363bf814d0036))))) (q (q (q (q (w 0x5360a68b9f0f8d 0xecc1dcc3b915ad 0x13a60a68d870fd6 0x13ac1d783ab15ad) (w 0x5346c387eb0c76 0x1dc0828d6b09d2 0x3522274c737029a 0xce41a583790012)) (q (w 0x161c47544ef9152 0x13a42a084ee89f3 0x1fac27a85450ff6 0x5340e48d8700ee) (w 0x1f1c39b84170b92 0x6e00d87d5173e 0x20520a6c10510b5 0x2da2274c5390366))) (q (q (w 0x13d45f944ef825a 0xc3c5fa44fd8a8e 0x28d20fcc1f903ea 0xb743fe454f904a) (w 0x2ce402545e78036 0xbcc63646ab8ffa 0x1fea3a1cc9f0da3 0x2a5a3aac77f0a82)) (q (w 0x15dc67f48219072 0x179c3f087eb15ba 0x257a2f3c7550d56 0x1dfa3aac5f9025a) (w 0x21d639b85e71b0e 0x18ba475c3b315ad 0x6744bf495f8bf2 0x2c7456b8501076e)))) (q (q (q (w 0x2c4c39b4a9789ea 0x13d443386d4960b 0x1fec29785330fd6 0xb0c3fa8251082e) (w 0x1aac43a8b050c66 0x21d602189128d57 0x103c2e989cf08b1 0x2c162368bf09227)) (q (w 0x27840b14b29878e 0x1004201816a96d3 0x296a646c421083a 0x36640904caf8966) (w 0xf844174cb38236 0x28a425d84b9070e 0x26bc6b6837a87c3 0x160437286e70d26))) (q (q (w 0x1b960b689828b03 0x1b9e24580c90f09 0x41408f816718a5 0x260e1a78a4a905f) (w 0x18ec2bb8bfb0f11 0x1504134899f1906 0xb146c3878b0f22 0x97c6334a298392)) (q (w 0x30a434b83e09497 0x18cc525816d0182 0x238267fc78d0f02 0x2386082811f008a) (w 0x6ea3c1c5090f05 0x97c499868706a6 0x1e3447080c10646 0x6ee31982f71452))))))) (q (q (q (q (q (q (w 0x6ec470c9710579 0xc8408282c1020a 0x25a40ee884c8377 0x234404819d05ce) (w 0x13d444489eb04e6 0x1ae429785330f16 0x18ec5cf8db119ce 0x18cc2ff873f0b92)) (q (w 0x8ac56841dd886a 0x14cc4f5878b033a 0x172431d81dd1782 0x1e3439f82510a5e) (w 0x18cc51487690bfe 0x1c0c0b38cff0f12 0x1e120ddc1bb02d2 0x33fc3c481bb173e))) (q (q (w 0x152c5a441bb8e42 0x7742998ce683bb 0x6744a141dd8f16 0x261c4f5895f0cc2) (w 0x152427a88890c76 0xc3439f81dd0b96 0x28a439041bb8376 0x6ee3c881bb0ed2)) (q (w 0x6ec3c3845f1075 0x77616289b08377 0x18ca128c1e50d29 0x1ae60dd87890dce) (w 0x12da373c7b70e41 0x214a25bc3890726 0xc443db848d0e72 0x2b9c39cc16d061e)))) (q (q (q (w 0x1e3467f81051346 0x1e240b686330f02 0xf7426946338376 0x21366b486509077) (w 0x18ce39086330f21 0x1e244b8c92f0e41 0x1e1c35c81bb1453 0x15a463741bb8c66)) (q (w 0x2462319c6e1070e 0x149431a46b98a86 0x17cc31f452588b2 0x2b4626383749233) (w 0x12341bd89af1829 0x14625e0c7b707d2 0xc041918233046e 0x33fe2638a9c99cf))) (q (q (w 0x145a53eca7d0779 0xff42d582bf151a 0xc4432545178b5e 0x6ec0cb87929a5b) (w 0x34c63b487850f22 0x24140d880691959 0x183a0d8c7810cf6 0x98a15ac609056a)) (q (w 0xd4c2c142638aca 0x1ac435286ed134a 0x351625d84b9182a 0x2f343768aa91491) (w 0x1c82554c8530d62 0x1214554834f11ea 0x166411b8d45099e 0x105c3c0878d0b46))))) (q (q (q (q (w 0x368211bc3e904c6 0x269443a806f18a2 0x2aa61a789830976 0x22ac0148ac50e41) (w 0x121435981b100de 0x2aa43c68c51099e 0x6c63c0876907d2 0x6bc5fd82410581)) (q (w 0x10ec5108c2504ba 0x1a944d28437065e 0x2aa40d884b9182a 0x105c3c0878d046e) (w 0x13520d8c3e90ed2 0x6c42468563056a 0x32437341b187d2 0x1e243c881b10f0e))) (q (q (w 0x3244b841b19a62 0x8de0dd87931b52 0x8dc3ca85430361 0x1e4c3c487691a62) (w 0xd3c22141b18376 0x1e2425d8721020a 0x19447068764846f 0x41408f88751b76)) (q (w 0xad41f18386856b 0x2b9c11b87810f1a 0x36a43ca87890e42 0x5b40dd8793086a) (w 0x1c8465b87890e42 0x1e0c3b242378f12 0x36ec43a869f0de6 0x123455d811f0236)))) (q (q (q (w 0x1c8408282370916 0x6c40e487810f1a 0x1e4c21a8da90f2a 0x1bca0d8c7890376) (w 0x1e3c328840713ae 0x134c1ee8a44846f 0x5b43c0878d09a2 0x1e1406484d0856b)) (q (w 0x1e24390816d056a 0x28a215ac1b10f0e 0x1e140d887870192 0x1c84245892e8193) (w 0x33020d8c7890192 0x291459883cb04ca 0x1e445b888df07d2 0x6c458d8b910dc2))) (q (q (w 0x1e043c6816d0192 0x1e4c39082b50f12 0x36cc6d440c98376 0x6c606481bb0f26) (w 0x3242628a950679 0x6ec3c987870f16 0x1e4c54a8a0e856b 0x3402197c78b0376)) (q (w 0x358c3c344378202 0x2c2461f443b8e42 0x1e1c16e843b0e06 0x10ee06481bb0f26) (w 0x1e14373c4a71629 0x1e142538b108de7 0x1e4c064878705ba 0x1b1221dc43b0376)))))) (q (q (q (q (q (w 0x1dc2dd87690a8e 0x173c2c2882f0c56 0x41426c898d065e 0x32416e87850e42) (w 0x6ec3c9843b0f0e 0x1e2665580c88f07 0x314414184fd0ec9 0x259c03b87690d3e)) (q (w 0x1e0408d811f1b76 0x3240dd879305ba 0xf9459e44fd820a 0xcdc2d18ccf087e) (w 0x159413285a70bd6 0x7ec414482f91fa 0x34ac30541fb8bd6 0x29ca414c3e50ac6))) (q (q (w 0x151c2c2838b1aca 0x6b413c852b0a5a 0x1be416082bd09ea 0xbac54483191252) (w 0x2cf461a887b0ac2 0xd341a781fb1052 0x33ec38187830f12 0xad42e784fd119e)) (q (w 0x2dc43908105105e 0x36a43ca82dd0f0a 0x32426287910f0e 0x1e343c081bb0f26) (w 0x20a42028d0883f7 0x27fc19b84410636 0x1e343c0810503f6 0xad426285cf09fa)))) (q (q (q (w 0x1e44064872116e2 0x6ec3c98da90f2a 0x10146bf41fb8f0e 0xc4418c834f0b4e) (w 0x2eb4221843f061e 0xad42e784fd03f6 0x1e1c39081050f02 0x1e4c6d487950f22)) (q (w 0x1a2c5da41fb8376 0x1684381838704d6 0x17e42bb8c3f0ab2 0xd3c202862f0c62) (w 0x20ac21f830d06aa 0x1e043c68bad0886 0x1e444f383db0192 0x156459e42b5820a))) (q (q (w 0x1e3418686310aee 0x1e4406484c50f02 0x2ee410a8c5489fb 0x309430585990b46) (w 0xb0415e8bd90502 0xf6c3c0878d09fa 0x173c15a810513ce 0x137c3c8832f0a12)) (q (w 0x3243908b7103f6 0x1e4c6d487950876 0x360a10ac7870376 0x28cc2d7887500da) (w 0x11043b286b906f6 0x13f6082834f1662 0x13fc4ea85470ed1 0x1c0c4d984f50672))))) (q (q (q (q (w 0x11ac61a8c3f0ac2 0x173c15a84fd042a 0xf6c26f832f0a12 0x10ec3908b7103f6) (w 0x1e043c38da90f2a 0x1e4406481bb0f26 0x1c0c5b58c3e83f7 0x3240fd84d719f6)) (q (w 0x33ec39042158e42 0xe4c6f842b58e06 0x8641b782d0865f 0x1e443c68067191a) (w 0x1a521b7c1bb0f26 0xd5c1b681e506be 0xd7e3c887810f1a 0x1e4440a81b905a1))) (q (q (w 0x862168c1bb0f26 0x474168835706be 0x12ac33083bf06de 0x183430482cd0aca) (w 0x1e240c484eb0902 0x8543c6845b0f0a 0x2a544f387210f16 0xcbc0dd87930f22)) (q (w 0x21f406481fb0ba2 0x298a10cc2150192 0x14b431888250a8e 0x17442c283610d8a) (w 0x1e2427589f509ea 0x86410a81fb0192 0x1f41f842198e42 0xd3422885fd010e)))) (q (q (q (w 0x1da42a3878b05a2 0xce426c81fb032e 0x120420e80d50836 0x1c840dd87930f22) (w 0x22a429780c90432 0x170420d83390956 0x32424085ff07fa 0x29ec4bd83e6859b)) (q (w 0x198404f83d3032e 0x1e4c39f84ab0936 0x7ec2e887910376 0x113c2fe80c902ee) (w 0x7ec2e882cd106e 0x32410c84d9042a 0x32410c84d90de6 0x151c5604219842a))) (q (q (w 0xe42bb82550b36 0x348c4bf897b0076 0x282c059825904e6 0x174439f808700fa) (w 0x65c3b48b710bfe 0x1e143c881bb0f26 0x3240bb81fb1926 0x2ec06a8be2859b)) (q (w 0x83c094808d0286 0x1cfc04b809d0df2 0x2782168c0c902ee 0x348c168816312e6) (w 0x1da416685fd1216 0x8646498785032e 0x7ec39f872102ee 0x6ec3c987910192)))))))) (q (q (q (q (q (q (q (w 0x6c210ac2b5042a 0x1e5460e86391b4e 0x7ec064873f042a 0x3045bf86948363) (w 0x856080811303ca 0x3045bf8c5f0241 0x64c19f8ade8433 0x1a5433d89050cb6)) (q (w 0x64e3c0878d1266 0x8bc2b08b77126d 0x7a215ac31f05d6 0x13ac0d68be5015e) (w 0xb6424082bb0246 0x64c6f582810bda 0x45c15a825f063a 0x2340ce82150432))) (q (q (w 0x65c381876904e6 0x27841638211177a 0x1c844fd810102ea 0x1cfc70987950312) (w 0x17443c887810f1a 0x26f43c281bb0f26 0x3240fd81b101f6 0x30fc02b80a6815f)) (q (w 0x5d451684eb02c6 0x11641e986610956 0x18bc31885bd0bf2 0x7ec2e880c9015e) (w 0x1be202bc1b101f6 0xfd404b8129059a 0x34e40b1815f0956 0x18e43ca81b101f6)))) (q (q (q (w 0x29f2057c0c902ea 0x279422c8571069a 0x2dc37c809f0822 0x6c407d85d1059a) (w 0x5d431c879503f6 0x278404686230192 0x2dca091c73f015e 0x17440648c3f09be)) (q (w 0x64e0d880fb03f6 0x48c37c809f19dd 0x20240c98a0b016e 0x348c05789e1011a) (w 0x1da40ba890b022e 0x8540cb87030432 0x1e3439f89fb177a 0x1e543c88c290f02))) (q (q (w 0x6ec3c980570c72 0x6c407d89bd0f0a 0x15e39080c903f6 0x11641a68aad0e41) (w 0x2c942bb86350b7a 0x1744057870307da 0x15c18681b101f6 0x29a057c79103f6)) (q (w 0x58c1b384eb187e 0x5d4516878b0956 0xd341e985190cc2 0x16f42fc857708b2) (w 0xae4057862f0c62 0x3ec2e88057061a 0x2dc406481fb0362 0x2ed202bc1bb0f26))))) (q (q (q (q (w 0xcb420f40a78506 0x3260d78a36815f 0x48e24c84a914d5 0x2ac20c9c3a3121d) (w 0x173c4af419781fa 0x6ee7088a0c8363 0x7ee4e68b850565 0x39c4fc83110f51)) (q (w 0x65433f867b0cc6 0x357c6c84215804e 0x2ac17580808433 0x1cc09080d512d6) (w 0x83a040c26d02d2 0x127c41642b585be 0x214c12f8910859b 0x874012808485a3))) (q (q (w 0x21614189ca804b 0xb7e3ea86ab0f8d 0xcb607980ed0dd5 0x1f0a1afcd571369) (w 0x288a1b6c0950652 0x306c31a436f85e2 0xf9e2e88b728747 0x1ef2038c0710e29)) (q (w 0x1f2a1f8c7cb05ba 0x374c3e4443b9352 0x2e8c6f0850089af 0x6ac27ec54509ea) (w 0xd9c4e784548ab3 0x188e14588ba8bfb 0xd2c28081a91731 0x20e41c488a90aea)))) (q (q (q (w 0x14a429381fd0386 0x1b5232dc4f511a6 0xbb440746618a8a 0x1dc0b689468cff) (w 0x22d41a483b88de7 0xee62a284f51a1e 0x1be614b80d717ed 0x24f2381cd510efd)) (q (w 0x24b43e147219506 0xf3c1fb473f8ff6 0x1cfe39f87328ed3 0x1c223c0cb2b0e3d) (w 0x1e0e3b787c30dfe 0x1f821a3c347001d 0x3c40547858036 0x1e2637f870c8f0f))) (q (q (w 0x79a3c5c17512fd 0x21323c6ccd91252 0x1da23c8c0dd01ae 0x12b430f43b18762) (w 0x115608784548f27 0xab23cac2f70d2d 0x1e4465947a99272 0x2fa424283dd070e)) (q (w 0x2a023c8c4d109a6 0x3ec50c480f8966 0x3543d4482588a6 0x20ae04f89728f53) (w 0x214a416c9d315ed 0x2f2c355484d8742 0x11ec0a0487d8652 0x188e005862288f7)))))) (q (q (q (q (q (w 0x194a2cfc3e90b3d 0x1b54147873d0066 0x151427a85cb10da 0xa1c07782b08ca7) (w 0x1b56030811e81df 0x1cf603b816d1b19 0x22220b8c4b902e1 0x21b607a8cc313a2)) (q (w 0x2e8c1a18b4503f5 0x18d245ac4f50a02 0x684436490f96b2 0x2fbc022811e90db) (w 0x4e460c8311057e 0x35c13d816d020a 0x244628481c901ba 0x243e2e58585121d))) (q (q (w 0x24c0a5814f0291 0x244457e40938962 0x68445a4149820a 0x53e1618c0f0a92) (w 0xf8434b83111495 0x30245ac16d0272 0x5b445a8911861e 0x1524671814e916b)) (q (w 0x10d402b8c0f08c6 0x19820a4c149098a 0x53e2a484f510ce 0x852330c26d16e9) (w 0x2edc073486784ca 0x3132332c68b0cca 0xe1a345c48d0ac6 0x12ec25c868b0cca)))) (q (q (q (w 0xa5c14a80270272 0x22a332c2f504f6 0x4a437a807d075a 0x2c744bf81431012) (w 0x2e9a045c4b1011e 0x3194186808b121e 0x23640b38867119e 0x142433286610df6)) (q (w 0x1cbc2ff85490392 0xa3439982950e4e 0xbd413d829701aa 0x109c661408b8292) (w 0xa3e56e8587051e 0x22c02b82c3181e 0xa3c395408b8e4e 0xa3e3938b6f08c2))) (q (q (w 0x1524172808b0e51 0x1c9c5b784610e56 0x1ca4147817d0e6e 0xa3e393854905ca) (w 0x203c59d80f303cd 0x2fb4394840908aa 0x20320f3c72702fa 0x1c743948bed0b1e)) (q (w 0x79c39b808b0e4e 0x2e52045c2c30e66 0x1c9c045872b0c76 0x22e14785490b96) (w 0x25a20f3c175152d 0xa3e54b89eb033a 0x105c4ba848102ea 0xbd404585ff0e3a))))) (q (q (q (q (w 0x22242e5854900ae 0x1e1a1d6c63b09ea 0x3540f3849b0956 0x152427a8987075a) (w 0x1cac2ff808b082e 0x53e161814e83cf 0x17fc045841703ce 0x79c700878483cf)) (q (w 0x25d20f3c08b082e 0xeb624582f50e42 0x19a222ac08b0a92 0x38040a746618092) (w 0x15a0a7c08b082e 0x380439b814f08aa 0x53e0f3808b082e 0x53c04584170ca5))) (q (q (w 0x115631b8df683cf 0x22c24587370b96 0x1bc2332c4810e3a 0x1994395868b88be) (w 0xaea332c481029e 0x198613d82bd0cc2 0x15c33282f512ea 0x22c0a7843503ce)) (q (w 0x15d410887c08de3 0x13d45d18501076a 0xc441878295031a 0xbd44ba80e30de2) (w 0x9ec2a481c90bfe 0x1cbc0f380570116 0xb84570408b8cca 0x23ac22b41e79176)))) (q (q (q (w 0x79c5d384578ada 0x15242e589871a76 0x53e65f84f5029e 0x17de2fb828916d9) (w 0x22c39b871d029d 0x53e1f986e68117 0x202a332c461168d 0xedc0d482a918f2)) (q (w 0x151427a8ad70a02 0x28e40ba89bb0ae2 0x2440586f18a8a 0x320c4ee85870546) (w 0x172c17582f500ae 0x13d439586650e3a 0x1c8639b808b0a8a 0x161c3c389390de1))) (q (q (w 0x320c4c3863b0362 0x199438e831f061a 0x22c38f826909ea 0xb1451c46f18a8a) (w 0x1c842a2808b0de2 0x33da378c7330e56 0x214160471d8622 0x340a042c139057a)) (q (w 0x1bc43328e010c7a 0x2c9438646f18e56 0x202617a87da8e43 0x203e09c82f91645) (w 0x219e1c5838d1699 0x17ba45dc2010516 0x22c3c045ef86c2 0x22e3788add0aee))))))) (q (q (q (q (q (q (w 0x1cca378c40b17bd 0x2194310408b8116 0x25145d147818b0e 0x172c151851e90cb) (w 0x1f6c5068d2091d7 0x266a487c27b0272 0x2c14269492f8386 0x27418a8160926f)) (q (w 0x26ec49c851a928b 0x3ac09489450a37 0x4b4106851a81d7 0x2344dd451b8bf2) (w 0x2b924a3c9450282 0x1fb4534400f801e 0x1dea4b8c32511b6 0x25c64b887771b2e))) (q (q (w 0x317437580f711ad 0xc0c17e892e81ef 0x18ba009c0131272 0x1443d548d78126) (w 0x10b41508620925f 0x13d42e585e5167e 0x171421188908543 0x10cc1548ba28847)) (q (w 0xaa41a1838a8553 0x13d46a982a10b8a 0x3dc2e585450bca 0x26c46b282a88717) (w 0x3dc1c583650816 0x151415085288553 0xe2c02e82a909ea 0x17602b85cb01ee)))) (q (q (q (w 0x359207bc0151031 0x13d42a288a9130e 0x174259849f0962 0xd54093876080bb) (w 0x1dc09c8379069e 0x126c07b412787fe 0x3da150c4ab19de 0xfd458a40f78032)) (q (w 0x196c6a7880a8553 0x2be43b9435589ea 0x1dc470185e71692 0x22c284876f0ef6) (w 0xd545dd8bd68717 0x49c19c84f50cb6 0xb7c2a0800d00ae 0x49c6a887d8824f))) (q (q (w 0x15141c5808b0b96 0x49e02b8c0f00ba 0xe2c0938d510f75 0x15c607805d0a8a) (w 0x49c6a887c8824f 0x303c02e85450716 0x1cf43e8412780ae 0xe2c04581270fba)) (q (w 0x17402b8c0f0a8a 0x15145a48545108a 0x49e4e7845080bb 0x2a840d483471745) (w 0x1f721c5c98707ce 0x254c6bd87730f12 0x88c19c803302a2 0x14045d18dcb0752))))) (q (q (q (q (w 0x1e0431081a7050e 0xe2c1b380fb089a 0x261c28f8885024e 0x22c00685cb0c76) (w 0x151427a8b3f181e 0x1514422805d00ae 0x151427a886480bb 0xa7c27c8b6c824f)) (q (w 0xe3420a8127034e 0xa8c0088ddb06aa 0x172c2a284f50586 0x12a4152861e82a3) (w 0x2e2a1aac8cb0ada 0x280430d85890bea 0x12643088d168717 0x2b5c14f82a50716))) (q (q (w 0x2f6c1aa834b1746 0xa8c008800902a2 0x15142e58ddb09ea 0x3440b041518586) (w 0x61c26d861116da 0xd2c143817515ae 0x93c12683550dd6 0x13d461188d30a52)) (q (w 0x118c2ed81510cb6 0x15c2a282c300ba 0x1bfc38540d18b96 0x2d43c183290fa2) (w 0x2e8c19c83b70066 0x93c1e680d10352 0x14a40ed8e0318b2 0x196c6a98c2311a6)))) (q (q (q (w 0x172c16185db02a2 0x118c2a284f500ae 0x1742318a3900ba 0x28c428040b58a8a) (w 0x1504134859b0ac2 0x1dcc2a284f50fba 0x194c64185770116 0x2d402e845f00ae)) (q (w 0x3462c2889a816b 0x16bc14180e50d3d 0x11843ee41518272 0x21aa0c3c05d016a) (w 0x17405a80570bb6 0x76e05a8057159e 0x93e02b886d0169 0x2f4418187810a3d))) (q (q (w 0xa7e56682b313a2 0x23ac02883a90f55 0x13d44c388851c0e 0x59c2a288cf0b96) (w 0x61c46d81690e1a 0x76c22e824f0ee6 0x17405a84610116 0xbac63d82b2854b)) (q (w 0x150413480f5054a 0x15c127877300ee 0x22c02e80b508c2 0x26b4045424f830e) (w 0x26ea152c2690a82 0x233c2c38bfd11ae 0x6b4295852907a6 0xac42df85c311fe)))))) (q (q (q (q (q (w 0x172c17582a5031a 0x9a42ee85db0ea2 0x93c161877301ea 0x174230808b030e) (w 0x2ff2152c057016a 0x14ac16683d3024e 0x172c2e1829d103a 0xc0c27e429d81ea)) (q (w 0x6340d6829d0562 0x150404589ad11fe 0x3d4161877304d2 0x1dcc15288db02ce) (w 0x76c12782c30bba 0x15c05a8461030e 0x237c6c940b580ba 0x172c6bb418789aa))) (q (q (w 0x123411b8c1483b7 0x4e426a84d307c2 0x19c3bb877f049f 0x47c1f4807700da) (w 0xa7602b886b020a 0x2ecc218895f1ac9 0x172c1b48585053a 0x3d44cf85dd03b6)) (q (w 0x174045843508c6 0x76e02b80b5098a 0x36ec3bb8067049d 0x4141f48a19023e) (w 0x93c50c877a849f 0x93e05a808b020a 0x93c3bf8b970ff5 0x376c07a829f031a)))) (q (q (q (w 0x176c56785cb0bae 0x10d4231805703b6 0x2d4262805d0116 0x76e04580b502da) (w 0x2d4127c1490115 0xfec42041db83b6 0x18dc06883070eba 0x11743b78af90efe)) (q (w 0x15c2e587710ef6 0xa7604580b500ba 0x18dc1fd875d151d 0x1e1c2ed895e853f) (w 0x69c4b481270566 0x1f4422e829f1376 0x261c2c389391aa2 0xa7427a854515ba))) (q (q (w 0x2d402e80570b96 0x118a0edc00d03b6 0xa9607a8dff1822 0x2b7415285871985) (w 0x2d4262805d09ea 0xa962a480570586 0x2b7405a41db83b6 0x233c04980f686ab)) (q (w 0x24e407a800d13c2 0x1614006805704a6 0x61a049c35503b6 0x8b4096814102e6) (w 0x69c09385010f0e 0x1fec3e1848b13c2 0x5b414e8b2b053e 0x94c49c8577054a))))) (q (q (q (q (w 0x13d46e08585001a 0xd540ed8627133e 0x24c231843500ae 0x2d4262805d0116) (w 0x54007405d8a8a 0x563118abc801f 0x37da049c233071d 0x194231863d0e9a)) (q (w 0x172c045805d051a 0x13d401e8ad6816b 0x253c3dc403d8a8a 0x22c02e828d00ca) (w 0xa2c170815e8283 0x2420a811116da 0x5045d1834b0016 0x136c01e8611070a))) (q (q (w 0x118c05a84990952 0x13d402e828d0b96 0x76469f88d08017 0xf4c2c4899f132a) (w 0x2e8c535856f0c26 0x109424e84af15ae 0x2c23087c915ba 0x22c02e828d00ca)) (q (w 0x242c788208017 0x172c6fb403d89ea 0x17414680650e9a 0x2e00586370116) (w 0x2d625084b501ed 0x151427a8cbf1a75 0x5407b4141801a 0xa342e5814108ae)))) (q (q (q (w 0x13d4005845d00ba 0x79c07b40158a8a 0xa342e58b990ada 0x8042a284f500ba) (w 0x13d42e581e68283 0x17da0ecc00b002a 0x2b5c0d183310822 0x76407b856d024e)) (q (w 0x2c00a81411b5a 0x2e5878987001a 0x5624e84af01ed 0xcc2005c6370015) (w 0x10ac57b847f0196 0xeec066802c8197 0x2b74587862116a6 0x117400584f50772))) (q (q (w 0x17bc416402d8812 0x1fea066c40908ba 0x1882016c00b005a 0x50656e84f50512) (w 0x83a0ecc8f50ff5 0x67420889eb0282 0x172c56b8501149e 0x13d44448dad0a8a)) (q (w 0x83c2b8880a8283 0x1c640b9890b1416 0x15842cf825904da 0x22243b380fb0282) (w 0x1fec4c388850e06 0x2c27a8add0aee 0x46c2628545005a 0xb43e380e102da))))))))) (q (q (q (q (q (q (q (q (w 0xb6005808b00ba 0xb402e892d0115 0x2bec25880188283 0x3400cc6eb08f2) (w 0x1174204858f15ea 0xa2469d41db9b5a 0x13d440585710c42 0x8b662b850083cf)) (q (w 0x9ec371841103ce 0x15143a48dad00ba 0x1c220f3c00b09ea 0x183c1368481028a) (w 0x15843e18b45064a 0x68c4b481270a02 0x17417a816d0016 0x516045854509ea))) (q (q (w 0x9b40f189490e11 0xc9409383af04b2 0x2c3e1880b0752 0x151427a808b02da) (w 0x5140f3899f045a 0x50413d8dad03b6 0x13d4016805d05ea 0x1cfa016cadd0a8a)) (q (w 0xb14172876f1aa2 0x1741468545005a 0x62016c1410016 0x102406681db0bfa) (w 0x151427a85cb08ba 0x6448187ba8033 0x1743a8808b130e 0xb4350800b0f0a)))) (q (q (q (w 0x2c48187d48033 0x6404587b900ba 0x315c093402d8cca 0xbd413d88cf14d6) (w 0x1f544c3892d0f72 0x1f24045805d0016 0x77200cc019005a 0xb602e828d08c2)) (q (w 0xa2c4ca83d310cd 0x2c00485590402 0xa8c008805d051a 0x13d400c84350a8a) (w 0x33656e88b30b96 0x1dba093c24f0031 0x9ec4ae8127019a 0x22c00c810500ba))) (q (q (w 0xb45c3876e819b 0x22c00c805d0ee6 0x1a14367811a824f 0x6b41738041176a) (w 0x9ec09c8509057e 0x64082843500ba 0x33409384f50116 0x24cc6b08760819b)) (q (w 0x41415f81af0272 0x2864066412784f6 0x3360458019020a 0x316c093830f1831) (w 0x5343df414184f6 0x154c5e787d9005a 0x7242a081410aa2 0x50602e80190116))))) (q (q (q (q (w 0x516045816d0199 0xb63b7802d0ee5 0x18ec5ca82a1051d 0x2c02e828d0b96) (w 0x261c2a284f5001a 0x3b449786f6829b 0xea42b884b112fe 0x163c4678e0701ee)) (q (w 0x5343dd88850e1a 0x320c4c38587005a 0x151417a81691022 0x172c0a0814509ea) (w 0x59c005805d051a 0x13aa016c08b019a 0xe3c15f40cd87ea 0x156400888ba8283))) (q (q (w 0xf64c3803d1042 0x2c0168d510f09 0x5140a4877e828b 0xb43c2808b0032) (w 0x2c3fd802d8016 0xbe4630860a828b 0x9ec62d8126829b 0x24946b08932824f)) (q (w 0x76e13d813918b6 0x1f0c27a803d15b9 0x10d4005828d0b96 0x1744ae8545005a) (w 0x640458149028a 0x2e5468d87c28017 0x151400587dd0c76 0x22c00c81050b96)))) (q (q (q (w 0x2a6a005c05d005a 0xb0c02b40198abe 0x168c1cf8614805b 0x434229403d8b36) (w 0x6cc42e405d8822 0x5161878d2c8117 0x88c15083bd1081 0x2cc12480bb013e)) (q (w 0x254c693414982e6 0x172419741dd8e02 0x158c4d241e78016 0x8b61a489968403) (w 0x8da119ca330ef1 0x4146dd811f10ea 0x1b406e811c846f 0x6dc0dc8250849f))) (q (q (w 0x94608686da836f 0x94e429839b1081 0xa2e05c8a7b00fd 0x25cc05880531bd1) (w 0x1dc2147cc7d011a 0x1b6a14ec76f0096 0x156a14fccd91252 0x15c24283870d3a)) (q (w 0x27445e89390efe 0x134c1ed83dd0516 0x1cec3bb876b11b2 0x96417581730152) (w 0x25dc38340a9846a 0x296c02b877b04ca 0xdec19c806d00ce 0x8d405484c706ea)))))) (q (q (q (q (q (w 0xa7c175832511ca 0x5b43bb876b02e6 0xd34651848103ba 0x1b6a054c40906ce) (w 0xa7e46189f31baa 0x13d428282d31b85 0x2aac05742a38ada 0x1b403382a30672)) (q (w 0xa7c02b80e10242 0x1dfc46184f51082 0xd9c054876f0916 0x12040b6877706c2) (w 0x58a054c34d1946 0xa2a057c09700b6 0x2bc41c83cd07aa 0x239c476830d04b2))) (q (q (w 0x2b4421e40af82da 0x281421983fd0672 0x5cc057805701ea 0x119c02582750ede) (w 0x131424080a90ee2 0xd34005877d03ba 0x2be4e98df28153 0x1dea145c0f317d5)) (q (w 0x2a6054829f8f6e 0x19bc22581fd16d1 0x1024259817310c6 0xd8c12942a38e76) (w 0x356c49286db05da 0xa8c06a80f301da 0x1ddc3b58baf00ae 0x2a42ea8c7d02da)))) (q (q (q (w 0x1dc4461834d03ba 0x1dbc5c8883c84a7 0x5b43bb876b04a6 0xa96025827484a7) (w 0x193433b80c5193d 0x19c1768bc50c96 0x356c4928ce700da 0x15c06a81210236)) (q (w 0x1ddc3b58baf0546 0x1dd42ea8c7d02da 0x1dfc1a681dd0152 0xa3a062c2a50ee2) (w 0x27842788339064e 0x94c0b18a4305aa 0x1cec08d8aeb01f6 0x7740b982a518fa))) (q (q (w 0x2a43ba816d19ce 0x1dfc1a680c50ede 0x1b6c1b1884084a7 0xc1c51781a91132) (w 0x354070805713e6 0x1dc446185d504a6 0x1dfc062876f054a 0x94e46c877a818b)) (q (w 0x229a062c16d018a 0x30d2151c4d112c2 0x28ec42986971c0a 0xa415184c7147a) (w 0x48435d83e907ba 0x5b4673837906f6 0x1a5c5c18c348547 0x28ec1ee83e310a6))))) (q (q (q (q (w 0x5b43db84d5147a 0xc344738056854b 0x119c225816314b6 0x1dbc19c843302e6) (w 0x1204263848b06ea 0x31f426280d5054a 0x5b467381dd0baa 0xd340548775018a)) (q (w 0xa3a152c76b0eee 0xc344f0832304b2 0x31f439d817302c6 0x3ec1a681dd0152) (w 0xa960b682a50236 0x964192808318cd 0xf7435881730172 0x134c5f4848507b6))) (q (q (w 0xa8c03082a509a2 0x1ddc3b581dd018a 0x31f43ba816d069a 0x20a424840838152) (w 0x2a62d384051276 0xd3c062c87b097d 0xc640548441087e 0x1a1c5db89af023e)) (q (w 0x133449986c30d9a 0x111416e84c5105e 0x1424005877d08ce 0x4143bd87770ed6) (w 0x2a6188830f0ee2 0x290c1cc87390ee5 0x275c22185ab080a 0x2a43ba897906a6)))) (q (q (q (w 0x4143bd87770ed6 0x334445840a98ee2 0xd2436d41dd85ea 0xa9622380568547) (w 0xbd407ac0f500ad 0x1dec57c871e8587 0x2be43bd42d38ede 0xb8638f876f0efe)) (q (w 0xb841c4800b1861 0x94e0b6825285cb 0x1dec4b882f71169 0x1ddc3b584bb0d62) (w 0x5b4488825315ce 0xb943b8877f0736 0x12ec41d42538e3e 0x12c41a1843285cb))) (q (q (w 0xbe643e877085cf 0x2b6a198c2f512e9 0xd8c56d4355821e 0xd545b9884108a2) (w 0x94c3bf892d00ae 0xcca1aac5cd0e3e 0x1dbc39d833381e6 0x233c3b7435586aa)) (q (w 0x58a1b4c0d505f2 0x34d4098c1650262 0x3cc07686db0146 0x1dc41b4884101ea) (w 0x3ec06a82f90ede 0x3b60b680d50236 0x3b41aa845d05a5 0x3b63bf82530e3e))))))) (q (q (q (q (q (q (w 0x21820b2c5630c1d 0xe4c0f042538b7a 0x2d4c08682a285a7 0x3b417082050776) (w 0x816143805681db 0x1342143c16d0e3d 0x212c4d742a3890a 0x2c3ba876b05c3)) (q (w 0xbe44bc837a85f3 0x131c005877506a6 0x4144d186b3102e 0x1dd43bb876b0e3e) (w 0x121407687710016 0x247a076c77f091a 0x3b60768287850e 0x58c6ec809710d1))) (q (q (w 0x4c217cc59302be 0x25c0bb87ab009e 0x210431383d886ab 0x37ec0298427077a) (w 0x13ac27387ab009e 0xd541238223026e 0x5dc04b80b70e76 0x171416482aa848f)) (q (w 0x3e431d8465146a 0x148c27384eb048e 0x4409b812b06aa 0x13c05b80530012) (w 0x2f9404b81770f56 0x5dc04b87ab009e 0x1fd404a87be81f3 0x22c41098cd0848f)))) (q (q (q (w 0xd561798b1f064a 0x321a1b4c3f51ab1 0x21c21c2c4ad02ee 0xe141b4812d1046) (w 0xdf21c2c4ad0e92 0x15a0c9c19307ca 0x69402b43038606 0x6660cc8056834b)) (q (w 0x15a155c2ab00ad 0x201c02b42af855e 0xab615680568717 0x15a158c2b100ad) (w 0x3c402b42b38566 0x67e0cf805681e3 0x15a142c28500ad 0x68402b42fd85fa))) (q (q (w 0x69e0d380568343 0xb120d4c1a900ad 0xa3416342c5851a 0x6ae14681aa858f) (w 0x15a185c28d0615 0xa344914307860e 0xf4e49c80568773 0x15a067c28d019d)) (q (w 0xc1402b43e7927e 0xfee4c28056860b 0x15a208c9cd00ad 0x281c02b441593a2) (w 0x109e4f98056884b 0x15a223c9f700ad 0x28bc02b444b94b6 0x115e43c8056889b))))) (q (q (q (q (w 0x15a23ccadb00ad 0x21ac02b447f95c6 0x127654880568923 0x15a16bc28d05ad) (w 0xa3455a44a19376 0x131e6628056896b 0x15a27cc85700ad 0x212402b44fd959e)) (q (w 0x151665d80568a3f 0x142a032c28d00c9 0xa34184450b851a 0x5f6146817c8613) (w 0x278a2a4c28d12fd 0x378c02b4559851a 0x157e6fc80568ab7 0x15a2c4c75f00ad))) (q (q (w 0x37fc02b458f9776 0x172e70780568b3f 0x15a2f3c28d1639 0x32bc02b45ef9516) (w 0x17de5e880568beb 0x15a0fdc1fb00ad 0x1ea402b40ef81de 0xa36146878a8bfb)) (q (w 0x15a075c0eb00ad 0x251c02b451b8a36 0x4e00980568c23 0x1ef202bc42300ad) (w 0xa6a211c7c50016 0x2752309c0e310e6 0xdea30dc53d0baa 0x3da30fc1d51356)))) (q (q (q (w 0x2552310c49f0962 0x2464318462381ba 0x1f2a31ec5cf0c6a 0x171a329c4230652) (w 0x12822e3c5fb050a 0xac232dc3d31332 0x33b217ec28505fa 0x1054281466582ea)) (q (w 0x1a862e88a708d3b 0xf4a371c2ef0f29 0x1932308c611128a 0x287a23ecc9d08fa) (w 0x59237bc56518da 0x36ac08f4165891a 0x1aae19486aa8dff 0x34a277c40f09dd))) (q (q (w 0xdd4243840307be 0x34e210841f06f2 0x12f2157c5b9055d 0x15a225ec6930d8e) (w 0x9a463b4693874e 0xbd43c987d48e07 0x122c626473985d6 0x1ade0a286b68e7b)) (q (w 0x38c3308749916e 0x2d443088bc8ebb 0x185e2f986170c32 0x225230cc26d17f5) (w 0x1f0211ec23d0482 0x1d7e3068bbf0bda 0x14fc12e823d0b41 0x8161028914847b)))))) (q (q (q (q (q (w 0x7d60fa869315e1 0x3a12ec4a509ad 0x29ba007c40d0816 0x2d14226440b8b6a) (w 0x221c21e44f789ee 0xd6625d857906b2 0x2c5213ac6ab04e9 0xce46eb443d87b6)) (q (w 0x10242d9842b0196 0x32c583828a8197 0x324c1ed83f501ee 0x1cec08d8c1f02ce) (w 0x354705845b0812 0xdd421e87008197 0xd3421583391366 0x102406580fb08a2))) (q (q (w 0x1924705877b08b6 0x1024705842d0e3e 0x116c58b40cb88b6 0x53c380428b8812) (w 0x32c22d871f0cbe 0x2b2a065c28b01aa 0xce44d9428b82f2 0x1c7c4b582c30866)) (q (w 0x1c04253877b04ea 0x19240658771029e 0xeac007842c829f 0x3c4a0442b8866) (w 0x197c38083f501ee 0x382c38f842b01aa 0x249407a400f829e 0x1dc413a80d50586)))) (q (q (q (w 0x1b9c380442b8196 0x10ac21983391366 0x19243bd814f1c16 0x24a007c71f001e) (w 0xc7c4ff8281009a 0x2a415e82c1105e 0x1dac3bb81050732 0x1dec38f8771098a)) (q (w 0x1924065877104ea 0x1041c74093801e 0x4141cc80a90582 0x24a425086db0462) (w 0xbdc22681a9034e 0xbac17782c305ea 0x129c0ba86490126 0x1c7c2ea873b0eee))) (q (q (w 0x32c3b88275001e 0x1dcc0b682e4801f 0x11c3284093801e 0x4142218dbb023e) (w 0x13445f48485070e 0x9d43b5877715fe 0x24c007877302da 0xc0c0d282b08153)) (q (w 0x53e0d382b08197 0xd5406b8ab1071d 0x27240fc827b11f6 0x3a61a980e8834b) (w 0x123460a8237070d 0xa0c3b280e91476 0x47c03381a50d3e 0x1dac3bb811b1b76))))) (q (q (q (q (w 0x24c0b68275082e 0x3c3b980a90972 0x33ea049c71f020a 0x16546ab826f136a) (w 0x183424686b5078e 0x5b439282f51162 0x1a6449986a50d2e 0x652054c2350c96)) (q (w 0x16a4585829701ba 0x1ddc499867b0152 0xbd419282350ed6 0x1dcc0b6835511ce) (w 0x105c38f88e7061e 0x2a8a054c00f0ee6 0xa7c3b940e98962 0x43c5b141f9801e))) (q (q (w 0x112c1138a4f13c2 0x11340fc84810296 0x3d438f85d50e76 0x24c3b880a9084e) (w 0x162c23941f99082 0x3c2ea873b13c2 0x7e418183d31082 0x7e605485ff0e76)) (q (w 0x7e425883430895 0x7e604987710152 0x112c19c864914a5 0x24c3b8800f0ee6) (w 0x8dc2408920846f 0x2a40fc81730e02 0x3c3b9871f02da 0x1d1c1a6891283f3)))) (q (q (q (w 0x294c1f583770a5e 0x24c3b8870112a6 0x35e211bc00f0ee6 0x5cc05786db021e) (w 0x1ab419c85bb046e 0xe4c24f812d158e 0x24c3b8842703f2 0x2a605480f50e3e)) (q (w 0x15dc31a830d17e9 0xe9c2d1859904ca 0x10c419c82d517e2 0x116407d811b01aa) (w 0xfa43db808308da 0x1dec324816d11b2 0x1dac3bb85d10be6 0x3c3b98409082e))) (q (q (w 0x2a43bf871f0966 0x1df2007c0930ee2 0x1152049c00f173e 0x3b425980a98b92) (w 0x1df439d80930ee6 0x27e436e400f801e 0xa5410d859a8127 0x351a0fcc2f304ca)) (q (w 0x258c38f423785da 0x17446fb426f8ef6 0x3c39d8e030c72 0x2a6c1cb884084eb) (w 0x117c19784e51afa 0xfb46d2429f8ba2 0x59c0bc870112a6 0x1c7c2a6888309d6)))))))) (q (q (q (q (q (q (w 0x1d1c54d85bb0b7a 0xa7c3be85d10ef6 0x1c02161c5090712 0x35f41f984e10102) (w 0xdde38f8cd707b6 0xb0c3bd832f1082 0x202161c5d10a12 0xaa438084e707b6)) (q (w 0x1e7401280aa8553 0x1c046d7895307da 0x1c7c0ba82a8804b 0x2061f680808157) (w 0xaa64298d1514cd 0x121c2cb86b11b7d 0x1dac3bb8a3d179a 0xe3e1cd800f0ede))) (q (q (w 0x1dec12f8311063d 0x1ddc1c782a88857 0x3c3b7839b0ed6 0x27842f48d9e871f) (w 0x84447e856504ca 0x10f4215838e887b 0x17443bd85090e8e 0x3e42cf438f8e76)) (q (w 0x115617582f50296 0x1c0404783df071e 0x1df43bd877f0102 0x9bc3b982750c76) (w 0x18d42de8da4871f 0x2dc05d825500c2 0xc941908259061a 0x15845e640b78ba2)))) (q (q (q (w 0xce41a883bd0552 0x11ce1cd837d06f6 0x1c1c04e84790cb5 0x19c08c80b30f56) (w 0x10ac239806100da 0xe3c22a80b7087a 0x137c0408701011e 0x1ddc38f80ab09c6)) (q (w 0x1dfc2e8876b0e76 0x1dec3a3800f0ede 0x9d4161863b0efa 0x2ae284826f0ee6) (w 0xc7c280830d0815 0x95412c821f0446 0x2de05980bb0492 0x140c28385e709ed))) (q (q (w 0x1fc4a58033005e 0x202c2e08458805f 0xbc004804f00a6 0x81c2918bc6805f) (w 0x31f428980b90aee 0x942029c509069a 0x13c40298459021e 0x22a428385bb0b82)) (q (w 0x2dc1db80870752 0x1744273854d005e 0x3c4b5870102f2 0x18ec3be877b0e8e) (w 0x1fe28482750586 0x137c1f982d31081 0x25ac380807f016f 0xb0c284877b0ba2))))) (q (q (q (q (w 0x2de2e880b680ff 0x43c16484f90db5 0x1704278805308b2 0xea445485070b76) (w 0x1d1c2e883b7010e 0x2dc0bc877d001e 0x14e31d85090a9a 0x87c1118c430a0d)) (q (w 0x14c05d82490296 0x2dc273854d005e 0x18ec00785d102f2 0xbd417585090586) (w 0xbe13a877f00fe 0x2c9432c857b0c95 0x5a43448777004a 0xbbc01780258e02))) (q (q (w 0x1d1c3bf807f05ee 0xb0c31d877d0ef6 0x1c7c017c50904ea 0x14e13787730156) (w 0x31aa03fc0e10cbd 0x2ae17a80e1115e 0x1dbc0298ad30ee1 0x17e42774053801e)) (q (w 0x2c3be829d016f 0xfd43804207801e 0x21040ba84eb0102 0x1df414e820706ee) (w 0x3222103c00f0016 0x158408e8231197a 0x163c1de80610942 0x1cec19c833f0292)))) (q (q (q (w 0x1ddc007876f09ea 0xe343b582750efe 0x1b6a0a4c3f5011e 0x11642b0810f0abe) (w 0x169c1fe834d0c16 0x13d40a4841f01a6 0x1cec2e9843d0312 0xfd422a829d084e)) (q (w 0x1dec0408701011e 0x1ddc007876f02ea 0x1dfc005877d0ed6 0x2d7c0b140d384ea) (w 0xc5404e82490bde 0x35432d81fd041a 0x1cec04783f501a6 0x5d404087010592))) (q (q (w 0x1dec00584450e3e 0x162c1f98a6081a7 0x146c32d8841014a 0x3e2052c1750e76) (w 0x2f9400984df0266 0x43c1b38097101a 0x34c052859f01e2 0x81c14e84f50e76)) (q (w 0x3c0ba80810e02 0x2c222877d0e3e 0x3c3b789030ef6 0x29613a877f0e3e) (w 0x1dd2069c9af0241 0x1dca029c053014a 0x1c7c3bd805312c6 0x3e61e1863280a7)))))) (q (q (q (q (w 0xc742b088a11749 0xfa45fd84d50b32 0x2c27a877b088a 0x3c3b7877f0916) (w 0x297c30441338aee 0x1dec22289308293 0x5242b084ff0672 0x14a41a688d3049a)) (q (w 0x174c27a81330a4e 0x1dbc3bf848b0016 0xc241824133801e 0xfa42cc85611b86) (w 0x161c6fb877b088a 0x174c27a873b0aee 0x234a099c1330016 0x14a4005863d049a))) (q (q (w 0x174c262813309ea 0x52605287728267 0x522103c3df0b31 0x17f448641338266) (w 0xb240b684511b92 0x3c39d871f08d2 0x14742c380a50ee6 0x14b20a4c00b0266)) (q (w 0x11a40418451038a 0x1c7c05287730c7a 0x1df42e984f5001e 0x524099852f0016) (w 0x20c52e8afc8293 0x1dcc38f846901c2 0x4cc2978149014a 0x2c3be800f0ede)))) (q (q (w 0x29607086608107 0x36d2099cde70641 0x16f422784e5072e 0xf0c5c48b308293) (w 0x120c244883c838b 0x8c63db871e843f 0x1dac3bb821f050d 0x3c3b7843500a6)) (q (w 0x166427888a2843f 0x25e42a68ac305aa 0x1dd439d80a90ef6 0xf7402983cb0106) (w 0x249843e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1805979735667294212),(5,2040039),(6,163),(7,14295564328),(9,8523413684433934409780),(10,139103053717710),(12,1153058960070983879),(13,138555177050236),(18,228693679129246143859702235971986661900313),(22,136901614182452),(23,557139516531518706694194790425),(30,18777536198221792527885992874081648684),(37,66527433515093),(40,9076843046387410083975),(41,120957554114600),(43,8744716073670656098356),(46,135254427492499),(47,7305658333200229924999),(49,713087618620138302997017067527),(50,1139537705156648985),(56,5313166749715681976340),(63,46732801155089),(64,990879886535237649),(65,1040452474631421992),(66,3910988990995329368068),(69,62129319518244),(72,6936754982421592703109),(73,215421516399346319471870803974),(74,139102516093015),(82,387356301359226901),(83,10847144904494917246982),(84,139104932823202),(85,1044903838731378713),(87,968391031698653317),(90,16980353230),(91,15101288663),(96,68723637968928),(98,12913283854333041557564),(100,468401852191678500),(101,801735851360952372),(102,9445746396615486472337),(103,12013756469),(104,1153060609338433743),(105,14647012049694654365714),(114,5839142919),(116,7859236316688711581841),(117,729671110430433332),(118,1135044006570106920),(119,959370085729984564),(120,10000310324),(122,14295408692),(123,14631420108),(124,67793163363561774816306347239704903724),(145,9335065932723589333078),(147,37782842964545845110054937),(151,21442624430087),(152,104463672189070),(153,4161118240),(156,67),(160,2150187975286360548523756845449222),(162,213862125658156),(164,5192918378791973311432973396672727),(166,563017027187785773),(167,846774598091571252),(168,3210111799784886149124),(170,8301732974134400450693),(178,563012082338471996),(181,32039855016569794759639046),(184,53332421566486),(189,17614035677211269466238532514847277060),(190,139103723774005),(191,26643054691),(192,27381252195),(193,277330607474187983474303238160),(194,1121517267924459682),(195,79171347513376),(196,68727060734029),(197,7969961802832651796612),(201,4612235519711314026504),(202,1315075283132653572),(203,17614360195764927892965315670062587908),(204,95119098552372),(207,92919806599220),(208,11342749748),(210,170158797070183649442616677818186592206852),(211,11611185204),(212,11074052148),(213,774711505958502453),(216,140752992297150),(218,74357498236005668575559814),(219,2150190459327278751536607739977749),(221,5838807047),(222,139103657795686),(226,4169459613798350053421),(227,126455515512999),(236,9297717512834419859481),(237,309517048569435383161589932057),(238,68726724927524),(240,9076834032590415126734),(242,14942245541958624911366),(243,17181909211),(250,13429792697192867651637),(252,4169459613795531243565),(253,70125704383946569150660660),(255,1013428127954141332),(256,802222928558244485494326558790),(257,982955826473932651420346269719),(258,959349193935314996),(259,508967238281003087),(260,17181818943),(261,508960090381574231),(262,16779108527),(263,102266259734690),(266,262469585564328421222688948245),(268,28412966872742469168177156),(271,8117535758717574299688),(278,972895731307413637),(280,756666866315526184),(281,4169432579004298551318),(283,3959857172),(285,3837138962656239214599),(286,4464621016579626623017),(287,3557064724),(289,1135026966690889852),(291,558512881428783188),(292,9335043411423829696552),(295,29138736037893),(297,135254091882671),(298,16040902799),(302,9335047914476721348704),(305,563012081197359145),(314,1139534415548186664),(315,2150098842092227130141894210797572),(319,9335178530960543432866),(322,12550823988),(325,1013430876934627473),(326,76170628661441293259472949),(327,8486398587000874860689),(334,7896161319035788394536),(335,633900564232901416197738004520),(336,15101305038),(337,563003286044237856),(338,123709488275508),(339,8302025743299115630788),(340,20771337580030681127386425495774412844),(341,846777896962129972),(342,846777896961998900),(343,1112490274037334068),(344,846774597487591476),(345,846777896022474804),(346,1130507421997170850),(347,47834259169287),(354,12416516149),(355,16644513845),(358,986405429000274068),(359,8486511133005321674777),(360,2211045117290069552543043582042156),(361,1108011966868947159),(362,57180980633668),(363,1008859098793811989),(365,77380587633858430155210914),(366,123703179010133),(367,138552828133500),(368,14647178713120188342281),(370,53332153065504),(371,118761551667348),(372,1022421581635739802),(380,8302007715153153540241),(381,37480611392548597437677612),(382,102815344263220),(383,81919455076377),(384,468430990793498671),(385,12684992564),(387,16980090932),(389,1135011022429847605),(403,124257968726189),(404,16979255381),(405,74357424381469331744735366),(406,14295408774),(407,140753999020251),(408,68725651185684),(409,1121514519010754709),(410,950348591616016516),(411,67625804152854),(414,468430992538525721),(416,1459212463857246212),(419,119860593467525),(421,116561924366468),(426,68723033874464),(428,4169432591650964299855),(430,56630687506439),(431,14647012061239996260375),(436,8302016734450324480084),(437,126457663250566),(438,139096342003799),(439,68725651234869),(449,9076653835821245063238),(450,1139534415011127380),(451,15053020595190753755202),(453,101166680678452),(456,932334193106534532),(458,1153045214430625937),(460,1013367097675931673),(462,1459212464192790532),(464,68725181653069),(465,9076870067983295692966),(466,1639371844329447468),(468,16913375373),(470,1044903839536947253),(472,131406673617037),(475,14228693133),(476,50779496524210751244927001),(477,136903627808918),(480,468430991934496847),(482,508966138500735024),(488,7637744768020833730696),(489,103915527094324),(491,968387732090126486),(496,1010196855158174857030407831584),(499,828760199582089268),(504,8486515701484524347494),(508,15034097808),(509,828760197904244788),(520,1022420481855488052),(521,609131486839312310870984622105),(522,1022418281489924148),(529,116556286443604),(530,1139529467276443700),(531,14429610036),(532,468430990793490473),(539,1677885447),(541,1139537163924217958),(547,56825564333195514358210581),(549,990910129817288756),(550,9150431829659867054132),(552,118761685827734),(555,1153060609606819892),(567,70126036348737465604702288),(571,104466155307150),(572,756686660007526440),(573,5111721884058794669231065699352716),(574,67294317479540830730241418920158445572),(575,101167016222772),(584,140754468642868),(585,468418346409451527),(590,7859209280796557885492),(592,95669055668276),(602,61578355843093),(603,1135030266232471759),(606,262472306053458114634320543810),(608,1139534415615606868),(609,1576312102623821902),(611,9113736524086650372148),(614,222108462866476),(619,1139533865389334624),(622,1153045214162247887),(628,544992184458616854),(630,9445746394417134690464),(633,139104932790456),(638,139102516609076),(645,1139466786656657432),(646,6494042131851214160008),(650,468430992672546863),(651,9076766415366501589030),(655,1153060609337868340),(656,139104932782255),(657,105015844151461),(658,619044377103960588578977013910),(674,139104932347956),(676,76170443977821176980406325),(679,1153052360920580246),(682,66527634972742),(683,18777455063624665444250617059949461508),(684,1134975281522974741),(685,7231862344207974834228),(686,554003234286264358),(692,1639371844329504812),(693,4575283464424686731308),(698,138554371571884),(703,46732801286149),(704,152464945569214884058285737180897210474514),(705,1648378493358686254),(708,70126036425325599721046068),(710,544758604907153001017950543893),(711,1017926228882333748),(713,1013423728363749521),(714,97927160843884165482463281),(718,34156139369251540314693640),(719,10000318516),(739,1108009767241474100),(741,6936804515419081547828),(753,1013422626436186257),(755,9298226487218318508085),(759,1130504672546816052),(760,140749032390806),(762,1139528917520515124),(763,950360687451996212),(770,66528037658665),(776,5977465740494602641460),(777,46733271146501),(778,279808000370424893023302664236),(779,1153060609338474658),(780,508967238012510225),(781,66528037117969),(783,4990062091780815244786372289306632),(784,14832804046),(785,238718270792998917),(786,17181425775),(790,1153058959534121150),(792,17181819070),(798,1117023564975571134),(800,1751936540138848260),(801,67707446749699107198189704),(802,1769950938648330244),(803,92367097765991),(805,1751958533056086060),(806,1823994134176776196),(807,53332622442513),(808,1842008532686258180),(809,9335088446873300566118),(811,3318025),(813,66497340275413366030344244),(815,1677885457),(817,3318037),(818,123707810013326),(820,25995041347459373445849094),(821,3318039),(823,9335043388883439091857),(825,563000534983155748),(826,1824010627857973264),(828,3219749),(829,3252517),(830,972894630654484501),(831,46733204037657),(832,3350821),(833,3186983),(835,3252519),(837,136904298954967),(838,1769972931565568044),(839,14352044320389790793794),(840,120409275236502),(842,1819512527466643500),(843,1842030525603495980),(845,18610530701354691351287750754771795977),(846,8560172056894273388596),(847,25389877416323669033009156),(848,118211795796118),(850,3252549),(851,3318085),(853,8322211925),(855,307043285808320561773151920194),(856,14942340130748496445506),(857,14610298737421724516418),(859,3910993494594889752580),(860,544979540074897433),(861,468427692728123400),(864,14647106646730057334788),(865,3318109),(866,9445804950009457426454),(869,79172420902936),(870,3318111),(871,14499438108649850052614),(872,10810269442293295915054),(873,959356890315292805),(874,75318694191126),(875,141302344679536),(876,192420978090061),(877,756685010740740136),(879,468430991934169110),(881,1842040974185308206),(882,563003285440167961),(883,1013428677710053521),(884,391859351230611481),(885,9798992004),(888,120411020501140),(889,436895896656224281),(890,80273342496792),(891,2535581007852476854415173825634308),(892,163426221028544491710826356742),(894,1153060607592603709),(895,7822068051780827291670),(897,508960088233680921),(898,120960977617050),(899,2150098844208105591415719610859524),(905,62126568210477),(909,8338919220998489505940),(910,33551602663459633196646444),(912,8264789925498010271840),(913,10133946421),(920,68725986926624),(924,77379960331966627763953717),(926,563009333559468085),(927,1135023661846896693),(928,1117012568181407864),(929,2150086464203249845821155395665924),(930,140754468700333),(932,32038858779786078186700804),(933,1837535725022232626),(935,139104731644129),(937,508960089911697440),(938,1108011966868734112),(939,56631157776409),(940,47831507533849),(941,262470492037476332793527386156),(942,2150148369365721665160378585382933),(943,20771337597356400662571190830609244164),(944,47831507476500),(948,131406673617100),(950,1117019159478853717),(962,138555176222816),(966,66498779238544705485586545),(967,1787976885251268612),(968,20771337609746078179342376382230691865),(972,2150168177918503742550628370685956),(974,544997684566949905),(976,4169432557562009690129),(978,1130534910794539170),(979,76170886807767536089759877),(981,7674566190327542120583),(983,12012994582),(985,1116972980930379896),(987,62128917282841),(999,57181517570055),(1005,34088887427113),(1010,563017030140862524),(1015,50583239294981),(1017,414377900465774601),(1019,74357719596934553157288071),(1023,56631157776466),(1024,463924093772251215),(1025,1139548160517644476),(1026,382835107532316694),(1028,68723637919785),(1030,1040450275608117380),(1031,309517048606306346713332465668),(1032,46733271146521),(1033,118761685926086),(1034,468430990793293846),(1035,56631157776406),(1037,122407650351096630683951170),(1039,47830903496724),(1042,74356907868128908128026649),(1043,139103724904655),(1045,7674777876554673553553),(1048,4161183766),(1049,14905478176593488027680),(1050,9150661540731338219640),(1051,118761685926038),(1054,32040039506532928642973762),(1055,139104932823228),(1056,981897982156013608),(1057,2435235959247418310662),(1059,4464621033075656753200),(1061,56630687506451),(1062,20771337592412197324946041076980236332),(1063,1842034377115516977),(1064,5132068656567198261872026636910624),(1065,262470492037476332793191841836),(1066,1153058408905760952),(1068,563012079385387040),(1069,382835108136296470),(1071,116562259910788),(1072,137455463948463),(1079,4169428084752130580505),(1080,1139531666702352538),(1082,5838544903),(1083,139103322153148),(1085,68725852823612),(1086,53332153114644),(1087,9261305965379312730274),(1088,1108004270019092630),(1089,127558517137613),(1093,47834259308569),(1094,563012079989465129),(1095,13540387581146570522690),(1097,12818202662),(1098,4161183782),(1099,508963937195270152),(1100,16980222140),(1102,544992182982221832),(1103,2150190453584290749503065928286212),(1106,262470492258846274375257702404),(1109,508963939007627272),(1110,626473225859204689792445423649),(1113,11207589910),(1115,4026966052),(1116,62128917299292),(1118,139100905914530),(1119,11990861078954968186946),(1120,8121032728),(1121,16980336855),(1122,121502545084448),(1123,1121531561642492073),(1124,238708374114467845),(1125,1139538264241840292),(1126,9335160511064274591891),(1127,1794261),(1130,37480722203628425615786021),(1132,62128917299232),(1133,62126433837088),(1134,9298172442926566744188),(1135,62128917282848),(1136,47833453936662),(1137,140754468913342),(1138,53330475188249),(1139,563003283896442905),(1140,68723637919776),(1142,68723033899040),(1143,563003283292422169),(1144,62125158744072),(1145,62125158744089),(1146,508960088904769561),(1147,896278454763593753),(1148,51682885550105),(1149,3557081110),(1150,68727664943149),(1152,83015275585544),(1153,68725181423641),(1154,1787965337157812228),(1155,53327991832584),(1156,8560307153885360521301),(1157,12550668438),(1159,262469584678925240280568446980),(1160,8389091360),(1163,46732801245209),(1165,68726724927508),(1166,563000536660877337),(1170,4026966036),(1171,8389042196),(1173,7674638264415596716168),(1177,1783483730447679532),(1178,495453140528119846),(1179,20605184110272661353157096541172285472),(1182,563000536661000252),(1185,1044959372122628260),(1186,96218006110353),(1190,62126567981073),(1192,53332622835737),(1195,53332018872397),(1196,7181500513),(1197,972894631594008597),(1200,563003286044188704),(1201,62128917299225),(1202,1130524467044843668),(1203,2147688455),(1204,1044959372592316565),(1205,62126433706001),(1206,47833453740057),(1207,1044959372659425413),(1209,7674638263316085088398),(1210,563000534983155732),(1213,16510730427),(1214,563017031214342189),(1216,563012082338537504),(1217,468427693399597064),(1220,64080337249461892902092932),(1221,3099161102320341663748),(1223,468400752277372953),(1224,508963935249285145),(1225,752158315597078564),(1227,972895731307806868),(1229,69823804902881143901438114),(1230,9298280532616964399313),(1232,14647097636781151133702),(1233,53332153065494),(1234,11953958580309893677126),(1235,495453140528185385),(1238,468400752277356569),(1239,1787965337627672585),(1242,1787965337627713540),(1243,74357498236005660521848857),(1244,32040076422541273087926338),(1246,123709488275606),(1247,1769972931901112364),(1248,1076479072627450006),(1249,1035945576267300947),(1250,117655261208647),(1251,508966138500882449),(1252,3154378774),(1258,1116954836974510097),(1259,56630687973398),(1260,495453140528324649),(1261,137455463809135),(1263,46734747541509),(1264,12819202210),(1266,1126020866947776659),(1268,138004548583588),(1269,1153056756215414946),(1270,31434395815928970195705864),(1271,62129588469808),(1272,1130538760830238870),(1277,4160954387),(1278,140754468659390),(1279,47833453936665),(1281,468430992672604201),(1284,1153060607929049209),(1286,47832111587335),(1288,6494033124651959435400),(1289,1153045214430691473),(1290,30830818430908584566194201),(1291,1787965338097491988),(1292,22542136057878),(1293,16912310332),(1294,990910679573217301),(1298,1153060608331710626),(1299,137454927143102),(1301,1117010915222388856),(1302,140749233717398),(1304,743151116342337561),(1306,118211594469526),(1308,136904768757944),(1309,68725651120160),(1310,8389361723),(1311,468430992672219143),(1312,382828510462550021),(1315,990910129817288852),(1316,4094124070),(1318,25389877416324768745963524),(1320,22542136057876),(1321,468427692124086289),(1322,22542136057863),(1323,468396903785209861),(1324,9298203972521199763620),(1330,139103724904610),(1332,1819512527466668073),(1334,3221610528),(1338,1139547059999326328),(1339,9335115471767049961634),(1340,60480119693319),(1341,7674638256168252850309),(1343,9445840982105078423750),(1344,1121517267924459668),(1345,8559852246888528388117),(1346,906206264896267624863181963310),(1347,123159329734855),(1350,1108003719926571031),(1353,57181517258799),(1356,15089828501747556081668),(1357,1153058960070983886),(1358,17614380554937997909390970015904743490),(1359,74357719601440902302277839),(1361,8117490733720645304465),(1362,6493974569610130817159),(1363,633893309866034219464864678024),(1365,468427692862636064),(1367,6912622639),(1368,17614360195764927892965315670062546948),(1369,563012079385419817),(1371,6979977283),(1372,131407076188294),(1375,1153058960272310478),(1377,62129319985231),(1378,47830433693704),(1380,468412845562855429),(1386,129757943226564),(1388,9076770979996407218326),(1392,16980582590),(1395,563003285842878496),(1396,563012082338471968),(1397,52232909922324),(1398,54432000286740),(1399,6979870728),(1401,1126035162276708530),(1402,1040450275608510671),(1404,563012082338537497),(1405,120960776315027),(1406,53327991848980),(1408,382851053739630612),(1409,3099323249499515797510),(1411,1108004270019068039),(1413,68723033915428),(1414,66528037576771),(1417,47834460495897),(1420,508967237542346793),(1421,1842018981268160537),(1423,7315234848),(1424,5839020054),(1426,62129789796369),(1427,544974042382540825),(1428,307041169782294350802862006338),(1429,62129789739049),(1430,136354877866089),(1431,16980385980),(1432,508963938873499696),(1433,12684083232),(1434,62129319518216),(1435,2150175607069896720337864199553028),(1436,138546787590249),(1438,32040076422541273222185026),(1440,972894631594926228),(1441,1108005919286411414),(1442,138554371571901),(1444,136904768757976),(1445,1153045214162165920),(1447,118761685901447),(1448,1108012516356276359),(1449,136903627808903),(1450,9999712309),(1451,544961945942655001),(1453,508967238012370985),(1454,31435871731116693440888848),(1456,1108003719927685255),(1458,138003206561927),(1459,1153060607928680610),(1468,81915294171144),(1469,139104060448988),(1470,139104060448981),(1471,7583686688),(1472,563012082338611285),(1478,120410953269398),(1479,47834460635158),(1480,53332018831392),(1481,5838782483),(1485,4612235519711314026566),(1486,4169428084752600719385),(1487,16711950549),(1488,15089819494550180372486),(1490,563003285440069692),(1491,119860593524760),(1492,4058752127208035762239),(1493,15436030057),(1496,170161456337575601869779096912309474443270),(1498,10847144909993683369990),(1499,1324114371378741267),(1502,62126567923729),(1503,563000534513369133),(1504,170159960956102632503596892906615438778386),(1505,118761685926023),(1506,1819512527668027438),(1508,53329065615382),(1513,3210030734989714432004),(1514,2535581007851702181243768159764486),(1518,9335178463333262827537),(1520,68727664771117),(1523,1013429776952729733),(1526,1121515609998917656),(1527,252559716987521837668862312452),(1528,307041169708493863709275947074),(1529,609136625549358371544742027314),(1530,32038969469252771090997270),(1531,163426221028544491710826299398),(1532,2068969206095951725550273256538116),(1533,508967238012510256),(1535,18777495598732707489532599266479063046),(1536,1819512527600820256),(1537,56630687973383),(1538,468427693399597124),(1539,107764153352301),(1540,1067474069577007252),(1541,262472305979671137239970709570),(1542,65289927286972264288927876),(1545,837764099563708551),(1546,119687567288493311217205314),(1547,2515298598550982951010975776882732),(1548,47832916992025),(1550,139103322169534),(1552,1463728156904374316),(1554,309519165997544756919495245870),(1555,56629010014249),(1556,68727060545581),(1557,508963385963257881),(1558,382835107062530056),(1559,62129319518233),(1561,508967238012370989),(1563,15435898921),(1564,56628405936150),(1565,2292174755704676234238832251617312),(1566,468430989316923400),(1568,2515281263158676100723159224303636),(1570,56630687973401),(1571,47830433603591),(1572,121503618965529),(1573,8389042212),(1574,68726725247029),(1575,549493033964576787),(1576,6308945939),(1577,1153045213960863904),(1581,562979093835259945),(1585,10773281374154447331332),(1586,68723637919792),(1587,53330475089945),(1588,544992182982221849),(1591,68726725238869),(1592,31434026881047496004640776),(1593,68725584339004),(1594,508960088367898649),(1595,53330340872217),(1597,743151116342337544),(1598,15436669071),(1599,62126568210473),(1600,25389988159855548705161222),(1602,144296838723706290206013813650359027146756),(1605,563003286044237904),(1606,3911124121526621863942),(1607,68723436593188),(1608,4161232934),(1610,123709488275664),(1611,68725584339012),(1612,33853944816841031409844268),(1613,558512880086581315),(1614,262463237744544753136515039236),(1615,10773137257317103992836),(1616,138004548878532),(1617,57180846399558),(1618,1315075283132653589),(1619,68726725247027),(1620,8389484597),(1622,88255421988844984502124548),(1624,1108009217821417670),(1626,508966138500743185),(1628,68176163799064),(1630,8389492795),(1635,906206264896267624863316426793),(1636,468400752277233669),(1637,9150598490336890331256),(1638,7181320242),(1641,29140078370836),(1642,1918569482702643314692),(1645,6510313489),(1646,16912310325),(1647,1152978686124417049),(1648,119688268305299409180672066),(1650,508966138500743209),(1651,468430990793367584),(1652,463924093772226582),(1653,1152978686124277801),(1656,50583374045252),(1657,563003285574426692),(1658,56630687997977),(1659,33551602663459632861003820),(1660,10133643281),(1661,1677901841),(1662,1116971880478351382),(1663,17614380554937998130765411898324729922),(1666,1116971880478416921),(1667,9224480048819698139286),(1669,178677753569324),(1670,6510329873),(1672,9298226487220197654676),(1673,1008875042450874421),(1674,2535563671855448907461402672087084),(1676,495453140528185395),(1678,62128917037073),(1679,120409275236494),(1682,9445746396615620690065),(1684,10773344424549230477316),(1687,508929299424804871),(1689,1153060609337966616),(1691,74356870952116164428464136),(1694,3099161103420054618116),(1696,262463237855265752722788368388),(1697,12684009492),(1699,32989308690452),(1701,391835709717291015),(1702,53329065615380),(1706,3763527633344072458260),(1707,29139205824517),(1709,29140078297108),(1714,119861063303365),(1715,391850002898657289),(1716,47830903496711),(1719,16980336853),(1720,2150150837085292667578302660231172),(1721,108309478973457),(1722,1116971880478351369),(1726,1153040266292764879),(1728,15089733919008555704326),(1730,262463237486299344951694114820),(1731,56630687637529),(1732,77375089842022193841037334),(1733,2535563671855190409825249164050436),(1735,633901773896568274677445279828),(1736,28412966872728175315566596),(1737,79172354187345),(1738,1315079681447600137),(1739,1819516378978680864),(1741,238713322386694149),(1742,8121049129),(1745,1139537164663185614),(1746,609131486839312310870380584968),(1753,139104194666711),(1755,1044962122311327951),(1756,20771479616315401206964439781539463174),(1757,17593863946245),(1761,139104060407996),(1762,1010196854899879905402200621122),(1764,118761685827763),(1767,109408386842632),(1768,37783470270965980770877486),(1772,123709555318929),(1774,51133398310982),(1778,50583239294995),(1780,126457864577158),(1781,563000536660934676),(1782,11953958580309222031364),(1783,7674638256168252833927),(1785,990910129816895621),(1786,262463237892195271317433557014),(1787,1153060609338343586),(1792,139102583947288),(1795,8707908162163903733966),(1801,139104731537570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596664 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd418c8cd50579 0x2bb419f80450c1a 0xb541bd85ad0b4a 0x13540b685190a26) (w 0x3b4245877d0a6e 0xf1c1ee82490efe 0x3c3b7821f0796 0x3b6041877500a6)) (q (w 0xf0c3bd854d08dd 0xf2c28984f10baa 0x14c16a8339078e 0x87e04187750a6e) (w 0x1dcc041863b053d 0x5e4551424981da 0x28f429b8025005e 0xbac06a847517c2))) (q (q (w 0x12f42368aeb10f6 0x10d410f877b0312 0x1dfc029876b0eee 0x1df4076877304ea) (w 0x1dbc04187750492 0xa72012c71f001e 0x2e3a017c00f0c8e 0x15845e98ca717e6)) (q (w 0x1dd427a85cf09fe 0xeb419c8029005e 0x1dcc2458cf310fa 0x1dac14e82dd0a5e) (w 0x943b886ab00a6 0x1dba017c00f0ede 0x2c3ba800f19ea 0x1dc4017877d0e3e)))) (q (q (q (w 0x13b44204025804a 0x2c31d832f1696 0x28d2017c5cd08be 0x35409e82ad0b8a) (w 0x43c0518c8d02ba 0x136c1df84810082 0xa14430820e80a7 0xfec1c585b90b7e)) (q (w 0x14c23c80838db6 0x1cec3bb82c9084e 0xee4255849b1082 0x9424084ad0efe) (w 0x1df438f82dd0ee2 0x18aa029c00f0ede 0xf4c30685e90b16 0x3232051c73b05d6))) (q (q (w 0x1ddc06a84790082 0x1b6a076c00f0ede 0x28c22681a9084e 0x1364029844906c6) (w 0x1df407682dd0ee2 0x21041df871f0772 0x12b43bf84ab0936 0x94240800f0ede)) (q (w 0xb24213808280a7 0x120438f83b90e76 0x2d3c007876f004a 0xb743b880ed00a6) (w 0x126c42083bf0efa 0x12b43bf83b90956 0x1dbc38f80250902 0x33d43b84053801e))))) (q (q (q (q (w 0x1c7c029800b0eea 0xba007c00f0ede 0x3e029800f02ea 0xbe44a80491061) (w 0xcc413d8bbf0eb9 0x97c598404985ea 0x1b841ee8569099e 0x19dc340864b0d1e)) (q (w 0x255c626852f032a 0x17ac2f683ad0ce6 0x38c17a87e50b4e 0x16a45df40538662) (w 0x14e17a87e500a6 0x20e1db83b308f5 0x1dec01284810461 0x1aba007c00f0ee6))) (q (q (w 0xefc07b402587d2 0x12042548499191a 0x3b640b87d28147 0x1a5209ec3cf153d) (w 0x26fa10fc13908fa 0x2ed441886850622 0x2fe13d8005017e 0x87e188830f043d)) (q (w 0x2ea42bb86390c61 0x14f41b64231861a 0x209c2608d8e8493 0xca404a85f31412) (w 0x9464ff8e00849b 0x942126c6390499 0x93421d83530462 0x1eca118c0950492)))) (q (q (q (w 0x2c4007807d00f6 0x2ba124c25904d2 0x216439b40af81e6 0x23bc3fd424d8e66) (w 0x214a128c7330fba 0x166c2cc825f07be 0x9be39781390c2a 0xbbc51e84191a8d)) (q (w 0x2684026851284eb 0x25d449985a50aba 0xa1617a8a3d0c1a 0x6541ad8d190529) (w 0xa1e33d80e31342 0x1d2214ac3ad0e4d 0x84439782eb0c26 0x3f40808640853b))) (q (q (w 0x30b40228bb4853f 0x19dc341829f11f6 0x20c0a5404598c6 0xb0e1a387a68107) (w 0x3a022c27b0089 0xbac46d41a18342 0xc5425682da860b 0x17cc57086370e9a)) (q (w 0xc243db87c88613 0x2b8418a82db0902 0x17cc3e887290e9a 0xfb465a42db8c6e) (w 0x7ce0f9800e8613 0xaaa1adc3e91b25 0xdac6e443638b8a 0xe3e67986aa86ef)))))) (q (q (q (q (q (w 0x3a1cbc5bf0559 0x2b543f443b3918e 0x73c0eb81b30a5e 0xee629f804a839f) (w 0x3a1e1c5310095 0x7bc00743fb8a96 0xe7421c8bfe83df 0x8f435188fb07be)) (q (w 0x6446b88641101e 0x1014203827b141a 0x206c1bc439d85e2 0x1a5403780290326) (w 0xe7411f80c91316 0x101c2028b0305e2 0x28342a181390b4e 0x1ac21cec27b18b6))) (q (q (w 0xd3c1f285b10bd6 0x6cc1bc837d0302 0x102e0378a570052 0x180c35883e5198d) (w 0x275c1e3874b0bd6 0x24143c78c510882 0x1a5434b86ef0816 0x32445b8c8f1266)) (q (w 0x316c5068543047e 0x374454240c984f6 0x5fc37781cb0b62 0x35c449986971726) (w 0x34f20bfc19104f6 0x20c401781cb804e 0x10ae00587ca8817 0x10e6299853d0fd1)))) (q (q (q (w 0x1c2221ec59f0295 0x1116385871705ba 0x112637d816d0e19 0x11360b4816f0e55) (w 0x305a22ac9af06f5 0xbb459883cb04be 0x134c6ad8925107a 0x38402583e902da)) (q (w 0x21ec151446f8a7a 0x11ce5aa842c8547 0x11d606a84b30861 0x91a23cc6ab1935) (w 0x18ec0f342478d56 0x11ee21d865283cf 0xcba224c44d0891 0x173c068432f8ba2))) (q (q (w 0xb4e2e882d281a3 0x2afa23ec1771a49 0x154c67b449f8016 0x12c62a88c988957) (w 0x162225ec6390a3d 0x5cc3c644c1801a 0x13462a9871c899f 0x18f200bc01701d5)) (q (w 0x154437b40eb8016 0x6d62e781b489b7 0x1842270c5cf0a49 0x5cc32d44ed82e6) (w 0x13c6006861689df 0x165227bc1911ae1 0x85c16844f98ac6 0x5262d98148842f))))) (q (q (q (q (w 0xe5a168c0e10cd1 0xad62df83e7056a 0x3a139c273001d 0x664007419b8336) (w 0xf9e2a3800e8333 0x3a138c271001d 0x1ec007407d80fa 0x67e0cf800e80f7)) (q (w 0x3a0dfc1bf001d 0x67400741c18382 0x68e0d1800e833b 0x3a0efc1df001d) (w 0xb400741e383c6 0x7ae0f5800e805b 0x3a0f4c1e9001d 0x7b400741f183e2))) (q (q (w 0x71e0e481c6801f 0xb220d5c1c90355 0x7242a641ed8392 0x7260e482c48593) (w 0xc82162c5530b01 0x140a289c3231bea 0x6340ee451b8342 0x30c4c541dd8ac2)) (q (w 0x12342b3860e8187 0xd4c1278bee8a3b 0x2d0c121404d809a 0x1f405d424387e6) (w 0x1142127c08904e6 0x3c4065451f88d2 0x161c07540cb8b7e 0xc0c0484525862a)))) (q (q (q (w 0x3c40a989e102ae 0x17bc43084a08123 0x1932078c0f10716 0x1f8a0abc1e51bca) (w 0x652293c7f10016 0x192c08586770006 0x2f1417682f30cd6 0xaf40dc82970532)) (q (w 0xe13d82bb014a 0x10241a280f30861 0x151e1c48a750f8a 0x146a153c409054d) (w 0x1fec27f850303ba 0x1f443f3809509ea 0xa9c29b853d0a86 0x77629784a30686))) (q (q (w 0x6340d08c4b0ff9 0x13fc28185410ada 0xd0c29784f50ff2 0x774596846103ba) (w 0x35d444b41dd88c2 0x1536665854b8e2e 0xd4c39a808f0a95 0x1fe43e987e903ba)) (q (w 0x11842518343054e 0xd4c3fc854d077a 0xa9c3e987350fd2 0x11840ee84a30686) (w 0x15e4103454d871a 0xbac07a814a840f 0x302c0bc860f189a 0x131418482070e2e))))))) (q (q (q (q (q (q (w 0x15463d887f1082e 0x1ff42a884051889 0x15342b0856d0752 0x1fa439a81dd0736) (w 0xa9c23087f90fa6 0xa322a6c4a30686 0x15c439a881f01aa 0x381c28d856d0752)) (q (w 0x13d43e9838907ce 0x15341c684a3054e 0x1ff2146c34308c2 0x154639a806510b2) (w 0x63417580f50565 0x15440f681d7064a 0x774146807704d2 0x128c1a182a70fa6))) (q (q (w 0x11842a687f90e6a 0xd341a08378851b 0x704328852b0d52 0x16dc20683350082) (w 0x46406e80d70862 0x9ec14c841701aa 0x6340d187b10ec6 0xe6c1f3851b0a06)) (q (w 0x73a14cc4f50686 0x1c5c282826b031a 0x1dc1c68ccb075e 0x89c01a81aa839f) (w 0x179a01ac505077a 0x1940e7803505fe 0x59c3fc84f50fa6 0x7742a6828d0532)))) (q (q (q (w 0x1cd42518343054e 0x7b42fb403588c2 0x1eac68240658862 0x6a427d86eb00a2) (w 0x10c403285b7081a 0x59c2b683a901ea 0x77439a828d0532 0x11842a6803509ea)) (q (w 0x1c5a01ac4a30686 0xa643fc808f0f42 0x118439a81dd051a 0x153427a8505031a) (w 0xd0c2518035077a 0xd46658d04806b 0x11841c68735051a 0x222c28788fa806b))) (q (q (w 0x1c9a032c5ab020a 0x11ea0d5c737012a 0x73e21a817d012a 0x9f46478ca5052d) (w 0x77633c868d05e2 0x89e24b84a3174d 0x7fa135c49701ed 0xbcc38941ff81aa)) (q (w 0x232c0ce8a7684fb 0xd240c5428d8ada 0x2c1c1998997021a 0xeec20485c90ea2) (w 0x224c513418b8fbe 0x269c50185770b5a 0x68c4b742998366 0x58a153c3e709ea))))) (q (q (q (q (w 0x1baa17fc45118fa 0x58c094812b1826 0xe7c59e415f82be 0x1f6c0178092866b) (w 0x8fa049c31104f6 0x322014c02b0052 0xbc427b402b873a 0x351a064c23f124a)) (q (w 0xf1c21f42f185e2 0x12ac2cc43418882 0x2e6c59e439d84c6 0x29a42668c90873f) (w 0xbdc64e43bb84c2 0xf94605440d85de 0x11ee03d8aa48883 0x128e1398497811a))) (q (q (w 0x1600280d70e0d 0xdae1b586a10a3d 0x70e0e1836710fd 0x3da27bc1b31269) (w 0x28fa24cc4a90932 0x12646fb44a98b56 0x342e880d181a2 0x10742548c8c8933)) (q (w 0x107629b8077023a 0xcae2e88bc30655 0x161c107819d1285 0x6c431885fb01ee) (w 0x6c627a800d0c5e 0x9aa254cd870fd5 0x9ae24e842d1682 0x1e6224ec9d90e59)))) (q (q (q (w 0x1ffc2d784050c46 0x2e41d880b089f7 0x15dc12a884704b2 0x15bc0ce85008a0b) (w 0x88c11481f28a1f 0x147e32688328453 0x1d4c0708aeb08dd 0x1f443cd87b911b2)) (q (w 0x328c5f8452b82da 0x1edc1a984b90a9b 0xdb423c835911b2 0x5b42ff852b0652) (w 0x1546700843b12b2 0x2b0c143867b1a51 0xa1e30a88531266 0x1542029c48b00a5))) (q (q (w 0x14c3dc45519756 0x212c5e040538f36 0x1ef41a98553973a 0x14c02587970e4e) (w 0x25642a8873f05be 0x213c1c340539756 0x106411b856a8aa3 0x2aac2bc8207038a)) (q (w 0x236426a846d1876 0x2abc5c8813907d2 0xc64001423784f6 0x1222aec27b155e) (w 0x941be40498916 0x108420f80210802 0x4e40718029047e 0x370c1878b32804b)))))) (q (q (q (q (q (w 0x7142cc85610ad6 0x11b4240883d0796 0x2e4446c8b7f09aa 0x7161f4804b0272) (w 0xc6c2afc9db17f5 0x17cc2e88567861a 0x160613989e08ad3 0x11ba2c4c5770e41)) (q (w 0x236426a872d08da 0x2e4409c83e9046e 0x24cc07e8904846f 0x355c4028aaf1ab6) (w 0x1f9c25a867f12ce 0x9ec09c82370e66 0x24942b380a4846f 0x1ccc39685f30aba))) (q (q (w 0x256411b816d0e6e 0x2962e884351756 0x256405289030091 0x25aa024c4351756) (w 0x1bfc38480fd1a82 0x3ec36a40a58272 0x8de31a8d070a0a 0x11be09c89fb0a3d)) (q (w 0x1f1c07d81a5124d 0x8dc2de85f3106e 0x2940b9846f061a 0x259c6ab8aaf07d2) (w 0x1c9c3de87c302da 0x175423481390092 0x17445d5895904f6 0x943a1404980a6)))) (q (q (q (w 0x2abc40889030cfe 0x1f5c3ee872b05ae 0x9ec02487d90f76 0x27a431540499756) (w 0x1fac0d081730a0a 0x1c6403085610c7e 0x9b41bd8599038a 0x2cc41e383cb0672)) (q (w 0x4e42e8883d1556 0x12c4ac80490baa 0x135446c846d1722 0xb7a029cbab07d2) (w 0x2eac4ac8053038a 0x341c14789e080a7 0x2962e8800d08a2 0x1bac13c819f0561))) (q (q (w 0x3ec08782bd0b3e 0x1604052419f884e 0x17440d2c19f1a0e 0x1ca42f98569060e) (w 0x59c224816d0e6e 0x1754234800d00a6 0x14e5d5804b0092 0x1c5452984190cbd)) (q (w 0x2ca0c3c16d030e 0x18444c80870ed2 0x3ec087811f0dd6 0x17cc31a8d0704aa) (w 0x5cc21383070ba2 0x9cc1478450846f 0x8dc18689e1033e 0x5b4183818702e6))))) (q (q (q (q (w 0x14c3fd87330fa2 0x1242ea8469001a 0x1f92029cbab0096 0xc3418c862f0bd2) (w 0x27041e9819e830f 0x343158a9b0b16 0xbac0cf42d78ba2 0x16f42f488370c1a)) (q (w 0x1ca42e8818705ae 0x122c1f48af909aa 0x2e4451d80f88833 0x5b458d89610dca) (w 0x122c31f84190e66 0x11a409c80530bfe 0x12c4ac80490baa 0xe9c2b540539756))) (q (q (w 0x18d42bb85991866 0x3e6186830f0622 0xd341038ca31079 0x3ec30e84510ac2) (w 0x23940998bf505d6 0x4e421a85d101f2 0x2364236848107d2 0x153220cc5f302da)) (q (w 0x10643dc835306b2 0x236423681390f8e 0x1a9c6cb441982da 0xf1c10384f90c0e) (w 0x18fc66f883d1662 0x11b420c85ff091a 0x1f0c3db816d11b2 0x256402987270f7a)))) (q (q (q (w 0x175423481391756 0x18d411b858880a7 0x17cc2e887dd1756 0x9640b980a4846f) (w 0x2ef4191819f0e1a 0x17cc1838237061a 0x2ae422740a58fba 0x18bc31885bd16ca)) (q (w 0x2d9437542378ba2 0xc344f082d70196 0x294065c63f046e 0x1cac00685d5084e) (w 0x2965d5804b0f92 0xf6c043807d0165 0x95408785a10dd6 0xc6c31a8d070aee))) (q (q (w 0xb5e0b385d1061a 0x342f98307034a 0x32c21381670ba2 0x1f240528449084e) (w 0x14c3dd87dd0096 0x345d584690092 0x1a4407b40498baa 0x356c0cb405387ae)) (q (w 0xbac06a8082814b 0xce41db8ba50842 0xd5435b40838916 0x312c01380cb91d2) (w 0x32c6254197924e 0x69619d84b08197 0x17441ebc00d1c25 0x6f60de87ea8833)))))))) (q (q (q (q (q (q (q (w 0xdf41ba804700f1 0x195465e82750b2e 0x97c13681dd050e 0x184c09c88ed06aa) (w 0x11e0c482f518e6 0x36cc25683cf09d5 0x318a13ac6391b46 0x9433f88110da2)) (q (w 0x384c3fd87f50e6e 0x9ec55785d1001a 0xdd602481bd1756 0x111431c84ad1425) (w 0x119439482df00fe 0x12416e85d506ea 0x16b428a828686eb 0xbc448d82970aca))) (q (q (w 0x362a178c2f518e6 0xe0c307820706ae 0x18a210c97d0aca 0x774421867106ae) (w 0x36e2031c2f5050e 0xc0413785ad06ae 0x108403181f70a2a 0x31cc09c82f101b6)) (q (w 0x18e0c485d105ea 0xf7c12f857d0b41 0x65433b868f0c96 0x19fc48d829b0436) (w 0x1f9c396818901c2 0x65617a8c730272 0x11c001830d00c5 0x249c4818aaf096a)))) (q (q (q (w 0x131417a861304f6 0x97c143400385ba 0x19fc1788c6504fa 0x1f44394818901c2) (w 0x184c63981950006 0xb741ba8ca905ea 0xe5d581390092 0x2b0c103860715d9)) (q (w 0xa142b18614808f 0x6562628cb880c7 0x77631c85f308ad 0x24144da8283018d) (w 0x1004238841f067e 0x15ac10386b1191a 0x26ba063c9330272 0xf94620837d0806))) (q (q (w 0x31c1bf83810676 0x31e4998139086e 0x6dc4da83571029 0x24cc06380df03ca) (w 0xc441878139099a 0x29ec08786ea818f 0x5dc04e827102c6 0x93c6f786ea83ef)) (q (w 0x7dc250808d04e6 0x34213875511ba 0xc340fbc1770ba2 0x90c41580f68437) (w 0x8bc2b8819f171a 0x664181808d051e 0xc7c12c81f713c2 0x77438c81770436))))) (q (q (q (q (w 0x1744006819512d6 0xa160ee87fa8487 0x3425e42438486 0x1e7438c42878ba2) (w 0xc5c063821d0436 0x171415840c7898a 0x11ec51a859f0437 0x27840468273051e)) (q (w 0x5e400681f7033e 0x1c640fb89e10332 0xbac00680c7177a 0x90c0ca82871756) (w 0x31c14387fa818f 0x31c25e87f4818f 0x31e0de85d1001a 0x31c0cac1dd05bd))) (q (q (w 0x572063c0030092 0x167c09a80a1021e 0x3da050c00d07a6 0x37bc05c808f0136) (w 0xfd41f980f68137 0x28d20fbc09b026b 0x341c0b185bd18fa 0x125c37d421d8ba2)) (q (w 0x278418f825904da 0x5d4087821d061a 0x90e399800d0b3e 0x2e40468099041d) (w 0xcbc0f084df1bde 0x3403d81f70726 0x13bc36541e18ba2 0xa1e1868315063e)))) (q (q (q (w 0xa3e276807d02a9 0x159412085790eb5 0x9b41848b25063e 0x43c14786ea8483) (w 0xfcc4b9428f884e 0xa1c0ac82730542 0x13b4147821d13c2 0x1bec00681790486)) (q (w 0x1cb40c48c730482 0x2eac09c872f0e66 0x9be637826e8487 0x167c023804117a9) (w 0x16ac561404181aa 0x1a5464b841b0d62 0x9e46038aaf0672 0x9bc30380410562))) (q (q (w 0x90c17582f705de 0x1ccc39681a10312 0x1065d581390e5e 0x5d4121c10f0439) (w 0x103c382426f8b3e 0x1ec0f081f705c6 0xdf419f8006850f 0xaf409281170cda)) (q (w 0x32f414082d90b2e 0x27ec09c8c730bda 0x24cc1a88454800f 0x1c3c08bc1391526) (w 0xa1c003855107be 0xc7c4fd816704b2 0x9bc1868c290642 0x167c6f584370902)))))) (q (q (q (q (q (w 0x17fc50d8c7301aa 0x2eac4b581890272 0xaa41ef85a0824b 0x31cc2ff8a1b0c2a) (w 0x168a143c1890272 0x15942d383831602 0x46c18d828711fa 0xb66188830f061a)) (q (w 0xe0c2cd8511057d 0xa1c47e85650b52 0xa1e188830f061a 0x154408bc3df022d) (w 0xb6406c828704ca 0x1744387821d01f6 0x4e42ff8a1b18e6 0xc345d5896b0312))) (q (q (w 0xa3c10e4287861e 0x34186828705b3 0xa1e0208175024a 0xb0415e81b91b09) (w 0x87437580fb003a 0x1c3c0ba81390486 0xedc38d42bd884e 0x170c6f584810296)) (q (w 0x278418182b1088e 0x286c00681a1057a 0xaf64fd81750bfe 0x32f4003859114f1) (w 0x1c08b82a8800f 0x62409c85ff1436 0x97c4fd83211852 0x2f9c4b94007863e)))) (q (q (q (w 0x7844f081590dd6 0xa3c17e812d043a 0xaf40d0842709da 0xc8418f825904be) (w 0x4940ba82871852 0x45e020800d12d6 0x167c67d828f0e29 0x3410e824301f6)) (q (w 0x2f9c127412582ea 0xa1e21e86eb0936 0x96438a808d03c2 0xc8418f830302d2) (w 0x49418689e10626 0x3408b8175084e 0x9bc16c41178082 0xa1a137c175001a))) (q (q (w 0x9cc0f0428f811a 0x9bc4f08313051e 0x7860068175084e 0x133449981e5142d) (w 0xc6418b896713de 0x34a147c1390622 0x34e34a893303ca 0xaa609c8b7f12ce)) (q (w 0x2f546468c6f0079 0xf609c8437008e 0xf408981b70581 0x784387403d8272) (w 0xaa418e803c808f 0xbdc177828f13f6 0xf40f08710807b 0xbac1478bbd008e))))) (q (q (q (q (w 0x11e5d582ef05ee 0x259c1918a9301a5 0x1c52069c9fb0272 0xc34069816903c2) (w 0x11c3f687e7024a 0x45c17582f705de 0xc5d580490082 0x4ec3d54041818e)) (q (w 0x58407b828b07e6 0x44402a804f1a3e 0x3764003830d05f2 0x25ac2228175002e) (w 0xb743e887290baa 0x1f342328729007a 0x31c02087d107e2 0x12416e8bab0baa))) (q (q (w 0xdcc20f40038006 0x9bc18189e0800f 0x14441c1403d83c2 0xc6c6dc860b0b36) (w 0x23ec41881b9061a 0xe143e380cb0226 0x9ec49280d701ba 0x1efc393896b0e12)) (q (w 0x2eac2e887c30f2e 0x253438440418f7a 0x9d4186816702f2 0x10417a87c7183a) (w 0xc3413740418f86 0x1c22023c7090082 0x34393896b007a 0x12400180410f86)))) (q (q (q (w 0x11c67c821c807b 0x7843844047861a 0x1c9c0ba8047177a 0x124020803d05d6) (w 0x1ee201ec0030f86 0x31446c540418462 0x9045ae83c1167a 0x9c3af8ddd1946)) (q (w 0x11e49288b70126 0xc2410085651a15 0xcf439340c787da 0x1ee402487bd098a) (w 0xe5d58003007a 0x22ac010801f047d 0x6b40f4401f8052 0xc344f0889504e6))) (q (q (w 0xd7c08d4029801a 0x2dc07b403d8272 0xc3c1328c848093 0x9ec4728c77124a) (w 0x34e0b68d5716fe 0x2ac449980d70079 0x45e59782de807b 0x8641aa84c9177d)) (q (w 0x312c013827b042a 0x21342d14125924e 0xfda09dcc6f078a 0x2ec1e8822f075e) (w 0xc3c26841b7811a 0xa3407b41b99662 0x2d42f988c3041a 0x13d46db82950e6e))))))) (q (q (q (q (q (q (w 0x1cac001800d07ce 0x11400e880c816b 0x342ea80b508d2 0x2d609c80030a12) (w 0xf9c1d686ab0e51 0x78639580b50006 0x35543e6852b0f91 0x2d40f080e11206)) (q (w 0x6da05ac0030a12 0x18e424c41e184e6 0xa740178bf683d3 0xedc2a4814b0422) (w 0x36c0c685e70a0e 0x249c62582f501aa 0x384c150873702ea 0x2d42e7800d04f6))) (q (q (w 0x36dc00183e70272 0x85600184f507ce 0x355c18e89ef0049 0x4e402289031022) (w 0x2892012c5090a7a 0x436b87fb0146 0x943f680450156 0x38409c850907ce)) (q (w 0x2d4001800d042a 0xb7c05587288003 0x173c00683e71c26 0x405a82dd0006) (w 0x7c1f485568003 0x68448440258272 0x5b40e2404589ea 0x2ae44785828147)))) (q (q (q (w 0x103c2e38525041d 0x143c6db88cb01ee 0x173c00684f50342 0x2d6001800107ce) (w 0xb5419c84f50a35 0x23642418489107a 0x1fd459c816d0f6e 0x2d439b87e10ff6)) (q (w 0x10d4000800307ce 0x9cc05d40b58272 0x1120e2c173011a 0x4001804587ce) (w 0x122c02242158916 0x85610a80b48433 0x15d438681fd09dd 0x15841da84810612))) (q (q (w 0x14044b480450a36 0x3427a83e70342 0x2d42ff80010006 0x2d610a87dd0a7a) (w 0x1ca20fec5cf14fd 0x1f343e8853d0146 0x86405a86ab05be 0x26da051c0010006)) (q (w 0x121c247888b1372 0xffc29784f5008a 0x135c39587e10096 0x28c3cf87d90f92) (w 0x2d400080030b9e 0x2d631c80d08147 0x70403d810f00bd 0x2dc1a340d186ce))))) (q (q (q (q (w 0x140c6db83b50696 0x13d41f381a10a02 0x85600180010146 0xafc18680fb09c1) (w 0x16fc2e281ad0576 0xcc158800f04f2 0x15d4111822b0696 0x14042818969076a)) (q (w 0xc27a83e70342 0x209c0918df68067 0xc2e7800d0c72 0x3022091c0a305ba) (w 0x114240817512d2 0x140428183b50aea 0xc27a83e70342 0x28c09182df0002))) (q (q (w 0x68c1a54001842a 0x15ac28084ff0736 0x2fec2cc825f0ac2 0x3ac165857703f2) (w 0x14f429289e1041e 0xf9c287827b07d2 0x1eec001800d09ea 0x11600087c70f86)) (q (w 0x347468681b90c31 0x51432e40a384da 0x48e01380e70816 0x259c0dcc64d1b2d) (w 0x2fc091816d042b 0x3429289eb0422 0x1efc00185cf0a12 0x249c01387c30f2e)))) (q (q (q (w 0x17542ff863f1896 0x43dd804505ea 0xc3c58f84d0808b 0x271c30c84d31662) (w 0x5bc13683ef1a3a 0x48e05f81228433 0x8ae3438bb71209 0x8be3988c1511b1)) (q (w 0x102118c1b7041d 0x4022800303d2 0x4a41a386ea83d3 0x179c2f1808f077a) (w 0xf9c6db82a101ee 0xda406880b709ea 0x3543848175016e 0x1f0c17a892712d6))) (q (q (w 0x1c9c02280030f8e 0x2c2a022c00103d2 0x169c0a6827b0d6e 0x23ec11c8bef056e) (w 0x355408280dd01ae 0x1c9c02287b91832 0x142413d81e90f8e 0x43cb87bf0006)) (q (w 0x156c01d84ee808b 0x1204384807d010e 0x14f43db80a3101a 0xc28485d508d2) (w 0x84400087270f76 0x11400684a10332 0x43e180030a4a 0xc3c13281408077)))))) (q (q (q (q (q (w 0x21440a888751392 0x46c6dd811f0dd2 0xc1c393810502da 0x1f0c3df83e90a7a) (w 0x17cc28487b90f76 0x401d8003008a 0x259c115822e8147 0x1c9c082816d1b76)) (q (w 0x1ee43e187970f7e 0x9c412b41418f76 0x161c0df8315013a 0xc2848140829b) (w 0x405187c70076 0x3453280328077 0xce01d80450006 0xa1a051c3b51689))) (q (q (w 0xf4c139808d08f6 0x5340bb80170942 0x1c9c0828cfb0e12 0xec0228003001a) (w 0x600080330f72 0x309c18682690abd 0x12aa001c53f0be6 0x9f4176856b06fe)) (q (w 0x15dc31a830d18fe 0xfa458c85a3047a 0x9a42f985ff0006 0x24ca001c5d10a7e) (w 0x29044da8cd316fe 0x38433f816d100a 0xc00040338272 0x46ce80331c02)))) (q (q (q (w 0x1ccc25a80708007 0xc3407d8d0702e6 0x1f446138c390ba2 0x17cc00080030fce) (w 0x26d439540038652 0xc3c0c781911266 0x2abc6138c390116 0x9ec00187d70fba)) (q (w 0xe0008d9d0272 0x3ec1a689f10c5d 0x309c61c8ceb061a 0x61c46d403b8ba2) (w 0xec3f582f5111a 0x1754001863f0ba2 0x18a022c0010a7e 0x31cc39e8aaf147a))) (q (q (w 0x1f2c24582f518b6 0x14fc1dc804505be 0x46ce813904f6 0x69449e40458006) (w 0xbd462d873d061e 0x1fec5578c270916 0x413d80450fce 0x344c3f040458006)) (q (w 0x305a001c003008a 0xd3414c40458c2a 0x174422984510b7a 0x18c271821c80c7) (w 0x30e401d830d01f6 0x429c8003184e 0x18e07d806280e3 0x240c0de41419872))))) (q (q (q (q (w 0x1c600180710e5a 0x166c63f85610e71 0x1d3c4718577061a 0x45a0c3c63904d2) (w 0x227c383892705d6 0x22c0218021031e 0x6cc61c8aaf113a 0x1e6c3e6826904f6)) (q (w 0xb7403883f10fa2 0x1c1a001c0010006 0x73411f40719342 0xc34034889505a2) (w 0x15dc27a80eb0c3e 0xc2e783e91632 0x429f8269086a 0x2e341b386ea822f))) (q (q (w 0x3dc2fc80f713ca 0x216c07e8c9c8323 0x3f6134867f131e 0x63c3ec857f0272) (w 0x45c395853f122e 0x12d46a641178002 0x45c3ee80010e66 0x31fc37e859a822f)) (q (w 0x3405a41a584d2 0x2d608b80030b9e 0x245c311818f01f9 0x9ec05a87370fea) (w 0x2d6000853f0272 0x193407ec23b11f5 0x36c18784cd193a 0x249c4468d9d0c26)))) (q (q (q (w 0x316c09c826905ea 0x429f827b016a 0x6f62a18000816b 0x29943fd89030e65) (w 0xc0068117016a 0x1f243e68032816b 0x41dc80b50e52 0x45e2b68b7a8067)) (q (w 0x41dc853f030d 0x3f403841878b9e 0xc3c1888c9d1266 0x36c0718ab30fb6) (w 0x61c16f82f5124a 0x1f343cd853f0006 0x2d41dc803304d2 0x150c02540038002))) (q (q (w 0x2d400180338fa2 0x145c3f940038002 0x174444e81b30532 0x168c24188d480e3) (w 0xd441f481d100e2 0x174428b89570532 0x319c396853f0366 0x2fec2bb8a27061a)) (q (w 0x4e42f9853f04d2 0x31a400040718002 0x4134872b0fae 0x2fea038c071016b) (w 0x319c18680fd8c4a 0x1c43f087370c7e 0x429f85d504d2 0xe2c234880c80e3))))))))) (q (q (q (q (q (q (q (q (w 0x7b429284a1030f 0x6fe000800d0baa 0x18aa038c0710006 0x33942bb85611942) (w 0x14fc2e883e917f6 0x136c09d41cd84d2 0x22c44e857b0042 0x14fc614826909ee)) (q (w 0xb2404181cc8043 0x175431f898102ce 0x6fc00080710bfe 0xbbc01041bf8006) (w 0x11a4583402198fe 0x6fc05a41cd8dd6 0x4ec3038156816b 0xc8c17b82ef099a))) (q (q (w 0x29541348b7f11b6 0x27aa0abc53f1482 0x18fc0f68525030e 0xc000800d0baa) (w 0x1c405a85ff0ba2 0x2d6181814e80e3 0x53e2c283610a9d 0x13bc0c3c41112d1)) (q (w 0xd1a0dfc00d07a6 0x167c375869d01e2 0x25c1e9843c83d3 0x14c0b1808f013a) (w 0xe2c3fb86ea80a7 0x174402989e10c4e 0x90c0f44053884e 0x2dc213818d061a)))) (q (q (q (w 0x1cb439b808b0042 0x1744001800d0e5e 0xb2403882750272 0x862ea800103da) (w 0xaca045cc690fd5 0x5741e981bf026e 0x90c0878097062a 0x1c3c05b842703d2)) (q (w 0x1dc5ab889d031a 0xb242e88003001a 0x22c0ab816903da 0x1c46ce827504d2) (w 0x8400085d50272 0x2d6c00381d68043 0xab42bb818d01aa 0x17141fe8a270556))) (q (q (w 0x172a003c2690b7a 0x264c296408b8b3e 0x1c1558627031a 0x1e13485d10b8a) (w 0x137c4cd808d0165 0x113c02a8059009e 0x174400385c708b2 0x3340c8413786ce)) (q (w 0x22a066c14f0542 0x1baa09bc4f5026e 0x8342f781c30352 0x109c18183d30142) (w 0x2408780cc829f 0x1bec0a7808b026e 0x14fc001800d13aa 0x40f6802100e2))))) (q (q (q (q (w 0x17bc106408b8baa 0x28d2050c3d30142 0x2de41b380fb000e 0x14fc20882b30b3e) (w 0x9a45ab818d00ee 0x289c5bc85ee800f 0x31fc2c3830d0572 0x63400382eb07a6)) (q (w 0x3403b898f16ae 0x9a4010853f0006 0xd8c51a40078002 0x167c5bc836701f6) (w 0x161c10441378566 0x4dc17583d318fe 0x1dc5ab8007031a 0x84001800d04d2))) (q (q (w 0x22c2ea800103da 0x2862003c07102ea 0x14e4399846900c6 0x1ccc3ee816d0baa) (w 0x732010c0070002 0x69c1c582ab0b8a 0x1f9c29284a107a6 0x17540f684270042)) (q (w 0x17440018001001a 0x7945284021800e 0x345420e406394aa 0xb041e482810226) (w 0xc6c27b84290576 0x96c13083bb00c6 0xa1429c81b3131e 0x1fb43d687e70e66)))) (q (q (q (w 0x10341dd898e80e3 0x290403180d91802 0x28409b406394a2 0x1364029408b82ea) (w 0x43c51a80cd0b82 0x109c0ba86eb06ce 0x2f9c01880ba80a7 0x14c4064031810e)) (q (w 0x74c12c81ad0062 0x1c54045818d16ae 0x1eb403b806302d2 0x5d405b85d503da) (w 0x6f40068a650ff6 0x4010800300e2 0x1e00387330fda 0x8600083b90e52))) (q (q (w 0x319c018c07713d9 0x9a4010805382da 0x14fc1dc80070f92 0x33243f740638002) (w 0x7546ca81d080e3 0x4ec35981af0cf6 0x2ee0c48c6f078a 0xf142cd83a10155)) (q (w 0x2d6a055c26919ca 0x1dc1ef837b0792 0xc4461780ab184a 0x1e6c63f8c73061e) (w 0x8400187cd032a 0x18c000853f0772 0x9a405d40ab800e 0x263c038840c8177)))))) (q (q (q (q (q (w 0xbbc4fd80bb0c0e 0x55c055831905ee 0x18c1348021032a 0x14fc1dc879b0f9a) (w 0xcc00380030002 0x313a001c001000e 0x1a5c07385e90302 0xc4466486630c5e)) (q (w 0xec266830d061e 0x9ec559888d124e 0x1c9a003c2690ba2 0x1f0c29f826900a6) (w 0x8600187bb0002 0xa7c08a86771959 0x12b40d2403394ae 0x36cc60e8577061a))) (q (q (w 0x1f0c29f80210c72 0x87a029c0030002 0x9a4446892701ae 0x188c13d8c5b0f7e) (w 0x9ec3e1853f0e4e 0xc02987c70002 0x63404587bc80a7 0x9a40f68b57113a)) (q (w 0x14c010800d0baa 0x1c9c00080770f86 0x16741ce40538006 0x12ec61c817e80c7) (w 0x30c0e58093061e 0xbd444680271b22 0x283429f89271896 0x13b2038c27b18b6)))) (q (q (q (w 0x14c020408b825a 0xc3e380030042 0x183c19a843e8083 0x169c2f58ce5078a) (w 0x9a417b88fd0aca 0x2ee15c82028157 0x1c9a061cb310189 0x332456240c58006)) (q (w 0xc64018406b80d6 0x9a464e8c510186 0x2ac26686cd061e 0x21d43264031820a) (w 0x13340188b9303aa 0x9a403581050156 0x2ac03580850a7e 0xc6082853f04d2))) (q (q (w 0x1ee42628041018a 0x1efc3cb87c300a6 0x601080030002 0x122c5d283a50c1d) (w 0x8613d8c5a8007 0xc4418782f503b5 0x1dc4c184fa8083 0x1ae2058c4a80a7)) (q (w 0x46c18680d70a3d 0x1a842bb80fb144e 0x328c1d3834d0b32 0x10246d2806d00ce) (w 0x1252055c5d10002 0x195c36180790d76 0x105c07c802f1066 0x17cc5ee801f0bfe))))) (q (q (q (q (w 0x135446c846d0002 0x9940a2407987d2 0x2fc424a8b310d7a 0x1e44b380ab08de) (w 0x105c46c84d508da 0x17cc2ff85d10002 0x19ba03cc3e9003e 0x249443080ab81aa)) (q (w 0x12cc46788ad01ee 0x341f480790892 0x30e2e880010be6 0x33ec06a866f0e29) (w 0x37b2062c00d15fa 0x1a8c1a68c9f022a 0x3ec14f84590cee 0x233c07b8861018a))) (q (q (w 0x1ccc0b68d570966 0x9ec2f984090186 0x30e2e88001082e 0x102c0a1812905ad) (w 0x23c49288b701aa 0x59c0b68449115a 0x105c2f983e900f2 0x1e600080c3095e)) (q (w 0x9ec55780a515f9 0x359423a40a582da 0xbb447240a5814a 0x5b46ab80a5061e) (w 0xe3403c87e70e66 0x10244ac80c30712 0xf203ccbab0002 0xc3c31a857703f2)))) (q (q (q (w 0x355c4b3846f061a 0x133a01ec27b155e 0x174443088bd16c2 0x29625985f30812) (w 0xc3416b810d1a0d 0xa2061c1670ba2 0x341c11f807b031a 0x20c407d811306d6)) (q (w 0x59c22480a50186 0x1f743eb872b007a 0x42ea80790fb2 0x17cc5d5800d0ba2) (w 0xa609c85d5058e 0xbec65185111491 0x1584103859917e2 0xc8c175825f1b86))) (q (q (w 0x11b407c83210266 0x105c46c84d50902 0xfa400085f30bfe 0x233c0528d64807b) (w 0x2f7437d80798bea 0x42f9800d0e66 0x1a1c4da80a68187 0x30cc26689330c9a)) (q (w 0xc3c18886350aee 0x2fe434a40a7861a 0x319c099864d04be 0x1b405389fb11ca) (w 0xfa401e8da500ce 0x17cc00084090ba2 0x162c07b403d82da 0x13bc4678803076a))))))) (q (q (q (q (q (q (w 0x342fa80f5060e 0x1cc38a80cd8be6 0x174426a8da50902 0x3665d580010812) (w 0x1a82066c4b30199 0x39e1a683711202 0x18d406c80cd06b5 0x42f985d1061a)) (q (w 0x1cc34d40cd82da 0x484640837881b3 0x40422c834d01b2 0x4cc5498bf501f6) (w 0x1f9c06689fb18ce 0x105c061816d007a 0x4e400084090ba2 0x25642ea863f0052))) (q (q (w 0x1e438640c39756 0x17446d28073019b 0x3e63ee800d0812 0x407c83ed0199) (w 0x1122066c7dd001a 0x1f7439580cd00f2 0x2eac00680010186 0x1e62ea863f0052)) (q (w 0x1e400080290921 0x2aac19c844a8187 0x120424280cd907a 0x236426a80f98e62) (w 0xfa421a8001032e 0xc3418d80fc8203 0x1ae035892681fb 0x278408ac27312e5)))) (q (q (q (w 0x18bc315809f079e 0x1baa096c00d1536 0x284209bc07b00fa 0x18c44f0815904e6) (w 0x109c27681370a0a 0x112407e806b01ea 0x30c39b810102ce 0x105c399872d07d2)) (q (w 0x1e409c800d0002 0x1932035cbab12b2 0x7e418b84cd000a 0xc34318857717f6) (w 0x5b413d846f16fe 0x1a9c1a889a48187 0x30cc1d384cd107a 0xc3431885770b32))) (q (q (w 0xdfc24a40fd88da 0x1b2449984c305de 0x4cc4d7825f0d7e 0x105c4fd88e518ce) (w 0x5b446c846d0002 0xf1c35389a48203 0x1cc447e883d099a 0x3f431787eb0bd2)) (q (w 0x30c01e8101061a 0x11b46d2806700da 0x105c3db83e911b2 0x420485d1086a) (w 0x2eac4ac80790272 0x1fea01ec06b02da 0x2eac4ac8029032e 0x1b601e806b02da))))) (q (q (q (q (w 0x33207ec4910001 0x1354269848108da 0x33639884350002 0x31dc15182170c15) (w 0x2bf406a82b105d6 0x15dc28c82b90342 0x18bc31885bf0bd2 0x4060b6830d061e)) (q (w 0x319c09980c10305 0xf74073810119ce 0x1fec39880cd07d6 0xf43f3806d01fa) (w 0x1744000806b02da 0x2eac4ac80790272 0x355c06587e0807b 0xf439587d90052))) (q (q (w 0x1840b985048053 0x2c9438687d71b4a 0x1ae5d587dd0aee 0x5cc036c7a50171) (w 0x46c03080d50562 0x146415c81a1023e 0x1c3403583db01ce 0x16fc2bb8255164a)) (q (w 0x1744186862f0c62 0x1f74000800d0812 0x17c2035cbab0fae 0x5cc0d08137036e) (w 0x96438680fb084e 0xc8c4a6851305d6 0x4e4014806b0642 0x1cac3ec87dd00f2)))) (q (q (q (w 0x1adc4184029807a 0x249c625811301ba 0x92c05c406b91fa 0x141424083db09de) (w 0xc64318860d04aa 0x3d40b3800d061a 0x6640f040b98002 0x3418a89e107a6)) (q (w 0xf6c036819e8183 0x18c412a850502c6 0x5c09b80b90182 0x17a42f987e100d6) (w 0xa40b38449025a 0x1f643ee87d70e56 0x1e400685d1007a 0x1bac047847a8053))) (q (q (w 0x36201ec0af01ee 0x2aac6d28023000a 0x39c564400587ba 0x47c0908da5149a) (w 0x420485d1082e 0xf60b9803c8047 0x174465883cd1929 0xa422d84090656)) (q (w 0x68c36940298002 0x249417584ce80db 0x12cc03cc00d0156 0x2f7437d80d1029a) (w 0x42f9872b0e66 0x2be45e84ce8157 0x5b44b380a708dd 0x14242e8801f07d2)))))) (q (q (q (q (q (w 0x1baa05cc5f30272 0x4ac17488cd01e6 0x27841078a4706ce 0x3ec2b983b508b2) (w 0x31445e827f01ee 0x174405c820d119e 0xa44ac85f30812 0x2e60068001002a)) (q (w 0x3ac22c830d0e45 0x174405c858506c2 0xa400080ab0812 0x1c3406884ce8157) (w 0x22f413f85610612 0x2ac3ee84b3041a 0x3400080290be6 0x27ac10881228157))) (q (q (w 0x312c17a89250a4a 0x420b87370e5e 0x342ea863f0a12 0x5b44b380c28173) (w 0xbc01240c3803e 0x30a017c9fb112a 0x33742ea80c58c7e 0xc3c00288528197)) (q (w 0x8d410982a30e62 0x5b462588e705ea 0x174406587fb04a2 0x4e466e80010812) (w 0x2ac2e880290172 0x23a40898830800b 0x27ac10886b7019b 0x312c49380dd0a4a)))) (q (q (q (w 0x2e466e80050fc2 0x2ac31f80290ba2 0x381a002c00d0baa 0x33c43880f70ada) (w 0x13d42f9801515e6 0x140411181ea8157 0x2bcc144820f033a 0x161c31482c70dd6)) (q (w 0x6b422c852906ce 0x1754418889501f6 0x415384090ba2 0x6c4006830d09ea) (w 0x13d46db80ab0c7e 0x17442ea80050a5e 0x1600080290812 0x23ec18681ad0745))) (q (q (w 0xd8422c80fb1062 0x420485d10b0a 0x4153880c8173 0x14014845b001a) (w 0x24dc26a40058002 0x1bac1a280f6819f 0x109c46786210896 0xa420485d116a2)) (q (w 0x2c2068c001000a 0xfe403e808904e6 0x278408683d90dd6 0x16145b0815302b6) (w 0x342e8836108b2 0x1024068858501d6 0x9aa03ec0010052 0x116c5e18cb115ea))))) (q (q (q (q (w 0x1f400684090ba2 0x160008029000a 0x174461c8a8d0531 0xa459587e68053) (w 0x17442f986350aee 0x142a180010812 0x1cdc06287fa80fb 0x1cb2062c1390baa)) (q (w 0xa418687e718ea 0x256406285f300fa 0x142a180010812 0x1f5c2f9802880fb) (w 0x4204807d0fc2 0x1cca014c0050a86 0x1c0a003cca9000e 0x30c3f3407d85ea))) (q (q (w 0x420b80070076 0x142a18ca90272 0x30c01d87d68187 0x142a185d50c7e) (w 0x1e2014c0290bfe 0x2f7437d852516a2 0x542f984090ba2 0x401485430172)) (q (w 0x163469b403b800a 0x23d403b8413069a 0x10242e883e90076 0x42a180b9002a) (w 0x25640628029000a 0xd6a01dc0050a86 0x104c29280d50cde 0x1ccc00a816d14a2)))) (q (q (q (w 0x174405c803b0ff6 0x401485430812 0x2ba01dc00d000a 0x1c34259852516a2) (w 0xec3ee87e10c36 0x401484090ba2 0x1a014c00d000a 0x105c2ea863f00fa)) (q (w 0x42a180290bfe 0x1044044007800a 0x256400387330077 0x1e01480050a86) (w 0x1c3ec803b0e55 0x13f2003c0050052 0x1c39b802983da 0x1062ea80050002))) (q (q (w 0x150c0b68a550045 0x104011c00500ee 0xad2020c139000e 0x3d4318862b062a) (w 0x1ccc1f48b5b0aee 0x1c2e8800103da 0x1042ff863f0a86 0x10600685d5000a)) (q (w 0x1c02081390045 0x1062ea80288047 0x3d40b980a10565 0x2d5c44e818d0fae) (w 0x1f7430d82690e1a 0x7b4000800700ee 0x8c002872b0baa 0x307439b4007801a)))))))) (q (q (q (q (q (w 0x26f407d8831061a 0x2872011c001000e 0x1cb457a8927044e 0x4003845b0812) (w 0x1c22d80230282 0x8e00285430002 0x1dc19c81ff0239 0x3ec0028023164e)) (q (w 0x1c658834d137a 0x1c15280010ba2 0x359452340058002 0xa5c175883e800f) (w 0x8c2011c0e104f6 0x4dc1248039013a 0x11ec094812b0dd6 0x23c12c814b028e))) (q (q (w 0xefc1e5874117f6 0x230c0b98963107a 0xa5c1758d1d0e2e 0x38413d84c5086a) (w 0x122409c80230fe2 0xe600684810906 0x3ec4da801d1819 0x99423d89330236)) (q (w 0x34187831104b2 0x1c5c047817317f6 0xefc1e5865f0e82 0xe44a8883d1186) (w 0x5b401187f108d2 0x1314240843501c2 0x4e42448483082e 0x34054401d87d2)))) (q (q (q (w 0x57a01cc4810047 0x34043808d13c2 0x7401c873480f3 0x7401187f8803b) (w 0xa343a0401d8902 0x36dc2f988c3041a 0x1204047c00d09ea 0x1fe400e84390a5e)) (q (w 0x193c38b401d8072 0x1c5c12c803c8143 0xdac008861917f6 0x233c07b85471456) (w 0x1fe426287e90af2 0x9fa008c3bf0f8a 0x233c29280f70ada 0x1f142f984c50022))) (q (q (w 0x10e2008c00d077e 0x2fc4008852f011e 0x1ec43f885ff0902 0x2aa008c01d0ff2) (w 0x1c5a01ec4f51b6e 0x233c07b80a50612 0x10e2047c00d0ff2 0x1024047852f007a)) (q (w 0xe6c1d385d10ff2 0x4600e87c50022 0x9c404c807b0c85 0x370c13f832d027e) (w 0x13141c4856d000e 0xf600687c50be6 0x1fe401e80a501ed 0x1f1439a816d0142))))) (q (q (q (w 0x44235846d001a 0x1c9a008c01d0902 0xe4008401d82da 0xf608686ea8023) (w 0x1a047c5330e59 0x37448286b3077e 0x233c49380d701aa 0x12343d887f112ce)) (q (w 0x1cd40b687c5090a 0x120400887fd0916 0x2661f38500800f 0x1204050c00d0309) (w 0x9940138c84814b 0x2abc45b8927061e 0x9ec17a88e7064a 0x1efc21187270153))) (w 0x122c3e1801d0f2e 0xec007014a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1736825),(1,110016861775406172570353708),(2,1761401),(3,74961333456543991778943016),(5,2040039),(6,163),(7,8560081975006121230376),(8,76472490731062278247325736),(9,8523413684433934409780),(10,139103053717710),(11,87970796412980),(12,1153058960070983879),(13,138555177050236),(14,64984375030790033368326184),(15,508963939007504389),(16,68723033874473),(17,16980582620),(18,2292169807571997424239335121764358),(20,1139547059461193769),(21,170161290326080233382468159211271826472984),(22,136901613223976),(23,279805884713378596774765461529),(24,2535600816102031411270230022103065),(25,257511477366028790703314886677),(26,1013429227465842808),(28,16980582493),(29,563008231094689817),(30,118207634522244),(32,1139527811833692201),(34,168798831447851581446187846678836261797932),(35,766332336755281972178252203586641109245643211749732843526),(36,123709488218316),(37,66527433515093),(38,14456794668666924536489712367167520786),(40,9076843046387410083975),(41,144297005627751490371528837205220867252249),(43,8744716073670656098356),(46,135254427492499),(47,7305658333200229924999),(49,20771479613851007473328132984813199368),(50,463925193283641369),(53,309521886228284886273212293145),(54,959346444350824488),(56,170161290326080236404893469784227944144920),(60,87970997739661),(61,79723788034088),(62,4612194978515151822873),(63,46732801155089),(64,990879886535237649),(65,623989487468036862131703652437),(66,3910988990995329368068),(69,986377388769288244),(71,126451421356056),(72,860276599404142644),(73,391849455491915823),(74,139102516093015),(76,1062976520820391976),(77,65894131807253458274287751),(80,136903963369685),(81,138554371514557),(82,136903627808861),(83,22838706228780021592410482754040343858972272410628),(84,2535581006945671984887842205859865),(90,97868145918004),(91,15101288663),(93,982955826473932659667153264663),(95,32040297594293682069217299),(96,67706893275311054931787816),(99,309519165886927346170824482833),(100,309517049565537041295142453266),(101,5111721853831996273128745015353369),(102,562984041838747669),(103,2515281263460686172177734709035040),(105,279806489213181894436265041945),(114,5839142919),(116,7859236316688711581841),(118,9150548896857805537302),(119,959370085729984564),(120,74356575687098712261173300),(122,14295408692),(123,14631420108),(124,2397620050189996254364106228447162444020088864),(138,7674624745369370738728),(139,139103322210509),(146,309517049934625066048190480408),(147,37782842964545845110054937),(150,77380476935385084865945640),(151,21442624430087),(152,104463672189070),(154,123709689569425),(155,80274080735272),(156,67),(158,9076843046387410673871),(164,633901168695811223512527077591),(168,3210111799784886149124),(170,8301732974134400450693),(175,7010537456216717836420),(178,563012082338471996),(181,32039855016569794759639046),(184,53332421566486),(189,17614035677211269466238532514847277060),(190,139103723774005),(192,27381252195),(195,70125519803913641005326388),(197,8265114240753186308192),(201,4612235519711314026504),(205,95118829854760),(208,11073388584),(209,11074052136),(211,11611185204),(212,11074052148),(213,558512880086581272),(218,8560329705974331129990),(220,279806487847956181101028884484),(221,5838807047),(223,574470676970743497410607194164),(224,127004801294376),(226,936843839980765224),(227,126455515504681),(228,12415574057),(231,1139477233024032821),(236,9297717512834419859481),(238,16980385844),(239,101716705189928),(241,101715899654184),(243,16711950555),(246,16644513833),(247,8560118003803140194344),(248,8560118009300832550952),(249,8560118009300698333224),(250,13429792697192867651637),(251,68010120926460533521055879),(253,70125704383946569150660660),(254,1153052362061701318),(256,802222928558244485494326558790),(258,959349193935314996),(259,508966138500931663),(261,508960090381574231),(262,16779108527),(263,102266259734690),(266,279806487847956181101498744836),(268,508963939343409169),(269,950362886475251764),(270,1035946124547195030),(276,8744801627218558124072),(277,119989651124392436487471108),(278,972895731307413637),(281,4169432579004298551318),(283,1153047962941317310),(291,68177841971287),(294,1134936245907226648),(295,7674624745369370665000),(297,135254091882671),(298,16040902799),(302,9335047914476721348704),(305,563012081197359145),(312,97318524297256),(313,97318390079528),(315,2150098842092227130141894210797572),(330,8560244082048221224984),(336,15101305038),(338,123709488275508),(339,127007888285736),(341,846777896962129972),(343,1112490274037334068),(344,846774597487591476),(345,846777896022474804),(353,623991905541077554871781097605),(354,18611443545973559436378147083843215378),(358,986405429000274068),(359,8486511133005321674777),(361,126458535805143),(365,139104932773974),(366,123703179010133),(368,14647178713120188342281),(370,53332153065504),(371,118761551667348),(380,8302007715153153540241),(383,8486475169636157751446),(384,468430990793498671),(385,12684992564),(386,103911432462368),(387,16980090932),(388,62129655578641),(389,1135011022429847605),(403,124257968726189),(404,16979255381),(406,14295408774),(408,68725651185684),(409,1121514519010754709),(411,67625804152854),(414,468430992538525721),(416,47834259382294),(419,119860593467525),(421,116561924366468),(428,4169432591650964299855),(429,9664471121),(430,56630687506439),(438,139096342003799),(439,68725651234869),(443,8486475169637231648902),(451,15053020595190753755202),(453,101166680678452),(455,53332153114692),(456,932334193106534532),(458,1153045214430625937),(459,1130506872912248884),(460,1013367097675931673),(463,170161456479579711635329858031830025420866),(468,16913375373),(470,1044903839536947253),(472,131406673617037),(473,1121531561642491944),(481,544997684231725141),(482,508966138500735024),(488,7637744768020833730696),(489,103915527094324),(491,16980558049),(496,1010196855158174857030407831584),(499,15638257704),(509,16712015912),(520,1022420481855488052),(522,1022418281489924148),(524,16980386007),(530,1139529467276443700),(531,14429610036),(532,468430990793490473),(533,136903559790678),(540,136354877808745),(541,1139537163924217958),(544,2292174757518618429043279567372354),(546,9150598488138068394000),(548,15033565217),(550,15032655889),(552,118761685827734),(567,279806487700350703314430640132),(569,8117540287063796449333),(571,104466155307150),(572,68177841807427),(573,6493974569610130808872),(574,1153045214430617745),(575,101167016222772),(584,140754468642868),(585,468418346409451527),(590,8485997727045847949336),(591,140754267611342),(592,95669055668276),(593,779210706197209128),(596,9298194909239468957721),(603,1135030266232471759),(608,8560307180824805031988),(611,9113736524086650372148),(614,222108462866476),(615,8117526762516657520753),(619,1139533865389334624),(622,1153045214162247887),(628,544992184458616854),(631,8117351107837740326964),(632,140754468913388),(633,139104932790456),(645,1139466786656657432),(646,6494042131851214160008),(653,1044959371517657128),(654,563003284903133229),(656,139104932782255),(657,105015844151461),(658,15503982767),(659,8053940326),(674,139104932347956),(676,76170443977821176980406325),(677,74958714018894321853972505),(678,2515281265576638442935957479538754),(680,279806488733480985624857493553),(681,20771479608899247353156666174908940313),(682,66527634972742),(684,1134975281522974741),(698,138554371571884),(705,1648378493358686254),(711,1017926228882333748),(713,1013423728363749521),(719,10000318516),(755,9298226487218318508085),(759,1130504672546816052),(760,140749032390806),(762,1139528917520515124),(770,66528037658665),(778,279808000370424893023302664236),(783,4990062091780815244786372289306632),(784,14832804046),(790,1153058959534121150),(792,17181819070),(802,1769950938648330244),(808,1842008532686258180),(815,1677885457),(818,123707810013326),(823,9335043388883439091857),(826,1824010627857973264),(830,972894630654484501),(837,136904298954967),(839,14352044320389790793794),(846,8560172056894273388596),(847,25389877416323669033009156),(848,118211795796118),(850,3252549),(853,8322211925),(856,14942340130748496445506),(857,14610298737421724516418),(860,544979540074897433),(861,468427692728123400),(864,14647106646730057334788),(866,9445804950009457426454),(870,3318111),(871,14499438108649850052614),(873,959356890315292805),(874,75318694191126),(876,192420978090061),(879,468430991934169110),(881,1842040974185308206),(882,563003285440167961),(883,1013428677710053521),(885,9798992004),(888,120411020501140),(889,436895896656224281),(890,80273342496792),(892,163426221028544491710826356742),(920,68725986926624),(927,1135023661846896693),(928,1117012568181407864),(930,140754468700333),(939,56631157776409),(940,47831507533849),(943,20771337597356400662571190830609244164),(944,47831507476500),(950,1117019159478853717),(962,138555176222816),(967,1787976885251268612),(968,20771337609746078179342376382230691865),(979,76170886807767536089759877),(981,7674566190327542120583),(983,12012994582),(985,1116972980930379896),(987,62128917282841),(999,57181517570055),(1023,56631157776466),(1024,463924093772251215),(1032,46733271146521),(1033,118761685926086),(1035,56631157776406),(1039,47830903496724),(1042,74356907868128908128026649),(1050,9150661540731338219640),(1054,32040039506532928642973762),(1055,139104932823228),(1061,56630687506451),(1064,5132068656567198261872026636910624),(1066,1153058408905760952),(1071,116562259910788),(1079,4169428084752130580505),(1083,139103322153148),(1085,68725852823612),(1086,53332153114644),(1088,1108004270019092630),(1089,127558517137613),(1093,47834259308569),(1094,563012079989465129),(1102,544992182982221832),(1106,262470492258846274375257702404),(1109,508963939007627272),(1113,11207589910),(1116,62128917299292),(1119,11990861078954968186946),(1120,8121032728),(1121,16980336855),(1122,121502545084448),(1124,238708374114467845),(1127,1794261),(1132,62128917299232),(1135,62128917282848),(1136,47833453936662),(1144,62125158744072),(1145,62125158744089),(1146,508960088904769561),(1147,896278454763593753),(1148,51682885550105),(1149,3557081110),(1150,68727664943149),(1152,83015275585544),(1153,68725181423641),(1154,1787965337157812228),(1155,53327991832584),(1156,8560307153885360521301),(1157,12550668438),(1159,262469584678925240280568446980),(1160,8389091360),(1165,68726724927508),(1166,563000536660877337),(1171,8389042196),(1173,7674638264415596716168),(1177,1783483730447679532),(1186,96218006110353),(1196,7181500513),(1197,972894631594008597),(1202,1130524467044843668),(1203,2147688455),(1204,1044959372592316565),(1205,62126433706001),(1206,47833453740057),(1209,7674638263316085088398),(1213,16510730427),(1220,64080337249461892902092932),(1221,3099161102320341663748),(1223,468400752277372953),(1224,508963935249285145),(1229,69823804902881143901438114),(1230,9298280532616964399313),(1232,14647097636781151133702),(1233,53332153065494),(1234,11953958580309893677126),(1238,468400752277356569),(1239,1787965337627672585),(1249,1035945576267300947),(1250,117655261208647),(1258,1116954836974510097),(1259,56630687973398),(1263,46734747541509),(1264,12819202210),(1269,1153056756215414946),(1271,62129588469808),(1278,140754468659390),(1279,47833453936665),(1281,468430992672604201),(1284,1153060607929049209),(1290,30830818430908584566194201),(1299,137454927143102),(1301,1117010915222388856),(1302,140749233717398),(1304,743151116342337561),(1308,136904768757944),(1315,990910129817288852),(1320,22542136057876),(1324,9298203972521199763620),(1334,3221610528),(1344,1121517267924459668),(1345,8559852246888528388117),(1347,123159329734855),(1356,15089828501747556081668),(1357,1153058960070983886),(1358,17614380554937997909390970015904743490),(1363,633893309866034219464864678024),(1367,6912622639),(1369,563012079385419817),(1371,6979977283),(1377,62129319985231),(1388,9076770979996407218326),(1392,16980582590),(1395,563003285842878496),(1396,563012082338471968),(1399,6979870728),(1404,563012082338537497),(1405,120960776315027),(1406,53327991848980),(1411,1108004270019068039),(1414,66528037576771),(1417,47834460495897),(1420,508967237542346793),(1424,5839020054),(1426,62129789796369),(1428,307041169782294350802862006338),(1434,62129319518216),(1435,2150175607069896720337864199553028),(1438,32040076422541273222185026),(1442,138554371571901),(1444,136904768757976),(1447,118761685901447),(1448,1108012516356276359),(1449,136903627808903),(1451,544961945942655001),(1453,508967238012370985),(1454,31435871731116693440888848),(1456,1108003719927685255),(1458,138003206561927),(1459,1153060607928680610),(1470,139104060448981),(1471,7583686688),(1472,563012082338611285),(1481,5838782483),(1487,16711950549),(1488,15089819494550180372486),(1491,119860593524760),(1492,4058752127208035762239),(1496,170161456337575601869779096912309474443270),(1502,62126567923729),(1503,563000534513369133),(1505,118761685926023),(1508,53329065615382),(1526,1121515609998917656),(1527,252559716987521837668862312452),(1533,508967238012510256),(1537,56630687973383),(1538,468427693399597124),(1546,119687567288493311217205314),(1548,47832916992025),(1552,1463728156904374316),(1555,56629010014249),(1556,68727060545581),(1557,508963385963257881),(1559,62129319518233),(1561,508967238012370989),(1563,15435898921),(1564,56628405936150),(1566,468430989316923400),(1571,47830433603591),(1572,121503618965529),(1573,8389042212),(1577,1153045213960863904),(1592,31434026881047496004640776),(1597,743151116342337544),(1598,15436669071),(1605,563003286044237904),(1617,57180846399558),(1620,8389484597),(1630,8389492795),(1637,9150598490336890331256),(1638,7181320242),(1645,6510313489),(1647,1152978686124417049),(1648,119688268305299409180672066),(1650,508966138500743209),(1652,463924093772226582),(1656,50583374045252),(1658,56630687997977),(1661,1677901841),(1662,1116971880478351382),(1663,17614380554937998130765411898324729922),(1670,6510329873),(1672,9298226487220197654676),(1673,1008875042450874421),(1679,120409275236494),(1687,508929299424804871),(1689,1153060609337966616),(1697,12684009492),(1701,391835709717291015),(1702,53329065615380),(1706,3763527633344072458260),(1714,119861063303365),(1715,391850002898657289),(1716,47830903496711),(1719,16980336853),(1721,108309478973457),(1722,1116971880478351369),(1726,1153040266292764879),(1728,15089733919008555704326),(1731,56630687637529),(1732,77375089842022193841037334),(1739,1819516378978680864),(1741,238713322386694149),(1755,1044962122311327951),(1757,17593863946245),(1761,139104060407996),(1762,1010196854899879905402200621122),(1767,109408386842632),(1772,123709555318929),(1780,126457864577158),(1782,11953958580309222031364),(1785,990910129816895621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2596664 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x18545fd825f0089 0x1ed440882f305da 0x1fac39b853307d2 0x122424187fb0016) (w 0x1c052801d0f8e 0x1fc401d40078022 0x1f439f40118e6a 0x4424080a10bfe)) (q (w 0x284393401d800e 0x12042458011003a 0x35cc38b4011800e 0x1494196866f148e) (w 0x10245a884c50ff2 0x12043f4800d0ba6 0x7600887fd000e 0x1fe41348c711a99))) (q (q (w 0x1c29d807702da 0x1bcc3e2401d803a 0x7639a8007003a 0x35454080230f8d) (w 0x11600e80110902 0x8c03ecd4d0e6d 0x4400380450902 0xe42ac4045803a)) (q (w 0x9140e3407d80fa 0x1204011807c814b 0x740088007008a 0x35f40a4849e800f) (w 0x117c31d81e709ca 0x120400580a10f76 0x344c3c24011800e 0x78c0ef8988803b)))) (q (q (q (w 0x158428084ff0346 0x17842dd85e90c16 0xfec0b9800b025a 0x278404e8130808b) (w 0x5cc4858549041e 0xe400e407d801a 0x1a2a008c0070022 0x10b2008c0110902)) (q (w 0x10242408bc3065a 0x443ef87c508b6 0x240c3fe401d800e 0x1f7c39a801d0832) (w 0x220a003c011000e 0x37a405940118b76 0x9c4286401d98fa 0x1fec24587c28073))) (q (q (w 0x1fac24587bc8143 0x2be2e98b508157 0x1fe405cc0070f6d 0x1352061c7350fbe) (w 0x3410740c5800e 0x36600683d281a3 0xe42073c00d13d5 0x344cd40eb801a)) (q (w 0x40600684a081fb 0x2d9a086c00d0a89 0x344f04113801a 0x4a600684ee8247) (w 0xcca095c00d02bd 0x340784131801a 0x246006809081e3 0x30a006c00d0115))))) (q (q (q (q (w 0x24743e2408b8832 0x102417a84728267 0x4cc06184a708b6 0x1cd4003808b0ffa) (w 0x30e3db87c28117 0x48a099c91d0fc1 0x27f4278813b8ade 0x22c09fc6370b9a)) (q (w 0x50e091812a8283 0x11740a080b90e7d 0xfa406241418116 0x4b422440c58e66) (w 0x173400585f30c6e 0xfec1d6414582ce 0x3140a28737028f 0x117c21a814117da))) (q (q (w 0x4fc09940c58116 0x314099c72b0f76 0x22c22f845d000e 0x30e37980c2818b) (w 0x18dc2e685211a65 0x51622e80c30283 0x30e20a4c7b70e7d 0x1a432286670216)) (q (w 0x36c07181b311e2 0x2fb439b80e38662 0x1cfc0a481390e5a 0x2c22e8435028a) (w 0x117422f80c50266 0x177a062c08b000e 0x173431b810b87f6 0x8b2099c0c50116)))) (q (q (q (w 0x2d4c37580f381e6 0x2e42e6873f00ba 0x2e604580c50266 0x2d4c098822d0de9) (w 0xa54098c5cd00ba 0x1cdc04580c507f6 0x220205cc0b90266 0x2d3c07541458b9a)) (q (w 0x8b4540801500ba 0x51407d811d01aa 0x5606180770b9a 0x1762e688f715b1) (w 0x3541168b530079 0x1dc02e80fb023a 0x373c409403d8186 0x353406a842f0672))) (q (q (w 0x102403b800b186e 0x5600a803d0e7e 0x724279403d8262 0x4e421a80e280bb) (w 0x17439b800b0e5a 0x54399803d0e4e 0x31404580070172 0x62c1fd8b48802b)) (q (w 0xf604580c5002a 0x1eea02ec91d0f79 0xfec5a480b9923a 0x1cac31d810a8187) (w 0x1e1401e85cd0186 0x31404580070266 0x3140c5403d802a 0x4fc3c280b9002a)))))) (q (q (q (q (q (w 0x5404580070e56 0x18ec0e48854800f 0x1e045803d000e 0xb9a00ac0350e81) (w 0x15441924035806a 0x4140b68ae91346 0x1ff417a891115ce 0x1fe43f887b102fa)) (q (w 0x1c3e9873502da 0x1edc355854c807b 0x1ec440b83530972 0x4143f48ce90fe2) (w 0x1c21c87d30e6a 0x1fa4054803d0ff2 0x1fe43f887b1007a 0x46a01ec73502da))) (q (q (w 0x13d404c408b9b02 0x2e60c685610133 0xdec1c380670115 0xd4c0b68ae71346) (w 0x26bc6c089068117 0x2b9c25d8c15070e 0x21ec59e40c382da 0x1ec401a8741077e)) (q (w 0xd617a87df0fe2 0xd2062c6cd1b2d 0x46c06280d50db2 0x1c3e982f5020a) (w 0x35a40dc40358fe2 0x1ec408d80dd01ae 0x1c3e981050fe2 0x8844b940c585ea)))) (q (q (q (w 0xf641b284cf0616 0x542c2809f12f6 0x5a438b81350dce 0x1fa42e787f9018a) (w 0x233c3ef84a702ea 0x1fa40be803d0ffa 0x31600387d30e6a 0x44c08b88cf1069)) (q (w 0x12943a281230c62 0xd407640e38c72 0xd600387d3020a 0x12fc36386cf124d) (w 0x3ae1ae82f510f6 0x139c00a83bf01da 0xd40b48717026a 0x129c3fc81050f62))) (q (q (w 0x1c3e987fd02ea 0x31407188cf0fbe 0x5601e87df0e6a 0x1cd40038b130fa5) (w 0x22fa00ac0150f8a 0x168c2d082010af2 0xf60b58cf0806b 0x31619d8c151701)) (q (w 0xf4401f834507ed 0x9cc12780890336 0x2263c78084807f 0x2b82071c53b1879) (w 0xb6c3ea40ed861a 0x44e25980228217 0xc8208ec00b0fd6 0x3b641f82eb01da))))) (q (q (q (q (w 0x26a089c1130029 0x9c401c86310762 0xc2c0738123099e 0x10c2073c173119e) (w 0x11ec07b832d0756 0x2340e2827307a2 0x4b42de85fb01ce 0x95a073c173119e)) (q (w 0x9c401c809b0762 0x5cc091847701a2 0x26e0b984a3012e 0x10cc01b803f00f9) (w 0x5cc57d86eb0222 0x2b423b4037865a 0x7c411285490616 0x175c2ed830d03de))) (q (q (w 0xcb426780371832 0x1c640b980e70136 0x6b40308073119e 0xd4c005896d06f6) (w 0x4742e483e90a66 0x44c3c280070216 0x44c3c28c49002a 0x44c39b4037802a)) (q (w 0xc1441f4037806e 0xdc00a84b302da 0xfc43787ea807f 0x1c00a810b0016) (w 0x2c167403f806e 0xfc00a80070216 0x2c396403f806e 0x9da03ec01500e7)))) (q (q (q (w 0x2c64037857b1316 0x9a408480e3020e 0x27bc04dcc390272 0x42c355807d0a6a) (w 0x1cac01b8269002a 0x2b8201bc007007e 0x172431b84f10276 0x42c35580370f8e)) (q (w 0x1fea01bc007002a 0x12cc3ee816d01da 0x1aac01b87c30ff6 0x1ccc00380150216) (w 0x12b40114037806e 0x6e00a80370036 0x5b43e6879b0151 0x1c00d800b0f96))) (q (q (w 0xbd46cb4037802a 0x1e8c3f18ae90d62 0x5b400d80150016 0xfe01b84bb0972) (w 0x22c07f81030185 0xfa45748ca9156e 0xfc0b6801b0a66 0xde0b688d9006e)) (q (w 0x3ac60c85791751 0x14cc1a9879f007f 0x1f2400d800b0fae 0x22e00a8037000e) (w 0xfe2998353007d 0x1f5c1a9808b11f1 0xdc00387c90016 0x14744994037802a))))))) (q (q (q (q (q (q (w 0x37406b89050186 0x207c4b38aaf1222 0x6c0b682f504f6 0x5400587e70fda) (w 0x23e43d680070fa2 0x5400587e7138a 0xdc3ee80070fa2 0x2a62b18ce48117)) (q (w 0xbd40b283531539 0x105c056c13907d2 0x540398ca90a66 0x22c00387290e56) (w 0xd6434740c38036 0x4e4068c9a50d46 0xfa464583530e5e 0x23c39688b9091a))) (q (q (w 0x1ca406184170016 0x5400d80070e56 0x2a454e40c38116 0xd2054c35307d2) (w 0x22e4246835307d2 0xfa409c80a91916 0x30c399403584d2 0x2e7c00a408b8116)) (q (w 0x51c3de408b8116 0x6c04580150016 0x2b2054c0370e56 0x123406840ad8a66) (w 0x4e405688b91916 0x2b61f483530a66 0x21f45d0849313ad 0xcec25c84bb070e)))) (q (q (q (w 0xffc2458cf10ffe 0xd4c1f48ca9015a 0x1cac00d81390a66 0x2a400380370e52) (w 0x2684062838e8153 0x1ef44e1833101ca 0x4e404585ff0156 0x2c65480070e52)) (q (w 0x26a055c01b002a 0x1ca4055801b1952 0x10c697409b800e 0x275c06d84b9007a) (w 0x122c19887ff1002 0x1c394809b07fe 0xf6055801b1952 0x2a2010c021121d))) (q (q (w 0xde01b872b007a 0x2e843708bbf0005 0xbd41ff827b1806 0x1eb400587e70662) (w 0x1c3e887c30142 0x6c2ff87dd002a 0x112001c0370116 0xc00a85c90c76)) (q (w 0x6c17a896b0e16 0xde00387290116 0x1e5c262803f0ead 0x22c00a800b0f7a) (w 0x240c01b801b0006 0x22c393403d8036 0x4407b403f807a 0x338427583bf1536))))) (q (q (q (q (w 0x2a0c67840118902 0x172400583fb0022 0x18ec49389a103ce 0xffc601813902ea) (w 0x1cc1ff827b199a 0xc01b803d007e 0xe52008c0150036 0x12043858037826a)) (q (w 0x247403f863b03ce 0x22c00a80070f72 0x1c3a01ec0030036 0x120431d81e7006e) (w 0x2c3de805d00fe 0xc045803d1b0e 0xe00a80110036 0x41c010403780fa))) (q (q (w 0x9a44f78c3913be 0x2c61b82f507fe 0x1c39480370e4e 0x6c04580110006) (w 0x240c00d4003802a 0x1e001808b0f86 0x1cca008c07501c5 0x2382001c003000e)) (q (w 0x19c1bd40079b12 0x2ca200dc357002b 0x236446f86bb01c2 0x1dc09c854314a2) (w 0x860b6800311ea 0xfa45868967014d 0x1421d85cf0be6 0xc29e802f003e)))) (q (q (q (w 0x13400a403782da 0x35c15f8233004a 0x9ec0178d55020a 0x14f400280370faa) (w 0x256400183e9161a 0x32a00ac0030a7a 0xc2ff853d161a 0x5b40974015802a)) (q (w 0x37406b823917de 0x35540828c19057e 0x543d687d104f6 0x1faa00ac003000a) (w 0x19f446f40258876 0x22ac19c816d14a2 0x142338001005f 0x542a180770baa))) (q (q (w 0x35c59b40378006 0x29443988d4b0f22 0x5b401ec1391b36 0xdc3e881cf0ff6) (w 0x1400a854312b2 0xc5c42840158006 0x17cc069846f05d6 0x2c3400287d5003e)) (q (w 0xc29b83e90036 0xd6465180ce803f 0xfa4586853706a6 0x105c00f800311be) (w 0x5429b89590002 0x1fea00fc16d0006 0x400f87d1012a 0x1be200fc003000a)))))) (q (q (q (q (q (w 0x81c61985ad0c0e 0x121441e85791586 0x256439888d911be 0xc29b83e90036) (w 0x6e3e8879b02da 0xc29b8b0d0aa5 0x23246f6403786a6 0x2b9c35986a505c2)) (q (w 0xc29b873105ca 0xdc3d6816d06a6 0x105c002801f0036 0x5429b89590002) (w 0x843e8401b8006 0x76200fc003000a 0x400f809506a6 0x7e001853712b2))) (q (q (w 0x14dc03b802f0fa1 0x132c02940218006 0xd4c01e86b907c6 0x6c09c801f0042) (w 0x400a853712b2 0xc2ea800508ce 0x1f243cf8a14802b 0x2cf200dc003000a)) (q (w 0x110c1ef83e5080a 0x8e4026837b1116 0x306406b811911f6 0xc29e8d55020a) (w 0x1f643ee801b003f 0xc00287c90f3e 0xf7c35c401b802a 0xec00d4021869e)))) (q (q (q (w 0x1426b87e10fb2 0xe7a00dc003002a 0x205c19b8ac3080a 0x14f408280651116) (w 0x6c017c3530006 0x143e484d70fc2 0xc3ee87d90f3e 0x105c0924015802a)) (q (w 0x105c0d5872b0e5e 0xc00287290002 0x1214105401b802a 0x4e4038801a806f) (w 0x6ac39587330e5e 0x143948001082e 0xea00ac003002a 0x6e00180050f9a))) (q (q (w 0xee06b80dd0429 0x18041e284410b45 0xec035831b0bd6 0x33462583110ebe) (w 0x374001853d04f6 0x1f3420b84c505ea 0xc00080050f36 0x350c43b401b8036)) (q (w 0x249c00180050faa 0xee00a80030002 0x18e46b7813518a5 0x1584184870b02f2) (w 0x1429e87d516fa 0x401d801b0006 0x355400dc0150006 0xf600d87610077))))) (q (q (q (q (w 0x15540828b21005d 0xde2017c00306a6 0xfe45286b30d82 0xc29e804b0326) (w 0x1166b38aee8087 0x18a00fc01f1429 0xfc2f683e50ac6 0x1dc29e804b0086)) (q (w 0xba010c0030042 0x14f41cc402f898a 0x6c00a803d0006 0x91c262801e807b) (w 0x243a01fc00308f2 0x9a45ab8293031e 0xfc06b80dd048e 0x54001801b007a))) (q (q (w 0x6c29e80150732 0x2e414d403d8006 0x32a400f403f9236 0x5401d8045098a) (w 0xf4001801b0a7a 0x16c454c8180803f 0x17ac202887b087e 0x2d5c14982910042)) (q (w 0x35c06e80030272 0x7c654876104d2 0x5200fc03d0036 0x7c01e801b005e) (w 0x7e05786ea8037 0x1f9a010c0050005 0xdb43fd82f5007e 0x179c04c402f8006)))) (q (q (q (w 0x1f9c625818d02ea 0x1f0c253836d0ff6 0xc16e802f01aa 0x5400d80210fa2) (w 0xdbc37081f4805f 0x1d840dd81271b02 0x1f441b687fb005e 0x1fb43d680030042)) (q (w 0x143e840218036 0xcf400d8003005f 0x8429b8015098a 0x14394401b8006) (w 0xee001801b0043 0x15d410880bf02f5 0x140c2b083b5197a 0x9c27a83e70132))) (q (q (w 0x249c6258093031a 0x1cb4397813904f6 0xec285873705ea 0xbd402340278036) (w 0x54262827b0f9e 0xd4c460872f0272 0x9c39983c30356 0x9e00d803b0006)) (q (w 0x4e400182930055 0x275433a84cc8057 0x17541268ab3111a 0x1cbc39988c1098a) (w 0xec2858737004e 0x5600d8003002a 0xc01d83c30355 0xf600a801b0e66)))))))) (q (q (q (q (q (q (q (w 0x3243ff802b1761 0x2e4c2bc85a50b56 0x6cc24e8a030602 0x4e413d8c270376) (w 0x1424013872f1182 0x6c39983c3007a 0x5401d83530006 0x5600287cc8007)) (q (w 0x1f2200dc0050fa9 0x2d843754027800a 0xae2048d651be6 0x371201dc2711255) (w 0x3a407b403d891a 0x1bc46b2403f859a 0x212c0b882c48087 0xd4c4ff83111752))) (q (q (w 0x11608289a30a6e 0x18fc3fd853119bd 0x1cdc00d84c50baa 0x46c02b895a808f) (w 0xed42338b450f6e 0x13d41f380990a36 0x17540d08047004a 0x1fec21a816d098a)) (q (w 0xc39b801b020a 0x6c39b816d0eb2 0x1f8415287d48037 0xcf2023c0030036) (w 0x144007404b8a62 0x3bc260804d8382 0xed42ba8b450446 0xf9c04c85cf0a36)))) (q (q (q (w 0x1fec025802509ea 0x10d400d87370342 0x362028c003008e 0x3542f782b3041a) (w 0x944d68761031a 0x1fec134853f0096 0x6c2ea805103da 0xc39b8047086a)) (q (w 0x6c04a80208037 0xc1c10d84248043 0x1314233800301ea 0x1c2a023c5d5004b) (w 0x28244b580f708fa 0x21dc31c811705d6 0x68402387c904ba 0x6c00180950fa2))) (q (q (w 0x102010c0050042 0x16e401540418006 0x12cc07a85f50562 0xae00180ef1186) (w 0x7e2048349003d 0x6e01080410035 0xeca010c4270dd5 0x2092020c003005a)) (q (w 0x1e1439b840902da 0x1ff422e85cd0082 0x68401540478036 0x11c18380470006) (w 0xa4023402b8006 0xaca015c0030056 0x1092025c00318f6 0x11c204802b08ba))))) (q (q (q (q (w 0x1ff4012802b8006 0x96001801b0342 0x1ff401281dd0fbd 0x1ff2012c0030036) (w 0xc00d80250052 0x6b403081ee8037 0x14cc1a9896d06f6 0x2c3f587fb07d2)) (q (w 0xfec01681a10f0a 0x1cdc015810b0006 0x12a408540258036 0x6c00587370056) (w 0x18dc2484025804a 0x6e00180250036 0x1f5a012c4110a01 0xc342144029854a))) (q (q (w 0x11e00182048057 0x14600181a90da5 0xf9c04c80a30a05 0xc0d0801b0bfe) (w 0x161c18a862c80a7 0x359431080d912ca 0xfe00188cf007e 0x1ac403784cd0111)) (q (w 0x4e460288ab0d66 0x1761a984e880af 0x18e03a826701c5 0x160a032ca8700bd) (w 0x1ac437685a114da 0x336c172848d090a 0x9a42a0813902de 0x1cc467f406b87d2)))) (q (q (q (w 0x2d742268cdb1a1a 0x1cac397813906a6 0xf540b9811480e3 0x7f437d813d0aea) (w 0xf9c04c85cf0b0a 0x1c4396821909ea 0x1ccc460863f07d2 0x3d446782e7174e)) (q (w 0x6c0d085ff082e 0x14394872b08ce 0x3082038c0030e6a 0x15ec2b2820105de) (w 0x2c9418480c7063e 0xea039c3ed04da 0x129c00b8129026e 0xee001817701ea))) (q (q (w 0x1cc37d8b5d07b6 0x1ca4397841706a6 0x1ce4608733000a 0x1bec0e0807b001d) (w 0x3bc18482230982 0x146c2b083b50aea 0x13d41f3809900a6 0x1ccc46080730e5a)) (q (w 0xc00d81a10bfe 0x1e1a9800680e7 0x1c639a807300e1 0xfc03783bf1149) (w 0x3d40b9861f00ae 0x339431f85770ac6 0x4e42ff826916b6 0x1bec1f48263006e)))))) (q (q (q (q (q (w 0x1cb42e784f513aa 0x1cac2a18733006a 0x1cd4002872900e2 0xc20b801b0e5e) (w 0x23f405d8932806b 0x15ec2d28269061e 0x17424e8a030852 0x1cbc09c850906a6)) (q (w 0xde00287290a86 0xe5c088805b0025 0xc5404e820d02c6 0x3d425380170252) (w 0x7b4009c00302ee 0x1cd400280370e5a 0x1bec01b872d09ea 0xd42a1873313aa))) (q (q (w 0x1600d873500e2 0x14c28d80ef003d 0x236200fc4f507ce 0x4e40b687b701f2) (w 0xd600180150a7a 0x10cc41e83bf0085 0x1cc4240848508ce 0x5b43db803511b2)) (q (w 0xbc00a802701ea 0xc00d80050272 0x101c66686b2802b 0x19c0a8869f0456) (w 0x1cc4172811f1b76 0x4e4022816d15fa 0x6c001810502e2 0x1f740028015082e)))) (q (q (q (w 0x1ac43718d96806b 0x101c666834107c2 0x36ec623869f0506 0x2bf45bf8ae9023e) (w 0x4140b8813902da 0x161436240378006 0xda01fc4f507ce 0x1400a801b082e)) (q (w 0xfc3eb4037806a 0x1bc417380f7067a 0xc29e810501ea 0x10d423385ff0c7e) (w 0xdc002801b002a 0x11ec3754015806a 0xc15287d0806b 0x14dc19e4037802a))) (q (q (w 0x3bc1118034807f 0x146c1da83a90aea 0xf9c04c82a700a6 0xfc0bb87e709ea) (w 0x6842ff8cfb0e2a 0xc00d8105098a 0xd600a8005006e 0x1c2c01bc1350075)) (q (w 0x129c0ba8081119e 0x3442021c003054a 0x17fc27a809900a6 0xc07a81a10036) (w 0x1c3c4678036808b 0x33ec2538175008a 0x1314021803f020a 0x560028015006a))))) (q (q (q (q (w 0x5cc2a540358ff2 0x642df80b50be2 0x1407d86a1069a 0x174400d85ff0c7e) (w 0x5401a843901ea 0x3040b140378006 0x1ecc0b98a2b012e 0x35d434f806d017a)) (q (w 0x46c6dd806100ce 0xdc09c8417023e 0x543ef800502da 0x68400f40378006) (w 0x1f4c15280370006 0x1fa200fc003002a 0x1eca003c439000e 0x15d40778223009a))) (q (q (w 0x173c029851b076a 0x13d41f38099054e 0x17fc01a863f000e 0x7c08281a10036) (w 0x1e0018015000a 0x152c01acccb0075 0x141a98007119e 0x1fa43fc8439003e)) (q (w 0x1b540074037802a 0x3bc11184c10382 0x14c28d83b50aea 0xdc27a83e70132) (w 0x4140d0801b0bfe 0x3e001801f000a 0x5a438b88cf0069 0x1c0028015001e)))) (q (q (q (w 0x3e01487ca800f 0xbac07a8a310565 0xbc134853f064a 0x227400740158006) (w 0xc134800500ee 0xa94009870a801f 0x3c27a80270006 0xbc00a816902da)) (q (w 0x3e002800703da 0x1f743f384f50025 0x5b40b484350e2a 0xc200acd870eb2) (w 0x1d640b680150c0a 0x4e400d81ed001e 0x362007c007000a 0x30bc3f4804b0a4a))) (q (q (w 0x3d403b826903da 0x1fe40038541000a 0x1f4c001800f054a 0x4a438b4015801e) (w 0x1edc03585250902 0x1fa43fc84c50fe2 0x5400d80031b0e 0x3d40078007000a)) (q (w 0x4c67e401f8006 0x1fa4082843503da 0x13d400f87df1b0e 0x1400a8d870fd2) (w 0x82002c00f000e 0xc00280f316a6 0x105c5f68729000f 0x1174003400f800a))))))) (q (q (q (q (q (q (w 0x3d41574007800a 0x140d0802d0082 0x23cc3e840138006 0x1f2c00980158366) (w 0x14005800f000e 0xd0c5a28500803f 0x6c2ff869d082a 0x860fd80f50006)) (q (w 0x7c0d0802d07f6 0x1f2c00a8003000a 0x3c002800b000e 0x4c0d08020800f) (w 0xc002802d07f6 0x2cc0528064801f 0x5cc005807907a2 0x1443758013813e))) (q (q (w 0x1bec478804700c2 0xb9c37880f70e66 0x18c26281b301ea 0x3c61b86df01f6) (w 0xc00380050016 0x1cac5cf8004802b 0x14005872d002a 0xe6c00980f6802b)) (q (w 0x1bac01e88b9182a 0x194407a88cf008e 0x1bc2bc80510f1e 0x9a44788b1900c2) (w 0x3ec08481070e66 0x6cc03186df0df6 0x1cbc396872b0a76 0x4e400d801508c2)))) (q (q (q (w 0x3c002800b000e 0x1b8c19240138006 0x361c0094015807a 0x5200fc00f000e) (w 0x1edc4d181d5035e 0x4e40b68c3700ee 0x149c0038013020a 0x1f9c00782690baa)) (q (w 0x6c002800b003e 0x1c5cf87d6800f 0x16002800b003e 0x1e00280010e69) (w 0x92007c0050001 0x6840f982210452 0x41c0b540138006 0x33c425d84b900d2))) (q (q (w 0xffc3ff80e30dbe 0x562a086ab0916 0x289a00dc00f0ff1 0x48c08080f70b16) (w 0x15b400185f31186 0x1f4c2408dc30ade 0xc1c00287c50d56 0x6c3db80030ffa)) (q (w 0x1f1200fc00f000e 0x6c00f800515f2 0xaca00dc007001e 0x4343fd401f830e) (w 0xc0c52c40218006 0x35415984150d3a 0x9c408040258006 0x1c5403081f30026))))) (q (q (q (q (w 0xfec012865f0242 0x5b42ff81a1005a 0xc00d87330042 0x29440198bc88027) (w 0x5b40098c370366 0x6c399800b0fce 0x1c9a009c0030272 0x1400f4021800a)) (q (w 0x2314011401f8006 0x6c39b83e90047 0x237c00940258026 0x9601080250916) (w 0x68401683fb003d 0x504394401f8006 0x8400d87370d56 0x109c09b81f28053))) (q (q (w 0x179406c846304e2 0xb41fd801f098e 0xc600180050342 0x3dc2e088830f55) (w 0x43c5a78b0700f2 0x204c12981288067 0x21c1a3801d096e 0x167c37581a90f4e)) (q (w 0xb4c21380050066 0x18447840338006 0x62019c4c50066 0x71c484805f0b76) (w 0x43c2f88a2d034e 0xc245801b0016 0x6a404187a6806b 0x1401a859f0dd6)))) (q (q (q (w 0x109c2ff8167098a 0x2c01985db0006 0x112401885ff02ce 0xce262801b0026) (w 0xd65a78b65093d 0x1bac00e809108a1 0x8dc091808d006a 0x2c01985dd0bb2)) (q (w 0x109c22481670036 0x6fa00ec003098a 0x2cc18a8523133a 0x242c03c81630162) (w 0xc002810f012e 0x6a407882c28067 0xcc2cf86eb001a 0x48a006c003084e))) (q (q (w 0x1704059885f0b1e 0x25c03c82ff01ee 0x240878b4f160e 0xc00582d3000a) (w 0x11fc07883768067 0x2c01986eb0352 0x62019c003084e 0x71c155805f0b7e)) (q (w 0x17c451681a70606 0xc00d800b021e 0x3c42f7849e8033 0x642cf86eb0352) (w 0x7400680330bae 0x17242138b3500c2 0x9a40d980150e52 0x1cbc39684490062)))))) (q (q (q (q (q (w 0x940b380290bfe 0x4c00d800b098a 0x1c22006c0030042 0x7c175803112d6) (w 0x340098005098a 0x25ac38c40158036 0x7c18382eb0062 0x1b9200cc003098a)) (q (w 0x131400c803106b6 0x5400d800d0026 0x2c61b898e802b 0x6c00a81b304d2) (w 0x1faa00ac00d0026 0x1ef41f48af90046 0x6c0058005002a 0x36009800d02da))) (q (q (w 0x1f12009c003084d 0xc1814015801e 0x6e00182aa8033 0xaca00ec0030715) (w 0xc0d340218006 0x9600181a88047 0x11fa014c00301b1 0xc08040338006)) (q (w 0x5e0018016806b 0xb201bc0030b3d 0xc0d0402d8006 0xe00180b48077) (w 0x1f72013c0270fbd 0x1714057403d801a 0x86010801b006e 0x18ec22f84dd0541)))) (q (q (q (w 0xbc3fc80378d16 0x1f9a017c03d086a 0xb743fc800b19ea 0xbc3e880050f86) (w 0x1f4a017c733007a 0xe401a403d8856 0x4dc09a8079038a 0x5544a2403982ea)) (q (w 0xe40e28a2b006a 0x5d40098137026a 0x2ef438b4013816e 0x240410e40398026) (w 0x1c5c0b48039061a 0x4e0ba80131aea 0x140c6db83b50091 0x4c27a83e70a02))) (q (q (w 0x1c3e9803b005e 0x4e006800f004e 0xc0da82791165 0xed41a585750012) (w 0xf9c28089690a06 0xca401d876d09ea 0x439a8105086a 0xe0098005002a)) (q (w 0xfec0068a390e55 0x25ac3864013805a 0xbac018800d005e 0x28e40018013003e) (w 0xe00183fb005a 0x50a009cc290109 0x1f7a00ac023004a 0x2644003401f8002))))) (q (q (q (q (w 0x1fa40d9802f0a82 0xca012c003001e 0xc54106812b0b7e 0x82013c0290032) (w 0xd200ac027002a 0xcc00e85bf041a 0x940f680151456 0x7c007800302ea)) (q (w 0x3f2007c005001a 0x11dc1a581f7064e 0x16c02c804f1a3e 0xbe408880550012) (w 0x5d400b84f5000a 0x1ebc00d40099bb2 0xc3409180230032 0x119467d84450012))) (q (q (w 0x1f4c082800303da 0x3c0008025000e 0x6002800d003e 0x40058c2b0fad) (w 0xbc00682690e56 0x401b80078006 0xa8401585928013 0x1bec0bb813509d6)) (q (w 0x1b7c07d82690022 0x79c396808f06a6 0x3439587290c76 0x40058003005e) (w 0xc617800f8012 0x37c0094011805e 0x4e08287e30ec2 0x2c943878135154d)))) (q (q (w 0x5840b18111009e 0x18c42bb82550cca 0x1ef40098175061a 0xf5c3c28011007a) (w 0x242ea800d000a 0x172461b81e7001e 0x2c00180070c76 0x2f0002)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h27 h28 h32 h36 h44 h58 h59 h64 h76 h78 h79 h91 h96 h100 h111 h114 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596664 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1062 85),(R u57 Z2070 57),Z3166⟩,⟨Z247,(R u57 (R u27 Z1248 27) 57),Z2329,Z3496⟩,⟨(R u27 Z520 27),(R u78 Z1536 78),(R (R u114 Z2589 114) u122 122),Z3900⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1875 37),(R Z2830 u63 63),Z4036⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1104 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u127 Z3239 127)⟩,⟨(R u79 Z343 79),Z1317,(R u78 Z2365 78),Z3613⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2632,(R Z3923 u76 76)⟩,⟨(R u114 Z924 114),(R u37 Z1908 37),(R (R Z2884 u64 64) u184 184),Z4086⟩⟩,⟨⟨Z88,(R u21 Z1144 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317⟩,⟨(R u1 Z414 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2407 u15 15) u63 63),Z3746⟩,⟨(R u78 Z718 78),(R Z1737 u50 50),(R u36 Z2666 36),Z3990⟩,⟨Z972,(R u37 Z1959 37),(R u121 Z2942 121),Z4119⟩⟩,⟨⟨Z141,(R u32 Z1193 32),Z2261,Z3417⟩,⟨Z475,(R u85 Z1484 85),Z2479,Z3817⟩,⟨(R (R u79 Z774 79) u111 111),Z1808,Z2753,Z4011⟩,⟨Z1028,Z2019,(R Z3100 u122 122),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1068 85),(R u121 Z2093 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z285,(R u121 Z1280 121),Z2340,Z3505⟩,⟨(R u27 Z532 27),(R u78 Z1546 78),Z2594,Z3907⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),Z2851,Z4041⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1109 85),Z2161,(R u127 Z3252 127)⟩,⟨Z353,Z1328,Z2369,Z3641⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 (R u1 Z1666 1) 37),Z2642,(R Z3930 u76 76)⟩,⟨(R u114 Z929 114),(R u37 Z1915 37),(R u57 Z2925 57),Z4092⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1158 85),Z2204,Z3322⟩,⟨(R u65 Z434 65),(R (R (R Z1445 u76 76) u91 91) u96 96),Z2439,Z3753⟩,⟨(R u78 Z722 78),(R u114 Z1758 114),Z2682,Z3996⟩,⟨Z989,(R u37 Z1970 37),(R u127 (R u121 Z3026 121) 127),Z4124⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1200 32),(R (R Z2275 u76 76) u100 100),Z3427⟩,⟨(R Z484 u14 14),Z1496,(R Z2484 u111 111),Z3822⟩,⟨(R u32 Z794 32),(R Z1813 u100 100),(R Z2776 u50 50),Z4017⟩,⟨Z1036,(R u36 Z2028 36),Z3105,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,(R u121 Z2106 121),Z3192⟩,⟨(R u78 Z290 78),Z1296,(R Z2351 u14 14),Z3521⟩,⟨(R (R Z562 u76 76) u91 91),(R u32 (R u27 Z1558 27) 32),Z2613,Z3912⟩,⟨Z897,(R u101 Z1894 101),Z2863,(R Z4046 u120 120)⟩⟩,⟨⟨(R u65 Z64 65),Z1129,(R Z2168 u122 122),(R u127 (R Z3261 u111 111) 127)⟩,⟨Z400,(R Z1339 u122 122),(R u78 Z2373 78),Z3663⟩,⟨(R u78 Z698 78),(R u101 (R u65 Z1692 65) 101),Z2652,(R Z3935 u76 76)⟩,⟨(R u27 Z944 27),(R u101 Z1935 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4097⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1168 85),(R Z2218 u111 111),Z3327⟩,⟨(R u65 Z450 65),(R u21 Z1455 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u79 Z755 79),(R u36 Z1771 36),(R u37 (R u21 Z2710 21) 37),Z4000⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1988 101),(R u127 (R u121 Z3037 121) 127),(R Z4129 u120 120)⟩⟩,⟨⟨Z158,Z1214,(R u37 Z2285 37),Z3470⟩,⟨(R u78 Z502 78),Z1507,Z2488,Z3854⟩,⟨(R (R Z799 u14 14) u15 15),(R u36 Z1825 36),(R u114 Z2798 114),Z4024⟩,⟨Z1040,Z2035,(R Z3129 u63 63),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1081 21),Z2135,(R Z3206 u122 122)⟩,⟨Z332,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2358,Z3545⟩,⟨Z576,(R u32 Z1609 32),(R (R Z2619 u59 59) u179 179),Z3916⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R (R Z2880 u64 64) u184 184),Z4082⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1140 21),Z2185,(R u127 Z3293 127)⟩,⟨Z404,(R u27 Z1358 27),Z2383,Z3670⟩,⟨(R u78 Z705 78),Z1712,Z2656,Z3981⟩,⟨(R u27 Z956 27),(R u101 Z1939 101),(R u121 Z2938 121),Z4114⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R Z2222 u111 111),Z3372⟩,⟨Z463,(R Z1470 u157 157),Z2473,Z3810⟩,⟨(R u79 Z764 79),Z1782,(R u101 (R u85 Z2736 85) 101),Z4007⟩,⟨Z1017,(R Z2009 u111 111),Z3096,Z4135⟩⟩,⟨⟨Z162,Z1235,(R u101 Z2310 101),Z3489⟩,⟨(R Z509 u76 76),Z1518,(R u114 Z2579 114),Z3872⟩,⟨(R u78 Z818 78),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2812,Z4029⟩,⟨(R u21 Z1057 21),(R (R Z2062 u100 100) u120 120),(R u127 (R u121 Z3143 121) 127),(R Z4162 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1064 85),(R u57 Z2074 57),Z3167⟩,⟨(R (R Z271 u5 5) u14 14),(R u57 (R u27 Z1251 27) 57),Z2330,Z3498⟩,⟨Z521,(R u78 Z1543 78),(R (R u114 Z2591 114) u122 122),Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1879 37),(R Z2832 u63 63),Z4037⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1106 85),Z2152,(R u127 Z3241 127)⟩,⟨(R u79 Z344 79),Z1322,Z2366,Z3632⟩,⟨Z618,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2636,(R Z3926 u76 76)⟩,⟨(R u114 Z925 114),(R u37 Z1910 37),(R (R Z2885 u64 64) u184 184),Z4089⟩⟩,⟨⟨(R u1 Z90 1),(R Z1154 u151 151),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3318⟩,⟨(R u1 Z415 1),Z1435,(R (R Z2408 u15 15) u63 63),Z3747⟩,⟨(R u78 Z719 78),(R u114 Z1755 114),(R u36 Z2667 36),Z3991⟩,⟨Z981,(R u37 Z1960 37),(R u121 Z2943 121),(R Z4120 u120 120)⟩⟩,⟨⟨(R u36 Z148 36),Z1195,(R (R Z2271 u76 76) u100 100),Z3418⟩,⟨Z479,(R u85 Z1487 85),Z2480,Z3818⟩,⟨(R (R u79 Z775 79) u111 111),Z1809,Z2767,Z4012⟩,⟨Z1029,(R u36 Z2022 36),(R Z3101 u122 122),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1069 85),(R u121 Z2096 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z286,(R Z1282 u91 91),Z2341,Z3506⟩,⟨(R Z534 u15 15),(R Z1548 u96 96),Z2606,Z3908⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),(R u127 Z2852 127),Z4043⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1111 85),(R Z2164 u122 122),(R u127 (R Z3258 u111 111) 127)⟩,⟨(R Z379 u136 136),(R Z1336 u122 122),(R u78 Z2370 78),Z3644⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 (R u1 Z1672 1) 37),Z2644,(R Z3931 u76 76)⟩,⟨Z930,(R u101 Z1932 101),(R u57 Z2926 57),Z4093⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1159 85),Z2205,Z3323⟩,⟨(R u65 Z437 65),Z1447,Z2444,Z3754⟩,⟨(R u78 Z723 78),(R Z1760 u100 100),(R u114 Z2688 114),Z3997⟩,⟨Z990,(R u37 Z1972 37),(R u121 Z3027 121),Z4126⟩⟩,⟨⟨Z155,Z1201,Z2276,Z3428⟩,⟨(R u78 Z491 78),Z1500,(R Z2485 u111 111),Z3823⟩,⟨Z795,(R Z1814 u100 100),(R Z2778 u50 50),Z4020⟩,⟨Z1037,(R u36 Z2029 36),(R u57 Z3111 57),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1077 21),(R u121 Z2109 121),Z3198⟩,⟨(R u78 Z293 78),Z1305,(R Z2353 u14 14),Z3522⟩,⟨Z566,(R u127 (R u79 Z1595 79) 127),(R (R Z2615 u59 59) u179 179),Z3913⟩,⟨(R Z905 u50 50),(R u101 Z1895 101),Z2869,Z4047⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1130 21),(R Z2169 u122 122),(R u127 (R Z3262 u111 111) 127)⟩,⟨Z401,(R Z1340 u122 122),(R u78 Z2374 78),Z3665⟩,⟨(R u78 Z702 78),(R u101 (R u65 Z1698 65) 101),(R u36 Z2653 36),(R (R Z3936 u76 76) u120 120)⟩,⟨(R u27 Z945 27),(R u101 Z1936 101),(R u121 Z2935 121),Z4098⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),(R Z2219 u111 111),Z3328⟩,⟨Z455,(R u21 Z1456 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3769⟩,⟨(R u79 Z756 79),(R u36 Z1773 36),(R u37 (R u21 Z2716 21) 37),Z4003⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1996 101),(R u121 Z3039 121),Z4130⟩⟩,⟨⟨(R u36 Z159 36),Z1220,(R u37 Z2287 37),Z3471⟩,⟨(R u78 Z503 78),(R u32 Z1511 32),(R Z2511 u50 50),Z3866⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z1831 36),Z2799,Z4025⟩,⟨Z1041,Z2046,(R u127 (R u121 Z3132 121) 127),Z4157⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1083 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3207 u122 122)⟩,⟨Z333,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3546⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u32 Z1614 32),Z2625,(R Z3920 u76 76)⟩,⟨Z921,Z1905,(R (R Z2881 u64 64) u184 184),Z4083⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1141 21),Z2188,(R u127 Z3296 127)⟩,⟨Z405,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2387,Z3689⟩,⟨(R u78 Z706 78),(R u36 Z1723 36),(R u36 Z2657 36),Z3982⟩,⟨Z959,(R u101 Z1941 101),(R u121 Z2939 121),Z4115⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1187 32),Z2250,Z3378⟩,⟨Z469,(R u85 Z1475 85),Z2474,Z3811⟩,⟨(R u79 Z767 79),Z1784,(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨Z1020,Z2011,Z3097,Z4136⟩⟩,⟨⟨Z173,(R u57 (R u27 Z1239 27) 57),(R u101 Z2311 101),Z3491⟩,⟨Z512,(R Z1525 u14 14),(R u114 Z2580 114),(R Z3895 u76 76)⟩,⟨Z830,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2813,(R Z4030 u120 120)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2063 u100 100) u120 120),(R u127 (R u121 Z3144 121) 127),(R Z4163 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1065 85),(R u57 Z2076 57),Z3168⟩,⟨(R (R Z272 u5 5) u14 14),(R u121 Z1268 121),Z2332,Z3500⟩,⟨(R u27 Z522 27),Z1544,(R (R u114 Z2592 114) u122 122),Z3904⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1885 37),(R u127 Z2849 127),Z4039⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1107 85),Z2154,(R u127 Z3242 127)⟩,⟨(R u79 Z346 79),Z1325,Z2367,Z3635⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2639,(R Z3927 u76 76)⟩,⟨Z926,(R u37 Z1911 37),(R u57 Z2923 57),Z4090⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),Z2198,Z3319⟩,⟨(R u1 Z420 1),(R (R (R Z1441 u76 76) u91 91) u96 96),Z2435,Z3749⟩,⟨(R u78 Z720 78),Z1756,(R u114 Z2675 114),Z3992⟩,⟨(R Z983 u91 91),(R u37 Z1961 37),(R u121 Z2944 121),Z4121⟩⟩,⟨⟨Z149,(R u32 Z1197 32),(R (R Z2273 u76 76) u100 100),Z3420⟩,⟨(R Z480 u14 14),(R u85 Z1490 85),(R Z2482 u111 111),Z3820⟩,⟨(R (R u79 Z776 79) u111 111),Z1810,Z2768,Z4013⟩,⟨Z1033,(R u36 Z2023 36),(R Z3102 u122 122),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1073 85),(R u121 Z2100 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z287 78),Z1288,Z2343,Z3517⟩,⟨(R u79 Z551 79),Z1553,Z2607,Z3909⟩,⟨Z883,(R u101 Z1891 101),(R Z2855 u120 120),Z4044⟩⟩,⟨⟨(R Z61 u130 130),(R u85 Z1112 85),(R Z2166 u122 122),(R u127 Z3259 127)⟩,⟨Z382,(R Z1337 u122 122),(R u78 Z2371 78),Z3651⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 (R u1 Z1677 1) 37),Z2646,(R Z3933 u76 76)⟩,⟨Z936,(R u101 Z1933 101),(R u57 Z2927 57),(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1166 85),Z2211,Z3325⟩,⟨(R u65 Z446 65),(R u21 Z1449 21),Z2450,Z3755⟩,⟨(R u79 Z751 79),Z1765,(R (R Z2698 u100 100) u120 120),Z3998⟩,⟨Z992,(R u101 Z1985 101),(R u121 Z3028 121),Z4127⟩⟩,⟨⟨(R u36 Z156 36),(R u32 Z1202 32),(R u37 Z2278 37),Z3446⟩,⟨(R u78 Z492 78),(R u32 Z1501 32),(R Z2486 u111 111),Z3824⟩,⟨(R u32 Z796 32),(R u36 Z1819 36),(R u114 Z2796 114),Z4021⟩,⟨Z1038,(R u36 Z2030 36),(R u57 Z3112 57),(R Z4154 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1078 21),Z2112,Z3199⟩,⟨(R Z296 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2354 u14 14),Z3524⟩,⟨Z567,(R u127 (R u79 Z1599 79) 127),(R (R Z2616 u59 59) u179 179),(R Z3914 u120 120)⟩,⟨(R Z906 u50 50),(R u101 Z1896 101),Z2872,Z4048⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),Z2170,(R u127 (R Z3263 u111 111) 127)⟩,⟨Z402,(R u27 Z1352 27),(R u78 Z2375 78),Z3666⟩,⟨(R u78 Z703 78),(R u101 (R u65 Z1703 65) 101),Z2654,(R Z3937 u76 76)⟩,⟨Z946,(R u101 Z1937 101),(R u121 Z2936 121),Z4099⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1171 85),Z2220,Z3352⟩,⟨Z459,(R u21 Z1461 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3773⟩,⟨(R u79 Z761 79),(R u36 Z1774 36),(R u37 (R u21 Z2719 21) 37),Z4004⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1997 101),Z3052,Z4131⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1230 u96 96) u120 120),(R u37 Z2290 37),Z3473⟩,⟨(R u78 Z504 78),(R u32 Z1513 32),(R u121 (R u114 Z2516 114) 121),Z3868⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2803 u120 120),Z4027⟩,⟨(R u21 Z1046 21),Z2052,(R u121 Z3137 121),Z4158⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1085 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3209 u122 122)⟩,⟨(R u79 Z334 79),Z1315,Z2361,Z3551⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1620 32),Z2626,(R Z3921 u76 76)⟩,⟨(R u114 Z922 114),(R u37 Z1906 37),(R Z2882 u184 184),Z4084⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3302⟩,⟨Z406,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2403 u63 63),Z3742⟩,⟨(R u78 Z707 78),(R u36 Z1725 36),(R u36 Z2664 36),Z3983⟩,⟨Z968,Z1957,(R u121 Z2940 121),Z4117⟩⟩,⟨⟨(R u65 Z130 65),Z1189,Z2252,Z3412⟩,⟨Z473,(R u85 Z1481 85),Z2475,Z3813⟩,⟨(R (R u79 Z772 79) u111 111),Z1785,(R u101 (R u85 Z2745 85) 101),(R Z4009 u120 120)⟩,⟨Z1023,(R u36 Z2016 36),Z3098,(R Z4137 u120 120)⟩⟩,⟨⟨Z179,(R u57 Z1242 57),(R u101 Z2320 101),Z3493⟩,⟨(R u27 Z515 27),(R u78 Z1532 78),(R u114 Z2586 114),Z3898⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2816,Z4031⟩,⟨(R u85 Z1060 85),Z2064,(R u121 Z3150 121),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1066 85),(R u57 Z2080 57),Z3178⟩,⟨(R u78 Z284 78),(R u121 Z1271 121),Z2335,Z3501⟩,⟨(R u27 Z528 27),(R u78 Z1545 78),(R (R u114 Z2593 114) u122 122),Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R u127 Z2850 127),Z4040⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1108 85),Z2158,(R u127 Z3246 127)⟩,⟨(R Z349 u69 69),Z1326,(R u78 Z2368 78),Z3639⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1659,Z2641,(R Z3929 u76 76)⟩,⟨(R u114 Z927 114),(R u37 Z1913 37),(R u57 Z2924 57),Z4091⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1157 85),Z2200,Z3321⟩,⟨(R Z429 u137 137),(R (R (R Z1443 u76 76) u91 91) u96 96),Z2437,Z3752⟩,⟨(R u78 Z721 78),(R u114 Z1757 114),(R u114 Z2677 114),Z3995⟩,⟨(R Z984 u91 91),(R u37 Z1969 37),(R (R u121 Z2945 121) u122 122),Z4122⟩⟩,⟨⟨(R u36 Z150 36),(R u32 Z1199 32),(R (R Z2274 u76 76) u100 100),Z3424⟩,⟨(R Z481 u14 14),(R u85 Z1493 85),(R Z2483 u111 111),Z3821⟩,⟨Z777,Z1811,Z2773,Z4014⟩,⟨Z1035,Z2025,(R Z3104 u122 122),(R Z4150 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R Z1075 u69 69) 85),(R u121 Z2102 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z288 78),Z1293,Z2346,Z3519⟩,⟨(R u79 Z556 79),(R u32 (R u27 Z1554 27) 32),Z2610,Z3911⟩,⟨Z894,(R u101 Z1892 101),Z2862,Z4045⟩⟩,⟨⟨(R u65 Z63 65),Z1128,(R Z2167 u122 122),(R u127 (R Z3260 u111 111) 127)⟩,⟨Z386,(R Z1338 u122 122),Z2372,Z3661⟩,⟨(R u78 Z651 78),(R u37 (R u1 Z1678 1) 37),Z2647,(R Z3934 u76 76)⟩,⟨(R u27 Z941 27),(R u101 Z1934 101),(R u57 Z2928 57),(R Z4096 u120 120)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1167 85),(R Z2217 u111 111),Z3326⟩,⟨(R u65 Z449 65),(R u21 Z1452 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u79 Z753 79),(R u36 Z1770 36),Z2700,Z3999⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1987 101),(R u127 (R u121 Z3036 121) 127),Z4128⟩⟩,⟨⟨(R u36 Z157 36),Z1205,(R u37 Z2284 37),Z3449⟩,⟨Z495,(R u32 Z1504 32),Z2487,Z3825⟩,⟨(R u32 Z797 32),(R u36 Z1822 36),(R u114 Z2797 114),Z4023⟩,⟨Z1039,Z2031,(R u57 Z3124 57),(R Z4155 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1080 21),Z2117,(R Z3205 u122 122)⟩,⟨(R u79 Z331 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2356,Z3525⟩,⟨Z570,(R u32 Z1608 32),(R (R Z2618 u59 59) u179 179),Z3915⟩,⟨(R Z908 u50 50),(R u101 Z1898 101),Z2875,Z4081⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1133 21),Z2181,(R u127 Z3291 127)⟩,⟨Z403,(R u27 Z1355 27),Z2376,Z3668⟩,⟨(R u78 Z704 78),(R u101 (R u65 Z1704 65) 101),(R u36 Z2655 36),(R Z3938 u76 76)⟩,⟨(R u27 Z954 27),(R u101 Z1938 101),(R u121 Z2937 121),Z4100⟩⟩,⟨⟨(R u65 Z127 65),Z1180,(R Z2221 u111 111),Z3357⟩,⟨Z462,(R u21 Z1462 21),Z2472,Z3774⟩,⟨(R u79 Z762 79),(R u36 Z1775 36),(R u37 (R u21 Z2720 21) 37),Z4006⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z2000 101),Z3095,Z4134⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1232 u96 96) u120 120),(R Z2299 u173 173),Z3488⟩,⟨Z505,(R u32 Z1515 32),(R u114 Z2574 114),Z3871⟩,⟨(R u79 Z812 79),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2806,Z4028⟩,⟨(R u21 Z1050 21),(R (R Z2058 u100 100) u120 120),(R u121 Z3138 121),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1103 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3210 u122 122)⟩,⟨(R u79 Z335 79),Z1316,(R u78 Z2362 78),Z3602⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2630,(R Z3922 u76 76)⟩,⟨Z923,(R u37 Z1907 37),(R (R Z2883 u64 64) u184 184),Z4085⟩⟩,⟨⟨Z87,(R u21 Z1143 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u1 Z408 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2406 u15 15) u63 63),Z3745⟩,⟨(R u78 Z709 78),(R u36 Z1727 36),Z2665,Z3984⟩,⟨Z969,Z1958,(R u121 Z2941 121),Z4118⟩⟩,⟨⟨Z139,(R u32 Z1191 32),Z2255,Z3415⟩,⟨Z474,(R u85 Z1482 85),Z2478,Z3816⟩,⟨(R (R u79 Z773 79) u111 111),Z1791,(R u101 (R u85 Z2746 85) 101),(R Z4010 u120 120)⟩,⟨Z1026,(R u36 Z2017 36),(R Z3099 u122 122),Z4138⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u57 Z1245 57),(R Z2325 u111 111),Z3495⟩,⟨Z516,Z1533,(R (R u114 Z2588 114) u122 122),Z3899⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),(R Z2827 u63 63),Z4032⟩,⟨(R u85 Z1061 85),(R u57 Z2067 57),Z3158,(R u85 Z1061 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
