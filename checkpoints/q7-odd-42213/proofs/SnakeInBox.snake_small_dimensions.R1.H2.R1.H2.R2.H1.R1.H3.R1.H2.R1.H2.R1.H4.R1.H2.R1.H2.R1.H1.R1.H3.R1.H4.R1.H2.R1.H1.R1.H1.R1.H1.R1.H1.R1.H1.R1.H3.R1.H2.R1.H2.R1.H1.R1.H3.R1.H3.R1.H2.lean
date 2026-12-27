import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2695792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358553464916) (lf 57349) (lf 57349)) (lf 7449600047) (lf 123709085573265) (lf 2056371)) (node (lf 918828891648401540) (lf 30239992635415) (lf 8255168603) (lf 3195139)) (node (lf 14765490316) (lf 105015844192430) (lf 53332488618016) (lf 3277149)) (node (lf 26940786663461) (lf 745539) (lf 68726792429645) (lf 1925155))) (node (node (node (lf 873787397950718084) (lf 131956428636256) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695672361) (lf 14698586323) (lf 1153058410315055288)) (node (lf 97316511015049) (lf 12416639145) (lf 68725718556749) (lf 3162391)) (node (lf 811043) (lf 811075) (lf 827491) (lf 92368640737296)) (node (lf 128104984289445) (lf 6241755205) (lf 139104127393965) (lf 11275165736))) (node (node (node (lf 1543577607) (lf 138555109113976) (lf 1543577607) (lf 1543577607)) (lf 1080961229026328744) (lf 120960574963908) (lf 68727664902236)) (node (lf 46732801122309) (lf 12685107379) (lf 139103053717709) (lf 3260709)) (node (lf 99517413531813) (lf 117111747289221) (lf 1062975421309026468) (lf 11275583528)) (node (lf 1532077) (lf 6375989319) (lf 1974385) (lf 138550545711156))) (node (node (lf 2751602697) (lf 1482805) (lf 123709622509781) (lf 7449862207)) (node (lf 10671579283) (lf 16980091067) (lf 123710025162959) (lf 3178813)) (node (lf 3154452519) (lf 118211393151111) (lf 1925227) (lf 12080021539)) (node (lf 12685025453) (lf 1712209) (lf 9445818464107209818288) (lf 15033172035)))) (node (node (node (node (lf 548871) (lf 136353669906516) (lf 548871) (lf 548871)) (lf 12819226791) (lf 132505178579089) (lf 1126035161941164210)) (node (lf 96217938911367) (lf 30239925518358) (lf 14832853147) (lf 3293443)) (node (lf 122608365592719) (lf 4228259873) (lf 141302345490649) (lf 3318163)) (node (lf 26391030841380) (lf 1794253) (lf 110016382146554406048989228) (lf 16107462768))) (node (node (node (lf 4630585349) (lf 15772450916) (lf 4630585349) (lf 4630585349)) (lf 7583703081) (lf 14698569875) (lf 1024123)) (node (lf 936828446616682632) (lf 136901614280873) (lf 123709890978005) (lf 3293463)) (node (lf 1859747) (lf 1859779) (lf 55531981545509) (lf 13087408144)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 1957999) (lf 138549740404776))) (node (node (lf 4764917767) (lf 3959857203) (lf 52232641372183) (lf 68726725247036)) (node (lf 47832446984199) (lf 16845889723) (lf 9298167940976811344076) (lf 3227943)) (node (lf 125906229469349) (lf 954875284410613892) (lf 7382777926) (lf 1597598)) (node (lf 1925295) (lf 7449731087) (lf 62129789829168) (lf 117659958689846))) (node (node (lf 11342520455) (lf 32988906012708) (lf 15101272279) (lf 7382745150)) (node (lf 14698111123) (lf 1135011022429913260) (lf 122609976598687) (lf 3293509)) (node (lf 3691372583) (lf 4765294601) (lf 1007723) (lf 548899)) (node (lf 11611185293) (lf 62128917192783) (lf 1007699) (lf 876611)))) (node (node (node (node (lf 1204357) (lf 14362173526) (lf 1204357) (lf 1204357)) (lf 16040452239) (lf 1080978823360118928) (lf 2039929)) (node (lf 927837191354310790) (lf 9076653869361651925158) (lf 9224371956933029675162) (lf 3211529)) (node (lf 999903581552459918) (lf 4161241120) (lf 141302345441489) (lf 3342701)) (node (lf 97318121824421) (lf 1925327) (lf 132507057823949) (lf 98967321215016))) (node (node (node (lf 9463472261) (lf 16107044971) (lf 9463472261) (lf 9463472261)) (lf 97318524493969) (lf 51132995510293) (lf 1007675)) (node (lf 1204243) (lf 1531963) (lf 14832853205) (lf 3326235)) (node (lf 29139809902597) (lf 5167947781) (lf 55531914428452) (lf 125353990062096)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 7584211023) (lf 116560312827956))) (node (node (lf 11208351879) (lf 3959840787) (lf 51682885550102) (lf 1153060609606910172)) (node (lf 1507464) (lf 8389107771) (lf 53332690001999) (lf 3195179)) (node (lf 125905692565637) (lf 5839118407) (lf 136905372803301) (lf 15302115428)) (node (lf 1417261) (lf 14027448463) (lf 132507057856721) (lf 15772074038))) (node (node (lf 756683911430455428) (lf 101716973740197) (lf 16711885013) (lf 141304224686305)) (node (lf 12684845197) (lf 4228309039) (lf 53332690051153) (lf 3244363)) (node (lf 100617059377319) (lf 4698177544) (lf 2056427) (lf 14227767331)) (node (lf 15906218125) (lf 62128917192781) (lf 679987) (lf 16107044931)))) (node (node (node (node (lf 1335431) (lf 138552827412566) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 5704933395) (lf 141303956185273)) (node (lf 44533509398537) (lf 1107989974220161190) (lf 68725718605909) (lf 3227925)) (node (lf 1335331) (lf 1597507) (lf 1153045214564942032) (lf 3219847)) (node (lf 128104984289447) (lf 1679437) (lf 132507057627309) (lf 116559507521576))) (node (node (node (lf 13221601413) (lf 16912449643) (lf 13221601413) (lf 13221601413)) (lf 132503030833321) (lf 50583239688212) (lf 1135045110511911098)) (node (lf 3422740499) (lf 4228341811) (lf 15101305045) (lf 3293473)) (node (lf 55528894275589) (lf 55531042086981) (lf 130307497435301) (lf 136349106503696)) (node (lf 876603) (lf 1695823) (lf 7449731119) (lf 12080472116))) (node (node (lf 1122313) (lf 12148170899) (lf 1108007568621101266) (lf 1153060608667254972)) (node (lf 14497022088) (lf 8389107757) (lf 6376054863) (lf 3326251)) (node (lf 8412490009117514285188) (lf 5839052807) (lf 136355549880548) (lf 16644292728)) (node (lf 4094009381) (lf 16040845519) (lf 132506789224625) (lf 14227767363))) (node (node (lf 112711552868493) (lf 101167217918116) (lf 6376104027) (lf 141304157569248)) (node (lf 12617728140) (lf 4228309039) (lf 53332622934096) (lf 3178833)) (node (lf 819750800968704162) (lf 630851) (lf 62129722662957) (lf 15033172003)) (node (lf 7449485359) (lf 7583965201) (lf 2023635) (lf 16912449603))))) (node (node (node (node (node (lf 155653) (lf 14227955796) (lf 155653) (lf 155653)) (lf 11879702695) (lf 132505178595473) (lf 1859795)) (node (lf 87420906365063) (lf 34638307581975) (lf 4501428942933745877018) (lf 3227907)) (node (lf 105014032031887) (lf 105015844126878) (lf 123710025212121) (lf 3293533)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 68726792429613) (lf 1335403))) (node (node (node (lf 1089541) (lf 136354475212896) (lf 1089541) (lf 1089541)) (lf 3288702993) (lf 14295916691) (lf 1121531562716496056)) (node (lf 114908697059465) (lf 136901614297257) (lf 12839366271999406669900) (lf 3211543)) (node (lf 1351843) (lf 1614019) (lf 1876069) (lf 98965710602256)) (node (lf 128104447385737) (lf 7315497029) (lf 8855504637150434525356) (lf 15771959336))) (node (node (lf 2617319431) (lf 1080961229026328720) (lf 120960776315076) (lf 68727664902204)) (node (lf 1243022085866012676) (lf 12685107355) (lf 14832804045) (lf 3309861)) (node (lf 95119098552453) (lf 125907840311429) (lf 1062977070777794724) (lf 12080889908)) (node (lf 1925293) (lf 7449731143) (lf 62129856946257) (lf 12214362166))) (node (node (lf 9740061023700435124228) (lf 33538661834773) (lf 136903762043093) (lf 8188182622)) (node (lf 12550660251) (lf 12685058221) (lf 123710025162911) (lf 3350935)) (node (lf 30239321546759) (lf 963883583311200390) (lf 893035) (lf 12080930868)) (node (lf 11879686285) (lf 6510223439) (lf 9445818464106941382832) (lf 15033983072)))) (node (node (node (node (lf 548883) (lf 138552693194836) (lf 548883) (lf 548883)) (lf 11745419407) (lf 132506252353681) (lf 16712130775)) (node (lf 113810124955783) (lf 34088551759894) (lf 14967070931) (lf 3318163)) (node (lf 104464276209806) (lf 4094042145) (lf 123709890961617) (lf 3178861)) (node (lf 22542538801160) (lf 1925325) (lf 110016824881924623630434348) (lf 16644333688))) (node (node (node (lf 2483200005) (lf 131956697071716) (lf 2483200005) (lf 2483200005)) (lf 62125695639569) (lf 8043744303020015894674) (lf 8389615707)) (node (lf 936845489248256140) (lf 16711622837) (lf 139103322218715) (lf 3326231)) (node (lf 1351717) (lf 1613893) (lf 59930162274341) (lf 116557896908816)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 925807) (lf 100067638165556))) (node (node (lf 4765048839) (lf 3557187603) (lf 51682885648454) (lf 141304224653501)) (node (lf 1252030384766599174) (lf 9224227824150620029082) (lf 1826911) (lf 3309863)) (node (lf 125905424130181) (lf 1026932878448541828) (lf 7382777894) (lf 14228373588)) (node (lf 1532067) (lf 4058707078566841466894) (lf 62129789599792) (lf 123157516910646))) (node (node (lf 9731907717) (lf 32988906012692) (lf 16711885015) (lf 67077592039486)) (node (lf 102815008776339) (lf 1564735) (lf 1008928926708973774) (lf 3342661)) (node (lf 3154436103) (lf 5369282628) (lf 1941739) (lf 1597475)) (node (lf 15906218149) (lf 6510223437) (lf 1007667) (lf 1925187)))) (node (node (node (node (lf 1335429) (lf 15772336214) (lf 1335429) (lf 1335429)) (lf 8781505959783715618958) (lf 1728595) (lf 141303956299993)) (node (lf 1187857) (lf 1107989974287311026) (lf 1810525) (lf 3260681)) (node (lf 122058542669966) (lf 34088887386144) (lf 9445746397716005191888) (lf 3285391)) (node (lf 92919941079177) (lf 1794243) (lf 132507057823917) (lf 100066832859176))) (node (node (node (lf 11074084997) (lf 16108052592) (lf 11074084997) (lf 11074084997)) (lf 132503030849705) (lf 50583239802948) (lf 16980599003)) (node (lf 1543675923) (lf 4228358203) (lf 16980353243) (lf 3178785)) (node (lf 55528894308389) (lf 6778691653) (lf 59380406452260) (lf 9664552976)) (node (lf 8560118009301034107016) (lf 13758931085) (lf 7584210991) (lf 117659824472116))) (node (node (lf 13355835527) (lf 92484965266054652776169490) (lf 122610110881991) (lf 1153060609606910140)) (node (lf 1769608) (lf 68723570860085) (lf 6510338135) (lf 3244331)) (node (lf 125906229436549) (lf 647239) (lf 132506789388457) (lf 1294443)) (node (lf 3288703013) (lf 14966972615) (lf 141303419347121) (lf 131953610063926))) (node (node (lf 9731940485) (lf 103916265447589) (lf 16711950553) (lf 141303956250849)) (node (lf 14832328845) (lf 516151) (lf 53332690051105) (lf 3260747)) (node (lf 96218610196615) (lf 5369282568) (lf 1941613) (lf 14228414548)) (node (lf 1433647) (lf 53331750395921) (lf 67076786634802) (lf 16107724912)))) (node (node (node (node (lf 1597575) (lf 125359358771296) (lf 1597575) (lf 1597575)) (lf 3288719377) (lf 6107619411) (lf 141303956054201)) (node (lf 44533509529617) (lf 101717107974313) (lf 53332555767885) (lf 3277077)) (node (lf 303139) (lf 565315) (lf 1153045214564909264) (lf 10604380176)) (node (lf 128104447402121) (lf 5436448837) (lf 139104127590605) (lf 117659019165736))) (node (node (node (lf 13221798021) (lf 16913358972) (lf 13221798021) (lf 13221798021)) (lf 132503030833297) (lf 990910679573217476) (lf 2072701)) (node (lf 5570224147) (lf 8254906427) (lf 139103322218701) (lf 3326241)) (node (lf 88253503491431971867082756) (lf 55531042021381) (lf 1062977070778040516) (lf 138548129792016)) (node (lf 10994736881380318609442) (lf 5436465223) (lf 132507191861423) (lf 15772057652))) (node (node (lf 1140924423) (lf 12550856883) (lf 1108004270019068102) (lf 8255299679)) (node (lf 14497022088) (lf 68723570810925) (lf 12913153249393756520526) (lf 3178801)) (node (lf 1368103) (lf 581639) (lf 131957033566376) (lf 16912728188)) (node (lf 7315234853) (lf 14966972559) (lf 9445818464107210014928) (lf 14228676692))) (node (node (lf 11610988677) (lf 103366241173668) (lf 6241869907) (lf 141303889133792)) (node (lf 14765211788) (lf 105015911309471) (lf 53332622934048) (lf 3211601)) (node (lf 783718705347707014) (lf 745549) (lf 68727060930637) (lf 15033720928)) (node (lf 4228243495) (lf 62128917192721) (lf 2023603) (lf 16913031292))))) (node (node (node (node (node (lf 548869) (lf 15772319828) (lf 548869) (lf 548869)) (lf 12819243183) (lf 132506252353741) (lf 1859763)) (node (lf 96217938927759) (lf 34088551858214) (lf 14967087323) (lf 3252619)) (node (lf 122606218076303) (lf 4228358193) (lf 141302345490653) (lf 3342685)) (node (lf 26940786663433) (lf 1695949) (lf 110016824881924623630630988) (lf 1925283))) (node (node (node (lf 1409359877) (lf 138553498501216) (lf 1409359877) (lf 1409359877)) (lf 7583703085) (lf 14698602707) (lf 1153058409375531192)) (node (lf 114908697043081) (lf 16711622839) (lf 12839492374438441861196) (lf 3227927)) (node (lf 1368227) (lf 1630403) (lf 59930162520133) (lf 100065222246416)) (node (lf 101716705222793) (lf 7315628109) (lf 9298240007368015970476) (lf 131952670539816))) (node (node (lf 4764803079) (lf 1466419) (lf 1761367) (lf 68727664771132)) (node (lf 1243039678052057092) (lf 12819325107) (lf 16980353237) (lf 3326245)) (node (lf 125905692598437) (lf 125908377182341) (lf 7449894951) (lf 12215107638)) (node (lf 1433763) (lf 5302181903) (lf 62129856946225) (lf 13087719478))) (node (node (lf 9731907719) (lf 29140480991253) (lf 14564384981) (lf 8188182590)) (node (lf 14698143899) (lf 16980091061) (lf 123710025097375) (lf 3178821)) (node (lf 3691323431) (lf 113263053914246) (lf 909419) (lf 12214255651)) (node (lf 15906250925) (lf 7583965263) (lf 9445818463007429755056) (lf 15301640259)))) (node (node (node (node (lf 9518817198302440767492) (lf 123159664394326) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226767) (lf 1080987069898670284) (lf 16712130743)) (node (lf 113811198828687) (lf 105015777091751) (lf 14967070875) (lf 3326211)) (node (lf 122056462254222) (lf 34088887386144) (lf 141302345474265) (lf 3244397)) (node (lf 26391030841352) (lf 1695939) (lf 110016824868412175078228012) (lf 16912449571))) (node (node (node (lf 4630683653) (lf 136354743648356) (lf 4630683653) (lf 4630683653)) (lf 7583703057) (lf 1744981) (lf 8389615675)) (node (lf 936845489248256136) (lf 16711622825) (lf 15101305051) (lf 3244315)) (node (lf 29140078370853) (lf 5704884293) (lf 59380406698052) (lf 117657408552976)) (node (lf 8560081976655523119240) (lf 14027432077) (lf 7584211023) (lf 12080144436))) (node (node (lf 11208302727) (lf 3959873587) (lf 51682885648406) (lf 141304224522429)) (node (lf 1252047976952643590) (lf 1548349) (lf 53332690034775) (lf 3326247)) (node (lf 99517413499013) (lf 1026937276495052932) (lf 6577242150) (lf 14362591318)) (node (lf 1925307) (lf 14027448519) (lf 62129655382064) (lf 125356540198966))) (node (node (lf 11342520453) (lf 29140413874196) (lf 136904298930389) (lf 141304224751857)) (node (lf 120409073901723) (lf 4228341815) (lf 1008928926708908190) (lf 3162443)) (node (lf 3691307015) (lf 43985163288584) (lf 1958123) (lf 1335363)) (node (lf 12684992653) (lf 7583965261) (lf 811091) (lf 1597547)))) (node (node (node (node (lf 1597573) (lf 131955757547606) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 5839167571) (lf 136905775456441)) (node (lf 26940249612297) (lf 1107986675685277862) (lf 53332555817045) (lf 3293449)) (node (lf 6509830161) (lf 4161142816) (lf 1013431976714764496) (lf 3252619)) (node (lf 101716705222823) (lf 1925339) (lf 139104396091597) (lf 11274838056))) (node (node (node (lf 13221568645) (lf 16643981419) (lf 13221568645) (lf 13221568645)) (lf 132503030849681) (lf 50583239802900) (lf 16980598971)) (node (lf 3422724115) (lf 4094124083) (lf 123709890928845) (lf 3211553)) (node (lf 55528088969221) (lf 5704818693) (lf 130307766132933) (lf 15771762704)) (node (lf 385069) (lf 15906480269) (lf 909391) (lf 123157382692916))) (node (node (lf 13356032135) (lf 12282405043) (lf 9076798002144061571270) (lf 1153060609606779068)) (node (lf 1769656) (lf 4094074925) (lf 6510338127) (lf 3260715)) (node (lf 6641602578041397330052) (lf 5302181895) (lf 136904835899561) (lf 1925278)) (node (lf 4094042157) (lf 16040714439) (lf 141303419314385) (lf 136351656640566))) (node (node (lf 11611021453) (lf 846777897163571364) (lf 1117015867454570708) (lf 141304157634800)) (node (lf 14832607387) (lf 516143) (lf 53332689952801) (lf 3293515)) (node (lf 100616656707719) (lf 5369266184) (lf 68727060930661) (lf 14362001443)) (node (lf 3288719399) (lf 7584096337) (lf 2056439) (lf 16643981379)))) (node (node (node (node (lf 1335443) (lf 15033262176) (lf 1335443) (lf 1335443)) (lf 7583703087) (lf 5839151123) (lf 1153058410315186392)) (node (lf 2951695242168969052168) (lf 12416639157) (lf 68725987057749) (lf 3293461)) (node (lf 319523) (lf 581699) (lf 1153045214430691536) (lf 9663963152)) (node (lf 101716705222821) (lf 6241787981) (lf 139104127590573) (lf 123156577386536))) (node (node (node (lf 882795696314450053) (lf 136355548954736) (lf 882795696314450053) (lf 882795696314450053)) (lf 132503030800529) (lf 120960776315090) (lf 68727732019293)) (node (lf 115460667555987) (lf 4501284810151336230938) (lf 15101305037) (lf 3178789)) (node (lf 88255274378863047984037892) (lf 97926681115943859833552900) (lf 1062977070778040484) (lf 1294371)) (node (lf 1433773) (lf 6376005711) (lf 131957436268718) (lf 131953475846196))) (node (node (lf 2751537159) (lf 12282388627) (lf 1108007568621101254) (lf 8255299647)) (node (lf 155035032051730) (lf 11658900734477227950124) (lf 123710025195735) (lf 3227955)) (node (lf 30239724216359) (lf 5839118407) (lf 136355080077480) (lf 11274616867)) (node (lf 7315365933) (lf 16040714383) (lf 9445818464107210014896) (lf 14362001475))) (node (node (lf 13758472325) (lf 103366442524836) (lf 8255152219) (lf 3162371)) (node (lf 14765490330) (lf 105015642808479) (lf 436900847076114464) (lf 3260753)) (node (lf 819750800901554310) (lf 647235) (lf 68727060930605) (lf 15301640227)) (node (lf 7449468967) (lf 101553901350691461298487312) (lf 2056419) (lf 117661971955796))))) (node (node (node (node (node (lf 155655) (lf 131955623329876) (lf 155655) (lf 155655)) (lf 11879702671) (lf 123709085556881) (lf 1728691)) (node (lf 113810124972175) (lf 34088551858198) (lf 14832853203) (lf 3260675)) (node (lf 122608365592731) (lf 4228358177) (lf 123710025179345) (lf 3211615)) (node (lf 26940786647049) (lf 1679555) (lf 110016824881924623630630956) (lf 16107044899))) (node (node (node (lf 2483101701) (lf 15301697636) (lf 2483101701) (lf 2483101701)) (lf 3288670225) (lf 14430134419) (lf 2056315)) (node (lf 792713258540826760) (lf 12416622761) (lf 12839492372788973043788) (lf 3277079)) (node (lf 1466531) (lf 1728707) (lf 59930162520101) (lf 9664225296)) (node (lf 128105521225897) (lf 14027432133) (lf 9298226494919463764140) (lf 136350717116456))) (node (node (lf 2617434119) (lf 3691421747) (lf 52232641470487) (lf 563017030879117372)) (node (lf 47832446984211) (lf 12819325083) (lf 16980353229) (lf 3211559)) (node (lf 99517145063557) (lf 1026937276964839618) (lf 7449665575) (lf 1294403)) (node (lf 1532079) (lf 7449862223) (lf 62129789829200) (lf 116560447045686))) (node (node (lf 92918464454791) (lf 33538661720085) (lf 136904298930391) (lf 8188051518)) (node (lf 12550627475) (lf 16980091053) (lf 122610245099679) (lf 3227973)) (node (lf 2751782919) (lf 5436399685) (lf 876643) (lf 12215148598)) (node (lf 12684992677) (lf 5436465169) (lf 1007715) (lf 15302418532)))) (node (node (node (node (lf 1106053) (lf 125358687682646) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 1008921229322190992) (lf 16577650871)) (node (lf 927837190414786694) (lf 855785096552530086) (lf 14698569883) (lf 3350935)) (node (lf 122058542669978) (lf 4161241136) (lf 141302345474257) (lf 3309933)) (node (lf 26391030824968) (lf 1794255) (lf 139104396091621) (lf 16912769148))) (node (node (node (lf 4630814725) (lf 138553766936676) (lf 4630814725) (lf 4630814725)) (lf 91882494582086001678942224) (lf 51132995624981) (lf 1007707)) (node (lf 936845489248239752) (lf 1116994424628740264) (lf 139103053766869) (lf 3277083)) (node (lf 55528357437477) (lf 6778626117) (lf 59380406698020) (lf 123154966773776)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 7584210991) (lf 13087703092))) (node (node (lf 13355786375) (lf 3691405331) (lf 47834259308566) (lf 139104127525053)) (node (lf 14564139145) (lf 4094124085) (lf 6510338139) (lf 3162411)) (node (lf 125906229502117) (lf 1630279) (lf 7382548518) (lf 15033679968)) (node (lf 1053944579064430754) (lf 14966989007) (lf 141303419347177) (lf 12214689846))) (node (node (lf 11342585993) (lf 32988905898004) (lf 15101272277) (lf 141304224751841)) (node (lf 981886983952621714) (lf 516155) (lf 1843297) (lf 3195211)) (node (lf 88858040197222780681601030) (lf 43985163288584) (lf 1925347) (lf 1597603)) (node (lf 15906349229) (lf 5436448785) (lf 811059) (lf 1925315)))) (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 3288719401) (lf 6107603027) (lf 141303956185305)) (node (lf 44532435656713) (lf 1107989974287311014) (lf 68725987057755) (lf 3178773)) (node (lf 158336117121040) (lf 4026925088) (lf 1153045214564942040) (lf 3187075)) (node (lf 97318121824393) (lf 1053962173398220994) (lf 139104396091565) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 16644923512) (lf 11074117765) (lf 11074117765)) (lf 97318390276241) (lf 46734747664404) (lf 16846119099)) (node (lf 5570207763) (lf 8254890043) (lf 139103322218709) (lf 3244321)) (node (lf 55528894341157) (lf 6778560517) (lf 128108474179749) (lf 131951059927056)) (node (lf 483373) (lf 8707854109071898083468) (lf 909359) (lf 125356405981236))) (node (node (lf 891803995215036551) (lf 12550840499) (lf 999917878962176198) (lf 1139548160517701820)) (node (lf 14497022088) (lf 8389107765) (lf 6376087639) (lf 3309867)) (node (lf 8412526040113757855906) (lf 712775) (lf 136905372803241) (lf 16107421808)) (node (lf 7315267629) (lf 13893165199) (lf 141303419314353) (lf 138550679928886))) (node (node (lf 13758505101) (lf 103366442524850) (lf 1794139) (lf 141304157634784)) (node (lf 14832607373) (lf 4228341815) (lf 53332555735073) (lf 3342667)) (node (lf 100617059360903) (lf 647245) (lf 62129722662989) (lf 14362632278)) (node (lf 4228259887) (lf 6510223377) (lf 2023651) (lf 16644595832)))) (node (node (node (node (lf 1597587) (lf 15772418144) (lf 1597587) (lf 1597587)) (lf 3288703017) (lf 14430150867) (lf 1153058410315186360)) (node (lf 114908697059469) (lf 136901614297269) (lf 68725987057741) (lf 3326229)) (node (lf 417827) (lf 680003) (lf 1859683) (lf 10939924496)) (node (lf 97318121808009) (lf 7315529805) (lf 130307497500845) (lf 125355600674856))) (node (node (node (lf 1105927) (lf 138554572243056) (lf 1105927) (lf 1105927)) (lf 797232803100295312) (lf 118761551708356) (lf 68726792364093)) (node (lf 46732801122323) (lf 12819341499) (lf 16980386013) (lf 3227941)) (node (lf 88255274414894044026257412) (lf 125908377247941) (lf 1044961022799544484) (lf 1335454)) (node (lf 1417379) (lf 7449747535) (lf 131407344681134) (lf 136351522422836))) (node (node (lf 2751537157) (lf 12550824083) (lf 1108007568553951430) (lf 8255168575)) (node (lf 155037179535378) (lf 12685107381) (lf 123710025195679) (lf 3309875)) (node (lf 25841275035655) (lf 5839052807) (lf 136355549880488) (lf 11275624488)) (node (lf 11879686309) (lf 8781650092566125265038) (lf 8892402629997261095088) (lf 14362894422))) (node (node (lf 13758734477) (lf 1499191) (lf 6376087635) (lf 3187075)) (node (lf 120958896783500) (lf 860289795624386718) (lf 53332622835744) (lf 3178845)) (node (lf 1384489) (lf 745551) (lf 62129722466349) (lf 15302156388)) (node (lf 4228243471) (lf 132506252353743) (lf 2056403) (lf 123159530176596))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x195a421c3570895 0x17ec14b4845898a 0xb8c13e428f851e 0x9541494297829a) (w 0x21260a3827c908f 0x3e2425c6290ccd 0x10ca426c1e703d2 0x199a427c6410bd2)) (q (w 0x139408948518bd2 0x214e0e3820501de 0xdc242ac3b30101 0x574142485786ae) (w 0x1b4c09e81bb05f2 0x1a0c33f86850d7a 0x23a42cc00d0cfa 0x16ac332485b8422))) (q (q (w 0x217e210843c90bb 0x3ec08082c301dd 0x218e2f5828690c3 0x219627284df072d) (w 0x10f2433c5f10899 0x21ae32888698bfe 0xc02436c247050d 0x3e2437c25f04ba)) (q (w 0x17e422e487181c2 0x179c335445788ae 0x1f042c787b688bb 0x163c400466b8f7a) (w 0x1942439c8071016 0x14842a448758bea 0x117622e854890ef 0x1e7243cc7190ddd)))) (q (q (q (w 0x1e9a43dc79908de 0x14c243ec2a70556 0x163c29d487f8bda 0x220e31486629103) (w 0x1162442c02504d9 0x17a4331488789c6 0x105421b48898896 0x223631486649117)) (q (w 0x21f43c882ad0f7d 0x52441481ce90fb 0x199a447c1230282 0x224e314889185e6) (w 0x13f244ac6a30195 0x17ec13b44fd89a6 0x226635180cc912f 0x9444dc24704d9))) (q (q (w 0xbcc18a489d804e 0x22862c78658913f 0x194a345c68b0d51 0x1c2437a46a98c02) (w 0x228e0dd83830dae 0x9da452c60d0c41 0xf2444448a784b2 0x1a3c36c43c5878a)) (q (w 0x107c21e43c98376 0x22a60ba828e8db3 0x14c2455c25d0525 0xb9432a48ad8bde) (w 0x1e6c15387b2915f 0x1a9638a86a49163 0x10f2459c5ab0cd1 0xa843d548b5898a))))) (q (q (q (q (w 0xa743c948b78f22 0x1aaa45bc8b7054e 0x22e606586ab8d1e 0x8245dc1df039d) (w 0x19623fbc78b0fee 0x9da45ec4c70b2a 0x5c414748bf85ca 0x230e12a88be9183)) (q (w 0x6ba462c2a90c3d 0x115a463c123024a 0x18bc33348c989c6 0x17e430382949197) (w 0x233e2f58666919b 0x10da468c4e30e81 0x1b5c0dd48d38be2 0x235625f88ae8daf))) (q (q (w 0x12421eac3d50b7d 0x82074c42901d2 0xa5239fc73f0e92 0x49c3b387498c1e) (w 0xbcc18848d7824a 0x236e123826a91b3 0x190a46ec6290c89 0xaac3d848df8c52)) (q (w 0xa9415587aa91c3 0x2396179828491c7 0x13aa473c3b10b49 0x42c1e988e9891a) (w 0x134c22548eb8226 0x23be2f8826a91db 0x2242478c32b06d5 0x23ce26988e50bd6)))) (q (q (q (w 0x1b4c47ac7150d05 0x23d437848f7801a 0x13e247ac383001a 0x91c13448f9893e) (w 0x23f62f3852e91f7 0x124247fc25504f1 0x39424849018966 0x240607289009207)) (q (w 0x198432b82cd0625 0x24162cd853c8627 0xa12483c5ef0509 0xb9c0e74909848e) (w 0x242e08082e185c2 0xc02486c1330a61 0x243e089810d058e 0x2f2346c68f0d19))) (q (q (w 0x174c473468f84b2 0x14f40d9853f03ca 0x14b22e9c2a90292 0x30a473c4330bda) (w 0x79c0e749118002 0x211c13c827705f6 0x4cc0c4491384aa 0x245e20a844a922b)) (q (w 0x242248cc6290c81 0x4cc299491b85e6 0x1f342ba87d2923b 0x178c0f285da923f) (w 0x632490c5db0b4e 0x15f432149238452 0x190a493c2d7124b 0xfec27f49298b8a)))))) (q (q (q (q (q (w 0x24ae199843887f7 0x32496c3330865 0x10d2341c6850d06 0x17c421a4685882a) (w 0xb5c322492f84da 0x169a499c6291263 0x169e2ee85e30756 0x43a2f1c33306e1)) (q (w 0x134c3a6493581c6 0x24e619987b6926f 0x190249dc3330f99 0x95413a493d8746) (w 0x25061758664927f 0x6ea4a1c0e301fd 0xa7c47f48f791ee 0x251e1fb8500928b))) (q (q (w 0xdaa4a4c5eb04d5 0x1b4c0dd494b87ea 0x25362f3852c8da7 0x73a378c6f10705) (w 0x1912171c2e305be 0x2546219894f8bd2 0x9ea4a9c33306d5 0x255e45789558c02)) (q (w 0x8a448a495985ca 0x25760f3827692b7 0x211a4afc0730201 0x167429e4961853e) (w 0x259646788e492c7 0x324b3c49b0865 0x23b233ec67f0cfa 0x3941cb467f882a)))) (q (q (q (w 0x25ae26984fa92d3 0x19621b1c32506c5 0x124c21e496d898a 0x25c6099818a92df) (w 0x2aa4b9c0e101f9 0x17ac322497580ea 0x25e611d80aa92ef 0x1e6a4bdc3450885)) (q (w 0x125c4b5497d89a6 0x260607080bc92ff 0x2616211898384ba 0x1032323c6290c8d) (w 0x261e05380ad00ee 0x2a24c4c46b0c45 0x39c181498b80d6 0x11c431140e781c2))) (q (q (w 0x263e03780ac931b 0x42a4c8c0e501f9 0xab4312499381c2 0x265e2ba8640932b) (w 0x11624ccc2ad1319 0x2676238899b883e 0x21e61c188790e0d 0xba24c5c0731315)) (q (w 0x82c047499f8586 0x268e070810c9343 0x188a4d2c227062d 0x8f44c749a78556) (w 0x26a62d98662931f 0x224a4d5c2a50c3d 0x11c430e49ad89a6 0x43c1eb8968935f))))) (q (q (q (q (w 0x25a619288650226 0x110a4d8c473134d 0xf3428a49b38656 0x26de20f843e936b) (w 0x14ba4dcc2a50525 0x26f613689bb8bde 0x26fe22785ed0a91 0x2b24e0c4930a31)) (q (w 0x16ac33149c3810a 0x271e2368620938b 0x2726307842708b5 0x272e29685e70c81) (w 0x153a4e6c32b0a81 0x27461ab89cf8b56 0x228a4e9c1e90201 0x15324eac5b50b6e))) (q (q (w 0x8240bd49d78bda 0x276630388cd0526 0x3624edc1650a9d 0x16ac2a549dd809a) (w 0x27862d5854893bf 0x153a4f1c5ab0b91 0x179c2a449e58b52 0x27a61b3843293cf)) (q (w 0x1d0a4f5c5730ca5 0x21963d787bb10ca 0x27b620a8939086d 0x146a4f7c4e30a35) (w 0x14724f8c3ff09c2 0x15d432149f3897a 0x1841fc837493eb 0x27e6042821293ef)))) (q (q (q (w 0x4ac30089eb0a65 0x113a4f5c27d04ee 0xd5c22849fb93ae 0x27fe1a7854c93fb) (w 0x266a165c0e30595 0xcac2984a0188c2 0x2816019827c9407 0x194a503c0e301f9)) (q (w 0x194c41d4a098b1e 0x28362d588069417 0x113a507c3571029 0x81445d4a1186ae) (w 0x284e30282749177 0x9e250ac32b06e9 0xeac28e4a178c0a 0x1a36346800c9433))) (q (q (w 0x44a50dc06106e9 0xafc1814a1d810a 0x28860a98278943f 0x95442382090529) (w 0xfe42d585ca9447 0x289e290854a944b 0x287e4238a23143d 0xa3a4aec95d04f1)) (q (w 0x28ae0ad8a2985d6 0x28b6147820b0225 0xfe42e64a2f85fa 0x28ce20580ae9463) (w 0x153251ac0370201 0x28e61ab8a378a42 0x9dc5118913143d 0xd5c2a7491384aa))))))) (q (q (q (q (q (q (w 0x28ee13f88d6943f 0xf251ec4b70879 0x17f42a04a3f8656 0x20ba521c6511483) (w 0x7a40ac4a458666 0xf7442d4a47806e 0x215601c885487bb 0x291a42dc0511341)) (q (w 0x4940bc49a18246 0x18e62b8863882f3 0x16f22dfc56d0b7d 0xc941b245bd8ada) (w 0xd1e191834686cb 0xd22215c3270855 0xc8c1a543498646 0xd36191834c8697))) (q (q (w 0x5ea0bec12502f9 0x15ac2d1417b824a 0x16962b585a48b47 0x5520acc12302b1) (w 0x48c0ab41558246 0xf562b683d482af 0x26da4b0c60d12c1 0x48c45d4a4788ca)) (q (w 0x16162b185849177 0x162a2c6c5630b19 0x158c2c4458b8ac6 0x161e2b185868b13) (w 0x94a0b7c11d02dd 0xc6c19e4253823e 0x4ee08d813a867b 0x4fa09ec11b0279)))) (q (q (q (w 0x18344dc413f8236 0x27662fc89d89373 0x27521e2c4d90789 0x81c42949d58aca) (w 0x214e08d8858840f 0x32344c6890019 0x1a1c00646818d02 0x1a1e36781ba801b)) (q (w 0x6ea367c6d10375 0x1b7412941bb8daa 0x94e36f82528da3 0xe0a36ac6ed0705) (w 0x1bcc1c146dd8dde 0x1bb637a83828dbf 0x1a821c1c6f70705 0x1c5c34346a18e2e))) (q (q (w 0x1b5638b86d48d0f 0x1b3a340c7190d01 0x1c6436e46cf8e32 0x1a6638a86988dbb) (w 0x1b2235fc7150d7d 0x1c5437346c98e2a 0x1b4638a86d08dcf 0x1a4a360c7130d81)) (q (w 0x1c4c37e46938e26 0x36389800c8ddf 0x1b7a0ddc7130375 0x1c2434a46df8e26) (w 0x1a76384869c8d2b 0x1ba235cc7090d71 0x1c2438146e98e12 0x1a2638486888de7))))) (q (q (q (q (w 0x1b12376c7090dd9 0x1b8c35846c58dc6 0x1b3637186cc8d63 0x1aea34fc6e30d3d) (w 0x1fbc01046bb8dc6 0xe361c680208dc7 0x82193c3270041 0x1dac01043238646)) (q (w 0x1bde3f680208deb 0x8218cc3190041 0xca40104325864a 0xe1e1c380208653) (w 0x821c9c3930041 0x1f9c01046fd8f2e 0x1c263ed80208e07 0x82389c7fb0041))) (q (q (w 0x1f7c01047158fe6 0x1c663e280208e2f 0x823b5c7e30041 0x1ca401047978f5e) (w 0x7e00f83968043 0xe5a394c76f072d 0x6c1cb4015802a 0xe5e3c287288037)) (q (w 0x1bd2371c7850dc5 0x1e0c37b46f58232 0xc663b683188def 0x1bf2194c1290651) (w 0x1dfc38146fd8ebe 0x1c263b987088e07 0x1c52389c78f0e25 0x1ddc38b47158f12)))) (q (q (q (w 0x1c663b387188e2f 0x1e5a394c77b0ed5 0x1c7c010476b8ec6 0x81e00b82068043) (w 0x26f22e9c5550ba5 0x15cc2a0471f8266 0x1e1645682688edf 0x92447b47978266)) (q (w 0x9ac09887af8496 0xcc0ac47c584de 0x1fda3edc27912ba 0x20dc00a801b003e) (w 0x1f8e4dd82688fbf 0x1f9e2c884050bb5 0x1fb62d181ef0ca9 0x10f422183b10bfe))) (q (q (w 0x28c23f7c4b710d6 0x1ef23f9c22d0aea 0x51c13c47fb8b56 0x23340ba832690b3) (w 0x1fb63f68650915b 0x11024ddc13304d1 0x17ac4dd49bd8656 0x8340534a3193ea)) (q (w 0x26840804a49840a 0x23d2526c27d1497 0xdd247ac419082e 0x4ac2984a4f87ea) (w 0x294621985ed04fa 0x1912529c8d304d5 0x59c47b4a559292 0x180413b4a5782c2)))))) (q (q (q (q (q (w 0x5942a54a598caa 0x232a52dc5210b56 0xfc41c148cb899e 0x180432b43e987d2) (w 0x297e2bb85c694bb 0x289a530c5ff08b5 0x1b8416e4a6382ca 0x8a418b42dd8d0e)) (q (w 0x158c2b285c88dc3 0x47408d818894cb 0x139c212890094cf 0x109c05e49018c66) (w 0x29ae070825914d3 0x1632536c4950705 0xa1a537c6ed0e1e 0x12542194a71849e))) (q (q (w 0x125426784fa94e7 0x29de2f8828694eb 0x29e636a86ff094d 0x132c3334a7b88f2) (w 0x153253ec4590c4e 0x139c3ef4a7f82ca 0x14844f04a8189d2 0x63c29585cc9507)) (q (w 0x2a1e03980ae950b 0x228a544c5eb0509 0x13e42d886310936 0x2a2e46586690cce) (w 0x10d2546c1630511 0x171a547c6570926 0x1d40534a918ae6 0xfc42804a938106)))) (q (q (q (w 0x2a5e2ba852c952b 0xc6c19087e50ff2 0x15a432188389533 0x18a44fa4a9b8ac6) (w 0x2a7e0418712953b 0xecc550c0390695 0x1902551c1010882 0x9342f94aa58ad2)) (q (w 0x2aa63168644954f 0x268413d86071545 0x15d448c4aab8202 0x7dc0fc8664955b) (w 0xc7c18d8432955f 0x7dc0fc86689563 0x1b54385858a9567 0x2ade0eb8ab58ac6))) (q (q (w 0x7dc0fa8a89155d 0x2ae634386da9513 0x1be255dc02d0a65 0x75c2c546f98daa) (w 0x27e617e89f8957b 0x153255fc5670a5d 0x7dc1424ac18bde 0x2a962b18aa49587)) (q (w 0x2b1608e811b0315 0x239a563c1d50c91 0x2aa2564c5810672 0xe6c4e54acb85a2) (w 0x1242a649cb8b02 0x7e40fa8a26959b 0x2b46290852e959f 0x2b4e1e083c70a91))))) (q (q (q (q (w 0x14b2566c0471599 0x4d455d4ad58a42 0xe841d285329577 0x2af41e4871095af) (w 0x15943314abd8ac6 0x18c43334ad98ad2 0x14b256ec2ef15b7 0x14845664adf874a)) (q (w 0x2b8e2b9865095c3 0x198a572c5830a65 0x2b9e26a84ff077e 0xc4255fc563157d) (w 0x149c2f94ae985de 0x25343214aeb8c7a 0x2bb601d8322929b 0x1c0a577c02b0315))) (q (q (w 0x2bc600a801f0036 0xc52563c1d7158d 0x48c5764af385ea 0x2bd6265845695db) (w 0x239a57bc2cd11b9 0x2bd257cc39b073e 0x13543334af5869e 0x158c2b3852c95f7)) (q (w 0x2bfe318866495fb 0x2aa580c3af0079 0x100c0554b0381e6 0x56c14c4b05810e) (w 0xe6c1cf884e960f 0x1bb438785889613 0x2ba2586c1dd1617 0x87c36b4ae985a2)))) (q (q (q (w 0x6c38b4b0f842e 0x2c46409801f002a 0x10ca589cadd1145 0x12cc3ef4b15882e) (w 0x18d432b4b17898e 0x2c6e29085309633 0x115a58ec4130865 0xebc1a54b1f869e)) (q (w 0x2a2590c43d087e 0x2b92591c0870806 0x57c0c64ae5825e 0xebc00a834a964b) (w 0x117a593c43d087e 0x133c37649ff93fe 0x133c3784b2989aa 0x105c5394b2b89aa))) (q (q (w 0x107c231843c94e7 0x2cbe2908a7e965b 0x1402598c3cd0819 0xfdc27f43f387e6) (w 0x49c09182749667 0x2cde1a7845e966b 0x254259cc49d0fad 0x2aa59dca51059a)) (q (w 0x6c38a4b3d846a 0x190259fc833003e 0x235c4ec4b418c56 0x18a442e49d984fe) (w 0x2d1603b81009687 0x2d1e11a80850155 0x14b25a4c6c50275 0x1f625a5c32f0b02)))))))) (q (q (q (q (q (q (q (w 0xec41a54b4d9562 0x2d4656984fe969f 0xa1255ccab9045d 0xa225a9c2f102d2) (w 0xeec2a44b5582da 0x2d465a88b57877e 0x2d6618e831b06d5 0x190a5adc1db0275)) (q (w 0xb2431c4b5d85ae 0x182c23586208593 0x1a1c38585888c73 0x2d860ad828e96bf) (w 0x23a5b1c5ab0b8d 0x2d96087810d041a 0x18825b3c5ab1105 0x15d42e44b698cde))) (q (q (w 0x2db6338865096d7 0x2dbe239860d16d1 0x19425b8c4b70885 0xccc59d4b738b1e) (w 0x2dd607086fc9677 0x221a5bbc04f06c9 0x277414a488788d2 0x2dee2b9852c96f3)) (q (w 0x1bf25bec3f509fd 0x19b43104b7f80ca 0x2e0e466845a9703 0x11645c2c3d306c9) (w 0x182c213845b170f 0x2e2e03280d89713 0x2e3601d853702b1 0x5625c7ca170a7d)))) (q (q (q (w 0x228a5c8c27912ba 0x199c1e185b30c62 0x11025c9c44b0cd2 0x275c4214b958842) (w 0xbac147815b172f 0x26e25ccc3571096 0xd5c33f4b9b85fa 0xf8c34f8382973b)) (q (w 0x2e862a8861e973f 0x116a5d1c06b01a1 0x19b45d04ba5883e 0x2e9e1f085e09743) (w 0x16c43314ba98ae6 0xf161e283ca9757 0x2e821e5c5b106a2 0xdca5d6c58f10ea))) (q (q (w 0x25745c64baf86ae 0x2ec61998530971b 0x118436c4bb38a42 0x2ede101817a976b) (w 0x29a5dcc4b70cb1 0x2b1c18b4bbb83c2 0x11fc21a4ac785b2 0xbcc143447f88f2)) (q (w 0x2efe0728746977b 0x17ca518c2d71461 0x1b406d4bc18c52 0x2f1624e8ab09787) (w 0x9f413b825915d9 0xc741b84bc78882 0x24a43324bc98636 0x2f2e12385f29253))))) (q (q (q (q (w 0x18a45e6c321063e 0x19bc2398516979f 0x2f4e47687dc97a3 0x252a5eac46f0879) (w 0x14c24a5c31b063a 0xb3446c4bd784ce 0x14b43f24bd98cae 0xc8418d85730b1e)) (q (w 0xc8418d852c97b7 0x2f7e1f08b5897bb 0x2f86338840b0a31 0x1db403980851215) (w 0x234089490b8fd6 0xa9c0a4827c97c7 0xc7c18e88ec97cb 0x33435286d297cf))) (q (q (w 0x1fa43b4886d059e 0xb725f4c00b0012 0x2a245f487e90ed2 0x2fae188831503aa) (w 0xc8418f82b7154d 0x914576827a97db 0x1f642f98a4714d6 0x2fa45e286290f5a)) (q (w 0xc8418f8a8917d6 0xc540ea82cd0fba 0x29a5f5c31117da 0x242c1708bef846a) (w 0x252c24987f10202 0x1f645e287f9169a 0x1cc03580d308ca 0x45439380e10632)))) (q (q (q (w 0x2faa485c7eb0eda 0x1f843a3890b05e6 0x1f0c3f08be70fba 0x2fae1f085149217) (w 0x13844da4bf196b2 0x218603e8860936b 0xdb25f9c05906e1 0x34c28a805907c2)) (q (w 0xc6c18e874709c6 0xd4069436d88d2 0x2fca5fbc44317eb 0x18a5fcc31b063a) (w 0x1c043f8869307f2 0x143fc84a50ce2 0x13bc1c083790012 0x1eb412385f30c52))) (q (q (w 0xc8418f8795054e 0x1a6c37783fc8d27 0x18ec33a80c30b82 0xde4005800506fa) (w 0xc3c166895e86fb 0x1fe433887f10452 0x1c9c13082f306fa 0x1a4c0bf8061055e)) (q (w 0xc6c18e837116b2 0x1bbe3e184ef0c22 0x1bbc28c83e106d5 0x222c5a68bf901a2) (w 0x1f64265831b063a 0x112c2658bf108de 0xdb43ee831f063a 0x38418c436d9216)))))) (q (q (q (q (q (w 0x2d321b6c74706da 0xc62377c49308de 0xffc5f8c01f002a 0x2ff62498ab097f7) (w 0x2ff65fe84b90fb1 0x44a1b6c90b06da 0x3843a34bff87a2 0xc8418d890c9803)) (q (w 0x30160f581549807 0x11bc2328bd30fc1 0xc8418e8a7e980f 0x2fee2028bfa9813) (w 0x2f8a605c5390881 0x13145fb4c0d89ca 0x17ca5fbc31908e2 0xc8418f8c0f8c4e))) (q (q (w 0x40401880d29823 0x304e5f980d28063 0x305618d831d08d6 0xc7460a867f0fb9) (w 0xbcc1874c158fb2 0x29c60cc215182f 0x1fd45fb8c149837 0xeac00a4bf786da)) (q (w 0x11cc5e8851d09ca 0x30443284c158cde 0x1eb41238c15183b 0xb0c07784bf05ca) (w 0x3ba60fc66f0fd6 0x196432a8635182a 0x307c33787eb097e 0x2efc3e18bf70fc2)))) (q (q (q (w 0x2efe18c836d0fea 0x2fde22c83d308b5 0x34260ac2ab04ed 0x11b451e4c1f80de) (w 0x2efe6008bbe9843 0x300621e83af087d 0x308e1558bcf0f59 0xc52612cbc50fc1)) (q (w 0x1fac5fd4c27844e 0x11cc61180d497f7 0xdb43fa87c30ff2 0x110a1b6c90b177e) (w 0x2d9c3f8490b896a 0x308e1b08456977f 0x1fc2604cc090f29 0x15542ab87e51506))) (q (q (w 0x30a63e1831d1812 0x2672615c9e10fe1 0xab4604499d8c16 0x3026305846b0c46) (w 0x2172616c06901b1 0x30243e14c2f85e6 0xf3c00d4c099852 0x30c62c7853c9853)) (q (w 0x30ce48283490a7d 0x2ef261ac4730fc1 0x18a46174c37848e 0x30ee3fc87f11873) (w 0x30fe3378c3d8ce6 0x2786190831d13c1 0x1472139c2730a79 0x14d430e45d18ba2))))) (q (q (q (q (w 0x14d64358b710bf2 0x30fc61a8c210fde 0xd2a620c7e1096e 0x21ac5b8858f0b2a) (w 0x30d40078c41096e 0x6a620c7e1187e 0x147424683cf080a 0x132c5e84c438a2e)) (q (w 0x1f643f0831d122e 0x2f463f08c41097e 0x2efa5fecbfd0fc1 0x1fac28b8c430996) (w 0x30fc5e887f917fa 0x30243ee8c350fc2 0x23ca5dfc7c306da 0x2f9c3ee48f382ca))) (q (q (w 0x2efe5df8c0917a3 0xb725fec36108bd 0x2a245f681d517d2 0x1fa43b483150622) (w 0x119445a4be985e6 0x18ec5f44bed883e 0x2ac427b8b5897d3 0x19dc5f48bed0fb2)) (q (w 0x2efc5f387dd09de 0x2fb43fc4be98f86 0x3004244801a9813 0x132c22b843d06c2) (w 0x119420f87eb1126 0x91c60e4c099812 0x2f6c32c82e50f5a 0x2ac4249894b0fe2)))) (q (q (q (w 0x30243ec8bc50ff2 0x2ac65f487c306da 0x123e24784890879 0x1462558cab117a1) (w 0xc7422584cb17be 0x2ac43f084bf063e 0x19410380ac978b 0x73c040808b17be)) (q (w 0x4041da81f10036 0x3c3f5876d0c96 0x81e07180e5097e 0x45c166822d061d) (w 0x1f8425f8bd90cae 0x30c1238c11040e 0x1294382869f0d76 0x1fc41798b4d0e8e))) (q (q (w 0x145e286711116 0xe041bc831b0016 0x2ac43f087c306da 0x30a2005c42d0c76) (w 0x194428e85170762 0x1c9c4fb8794840f 0x1fc4069806500d2 0x2dc42ff82070ce2)) (q (w 0x1f64237848f087a 0xdb418d87eb0016 0x2e55887e1097e 0x1962103c6711885) (w 0x81c61543799432 0xc843f5831d097e 0xdb400587dd08d2 0x34a005cab10fc2))))))) (q (q (q (q (q (q (w 0x9841be420797f2 0x1a4c0bf8061055e 0x2d641b883e10a32 0x112c2658b4d0dde) (w 0x222c068831f063a 0x1f7418d846f0fb2 0x2ac43f0820708d2 0x1f0c5df800b0ff2)) (q (w 0xb8c07e400b97f2 0x834349817f055e 0x43c08680d10a32 0x1d1c26583e100b2) (w 0x2d3448b8b5906e2 0xc6c3f5876d063a 0x11a43ee86110016 0x1f0c377846f0fb2))) (q (q (w 0x19c444987f886db 0xdf628a851d0996 0x10f21c0c01b17f5 0x6c5f8448f8846) (w 0xffc3f583808d27 0x1bbe27287468703 0x308a349c7eb0d25 0x7c42d24ab189c2)) (q (w 0x1d1e26f8746977f 0x2d342498bdf06f9 0x1a4a1bec7c306da 0x112c3ee84dd09c2) (w 0xc745ef85150996 0x8b460b4bc5863e 0xb345e280770e4e 0x2d3424980fb01fa)))) (q (q (q (w 0x1fc43e1836d0016 0xecc5e2437d86fa 0x12e4005844301f6 0x19421b6c36d06fa) (w 0xe9c1d5843b0bfe 0x2f1625e851486fb 0x19bc25e8c3d0a39 0x3fa5e8c4bd0a3a)) (q (w 0xb644924bdb80ee 0xdb45e887f4924b 0xfe42e54bd18f86 0x1bbc3494bdf845a) (w 0x1bbe5e8851b0e8e 0x1bba248c4ad0921 0xdb43fa87c3187e 0x2f4621284588ddf))) (q (q (w 0x1fd43e18c3f0a2d 0xdba5f4c4ad06da 0x1a4c200872700c2 0xf8418d831d17d2) (w 0x1d1c349436f8dde 0x1bbc1b78693879e 0x19cc2ab861c86df 0x1fb2393c36d0fea)) (q (w 0x1d1e5e787f90956 0x15543a386331531 0x1fc415487ad0c3a 0x1f0c1b687f50e4e) (w 0x1fd4310836f0f2a 0x19bc61d474786da 0x1f0c3938747179f 0xdbc3ca836d0fea))))) (q (q (q (q (w 0x2f3c15686208e4f 0x1fd43e187270702 0xdbc3ca86ef06da 0x1fc4248838086df) (w 0x17d4377800b13c2 0x1bbc349836f0bf2 0xe064f087f086df 0x11cc377836f080a)) (q (w 0x18e21b6c36d0fea 0x8a42e5436f855a 0x1bbe16b82688d27 0x352393c2ad0c45) (w 0x1dc05747478556 0xb944504bcf8812 0x1fa43b48ab897d3 0x1fa64a587f08ed3))) (q (q (w 0x177255cc4c50875 0x5fc2ae4bf18b76 0x2f4c232820697f3 0xdb43f0831f063a) (w 0x2f4c21987d897a7 0x2fee18d831f0926 0x3092604c49d0865 0x2f4c3ec4c1d86da)) (q (w 0x3f25e9c7f9183a 0x1da260ecbfb0016 0x300c08a876983a6 0x7cc188830f04d2) (w 0x1db45e6863105c2 0x2f4c1b687e10fd6 0x1f0c17985c1048e 0x1f843f48c1d059a)))) (q (q (q (w 0xb9407e47e986da 0x2e5e98bfb0016 0x1b623f4c7e90f5a 0x1fa43f24c1d88ca) (w 0x7d40c087688fd3 0xbcc48d8115061e 0x18c4166826917b2 0x91c5e68c110cae)) (q (w 0xdb43f0800b0f5a 0x1fc42c78bfb0f86 0x1f844a58bd30fd2 0xa94311400b86da) (w 0x1da6175829886db 0x14ea3e1c25d0529 0x1fa6301853f180a 0xc3a4a5c5730b99))) (q (q (w 0x45418b4bcd85d6 0x2f6633888a097a7 0xb5c27b87f90fc2 0x124c1878315059a) (w 0x3016307829897f7 0x112c2f987dd048a 0xc7417586610cba 0x19760058321063e)) (q (w 0x3445fd829d0f59 0x1a543654bfb8016 0x61404c816f00c6 0x2c13f8009000a) (w 0x56c0fe865d17f6 0x2d342a6854916b2 0xc8418e8bc900b2 0x164f087f1085a)))))) (q (q (q (q (q (w 0xc740028c070fb1 0x1882002c207063e 0x124c571400988e2 0x9942f940998a5a) (w 0xc86336861e840f 0xa843d68c030f29 0x1541b2465d853a 0x27864ee817a8d2b)) (q (w 0x2f245a6c05901a1 0x2f2625b843a96b3 0x183c026804f1705 0x1834152898c97f7) (w 0x18342ab898c9807 0xbac10a830e980f 0x309623780d49823 0x14524cdc60f1335))) (q (q (w 0x1640694c298996 0x30d60a482789857 0x1976005865d16b1 0x55215dc2bb061d) (w 0x143f24b5983d2 0xa6c13b40058cba 0xa6c0a488fe8cbb 0x5400f87089877)) (q (w 0x23da61ec8050036 0x2d4c14482ed0166 0x11ac1b64c3f850a 0x9d2620c60f0aa2) (w 0x113a621c14904ae 0x11e41c14c45882a 0xbe44514c47874a 0xec0aa4c4985ee)))) (q (q (q (w 0x14f429d81e71897 0x228432885fd189b 0x5ba627c66d0b1e 0x31462a4854d03fa) (w 0x2c62629c1150e35 0x1a3258cc1cf05c2 0x254262ac0bf0182 0x108c3474c57893a)) (q (w 0x316e15f81ce98b3 0x317632a865103de 0x2cfe4198015167d 0x19123d7c7af04d5) (w 0x11d406a4c5f85b6 0x112c1b384f898c3 0x318e20a849d12a2 0x2d7a632c46908ad))) (q (q (w 0x190c1d28aeb03b6 0x76c3244b5f8c8a 0x113a633c2db04d2 0x31a606482890096) (w 0x474635c3570a99 0x47c3774c6d8242 0xa9406a4c6f8236 0x31c4472876498e3)) (q (w 0x17ca639c11f023a 0x11c43ba8771082a 0x47c3148c7308d6 0x1b7444a4c758242) (w 0x307c562875c98ef 0x31e6068871d00b2 0xfd426984ff022a 0x1e1c30d846b0eea))))) (q (q (q (q (w 0x186e63a878d0cda 0x31d638e806f0eb9 0x31ca30dc61b18e5 0x186e30d877908e6) (w 0x19e2639c4151421 0xbac4dc4c7b8aae 0x48408e89de98fb 0x11c421f49df8f0e)) (q (w 0x2e662698b9898ff 0x2ec2640c49311b9 0x244a641c1210236 0x46463687750c1e) (w 0x299a08cc29d0f02 0x10545e04c858452 0x280e50184409783 0x321e0b882fd051d))) (q (q (w 0x2392644c40b0159 0x18e2645c11f023a 0x322c3b24c8d8cde 0x307208cc1191917) (w 0x181c13c4c8f896e 0x6c00f86f49923 0xe8c1b54c93802a 0x325e1558638992b)) (q (w 0x1e0427384e91925 0x18a426986629933 0x32762c486429937 0x34264fc2a7183d) (w 0x31bc3b04ca180d2 0x11cc3124ca38232 0x18341518622994b 0xed40f885a2994f)))) (q (q (q (w 0x32ae23a80d29953 0x9b254ac49b1529 0x4643b0811b023e 0x32be26984f8995b) (w 0x2dba4d5c60d1355 0x17fc2204b6f854a 0xdb6306836c9963 0x3ae21180eb0179)) (q (w 0x1472659c2311385 0xe742534cb5879e 0xeec2f488ec996f 0xe742e643bb95ce) (w 0x96c1654cb9874a 0x32f624e88dc9977 0x320c3be4cbf85ae 0x182c235861d0aa2))) (q (q (w 0x330630d8c6d0eea 0x1d8463788b50f19 0x1dc4231841f0232 0x31be63687751982) (w 0x1dd41b78c850eb9 0x186c637878718da 0x1e1e64c873c8c37 0x8fa3c0c7811925)) (q (w 0xec1a44c6f83c2 0x14f429d84c7190b 0x324e50485fd0cb2 0x15321bcc4bb06f1) (w 0x1dd4090811d163e 0x183c6454b1f98da 0x27fa645cc6d0eea 0xb343be8a090bfe))))))))) (q (q (q (q (q (q (q (q (w 0x47c08e82691906 0x4643b081210236 0x11943b88c8b13be 0x2c7e58f8c6d0eea) (w 0x31b43ba88bd0f0d 0x9a41668b1f13be 0x4643b0811b0f1a 0x176a3c3cca3023e)) (q (w 0xdd23c6c5a90ae6 0x186c33d49df80b2 0x303c32b4b1f8f0e 0x48408f8493085e) (w 0x21c03b87808243 0x1cf405680af1202 0xc2c38e850107c2 0x2b140c48061042a))) (q (q (w 0x1de415080cf0eba 0x48408e88e50eca 0x47c08d8269059a 0x32b4641877d0b1e) (w 0x11a458f81190ec2 0x31b43ba84650ee2 0x14041fb8c788e3b 0x3445338c748e7b)) (q (w 0x1c7439e830b022a 0x9a416681210ef2 0x1df42c7811f0236 0x4643b08cad1906) (w 0x11943b88469163e 0x19da08ccc6d0eea 0x11a408c87870c36 0x272208ccc6d0eea)))) (q (q (q (w 0x1b437a8427170e 0x183c15080d717f6 0x47c08e88e50eca 0x35e08c8c6d0eea) (w 0x2b1402c811901a5 0x2efa06bc0d70eba 0xea41be4119876a 0x4763078ba48237)) (q (w 0x301a08fc66d1759 0x158c62341218542 0x186e1538c3486fb 0x217a37ac2a11941) (w 0x1284564471d895e 0x1d763078b828e7b 0x29ba3b0c0171711 0x13641e547658ac6))) (q (q (w 0x186e12c861a8797 0x313a3b8c39d15f1 0xe744e547758aa2 0x1df62508b088ef3) (w 0xf2a3c0c4d31085 0x29b421943cb87ca 0xf8c02e88f518aa 0x3041b5837107d6)) (q (w 0x126c1c1478781ae 0xfac47a49c9892a 0x132c4e4843309f2 0xd4c1ad845f18aa) (w 0x35c0608787069e 0x2436290890c8f0f 0x302a4e5c4bf17d1 0x195432c89570bfe))))) (q (q (q (q (w 0x2d3a533c2e5098a 0x19642ff84410076 0x131417288af12ae 0x18bc103843694db) (w 0x9c0218ab511ea 0xdac1b8839f03b6 0x14b42988a83146e 0x402103c0d70a42)) (q (w 0x2b1632c8a6f9952 0xacc0598acd11ed 0x624136826903ee 0x59412389090512) (w 0x75413448f781ae 0x59412388f70312 0x9fc0058247110a 0x23de20a8842910b))) (q (q (w 0x24b2564c13904d9 0xa8c30f4af9882a 0x5941444b098c1a 0x2e0e2ab8320963f) (w 0x2e26336858f1925 0x9e2452c29f1149 0x17e42fd843f171a 0x2e3623882ab0c42)) (q (w 0x14ec29e83af1909 0x27225d6c58f023e 0x35c496843718aa 0x2fa62ab8b08977f) (w 0x2fee15982b50509 0xd2a483c9070a95 0x1522603c03b0a6e 0x303e2908c0b86ae)))) (q (q (q (w 0x112c1b584131379 0x2bc64148af0986b 0x113c623c0470a9d 0xe0c34683590b56) (w 0x313e06b85ed0796 0x5ba636c5ed0869 0xa9c13b4c758086 0x31c127828898f3)) (q (w 0x128449e84329907 0x19f434b80c29917 0xa9c6304c9381ae 0x328e0e9813e9933) (w 0x1cda654c34b0881 0x162a656c3f507ee 0x17b4298852d03b6 0x5400f80209983))) (q (q (w 0x145a661c7350036 0x3246494cb5996a 0x12fc32b4cc5818e 0x332625e8518998f) (w 0x7f42e54ccb880a 0x17a45d54ccd83ea 0x172c0eb87649757 0x95432e4ccf8b8e)) (q (w 0x334616c86448cbb 0x3f410681ed18b5 0x316e087810d01f6 0xa1c14280470199) (w 0x335602a845699a7 0x198a66bc04f08ad 0x199266cc62f09ae 0x13644514cdb90c6)))))) (q (q (q (q (q (w 0x110266ec0d709ae 0xe7427d4cdf8c06 0x19b430e4ce189fe 0x35c4ea4ce38c16) (w 0x2a2e06b8a8a93ab 0x295a3e2c0d70f89 0x35c33e4a5781ae 0x3606b800c8cfb)) (q (w 0x23d2340c0d70d01 0x35c34648f581ae 0x1a0e06b86828d1b 0x1b5a344c0d70d11) (w 0x35c1e446d781ae 0x1b4e06b86d28793 0x1b3a343c0d70d0d 0x35c0dd46cf81ae))) (q (q (w 0x2c4e06b8b128377 0x2c3a451c0d71145 0x35c16e4b0f81ae 0x2af606b8abc85bb) (w 0x30fa5c9c0d71725 0x35c6244c3f81ae 0x1ebe06b87ae9893 0x31525afc0d716bd)) (q (w 0xf8c45140d781ae 0x33962aa8ca698ab 0x339e2388465102d 0x201a674c46b0ff9) (w 0x19b45f44ceb88e2 0x33be15087d699db 0x32de65b86df0e01 0x5ba678c6890dad)))) (q (q (q (w 0x2cc56686890d96 0x33d61ad854c99e7 0x33a63088ce719d1 0x33de40781330f35) (w 0x1cea67cc06f0351 0x35c1c14cfb87ee 0x33fe2df85de99fb 0x340609e86890d85)) (q (w 0x5ba681c06f01b1 0x2da2682c6d30d92 0xfd42e54d0788ce 0x133424a84fa9a13) (w 0x5400d87289a17 0xe0a686c81f003e 0xd441b54d0f8d1a 0x2d7c1344d1187c6))) (q (q (w 0x179c2f782d705de 0x183c22c4b5f8bda 0x9b268ac4271a27 0x18043284d178266) (w 0x7c40f781009a33 0x347614e8a229a37 0x128a68fccd701a5 0x3402251c6d50dfe)) (q (w 0x3406134826b0056 0x171a690c1510a85 0x348e2d88663077a 0xd640b585b70a9d) (w 0x3496451838301ae 0x349e26c83510895 0x324a44ac6811129 0x13343784d298166))))) (q (q (q (q (w 0xa745104d2b89a2 0x34b61968d0e9443 0x1962697c3490a81 0x15c43294d31897e) (w 0x321429e4d338ad6 0x15bc2b5838b0a76 0x127432c883a990b 0x212a69ac56b0926)) (q (w 0x150c4144d3789a6 0x34ee099818e9a73 0x20ea69ec5450509 0x5944844d3f9a66) (w 0x350e2d58d089a83 0x77416989d50cc9 0x20ec46e86290c82 0x1fac219832d1a66))) (q (q (w 0x351e2d58b6a9a8b 0x63c1ba812b1399 0x4024e6c56f0ad6 0xa443e84d498992) (w 0x35362be88a29a97 0x9ba6a7c1650319 0xb4c36b4d518266 0x355614787d09aa7)) (q (w 0x18226abc35706d5 0x15bc2b8841f0c1e 0x1d526adc2551ab3 0x211441d4d5d89c6) (w 0x15ac2b886509abf 0x14f4625853a9ac3 0x15bc2b581c31897 0x359605f88049ac7)))) (q (q (q (w 0x1132455c8ab0dc5 0x14c0894d67818e 0x35ae02881129ad3 0x35b624986571075) (w 0x243a6b7c3331051 0x11a44094d7180a6 0xcac1998d389ae7 0xa7413c4d398ad6)) (q (w 0x39c05e4d7584aa 0x35e6172883a9aef 0x35ee12a829d1721 0x34fe16682d71a7d) (w 0x9d26bec895089d 0x331c41d4d7f848a 0x1b626c0c7bb05ae 0x233422c4d83896e))) (q (q (w 0x19ec5a18a0a9b0b 0x45439a823d1066 0x18442b58571103e 0x20ec16b87ba9417) (w 0x282c6c3ccc718f2 0xbcc60b8315059a 0x17ec10a856b0ae2 0x15ac2b88d869b13)) (q (w 0x302a6c3c2cd0bf6 0x16ac6c5c85d0bce 0x363e11e88331b1b 0x212c6b64d918e6a) (w 0x207c50584d309f6 0x15ac2b882cd1b0e 0x854187860f1026 0xa3a6c3cd890fa2))))))) (q (q (q (q (q (q (w 0x36561758d938542 0x361e6c487d11b0e 0x357a6cbc2cd18f1 0x15ac2b882cd05ae) (w 0x9141238d4a9abf 0x14f4095819d04d2 0x15bc2b5830f05d6 0x357c642419d842a)) (q (w 0x20120cecd87033a 0xc1c57d4d4b9a72 0x5ac5134b5196a2 0x228c47a8ab50b5e) (w 0x5ae20b87eb0ac2 0x20cc34382f510b9 0x207c25286710dfe 0xe9432c816b16a2))) (q (q (w 0x10e42f484170926 0x14b41338139086e 0x14842b585610a62 0x20ec16782d5059a) (w 0x5ae6af880505ae 0x20a46af88050666 0xbcc3e8419d833a 0x1f425a8c2eb1b26)) (q (w 0xc3c1758c171b26 0x67610a819d1b33 0x19643388d8f0485 0xb3416b883b097e) (w 0x7240e18b51061e 0x36425a8c2150ad6 0x207c10a8315022a 0x9541484b5196a2)))) (q (q (q (w 0x304460b87d10536 0x6743dd8d87042a 0x3046224828a8523 0x3426c3c02b0275) (w 0x6743dd8d8f854e 0x281403486e29b37 0x365c12c8d9b034a 0x6743dd8291059a)) (q (w 0x7640ee852e833b 0xa46166827c834b 0x20da6cdc10701f9 0x204a6cec19d08e6) (w 0x207c2358d9f973a 0x368e64288289b43 0xf226d0cda11009 0x20da6d2c2cf05aa))) (q (q (w 0x36766ce819d1b42 0x36726d3c8511085 0x36760ce883708e2 0x90a6d4cd611075) (w 0x7240e1866d1a06 0x67441b82ad0c4a 0xb5c60b4dab9b3a 0x36ac6d7c83b1b5b)) (q (w 0x367465387d1042a 0x36a653c19d106e 0x329c3dd8279033e 0x367415686230bf6) (w 0x245206dc19d106e 0xa943e8419d82ca 0x36766cf8804994f 0x20a26cfc47108d6))))) (q (q (q (q (w 0xdac19583330a76 0x135c36e86fb07fa 0x1054693844b1916 0x15841ab846f100a) (w 0x207c3f5856f0ad6 0x35ce40f8d730c52 0xcac69c8a471009 0x36ae0c783710256)) (q (w 0x60c2a18a371051 0x36aa6d8c56b0256 0x115a6d5c2151856 0x36ae6d5834f1aba) (w 0x36ce16b813104d1 0xa7456688950f76 0x17c42f6841d051e 0x224c22582eb0fa2))) (q (q (w 0x36d63f5884b08a2 0x34c14e80a1121d 0x237416b87bb01aa 0x36d426585150926) (w 0x1e8c3aa82410816 0xd5c0e481c3047e 0x20ec6b98dab1026 0x15ac20585db0ce2)) (q (w 0x9042e0881f0ada 0x7240e1823f0126 0x2392050c0db0f46 0xa62560c1651582) (w 0x345412e84e30606 0x35ce30781cd0392 0x24326d5c2d91145 0x20a44028db58666)))) (q (q (q (w 0x9543dd8d631abe 0xc541758c051b6f 0x36c3d18215062e 0x36ee09988289b73) (w 0x9543dd8d6304d2 0xbac1838c05048a 0x36dc3d14dbd8f46 0x20146da8da29b6f)) (q (w 0xa5414e87bb1abe 0x36e46de830f1b6e 0x36c3d182150c1e 0x226634088989b6f) (w 0x239402e805f049e 0x5941798d4f0516 0x1fac2228db70fa2 0x36de10a80db0f46))) (q (q (w 0x1eec6dcc131031d 0x1fac44a829d00be 0xbac1478dbd8fa2 0x10744288acd0fa2) (w 0x210c2288ac10bda 0x36dc40984d306ae 0x36c3d182150142 0x36e1ab8b968143)) (q (w 0x27ee1af80c913f5 0x2e5e249849d1b51 0x19026d4c6bf0da5 0xa126dbc62b0932) (w 0x9143e88dbf82ca 0x1eec13e827b053a 0xb34699883b05ae 0x2012699c215061e)))))) (q (q (q (q (q (w 0x204c1ab89c7122e 0x67415587ba9b83 0x20a43d18ca7042a 0x7240e182410aa2) (w 0x270457c4ca78142 0x37044e384cb100a 0x1f424e0c4450c1a 0x1e8c65389c1165e)) (q (w 0x154441485d90bae 0x7240e1824106ae 0x214447649c18142 0x1f4414782eb09a6) (w 0x270440f835711e6 0x23cc3e882a50f46 0x27063d189c1103e 0x9042eb82a50c71))) (q (q (w 0x204c05081c90386 0x325c3dd4ca79382 0x85465387d1033a 0x154441485d70f46) (w 0x2840e481c30482 0x207a4e0c9c11026 0x351c41d8d071a12 0x155441481a7042a)) (q (w 0x27042ab88330b56 0x3552653c60b0142 0x20a2683c2eb05e6 0x20cc2d58555181e) (w 0x270605089c10aae 0x27064e08ca71025 0x282c3dd8cc71b5d 0xc5460b82cd04ea)))) (q (q (q (w 0x15ac2b8845f0c0e 0x270441b82f3042a 0xd920d0c0a10342 0x9fc1c881c91ae2) (w 0x85418a41a18342 0x22cc4194ca785e6 0x329c08a8735047a 0xbcc26584e3103e)) (q (w 0x27046c48836994f 0x35fa0d0cca70342 0x62416687bb0256 0x85460b88e51a82) (w 0x6843d1816505e6 0x329e0b289648343 0x175c0c4812b1a65 0x69c3d1824102ca))) (q (q (w 0x70c17987550342 0x68605082150392 0x1eec12a829d0529 0x1574504883b05ae) (w 0x6843e8860f0ae2 0x7240e182410bae 0x85418782cd0142 0x2ddc0694d479382)) (q (w 0x1e1c4024b7788b6 0x15045bb832b08ca 0x9ac09581331052 0x221c40f8d3f04d2) (w 0x91430382550f76 0x351c17587550532 0x70c3d182410bae 0x15ac2b083910392))))) (q (q (q (q (w 0x183c05087eb0ade 0x282a3c3c1a10fa2 0x15ac2b882551b02 0xa5416689c1106e) (w 0x69c6838315061e 0x183c05082150f0e 0x9da0d0c1a10fa2 0x8541878787859a)) (q (w 0x282e14782eb1383 0x282a6a3ca570311 0x59c44a4a0b853a 0x27f442180db083a) (w 0x38404186e30046 0x13ac269810f0226 0x1fac1ca8391103e 0x35563aa81a11026))) (q (q (w 0x124c25b88dd1075 0xbac6aa846f0a3a 0x22526aac215061e 0x2fc6de4d71817e) (w 0x1524249816718da 0x132c33085190a9e 0x8541ab8a110896 0x69c3d185d90bae)) (q (w 0x68440984150142 0x194c07a865098db 0x134c631810f1076 0x2014636881f09d6) (w 0x69c3d1823f1aaa 0xc3c175828f0eaa 0x70c2eb85d91a7e 0xe541c881c90ae2)))) (q (q (q (w 0x68440982150ad6 0x28450587bb04fe 0x69c5148d908bb3 0x176412182410126) (w 0x204c05081c90386 0x364440945d98342 0x90c04982410342 0x1eea121c1c30392)) (q (w 0x2840d38b511382 0x1f4417981a11026 0x30444b249c18bb2 0x5941798a0b9582) (w 0x1f444e087a316a3 0x17660d088130bb2 0x1a0c33080b313f9 0xdc40c1805d0a9e))) (q (q (w 0x1b4c2a0832b06ae 0x4b417782f51052 0xc3c09581310266 0x1eec69f826904d6) (w 0x175c5a887d104aa 0x7240e187a30482 0x1fac2b7856b0ac2 0x68440980a1042a)) (q (w 0x36624e0c5d9048a 0x224a608c9c1042a 0xb445a587d119ba 0x194c3dd883b04aa) (w 0x30441668d3f034a 0x20a42908c0f0b6e 0x15842b885d70aa6 0x68440987eb0ad6)))))))) (q (q (q (q (q (q (q (w 0x68605089c10bb2 0x69c0d08d070485 0x5ea050c0a11382 0x4720d0c04d032e) (w 0x4760bd817900aa 0x14f20d3c05508b5 0x15bc2b581990322 0x24fc3dd42438142)) (q (w 0xb346af812b051a 0xc3c0c480510226 0x19843d1817b02f2 0x112c12187550996) (w 0x15342a788290bda 0x8540e483571472 0x11522ecc0a102b6 0x183c0ba83651aba))) (q (q (w 0x118408e841f0722 0x69a4e0c1c90142 0x27043e8817d1b12 0x2840e48461023a) (w 0x69e2ec8813083e 0x13fc33b84930625 0xfdc08a85db0a02 0x20cc11e8735081e)) (q (w 0x90c4148a270b56 0xe2c2b685710332 0x56c10a856b0722 0x69c40f86110142) (w 0x69c232811c834f 0x2840e485d91026 0x2840d080d2823b 0x90c41441a78392)))) (q (q (q (w 0x11a41ab88128627 0xc4c0d38a370bb3 0x34ca189c0a102b6 0x36c422585d70cc2) (w 0x204c1a4854f082a 0x3c09584690bb2 0x9040bd818d0312 0x70c0d383130f46)) (q (w 0x56c10a838b0392 0x207c08e88050142 0x3c0958d2e834f 0x6643d1817b0312) (w 0x15bc2b5838b0392 0x474050815b042a 0x20a2189c11d190a 0x228a0b5c31302d6))) (q (q (w 0x45403149c18b5e 0x1a0418b83750d22 0x23d420c816b07d6 0xd6c2988bbf0272) (w 0x1fac2b0817f0666 0x148408e8805042a 0x69c51b8a270786 0x2840ad83131052)) (q (w 0x56c10a89150f46 0x5ae18988290142 0x6640c8811d1a95 0x9f43dd41998142) (w 0x2840c8819502d6 0x66462b8d788323 0x4744028191059a 0x4760b587bb034e))))) (q (q (q (q (w 0x2840d0829d01a1 0x1eec08e81790392 0x47605081c902d6 0x56c1218a391051) (w 0x3620b5c8130142 0x7240d0816b08d6 0x2840ca811d106e 0x6466da882882d7)) (q (w 0x1e8c08e88370aa2 0x5ac0e481c30482 0x207c6cf8b8a832b 0xa940bd823f0ce6) (w 0x5ac0bc81c30482 0x47441b80a10392 0x654152861f0333 0x7240b581790c1a))) (q (q (w 0x65608e88370142 0x9543048c970855 0x5e4306856f0ae2 0x47441b81950f76) (w 0x7240b5817b002e 0x68621683950142 0x10ac0d085d71311 0x1eec14f82550c12)) (q (w 0xe542b8842d032a 0x5c0e182410ade 0x5ac0bc860d02f6 0x47441b80a10392) (w 0x6641528008832b 0x5e43068195100a 0x20dc05081c902d6 0x35043dd40a1823a)))) (q (q (q (w 0xbcc15682ab0f46 0x368208ec2a50fa2 0x474312847308e2 0x15c425f865082d7) (w 0x182c4c441958ad6 0x6862fc88b48333 0x20120d3c471131a 0x367211fc4d311ee)) (q (w 0x5ac337881f0332 0x67441441a7834e 0x1e8c6b187bb0452 0xa9415682ab0fa2) (w 0x5ac3368833034e 0x69e2698b7c833b 0x20ec60188930fa1 0x66440984d3033a))) (q (q (w 0x6660cc8813047e 0x66211fc1651235 0x12e421e4199823a 0x183461c87d08487) (w 0x66440f86731066 0xc4e0ce883b02d6 0x269c3dd82d71539 0x19cc41984730626)) (q (w 0x67441d8199103e 0x1c9c6b1416b82d6 0xc4c4d3816b1052 0x5ae0cc881f08e6) (w 0x9ba0ccc0091009 0xfd45b1419d8256 0xd5c54143138aea 0x1c9e1fa8cae8857)))))) (q (q (q (q (q (w 0x20a421586391025 0x5ac2ab88330aaa 0x56c6838b42906f 0x1bc39a4989944e) (w 0x4546818734931b 0x115c1a78a8296c7 0x20a427f84cb1717 0x69c40983f50aaa)) (q (w 0x19bc40f861716c6 0x1e8c2ab8833106e 0x262441d41a782d6 0x20a441985ab034e) (w 0x5ac3d185550aae 0x20de2f88842834f 0x183427c8b970331 0x69c47984d30fa2))) (q (q (w 0x15ac2b685e107c2 0x66641988130142 0x18344e389531009 0x66440f8b2f0fa2) (w 0x20a40d3881306ae 0x17841f0816b0aa2 0x2842b588330ada 0x185c06a41998c72)) (q (w 0x35a20b5c16b0332 0x8a46a141998602 0x5ae0b581a70c2f 0x69e2bc85771145) (w 0x35231cc2cd061d 0x5ac40f898988e6 0x287e0b28a1e82d7 0x115c089805306c9)))) (q (q (q (w 0x47608e816a96c7 0x10da0b5c229061d 0x127459d4b978666 0x14c45ad852c977f) (w 0x304604186e296b7 0x198a631c24904d1 0x243a636c4d50b6a 0x118428a4c85811e)) (q (w 0x126458a4d0789c6 0x112a699c3331a5f 0x34fe1ab841b09ae 0x2abc6a5c6870e15) (w 0xc5c1d281d70b12 0x18a42b088dd0c86 0x128c46e4d5595d2 0x35fe3448b0e9af3))) (q (q (w 0x63a6c0cb0f062d 0xff26c4c12f043e 0xcec29846f98df2 0xd7c51b4d91826a) (w 0xe842804d9982ce 0x35826cec3eb06ea 0x35644094d9f8926 0x201442187d1048a)) (q (w 0x29d423d88910be6 0x2bfa23dc4fb08fa 0xb946634d5985de 0x2b426d0c56b0ae2) (w 0x172a6d7ca270302 0x1eea6d8c3bd0b62 0xfd427c4dbd9b42 0x1b4c0b186829b83))))) (q (q (q (q (w 0x371611485cc9b87 0x371e31584790c81 0x372631682d30c85 0x36f26e5c49f1145) (w 0x12dc6b04dbd85aa 0x37361668cc69ac3 0xb3432c4dcf861e 0x7544514dd18926)) (q (w 0x375601286829ba7 0x2a5e2908333152d 0xb646ebc225061d 0x376e1f484fe9bb3) (w 0x37762e581d70b8d 0x377e36f87010949 0x37c15e4de189b2 0x228c35786310492))) (q (q (w 0x1abe3f585610dbe 0x140236fc3a11bbd 0x8744514de38936 0x379e079810c9bcb) (w 0x15ac2a04de9814e 0xe742e34deb8ade 0xdaa6f6c57b0c82 0x1b5a6f7c3bd0782)) (q (w 0x27426f8c2f505de 0x279c42e4df382b6 0x36866d0883a9beb 0x37ce14e8df3051d) (w 0x37ce6f982eb1b19 0x153c2f686610895 0xa3c0ad83570a9a 0x5ea6fbc29d05d6)))) (q (q (q (w 0x44c6b5885b193e 0xa741c881c9051e 0x5ec02680d090b7 0x87c2c44df98392) (w 0x1c2c0c785230c86 0x1b5402c87db059a 0x105464580d104ee 0x95414e87eb0ac2)) (q (w 0x11bc1214dfb8f46 0x9e40958dfb100a 0x95414e8df9119a 0x28dc61d88289bf3) (w 0x2b846224dfb82b6 0x2f54366880518a2 0x190c290849306fa 0x9e46cb888f11ba))) (q (q (w 0x5fc1ab8dfb119a 0x1fac0e681c91bf2 0x37cc12a829d04fe 0x212c26b84d90c52) (w 0x352622cda11bee 0x31144098d9788d2 0x10546454c45853a 0x37de5a887d09be7)) (q (w 0x1a40474df9988a 0xe440e48c9f01a2 0x327e0e4890f054e 0x132c3aa8df90f46) (w 0x368462287d11126 0x37ee1a78ac09bf3 0x224c2658dfd88ae 0x204c700c4691bff))))))) (q (q (q (q (q (q (w 0x368462287d11bf2 0x368615380d4988b 0x204c2348c450f46 0x6443d14c459bf2) (w 0x37e42af8d629bf3 0x1eec08e846f100a 0x632701c5c10542 0x8a414c815b1856)) (q (w 0x4b452b4e0584ba 0x15840c7818d0262 0x2c46158e078fd6 0x36ea704c2290f76) (w 0xcc01a818f1bd6 0x382437180d300b2 0x1e8c3dd82291c06 0x1845d74dbb8542))) (q (q (w 0x17841f0840b0e6a 0x2842b5856d0ce2 0x20146f581909c07 0x1e8c1c5846f0692) (w 0x1941fc87348323 0x6442d585cb01a6 0xbbc6dd800f02aa 0x380c41982290386)) (q (w 0x207c62287bb1076 0x8a46e782a10f46 0xa843d18e031066 0x20ec40f856b0ae2) (w 0x56c514885c8323 0x1764605854f0bce 0x81a2ecc0d50b56 0xccc6058a390a8e)))) (q (q (q (w 0x20a420a85211a4e 0x35843d18553100a 0x15b43388e030bba 0x2843f5856b0ac2) (w 0x81e41d8c450f76 0x81c41981910bb1 0xfe46664191903e 0x36f416781170da6)) (q (w 0xbcc2b08c17062a 0x207c62287bb1236 0x28a6318885c8bb3 0x176410e82250da6) (w 0x158433e86830d66 0x222a2ecc2f30fd6 0x20142ec80c1066a 0xa1c06380c908de))) (q (q (w 0x31143dd824705e6 0x263406945d9903e 0x1ace6e68c17045a 0x20ec2b585710bb2) (w 0x176640f82071066 0xb3c098813310a5 0x2d3460b818f1b7a 0x17643d182af0452)) (q (w 0xbcc14380c9018e 0x20cc0c887d1048e 0x1eec3f58561040e 0x20ec08e881f188a) (w 0x35cc1468e048323 0xa843d1860f08d2 0xd46f58df8840f 0x360c40280d30066))))) (q (q (q (q (w 0x31922ecc4690dc6 0xbac3aa84e31ad2 0x81c2ec8dcf1117 0x15c415087a30452) (w 0x35462287bb0ad6 0x27342ae420788d2 0x4743d1822700c2 0x17641508d968bb3)) (q (w 0x17841f0840b0e6a 0x81c41986710bba 0x81e050856b0ada 0x11a42b585710d65) (w 0x176415780d48bb3 0x81c3e8811d08d2 0x19c40ca4207988a 0x64440982071066))) (q (q (w 0x4020c8c81f1076 0xc404981958102 0x1264402811708de 0x1ae433185b10706) (w 0xbbc6f88cdd0792 0x70c18b830f05ea 0x18a43f585610716 0x3372049c81f0926)) (q (w 0x1714331866505de 0x15844928093043a 0x190c46e83a50fd6 0x4b46f840938c52) (w 0x89c030830f031e 0x32240398c10840f 0x1bb407082070e6a 0x126469380fd0202)))) (q (q (q (w 0x11bc0678805082a 0x124c05087eb0ac2 0x18a432188dd074a 0x31143dd875505ae) (w 0xc3c1778e068b8b 0x3554291855c8bb3 0x1454265884b0612 0x89c39a840b0bbe)) (q (w 0x2c406980590bb2 0x2842b5856d0dc6 0x1eec16b88dd0926 0x1e8c419811d188a) (w 0x34c03281948bb3 0x656249838b0386 0x1762359c06501a5 0x1eec16b88dd032a))) (q (q (w 0xa843d185c5188a 0xd422141959066 0x171401881948bb3 0x237424982a10f46) (w 0x20cc62287bb05ae 0x45c5748d80832b 0xe0c37686bb040e 0x201420a84991a4e)) (q (w 0xe943f5856108de 0xb5c314864311ba 0x207c62287bb0322 0x24c0ca87a301aa) (w 0x18ec17487bb05ae 0x64462281c3039a 0x56c63545c5903e 0xbac17a8b5f1b26)))))) (q (q (q (q (q (w 0x2545d746b98ac2 0xc4418781170136 0x349c1c186bb0d72 0x11bc40284150932) (w 0x23741d287eb0ac2 0xb5c04986290c86 0x73431d82e90f76 0x207c0c88c450386)) (q (w 0x24c0ca80d50b8a 0x18ec17487bb05ae 0x31140e181cd0322 0x89c1874093903e) (w 0x222c39a87a30137 0x1b8c33a840b0542 0x345428b851501aa 0x204c23480311aba))) (q (q (w 0x73431d82e90126 0xb5c46e84930386 0x47440f8c450f76 0x35c25140938322) (w 0xf1c23c837d008e 0x224c46d82870cca 0x1f4412382f31236 0x190c46e83a50126)) (q (w 0x15840c8862905ae 0x207c62287bb0fd6 0x6460ad854e8127 0x2a5c6d14195851e) (w 0x20cc402811d0abe 0x1ae63ed80d08b8b 0x216c40fc2eb1b4d 0xe541c884ef09d6)))) (q (q (q (w 0x1d5404984d3088a 0x222e3d18df710b7 0x13ac42d8c9f0ea9 0x11141ca839109de) (w 0xc5a42dc88b0126 0x24c2b584fb1ba2 0x2e4c1f88a8a9117 0x16cc6af82d5100a)) (q (w 0x214433488cb061e 0x24c26987eb0ac2 0x1b8c0358a86931b 0x1cd404180e1081a) (w 0xe441c5888b022a 0x44c04984ef0142 0x16c46e5488b821e 0x326c46e8497124e))) (q (q (w 0x222c41d862905ae 0x19ec4c682eb05ea 0x1fac2b085c10452 0xe541c884ef09d6) (w 0x2b7442d87bb088a 0x1e8c04984d3023a 0x55c51f87969117 0x2bc2ea8d631052)) (q (w 0x20c371806b00e6 0x454183873501c2 0x1eec04980a10386 0x29d4451498d8f46) (w 0x15846af82d5100a 0x210a51fc0930fd6 0x87c4518a878836 0x33841f18a3f062e))))) (q (q (q (q (w 0x44c087898d09fe 0x1fac2b082eb05ea 0xe541c884ef09d6 0x24c2698add088a) (w 0x1eec3d1888b1066 0x134c6d3498d90b6 0xccc3cb4a3f8126 0xf846cf84f8952f)) (q (w 0x15b451f898d0bc2 0x24c26980a10ad6 0x4024c6c88b1066 0x124c2078113013e) (w 0x212c46e85e105d6 0x20ec174867705ae 0x70c4458833131a 0x15ac1c581cd0ada))) (q (q (w 0xe4427784eb0142 0x24c2698445072a 0x1d5408e885b0f76 0x26362f3854a9117) (w 0x36a51fc5ab138a 0x207c6c98b4d82b6 0x23b240fc09309a6 0xbcc42886690a8e)) (q (w 0x2d7e04984d31236 0x222c5af881f0fa1 0xdca40fc85b0f76 0x1b4068485b80c2) (w 0xfce24f83f29117 0x24225afc0c90d05 0x27ea0c0c30f0302 0x8042a549fb82da)))) (q (q (q (w 0x29ac3714b9383f6 0x1cd4026806b175f 0x24c08a80d10eaa 0x3116461883a9823) (w 0xa541758c110621 0x183c12a829d108e 0x24a635c81f1026 0x2c1a644c2291a86)) (q (w 0x2c1e1348189048a 0x9740ba888b0dc5 0x327e1508293051e 0x204c3078c890f46) (w 0x20ce41982eb103e 0x181c402846516ed 0x56c52b8c05017e 0x183c3f585610722))) (q (q (w 0x1a0c2328d6494af 0x1fac02c805d01a6 0x27245f688049913 0x13fc6aa83e31076) (w 0x32240c6830909f6 0x207c40987eb14ae 0xf2441985c105d6 0x1eec0498add0da6)) (q (w 0x20ce2b082f518d6 0x1f142f7816719e9 0x4cc096883304d6 0x1eec3f585610262) (w 0x20ce17a87a318d6 0x33841e4847b0705 0x17bc184821f15ce 0x20cc1348b070bd6)))))))))) (q (q (w 0x1fac2b08add05ea 0xbac40f88130c1e 0x1e8c63587bb0126 0x207c409860f193e) (w 0xfac50a447b85d6 0x232c2da8b131bd6 0x24c3f585610cd2 0x4ac09981871052)) (w 0x85c10f88cf04d2 0x31ac3dd847b061e 0x1878f46 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1153058410315030712),(5,1491011),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(24,120960776110213),(73,1925216),(76,77380587633793002971570244),(77,34088887328785),(80,1925297),(107,15089819494550180372486),(109,6308945958),(115,105015038664851),(116,1126021967399051411),(117,959369536913793171),(140,138554573168781),(141,9445872495206566863053),(142,2040043),(143,9335174030110769250488),(144,1121528812662087849),(157,10773132750418941878276),(158,10773348923201055662084),(159,10773348927599370608644),(170,810742502202318980),(171,1026919682631073957),(172,1026915284316102788),(181,62126568210473),(183,10846928735012546469894),(188,100067236446375),(189,95668787273862),(190,100067236438150),(192,2287666511357753499685),(195,1058446529021067324),(200,11208081478),(202,855785096551972934),(204,67102725630522853525020807),(206,90713736257556),(208,139104798572757),(210,55531914371117),(211,2292182188181463838263381710028846),(221,1806001728584532012),(259,14905446626106724917265),(287,3691421737),(289,123709555384530),(297,14905230450026009223186),(313,71335183677961894706487477),(327,104465954168998),(328,101167217803325),(331,101167217877125),(349,67623992123440),(356,138555311210687),(357,9224227824150620029087),(366,37480611392548597437677612),(368,1139539361270186146),(369,1053946228801650850),(393,68727060865121),(396,80273342496835),(400,9335174032860353724600),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(414,11953940565911115702276),(419,125358554316997),(420,116561924366468),(421,125358017388676),(422,125358554259588),(433,117661570228358),(434,13826056326),(438,136904768684215),(439,140754200223913),(444,9445872500154570481852),(446,15053034108739421585474),(448,1966147),(449,15053020595190753755202),(451,923326993851793540),(454,932334193106534532),(457,986377388634980484),(459,119860593524899),(477,436896998047211552),(482,4058707082415199346758),(484,1842030525603495980),(485,7584014415),(490,16040648878),(494,131401304367238),(500,123314603042287727034376258),(505,563003284902903825),(509,508960090515308561),(533,7584129111),(555,122060287959238),(558,60479448334398),(573,1058446524054757436),(575,52232909922324),(583,120960776315027),(584,9224385468831423414426),(593,262472305979671137239970709570),(638,436899747228942368),(666,5192923331458787924176897320853715),(706,13429788193594314358860),(707,13429788193594314358828),(708,13429734148748914294828),(709,13429788193594314162220),(710,13429788191944442740780),(721,1080994217999302828),(722,1135039063399170220),(723,5192920853161189796119410466226348),(734,16108085422),(735,16040706222),(738,1080993117413638269),(744,77380144853461015077814488),(745,5213203265182545509298726564601992),(748,990910679572619397),(753,55531042029576),(779,7584096297),(781,125906229469331),(796,12684083248),(803,68726725247036),(814,103366375415977),(821,8744567407048492089396),(830,1751936540138848260),(831,53332153114694),(832,1769950938648330244),(833,1787965337157812228),(834,50583374045204),(835,1751958533056086060),(836,1823994134176776196),(837,3318039),(838,1842008532686258180),(839,115460868882579),(841,62129789599785),(842,13826056359),(844,3252501),(846,3318037),(847,3350805),(848,3186967),(850,3252503),(852,1153060608666992819),(853,3350807),(855,39047897986187850423645998744705794066),(856,3350811),(857,14496702599),(860,1026921882258391208),(861,3350817),(863,3252517),(864,3285285),(866,3350821),(868,3252519),(870,3350823),(871,1769972931565568044),(872,14646976032994075500562),(873,1783483730447679532),(874,14352044320389790793794),(875,1819512527466643500),(876,120960776331477),(878,14499618272979467206722),(879,307041169819187842248950194242),(880,62126433837088),(881,129202415255684),(883,3252549),(884,3318085),(886,14942340130748496445506),(887,68723033915428),(888,14610298737421724516418),(889,3318109),(890,12282306695),(891,80273342496875),(892,2271892347914856037619194541916176),(894,756685010740740136),(897,1026900988382969956),(900,954843394345042004),(905,1134987379439861884),(906,1080944183911415920),(907,963850593599782998),(908,819735405523927094),(910,139102919524565),(911,486444288650321940),(915,62128917282903),(916,1008886589873487968),(926,68726255427661),(927,86871217586308),(931,16711876789),(932,968375087236792486),(942,7969961822626411634854),(944,136903694934163),(946,307042076661112988414421516332),(948,1107986125593821247),(949,810728206269186100),(951,1031448572636463213),(952,55531042119757),(954,76473745654667421699965096),(956,68726255394893),(958,68725181653069),(960,6510272594),(962,454900949786730532),(963,101167217918013),(966,9445818460806795092077),(971,454900949786730537),(983,2150098844208105591415719610859524),(993,1107986675685179539),(994,2150098844208105591415721020260358),(1005,8412544059460740776073),(1007,1117012568181407864),(1009,486444289120182308),(1011,77380144857964065217847501),(1012,70126147096801536703266948),(1014,77380587633869427754893516),(1015,77380587588826834210062549),(1017,68727060865041),(1019,1116972980930379896),(1021,131953475838004),(1039,1925207),(1051,6308945971),(1057,6308946002),(1058,1139548160517644476),(1059,1107989974287311029),(1060,846777897163497605),(1061,8389378110),(1062,11611185306),(1063,563009333223923780),(1064,6308913214),(1065,144296340263207871467024375518977994047492),(1066,108313439240333),(1067,5839028232),(1068,828761849185247365),(1069,43985163067409),(1070,8188207166),(1071,120960977666261),(1072,8117549289861515722885),(1073,67624126308374),(1074,1013432525396541492),(1075,51682885394454),(1076,138003475005653),(1077,9445872506202152960213),(1078,34088551882774),(1079,105015374364819),(1080,103364764524684),(1081,8744711522236567945300),(1082,1153060609405583580),(1083,7382802502),(1084,12950091770787864870978),(1085,977373484559269928),(1086,101712879058984),(1087,55530907795492),(1088,9335137996365948010692),(1089,8389509214),(1090,32040150029353239517102089),(1091,1108009217821393055),(1092,60479448473670),(1093,12349415557),(1094,8389509182),(1095,6863004042621361627236),(1096,8188051511),(1097,8389378103),(1098,2435213424755130548228),(1099,135802304004277),(1100,3173137230899041058820),(1101,30240126828564),(1102,30240126607365),(1103,3691380768),(1104,9445872508951536042172),(1105,262470492037476332793191841836),(1106,1153058408301519029),(1107,103366442524819),(1108,855785096552456327),(1109,74357608731799434285858948),(1110,63777626210742465494925444),(1111,1153060609606779061),(1112,963872030854643752),(1113,7584071742),(1114,139102718173394),(1115,101708449873960),(1116,1842001935952134150),(1117,1053947328648847525),(1118,1153060609002676412),(1119,139100570427570),(1120,855785096552505513),(1121,139100570443957),(1122,9445854497302006636713),(1123,1044936279962443912),(1124,1013428677844189343),(1125,6510305342),(1126,116010826260646),(1127,6308741171),(1128,1013432526134640680),(1129,46733808001044),(1130,1153060609606820021),(1131,118209849352246),(1132,4026982432),(1133,32989040254996),(1134,8389361724),(1135,8389492796),(1136,1121512867863625780),(1137,136901613240372),(1138,3691397158),(1139,486444291267928132),(1140,1008928926440472731),(1141,8265105224756295360654),(1142,53332153090118),(1143,45633759518740),(1144,13221101638),(1145,53332152868905),(1146,262468981064678267941168398340),(1147,6308946005),(1148,563003286044147789),(1149,32989040255012),(1150,67627213692964),(1151,101167352160420),(1152,139102919516319),(1153,9224371956933029675167),(1154,9335097462319832735908),(1155,60477300727846),(1156,34088551882790),(1157,1013428677710028996),(1158,55529901039657),(1159,999899184512622734),(1160,1243022085866012679),(1161,9076852027745256251554),(1162,454892702644117542),(1163,51682885673030),(1164,8389492828),(1165,3691421734),(1166,486444289657053225),(1167,8855464076159572877366),(1168,5192920853161189796119410466488524),(1169,62125158744072),(1170,68727664943149),(1171,563017031214342189),(1172,4612235519708495314993),(1173,55531511914516),(1174,55531511914578),(1175,414377898519330836),(1176,68727664771125),(1177,8389361717),(1178,122058542899359),(1179,117658348167263),(1180,1026919676791791668),(1181,1026920776303419446),(1182,563017029805252677),(1183,846777897297813668),(1184,12818792558),(1185,990895284665180300),(1186,136901480063140),(1187,53332488224785),(1188,67623992074260),(1189,130299711848496),(1190,563009333827764284),(1191,68725651431484),(1192,563000536661000252),(1193,55531042111558),(1194,138001327235236),(1195,9445872497403912167588),(1196,1153060607593193636),(1197,508962286787174438),(1198,101167217918125),(1199,120958896709765),(1200,136901949841589),(1201,9335097462319832473764),(1202,51681207705638),(1203,436895898602676292),(1204,8634089648575770771615),(1205,53332488675360),(1206,1153060608667197628),(1207,118761551708253),(1208,454892702174330888),(1209,120958896824467),(1210,936845491127328910),(1211,68725651243059),(1212,8892267487367984693388),(1213,1031445275444158597),(1214,963862685744357416),(1215,563003285842878496),(1216,115460667596947),(1217,115461003141267),(1218,117110270582931),(1219,72543814246061062355009672),(1220,16711950520),(1221,114358941237381),(1222,8255291430),(1223,1085481870748164238),(1224,120960977436831),(1225,104464276152462),(1226,1153058409375531177),(1227,563017031214735452),(1228,1121531562716471465),(1229,999917878962200759),(1230,136904097587413),(1231,1135011022027194523),(1232,125355601207437),(1233,122056462196878),(1234,32988100558865),(1235,1121531562716496053),(1236,67077793366063),(1237,140754200363191),(1238,68725987008567),(1239,1153058410315186389),(1240,1121531562716569781),(1241,120960776314949),(1242,8302025743849005637831),(1243,118761685950660),(1244,136901949841586),(1245,454896551270432809),(1246,120960574963781),(1247,60478978572310),(1248,2292187139941215097370564656316460),(1249,7674638264415529607304),(1250,8188207198),(1251,9445854497301537136824),(1252,123314344747336099095494722),(1253,9445872508951536083125),(1254,8671001082941843775496),(1255,7583875110),(1256,7584014374),(1257,120958896939173),(1258,4095582550115855319084),(1259,5570609190),(1260,7933050312383834423430),(1261,60477837598761),(1262,118759605198983),(1263,9194569796),(1264,972878686260101287),(1265,7584186416),(1266,16039591974),(1267,8255291462),(1268,414377900465856583),(1269,77380587354615461377253444),(1270,8412525993378942713876),(1271,9445746394417134698655),(1272,9445818456959042117839),(1273,1153045214162190541),(1274,563017031214735420),(1275,62126970707985),(1276,71937838568131166416920721),(1277,5838921735),(1278,6308945942),(1279,9076798001593969295398),(1280,1108009218291196117),(1281,8117526774608332341284),(1282,846777897163235461),(1283,120958897053855),(1284,9445872513900143747260),(1285,391847256133017638),(1286,131955623321684),(1287,131955757547591),(1288,5839142934),(1289,1022420481855627428),(1291,124806919266468),(1292,9445800442560801079501),(1293,43985028849681),(1294,999903582626242705),(1295,60478978449449),(1296,1031424932129947781),(1297,1107986675685302447),(1298,7583694865),(1299,7382802470),(1300,7583809595),(1301,101167351193639),(1302,8191210153823593423007),(1303,999900284628361375),(1304,563012082606710825),(1305,8892344050210917417096),(1306,120958896873605),(1307,6778568742),(1308,6778708006),(1309,118209849516195),(1310,1139534415280120018),(1311,7584071718),(1312,1130533264211607716),(1313,77380587570812985120686244),(1314,1135032458745126981),(1315,14430150852),(1316,860283745827127432),(1317,1026941673937371301),(1318,8412706192896019570856),(1319,62128917086216),(1320,56826302738913760392159300),(1321,382843355748802580),(1322,563000534983155732),(1324,9445872497403912192181),(1325,62129185415209),(1326,1139540462862303411),(1327,508967237811044429),(1328,1130538760897487046),(1329,60479917973545),(1330,7584178224),(1331,1153060608197435573),(1332,118209446625427),(1333,118209647992979),(1334,1153060608130326709),(1335,1080994217999433916),(1336,34088551628819),(1337,53332421550148),(1338,53332421550112),(1339,45633893752854),(1340,307041169708493863709275947074),(1341,307041169782294350802996265026),(1342,9261373529272213979198),(1343,53880767832105),(1344,9150589481488032718968),(1345,7584129094),(1346,34155881006742070077235208),(1347,6308978775),(1348,3691388975),(1349,18777495616068704296262747039990136876),(1350,247725470047715335),(1351,76473782525615021933346836),(1352,130299712094288),(1353,6494033124102203572359),(1354,508960089911697440),(1355,454910295635566633),(1356,138553766846531),(1357,16912310332),(1358,68727060865084),(1359,76168193357942347430658172),(1360,125358017388685),(1361,1026941675615436988),(1362,8389484636),(1363,549493036112371767),(1364,68725651243067),(1365,8412706206640183353512),(1366,68727060865116),(1367,8187682863),(1368,1013428677844263047),(1369,6308634671),(1370,307042983687519092713074475052),(1371,307042983687519092713074475057),(1372,1139529467276443844),(1373,486444287844851717),(1374,307042983687456031321362907180),(1375,7181475876),(1376,4698071081),(1377,247725470584791078),(1378,9445872508401713119420),(1379,68725651120160),(1380,454892702778163205),(1381,8389361723),(1382,6576857095),(1383,6778396719),(1384,7248584740),(1385,6577446991),(1386,7248584772),(1387,55531578957860),(1388,876638),(1389,6308741179),(1390,770107),(1391,454917444675936324),(1392,6778183687),(1393,1153060609606778989),(1394,563005483322286121),(1395,67076719501344),(1396,8389091360),(1397,37782953708079925550268453),(1398,108312969494662),(1399,184668476852469765),(1400,1026940575633997924),(1401,3221610528),(1402,118761684983879),(1403,12684599388),(1404,55531511930965),(1405,67076719501374),(1406,7181475908),(1407,7382483003),(1408,8154384208672582598789),(1409,8154397726069541183630),(1410,8892262985418564313228),(1411,609123930056617366231785480228),(1412,1153058409375260841),(1413,2271899778577775274351287710793772),(1414,2271899778577775274351287710793789),(1415,1819512527466668073),(1416,981902380337037398),(1417,262471701406026817888745537580),(1418,50583642480708),(1419,1139547059999326328),(1420,76473266007791356970631330),(1421,6778552356),(1422,116004651442244),(1423,30239925542934),(1424,1026939476592181380),(1425,8892262976071775912072),(1426,216198623388565511),(1427,70730573144656898594324686),(1428,14942340134597927993410),(1429,14610298741271156064322),(1430,136903963369685),(1431,55530035273769),(1432,1080987069898653895),(1433,53332622442513),(1434,103366442524835),(1435,1108007568553951303),(1436,9297978721614351212598),(1437,6789217039383924539477),(1438,8892267488467496321164),(1439,1080983771162443888),(1440,68726725247067),(1441,8389533758),(1442,120960037912721),(1443,8892267488468435869836),(1444,15089670863666976956420),(1445,68726255534157),(1446,11207950423),(1447,130307430326404),(1448,5838921769),(1449,3691397167),(1450,30239925387271),(1451,6577332303),(1452,810740302977540228),(1453,88255311515560969450618884),(1454,68727664902197),(1455,119989097627488584571437060),(1456,104465954168871),(1457,8191327264457878913183),(1458,8191282197671789592710),(1459,8389533790),(1460,9335174032859279851704),(1461,563012083211083824),(1462,9335178533710866424028),(1463,139104932864183),(1464,1139534415280120004),(1465,9445872513900143747292),(1466,6198822166328306073640),(1467,1108004270019068110),(1468,9076770962951963558023),(1469,130298906689604),(1470,62128917299232),(1471,6198763614035793444904),(1472,9335174032860353593528),(1473,9335174032860353331369),(1474,14966907014),(1475,9076770979996205899910),(1476,76473745654669071571648700),(1477,999917878961381477),(1478,9445854490153905987752),(1479,8560320682280388829348),(1480,8412544059460740776068),(1481,6577184815),(1482,120960977641668),(1483,55531042127892),(1484,828762945139515479),(1485,1121496924476006559),(1486,6510272597),(1487,83722024154955344087973954),(1488,9335174032860353700024),(1489,12349218949),(1490,1108004270019092678),(1491,9445818464107209556049),(1492,9445818464103182475345),(1493,62128715882575),(1494,626472924403049034315885871288),(1495,8670938088079847637124),(1496,55531914567716),(1497,6778691620),(1498,123709823836373),(1499,97318054715526),(1500,9445872506202488479932),(1501,6973648462321869226120),(1502,3691397142),(1503,6789217039383924580437),(1504,563003835330240562),(1505,118759605215365),(1506,1013431976446263501),(1507,66498779337639293068157062),(1508,9335065929974743187652),(1509,549493036112338997),(1510,12818284592),(1511,1085480221950484616),(1512,1108007568822436055),(1513,53330340872209),(1514,123709823819986),(1515,3726683693040301154325),(1516,9335137994716412084412),(1517,990904630581084305),(1518,7248584771),(1519,7584202769),(1520,9335137992517187502225),(1521,999912929481842847),(1522,125906699329705),(1523,6510272579),(1524,1153058409979240617),(1525,1013431976714764369),(1526,16980304085),(1527,8892118853186917335176),(1528,77380144848956864486310063),(1529,9194487876),(1530,14497128581),(1531,1108004270019068111),(1532,136355080077353),(1533,33539064520742),(1534,9076798001593970188423),(1535,999914030134444191),(1536,118761551708365),(1537,136904768659639),(1538,968378385771675814),(1539,128106796458149),(1540,563003285440184388),(1541,7382777943),(1542,1013423728363954335),(1543,7382802519),(1544,8670938089730591744033),(1545,14496088132),(1546,136901815607474),(1547,4026982448),(1548,11878760503),(1549,5350195369497797820471),(1550,14765711573),(1551,12349415569),(1552,1139547610023633106),(1553,999917878962151559),(1554,15101239480),(1555,34087612186641),(1556,1013430876934635615),(1557,1769481),(1558,118759605215367),(1559,8188207159),(1560,9335137996365948010660),(1561,76473118411324070242320516),(1562,8117526710835718258758),(1563,3691421718),(1564,8389533751),(1565,125906363785385),(1566,981901280825409620),(1567,2150098842696837627422493162651652),(1568,1121528813736091831),(1569,8449455565305607004329),(1570,1058447079784226940),(1571,60477837336583),(1572,262470492037476332793527459884),(1573,71335183677961894102401192),(1574,71335183677961894706446504),(1575,2292174758425202099774611255345156),(1576,10847126906591229837318),(1577,86871083065377),(1578,2150175605558518084890695901233196),(1579,563003285440069692),(1580,117110136324243),(1581,8634076146570498400410),(1582,633901773896631326170330546338),(1583,563017029805056045),(1584,1117015867253227704),(1585,32989308690468),(1586,123709958054086),(1587,563000534513369133),(1588,391858251249369095),(1590,8188076111),(1591,851277648030400656),(1592,16711876791),(1593,5839167510),(1594,10846928735012546469897),(1595,2150158270771006118239627001348102),(1596,103366241173673),(1597,9482761497897642754217),(1598,136901480038463),(1599,136903493566660),(1600,14832083004),(1601,47832447107091),(1602,67102983866921087895994502),(1603,828762948495548575),(1604,982995423516832962750674182148),(1605,563017029335531597),(1606,1139547610023649464),(1607,139103322169557),(1608,116010826244260),(1609,2435204416456364179460),(1610,59928753053766),(1611,140754200223925),(1612,9150593984538441326761),(1613,68726859505751),(1614,901258132033129809412350246956),(1616,12349415559),(1617,10773348927599706152964),(1618,1153058409375604920),(1619,51681207705641),(1620,8412706206641659936900),(1621,1117015867253227656),(1622,131951059804241),(1623,53332488675408),(1624,138003474981060),(1625,7674633757517367353480),(1626,1153045214430691535),(1627,2515281262251981731508037960171586),(1628,62128648724528),(1629,9224227824150620070047),(1630,68725986992188),(1631,68725986992181),(1632,110016824881920224040419396),(1633,981897982155816976),(1634,26296571794562482562048004),(1635,1139548160517742780),(1636,1153045214564843725),(1637,1153054010859307213),(1638,62127776063527),(1639,2515298598550835422096582739853378),(1640,68727664771117),(1641,10256777048639016419346),(1642,999917878961823879),(1643,999917878961578119),(1644,7382720599),(1645,60477300727830),(1646,262472003526792244406432153644),(1647,124809335447748),(1648,53332622811168),(1649,9335174030110970544343),(1650,1121522215793647785),(1651,119311306784854),(1652,136903760986196),(1653,1121528263174127700),(1654,1139547611097129129),(1655,1135008822265348150),(1656,262463237744553761983627837444),(1657,1987839565565245217160819562946564),(1659,8412679160296561352741),(1660,6789194545579406164113),(1661,1134986279256858705),(1662,2150158272886700134584118252052486),(1663,72846488539933675269521582),(1664,2028404386586195586886435954900998),(1665,118759605215377),(1666,262460819745340580137078677510),(1667,8302025743299115614367),(1668,62129789739056),(1669,436899197473169440),(1670,1008926177124515936),(1671,262470492037476332790507159556),(1672,53332153065540),(1673,999917878962176183),(1674,999917878961954963),(1675,454892702778335252),(1676,1153060608667254963),(1677,15906603181),(1678,135252212621487),(1679,122060287959175),(1680,8707908163811694452869),(1681,67077793480783),(1682,144294679154210597713272527764579147939861),(1683,5839142991),(1684,2435204417556077133828),(1685,119687567288493311217205314),(1686,2150158272886700103058918511525892),(1687,68725584339012),(1688,1153060608667295932),(1689,68726255476821),(1690,9445791415012325826645),(1691,68725987008574),(1692,1058473466787438661),(1693,454892702644117512),(1694,499953988624900146),(1695,745559),(1696,34088551882793),(1697,7584096304),(1698,5192878747176199885427533897252917),(1699,2150098843603458205158820479647748),(1700,76170591758967940576673932),(1701,1643872141999194156),(1702,20771479616327491572077834781940203566),(1703,30239791325192),(1704,454896551270359060),(1705,122106119944511073196294188),(1707,5839126596),(1708,901179),(1709,1058464124227739829),(1713,1058473471150293160),(1715,423386199232012307),(1716,999908531435200647),(1717,999903582089371783),(1718,9224435015572068991069),(1719,129207917781061),(1720,210469755947025351500909035524),(1722,12282405028),(1723,945860937055060115),(1724,2535563672762327766641307690745916),(1725,1026921332502495364),(1726,215426352397799705313294729220),(1727,262463237744567271133242507268),(1730,74357129233564150646890662),(1731,10773132750418941878293),(1732,55528357437448),(1733,62129789657150),(1734,7584014398),(1735,12148088968),(1736,454917444138770437),(1737,104465886945446),(1738,100616656699455),(1739,15101255864),(1740,55531176009735),(1741,1004423676002009247),(1742,53331481591816),(1744,14496997545),(1746,1842030525804879918),(1747,6308945982),(1748,1319612968828518444),(1749,2535563670948496279326199804018734),(1750,68723168157744),(1751,495455339417051177),(1752,62128782958640),(1753,562979093835227141),(1754,55531041890345),(1755,68726725238869),(1756,238717171281231877),(1759,34088551858217),(1760,62128917299292),(1761,17613609726801645310645872814238875652),(1762,62129655382057),(1763,68726725271643),(1764,68726724976693),(1769,2150158270771006118243477641109550),(1770,14647012043646870560774),(1771,62126568210477),(1772,68727060545581),(1773,1010193228122421062065237540896),(1774,62129789599789),(1775,307041169819187842248950251586),(1776,2515281263158860604197091989356610),(1777,436895898468458528),(1778,2292174755704676234238832587186220),(1779,999920623982592141),(1780,67103537242213454141571208),(1781,129207985799332),(1782,563017031214809165),(1783,6375989316),(1784,222108462866476),(1785,563017029469773901),(1786,62129789517886),(1789,13355114537),(1790,999917878960906281),(1791,972895725401071657),(1792,1013428122047406121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695792,get4 s2695792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4408a8c1f0e69 0x61c419c2a10126 0xbcc653418788f6 0x28560c387d108f7) (w 0x295e669800d0d4d 0x9a402380b30056 0x91c46d886d1212 0x1cd40378d8f0f76)) (q (w 0x24c3f58311022a 0x1e8c635c81f05e6 0x61e0c387d1142a 0xfdc30d8d6f06e9) (w 0x1bc03487350dc6 0x2856049805900da 0x304427d849d1889 0x95414e8805052a))) (q (q (w 0x3116049860f1ab6 0x75410b849d05b9 0x24c2b0831509f6 0x5943d14c9f8f46) (w 0x207c4098c450fa2 0x17402f889899eb 0x93c64f830b031a 0x33d4145828517f6)) (q (w 0xbcc3d181870fd6 0x204c3dd8c450fa2 0x1945d74899903e 0x34c3aa8735006a) (w 0x307424984fb022a 0x22644028465148e 0x1eec049881f1026 0x29445df8d6c9133)))) (q (q (q (w 0xd2c52388050666 0x24c2b5838b0ae2 0x51c414881f1026 0x61c1668be504fa) (w 0x22663dd8899054e 0x15ac2b88413151d 0x19a446589d4951f 0x13ec27c830707d6)) (q (w 0x15ac2b886570926 0xb5404982cd0fd6 0x61c16b883b059e 0xcd421c41879132) (w 0x1a0424980c11133 0x33407086a301fa 0x2ebe05887eb0eaa 0x20c02b8453121d))) (q (q (w 0x72408a87550e6a 0x7742e644538126 0x1484442818a988b 0x1e1c18848858266) (w 0x211c14a82eb1822 0x204c3078255053a 0x29ac3aa4c11903e 0x37aa64fc81f1026)) (q (w 0x24ac21c88290656 0xa1c14280471a52 0x1eec3f5824504e2 0x24b4199887e84e3) (w 0x4ac0a9882910ff 0x124c011827104f6 0x15c42b587bb0cae 0x18241228dbe84e3))))) (q (q (q (q (w 0x29c267ac56f0ae2 0x10cc19a8c931a52 0x1fac2098a8f1aab 0x15c42b586570926) (w 0x17c41b48432951f 0x59456082850316 0x33d42fd827b0256 0x9c4371803f151e)) (q (w 0x15c432b8493193e 0x9c63dd82f30ad6 0x9ec49681531051 0x1772547c6070826) (w 0x19dc2e281530aba 0x2a3c67a85fb04f6 0xbcc050856b0ada 0x20ec24e84ef085a))) (q (q (w 0x1eec60887d104e2 0x47604987a3023a 0x15b63f58d550869 0xfc2b685f11b7d) (w 0xbcc64f811d0dc6 0x1f44138883b093a 0x24c3d187bb1822 0x15b40238284823b)) (q (w 0x19144a785eb10c6 0xc4427982e51076 0x1eec0498187059a 0x17c6bf427185e6) (w 0x624126824f00ba 0x4ac0b282850316 0xbcc3f5856104fa 0x30443e88271023a)))) (q (q (q (w 0x294a08ec7a30f76 0x1b4c19589cd1912 0x4cc096803d1052 0x9c61848b070256) (w 0x124c1f08501060e 0x1ac0398101015e 0x724371808f0046 0xbbc05085610722)) (q (w 0x44c08780e105ea 0x183c26582eb0eaa 0x24c0c3881f1026 0x3014303845e8adb) (w 0x132c3aa8d6b1ad2 0x61c40f88130c1e 0xc5c10f88a28b8b 0x1fac2b084f30936))) (q (q (w 0x140241dc093030e 0x2bc1f0883b04e2 0x8c0358073059a 0x1714371808f0ada) (w 0x1d54087811301c2 0x133c26a82ef05ea 0x15841c881c905d6 0x24c0c384cb0142)) (q (w 0x9c640f88130c1e 0xf22b6c4271305 0x17546b18157068e 0x1ac057840d0ca6) (w 0xe2c2b881c300e6 0x13bc050856b0722 0x204c2b686e30126 0x4546134157903e)))))) (q (q (q (q (q (w 0x1cc0ab8d488ae3 0xe541c5856d0dc6 0x207c409809309de 0x175469a8d4482af) (w 0x17c1968d3911ea 0x15c1a7837306d6 0x34426784d5051a 0x5544c380ad07c2)) (q (w 0x3c01f80830b8a 0xe440e1815700ca 0x13bc05087eb0ac2 0x1d54130842d030e) (w 0x47413885710e6a 0x1aba0abc0930f46 0x10cc21a832d017e 0x117c26784d50826))) (q (q (w 0x61c265839106ca 0x207c409860f0126 0x5541a48dea851b 0x2a5c414828d001e) (w 0xc3c279821f042e 0x9c40ab82cd0622 0x1e8c0c3838b0386 0x4741308093085a)) (q (w 0x55c11f87d082af 0x1f4208ec7a3023a 0x1194265899b1582 0x61c1a7881f1026) (w 0x201423287a308ae 0x207c40984cb023a 0x2854068411d830e 0x14020abc11d054e)))) (q (q (q (w 0x40408a83f70926 0x1b403780810e6a 0x24c1c581c301a2 0xbac37a88aa8387) (w 0x70c03682cd1066 0x204c30782a101a2 0x14f20e1c11d103e 0x15bc2b585530296)) (q (w 0x24ac2f68bd684e3 0x20a4199828d925a 0x2bc249840d04e2 0xe441c580730202) (w 0xb3404984ef0142 0x7243718c8500da 0x2ebc0c384cb0722 0x21b44848047059a))) (q (q (w 0x1f44635875505e6 0x55c3dd811d0386 0xccc09e4093903e 0x2ec05f84371136) (w 0x1a8c35e8cd30006 0xc540fa86cf0d0e 0x24c03480d308a6 0xb3c436890902b6)) (q (w 0x31ac179824705aa 0x55c3dd81c30fa2 0x5fc40f88130ac2 0xe441b24093823a) (w 0x266c22b87550332 0x724049880508ca 0x132c40f8813039a 0x3043414093830e))))) (q (q (q (q (w 0x1bb409786d68143 0x4be33888d4823b 0x55e19c8adf0865 0x61e33884bf12b1) (w 0x112c0ccc3c31105 0xdfc25241c389b2 0x6661e081988393 0x12640e6c62b0c89)) (q (w 0xdfe3b8850084e3 0x10ca1c5c5830c85 0xae412943918672 0xe56025818a8573) (w 0x135c62481a50715 0x158637f84a488a7 0x15ae09f81b704a5 0x15be32b86270cc5))) (q (q (w 0x32722e2c6711395 0x1b54451870b0c5a 0x18b432146af8932 0x15162a285f28dc7) (w 0x158636a86af0ac1 0x199239ac5c71061 0x1d560c586310a8e 0xe0a3d1c2f30cc9)) (q (w 0x328c0c547bb865a 0x6323e8c1651a9e 0x2d723f5c18b1946 0x94a402c5630ad2) (w 0x37cc1c148138d12 0x207e26b84d90c52 0x20a616a813704dd 0x230a1c5c2d90715)))) (q (q (q (w 0xb442b04833853a 0x1b8a2b0c4991146 0xd44687483b85a2 0x8a45324863866a) (w 0xd740b088a29157 0x28fc51588b29187 0x25660128aee91ab 0x261e012802b031d)) (q (w 0x32a4e6c29d0fad 0x159c2f94a158d16 0x246441c4a8f8ad2 0xb541374adf8ac6) (w 0x3046b84aef825a 0x18bc1c14baf800a 0x2f5e33486670786 0x2252608c1d7031d))) (q (q (w 0x146944c27800a 0x19a2642c04918d7 0xbdc56d4c898b66 0x91c0968852993b) (w 0x328e2ce8540993f 0x32aa64fc133193d 0x20c02b4cab80b2 0x18c4159866699eb)) (q (w 0x1bfc1a886d49a1f 0x1bc269ac3a1094a 0x206a69cc4a10932 0xb3c6a34d45897e) (w 0xb4c6314d4985aa 0x7261bb81c898c7 0x1d6a1bbc18306e9 0x4c444d4d55897e))))))) (q (q (q (q (q (q (w 0x6745214d5b8182 0x163c5ec8671059a 0x290e25f881c833b 0x218e196835910c5) (w 0x1c3c26886f30391 0x2bbc56b858b156a 0x105421a871f08fe 0x1141ca4d5d8266)) (q (w 0x11c020818a872b 0x20e21cac395089e 0x20744138831033a 0x124c19583a11bbe) (w 0xff26afc435086e 0xe541b98267040e 0x35c37d886300ba 0x10541c186ed0dba))) (q (q (w 0x89c08b4207817e 0x99c6f8830f0622 0x89c5834d61825a 0x2dcc17587330bea) (w 0x19c4132826317c2 0x209c3e78a430cca 0x15a42b2881d151e 0x81e196820684c7)) (q (w 0x18cc6614733800a 0x146439883ff16e6 0x132c50d867117c2 0x1054219849311ee) (w 0x2c1c6558374960f 0xe74222842d0c22 0x1ccc2198ddf0732 0x13646af84cb04c6)))) (q (q (q (w 0x1447b84d309ae 0x20c41034263882a 0x78c17e82408e67 0x21c05680a90226) (w 0x286c02c87370802 0xe641ce8b3f06ea 0x39439984331bbe 0x1f4c3ab84bf18b6)) (q (w 0x98c41887891042 0x135c26c8d5f0996 0x105400288f709a6 0x20e410341e38126) (w 0x377c1ce8d56840f 0x78c41c82070866 0x134c00284151abe 0x78e47b84d909ae))) (q (q (w 0x1a341c18ad70721 0x2afc1ca80c1017e 0x13640f181331aba 0x23dc002841509ae) (w 0x17342788dde83c7 0x11fc57783a10eca 0x36c44558435086e 0xe8c2e642078452)) (q (w 0x98e65c8dde8483 0x98a1c8c03716b1 0xe0a131cdb108f2 0x1d92120c3e90482) (w 0xc5c27a85cd0746 0x35c1ca812d04ce 0x8a46d888ab0482 0x9062668415040e))))) (q (q (q (q (w 0x35c18b82670729 0x90421989c909e6 0x81c1148db11156 0xb541874241882a) (w 0x19841d187650e67 0x8a46d886930b9a 0x35c6b08394960f 0xe6c1c186ed0d76)) (q (w 0x98c21984d7160e 0x22ac6d882070482 0x23dc00284150452 0x1741b941e383c6) (w 0x906125868c840f 0x1c7c136833b06fa 0xdf60998435086e 0x92c38fc3c11af9))) (q (q (w 0x10dc136837d0676 0xdf60998005082a 0x2b5c23c8d2b0949 0x1a0c38283330866) (w 0xdf406080bf01ae 0x78c0998abf072a 0x78e47b8005082a 0x1bfc22780c70cf9)) (q (w 0x2c1e1d084a51a6a 0x2c1a59fc0c7089d 0x10d421b847f09a6 0x91c6348a8f1ab6) (w 0x19842a74b07882a 0x1eea5acc1651a82 0x91c54784d709b2 0x1eee00280d7082a)))) (q (q (q (w 0xe7458f844906d5 0x1eec2198479094a 0x23dc58380d70e0a 0x78c20a824718d2) (w 0x78e47b84d3000a 0x1c2c1c18db10b11 0x1f1433e868d042e 0x92c137813115de)) (q (w 0x2c3c59244a584d6 0x1c1637688a300ba 0x63438582170d0d 0x1a4c02080470b12) (w 0xf041de83c7089e 0x92432184a50e0a 0x2bbc1358a9b0bd6 0x153a252c63b05ae))) (q (q (w 0x1c16451816113aa 0x1eee2a7818306e5 0x113c1de804106e5 0x11fc25084a4960f) (w 0x129620a8005086a 0xe54592c8951421 0x2fc060841504ca 0x1c7c69c4cab800a)) (q (w 0x30420a83950d06 0x129238fc005017e 0x35c40f4cab9956 0x32ac54780051973) (w 0x2372661c4a5082a 0x10c4661839504ce 0x23dc0f184a5082a 0x34d6065844e9987)))))) (q (q (q (q (q (w 0x341c186a70782 0x304002841501ae 0x1741b8400d817e 0x8a43574d5b86b2) (w 0xc3a357c4a1042e 0x11e437686af1be2 0xd7c4e746af8942 0x18a4321858902ce)) (q (w 0x2a3c00286ed0e1e 0x13642508479082a 0x1c7c0968267001a 0x330c21984790942) (w 0x23dc2528cab151e 0x24b2006c41503c6 0x2afc1ca837d0e3e 0x23dc20a800d0266))) (q (q (w 0xf1c3dd400d83c6 0xb4c1ab8705077a 0x11fc13584a1025a 0x91c54784351136) (w 0x23dc0028cb9082a 0x91c6348a8f03c6 0x2842006c00d082a 0x34d20f1c68d0172)) (q (w 0x1436e86a30eaa 0xbc01482530572 0x1bb41c181e30006 0x10dc1d0847f000a) (w 0x17bc5698415086a 0x94e361856a83c7 0x1bb41e083bd040d 0x1c000839504a6)))) (q (q (q (w 0x10dc23f83a103c6 0x23dc0028415086a 0x20cc3e741e3801a 0x78c00687b91072) (w 0x1ed433887bc83c7 0x2a3c0028de0840f 0xe8447b847f03c6 0x78e20a8435086e)) (q (w 0x113a129c3c1160d 0xae602e87eb008e 0x94c37686c306b2 0x134c0f142538002) (w 0x2cc50841e391ee 0x1420a8b2486fb 0xcb4129837d005a 0x1c8a129c005082a))) (q (q (w 0x2f841f0837d9436 0x94c21984930a32 0x132c20a87bd040e 0x10ca252c7b50f72) (w 0x15ae114825304c6 0x1420a87b9094a 0x4ac1ca44a589ae 0xa7405a881311fe)) (q (w 0x6e600281b9151e 0x1f4a38fc5fd0a75 0x1f4a3aac7cb0ce2 0x20cc3e687cb1396) (w 0x1eec41987548f77 0x22ac2b544a5894a 0x135c0028415094a 0x1641298856894b))))) (q (q (q (q (w 0x20e43e089cd01a2 0x3447b84d7094a 0x78e47b84d303c6 0x552252c0c714e1) (w 0x2d440f1456b8b3a 0x73e04981ce83c7 0x169a2e9c0930ba5 0x24c17045a78126)) (q (w 0xb8e04982e285c3 0x24823ddc09312d1 0x24c45d47eb8126 0x22ee04989129027) (w 0x6a00ac0930029 0x24c00f401b8126 0x244e0498b26803f 0x2c62490c09318b9))) (q (q (w 0x24c62d49698126 0x272e1ce836a8127 0x18ec0f149cf9bbe 0x146494a7182fe) (w 0x4fa58cc02d160f 0x2cc44a413f83b6 0x6e43e74895800a 0xf0415c41b98f72)) (q (w 0x1a5c34d86d50d82 0x1c00080c30372 0xd6422742b9800a 0x1a3440f469b8192) (w 0x18b63168aa68d83 0x1a7c50880b30185 0x2a9e01680050706 0x1a12592cb610315)))) (q (q (q (w 0x543b54b27893a 0x1334006825296c3 0x12745388adf11ee 0x316e20a8c0902fe) (w 0x129414581631631 0x33446f988a29633 0x4fc3244c5d9596 0x2c3c1b482d9031e)) (q (w 0x34ac37688a30d7e 0x4fe56584cd09a2 0xe8c28083070c91 0x2c64178813f0736) (w 0xb462d8cc5089e 0x105424e8c0915be 0x29c4002800d11ee 0x34a4508413f82fe))) (q (q (w 0x135c3148df30572 0x23dc0028415001a 0x8a42b042b982fe 0xae44c38217043e) (w 0x3420a82530866 0x136426b813f000a 0x5fc3148df311ee 0x22341828986827f)) (q (w 0x4fc2b281b91536 0x5fc538800d082a 0xb64382413f96a2 0x18408b41b985a2) (w 0x87c0ed8317031e 0xd5c0dc86af0c86 0x1364314881f0d76 0x2c9c47b847f000a)))))))) (q (q (q (q (q (q (q (w 0x105409f84350942 0x94e17886d68373 0x1bdc04489410225 0x9ec0a78153039e) (w 0xb3407e80e301c2 0x209c54d8753048a 0x15a42b287b9151e 0x10d424981b90f06)) (q (w 0x132c0068415027e 0x78c0bf8a7111ee 0x104227413f82fe 0x2b3c0c441b9831a) (w 0x2be409f41e39186 0x30c05a85f28573 0x207c48c869f0a4a 0x1054219833b0c52))) (q (q (w 0x5fc002800d11ee 0x2232178c685027e 0x36421b4c1fd03f6 0x1b5a292c0c30a42) (w 0x160c2f9825103c6 0x78e290852f0c7a 0x2c3c1e0815f0371 0x1a5c34e86d50d0e)) (q (w 0x57e00280c31926 0x14840f18aeb0a59 0x78e34c85248373 0x113a128c333027d) (w 0x10dc05980b50372 0x1364376841504a2 0xae423c813f0e7a 0x1b420dcc8f7000a)))) (q (q (q (w 0x14ac2f9864305a2 0xcec34183950a52 0x1bc40dc81e3086e 0xae423c84d90c52) (w 0x1400688f7082a 0x6e60bf813f0e7a 0xa740f1c12b0521 0x1ee43e78abf1536)) (q (w 0x4fc0bf800d0372 0x2b9462441b98c76 0x129422783c10666 0x1cf40028415018e) (w 0x23dc23c813f0372 0x10541ca86c084a3 0xbc412888f7000a 0x1b02148c13f0676))) (q (q (w 0xbc412888f7000a 0x114a292c13f0676 0x113c2f5828b0782 0x14940648c6902c6) (w 0x1420a82910a52 0x23dc09f81b90e7a 0x114e09f8b1b0523 0xac575824d02bd)) (q (w 0x1cf4006858308a6 0x9440bf88f708f2 0x1054148843705e2 0x57a0dcc13f0372) (w 0x253455d82d105b2 0x94414884370372 0x23dc20a82f108f2 0x4fc39e817f001a))))) (q (q (q (q (w 0x6e61998afc82bf 0x1c620afc13f02be 0x1f2a128c015003e 0x16ac34942919066) (w 0x114e4ef80d085e3 0x146ef83390ee2 0x343e089cd08f2 0xae45ce815f027e)) (q (w 0x14960bf88f709b2 0x37146ba81870fa5 0x2b5c3b883a50256 0x4fc00282911bbe) (w 0xae423c8b9d02be 0xa4629288f709b2 0x37143de8be106f9 0x377c19c8771074a))) (q (q (w 0x149414887b50926 0x3415c847909b2 0x4fc47b84cb000a 0x365ce817f02be) (w 0x320afc01f0e25 0x3609f81b916a2 0x2e3a09fc24718d1 0x2d820dcc1490aa6)) (q (w 0xae600f82918036 0x154c0a285930a79 0x49c09182788673 0x5142c9854286fb) (w 0x1b40d945258aa6 0x7c37e45298692 0x2b34628463d802a 0x1a76039803c8d33)))) (q (q (q (w 0x9a2357c2d70c91 0x6c0af46c18bd6 0x74c187415f802a 0x1b5a368c2691a02) (w 0x1912382c2cf05aa 0x163c2a148c38d82 0x167432949df8aa6 0x1d403b85a294e3)) (q (w 0x14ea2d1c1010cae 0x15d42994a9b8aa6 0x2b7e11880a69577 0x73a572c085014d) (w 0x73a58cc2330472 0x3f403a8b2781c6 0x73a5b0c2e10202 0x31425c7c2fd05f6))) (q (q (w 0xed40404be18a42 0x50409785a30cae 0x2f94080827d0c02 0xa9c172884918f2) (w 0x5cc0448056825f 0x21260f386588b47 0x30263da8c3b1035 0x82628c0e10125)) (q (w 0x1bc03687310c36 0x3843b54c5b80d2 0x344049806d00d2 0x6e449d4c938ec6) (w 0x9a20dcc32b0fa6 0x18f2655c2d5026e 0x6c128463d8036 0xb8450381ce84a3)))))) (q (q (q (q (q (w 0x1976172865c940f 0x14ca65ccb8f1181 0x31c3414cc38ae6 0x22ec122879318d2) (w 0xdc419a8c6984ee 0x31cc22480d100b2 0x1bc43af8415112e 0x135c26c86291be6)) (q (w 0x28b2694c00d0f2a 0x305c187879305d6 0x17041fe85610446 0xccc1f085190cea) (w 0x34402c837106e6 0xb8c0f98a110892 0x34a416688dd0926 0x18a46f986dd0df6))) (q (q (w 0x1e5430884150c76 0x136426b84cb0ebe 0x34269879d0e82 0x9545de87928ac3) (w 0x15843d488bf048a 0x225c63448bf801a 0x1bc4172875f0f2a 0x1641b8832d066a)) (q (w 0x1ea445f844901a2 0x135c3ca84150ac2 0xa2a2b0c00d09b2 0x10542278cdb0a8e) (w 0x941b848bf85e6 0x1a34516c335086e 0x343ca8415103e 0x34a625f8c5098d3)))) (q (q (q (w 0x10ca696c3351a59 0x10546348d2d139e 0x134c26c84d70f2a 0x22fc22480c9001a) (w 0x158445b82f3094a 0x151c4b24561801a 0x105422582f30cd2 0x10542b08842939f)) (q (w 0x9f4071888e8ac3 0x1d4451782e301fa 0x1992447cc3b06fa 0x37c42c48c698b66) (w 0x334462e89190666 0x37cc376870f0862 0x24440654c5d8c52 0x1a7c20a8a110166))) (q (q (w 0x207e002881f0d56 0x6e2447c2a7111d 0xdcc4478c5b07f2 0x6e602c82a70666) (w 0x342447c01d18a1 0x124c63984490372 0x105440f8685086e 0x6e62b082a70996)) (q (w 0x377c1ce82a708a5 0x1041b8439d800a 0xe721acc359089e 0x136426b84d30862) (w 0x2a9a1cec1b90ac2 0x10cc26c84d7065a 0x29121cec415073a 0x1c92229cc3b0cba))))) (q (q (q (q (w 0x222c38c465d87f2 0x114c49d8ca10c36 0x2e3c6c94453854e 0xe742298436903f) (w 0x6e62b084150372 0x34b45168cc5086d 0x32417984a5082a 0x6e41cec8bf0892)) (q (w 0x23dc26b84d9000a 0x114e60487ca8373 0x324a2b0c52102ad 0x132c0068791116e) (w 0x10cc24981b90e86 0x147c54d48bf882a 0xfe456687bd0cd6 0x34b4431844f06e6))) (q (q (w 0x164036876b0162 0x307c06886f50e46 0x135c3d6841518ba 0xccc49c832b09b2) (w 0x343c887ab116e 0x324a45fc8bf0372 0x22dc45f86850926 0x1d0c265800d0f22)) (q (w 0xae245fc8f70372 0xe72488c4df09ca 0x22fc4e784d709b2 0x28420dcc1b90f5a) (w 0x10541ac8437175e 0x76c13443598372 0x19c41ff8518873b 0x190c0ed813c917f)))) (q (q (q (w 0x73a54dc2d704de 0x2a6a49acb8f126a 0x10c40dc800d0c52 0x377c54dc333066a) (w 0xe841c186c509a6 0xd6418d84d909ae 0x6561758194954f 0xe841c186c51535)) (q (w 0x2a6e18d84d909ae 0x3492604caaf061d 0x1a1416d82d31be6 0xc6c0dc862911ba) (w 0x1464338871298b7 0x2e3c0874c5d98a2 0x2914389852501c2 0x1bd41958c5d097e))) (q (q (w 0x1e3c4ef877e98bb 0x31761958c5d0246 0x20fc3c48d290e29 0x317603686f518ba) (w 0xf8462e8c4f1599 0x218c02c844f06e6 0x1a1405f80d101ae 0xa8418d81b9082a)) (q (w 0xe0c199832d066a 0x316c18d84cb065a 0x135c26c8359154e 0x316e49981b8989f) (w 0xfe428c86710ead 0x1bc1b9871b07c2 0x3444318d5500b2 0xc6c0dc8685017e))))))) (q (q (q (q (q (q (w 0x2a9c6278c5b0eb6 0xa841ac84d70996 0x11142168c60989f 0x313e62782a10c22) (w 0xc6c26c84d70dbd 0x2a6c1ac46df89a6 0x317c1698d249537 0x37cc54d88dd0d0a)) (q (w 0x136426b81b90c52 0x1f4a54dc3590636 0xf44ef80730cba 0x104036814b06e6) (w 0x24ec01f844f0e32 0x135c20a8d2d10c6 0xd6418d832b09b2 0x132c0dc8d29017e))) (q (q (w 0x2a6c3eb8aa70d0a 0x1d9c3a284d30f96 0x16cc2e4465d989e 0x214170810093bf) (w 0x1c84553c98b00e6 0x146433887a507f2 0x1bf4020837307c2 0x34b4431803f089e)) (q (w 0x10d405f84bf1a52 0x1d0454d87a90dbe 0xc6c32e875f0f3a 0x134c26b84d906b2) (w 0x6e400684150996 0x2fc0608cf0801b 0x154c2c7871e86b3 0x3447b465d96e6)))) (q (q (q (w 0x5bc36486f0801b 0x34b44e583828d93 0x113c51680c70d1a 0x2c20a813f06ae) (w 0x135c0dc800d04fe 0x273c00646df89b2 0x136469646df8dbe 0x2c09f843309ae)) (q (w 0x1b7c21a80bf04fe 0x23dc0dc800d082a 0x159c2b28c0a801b 0x91c547400d801a) (w 0x1d8c4a2878a827f 0x2e3c42341b98246 0xb8c13e8141112e 0x183445d46df945e))) (q (q (w 0x6e43ac87430e3f 0x211c1718d9a90c7 0x32e417149459446 0x12f44a2889712ba) (w 0x1b7c27284df0fbe 0x318412a81b910c6 0x1c7c0068445085a 0x1efa0dcc00d0372)) (q (w 0x1b7e00681b91312 0x1b7c38fcb9d0f69 0x5144b141b98372 0xa8c14d87be8dbf) (w 0x2c6a0dcc00d0372 0x1fdc12c82790256 0x218e65080d100da 0x218a4a2c4ad0fbd))))) (q (q (q (q (w 0x251a431c00d0666 0x13943ef4947822a 0x288e27288be939f 0x1fda516c00d0eb1) (w 0x2a3e65080d100da 0x2a3a54dc39f06d5 0x218c006882d0c36 0x19e0338a9290c7)) (q (w 0x2dca549c2e504f9 0x16ac4f34c4f8ce2 0x163c2a9853c93cf 0x31762ce81ce98b7) (w 0x73a649c2050225 0xb946218a1312c6 0x284e0d781b30406 0x155c621c6730c49))) (q (q (w 0x34964c488629973 0x3284694c88b0e51 0x9f41668645093a 0x34d6314827904b2) (w 0x31446aec4cb1085 0x229c16686450926 0x10543a78ca10e52 0x34d43148b9d028e)) (q (w 0x1c4a69ac37d1a4a 0x20926afc06d00d2 0x4ac5d94d618f02 0x358620a8d609ac7) (w 0x35826b2c02b1989 0x9f2692cd251a6a 0x11cc5b44d3585c6 0x105449d84369ad3)))) (q (q (q (w 0x286650c86509ad7 0x358c5494d6d8fda 0xb9444b4d639a4a 0x96465087029adf) (w 0x358c0a382e518f2 0x14f263ccd251526 0x328613e8a170c96 0x231e0a488c71425)) (q (w 0x30ca509c9050691 0x231c03680690652 0x31e42aa81490c36 0x218e6928863085a) (w 0x1892619caaf13bd 0x9e263cc5570cda 0x7cc0e74d258bf6 0x95c0a081ce9ac7))) (q (q (w 0x19a6b8c27704fa 0x5a42a54067846e 0x15ec6a64d738b5e 0x12b425e801e9a9b) (w 0x32e461c87bc9afb 0x6e43d5871f08e6 0x3443187bf0f82 0x1ef454187b68373)) (q (w 0x11cc3128c790aaa 0x1efc0dc866f06ae 0x1c8a0dcc00d10c6 0x6e438f4d81822a) (w 0x26421941b990c6 0x340bf887c8133 0xcb46ef41b98372 0x218e25f85168e3f)))))) (q (q (q (q (q (w 0x183441084730c41 0x11cc65c4be997d2 0x2fa43e587d31973 0x52469288c49b07) (w 0x1a419448c58aaa 0x154c4638c5b00da 0x2512463c1490c36 0xaa44624945897a)) (q (w 0x12b46be8290918b 0x12ac25d82b88523 0x10dc13285309afb 0xccc2908d8f8be6) (w 0x10da6c8c1b9082a 0x1264250838301ae 0x367e26c88929b37 0x36426cdc0c91b36))) (q (q (w 0x344168d918c52 0xccc20a8d9a9b47 0x302617a8c089b37 0x368e0068da31081) (w 0x26224efc21d13bd 0x26246d14dbb855a 0x2a3a6d1cda3055a 0x1424547c78b18a2)) (q (w 0x343ac80d50a1a 0x66c3e187f69b7b 0x36fe06886f500da 0x1b426dec2a11b79) (w 0xbcc61b80c9018e 0x5fc6e5c24705ae 0x1f543fa8dcd8a46 0x21046de800d0372)))) (q (q (q (w 0x294a6d1cda3001a 0x36ec6d14dbd805e 0x373e0ad8a389b47 0x206a6e8cda30ced) (w 0x36460dc8cbf1b22 0x17cc13485270c85 0x366e6cd86449bc3 0x206c12386291bc1)) (q (w 0x378616b84150f96 0x36426f5ccbf0371 0x368c6b04df39b46 0x34a26f9cdf31bef) (w 0x132c3a786f518a2 0x2374249844b0ef6 0xa8c16b841506ae 0xdc4021854c9a53))) (q (q (w 0x374469481b89bf3 0x34a60dc8cbf1b46 0x368c3e58dcd0371 0x34a6694800b1be6) (w 0x6bc6d1c20302f9 0x37ac6944dcd8366 0x16c44514d299bee 0x128424c88a29ba3)) (q (w 0x37de6a585889be7 0x1faa701c2a101a1 0xd2428583dd0a4a 0x3846658c51021a) (w 0x141c68d85e487bb 0x65c5c783dd0a06 0x17e446682931b7e 0x97407080d5017a))))) (q (q (q (q (w 0x380c034806f0fee 0x208c445878b085a 0x28920cbc7590542 0x140e39c83dd845a) (w 0x65c41e8e0300de 0x372a0cbcd29001a 0x30dc31482d71b36 0x1fd40bf81970faa)) (q (w 0x65e00681b91082 0x146407283ff0fbd 0x141e665878b0126 0x344208cbf032d) (w 0x101428e41978372 0x1fae1568cb88bcb 0x65a512c5551611 0x39407d4b099b76))) (q (q (w 0x65c5128d909973 0x10ac41041979a52 0x65e5848196944b 0x37ac2918de10371) (w 0x5fc6e587ca9a53 0x34a40dc8cbf0016 0x35820cbc1971612 0x6aa0cbc1971612)) (q (w 0x33c2584c123024a 0x4545994cf182da 0x56c6ca885c9667 0xd5c605854f0bce) (w 0x8dc0d44d298b56 0x6a6037881f028a 0x27126c8cb9d1045 0x17f436f4d958c5e)))) (q (q (q (w 0x45411683149b37 0x372e215883c9b7f 0x34b41c189cb0865 0xd5c50880c901ae) (w 0x13640dc8415017e 0x1c7c21a4de189ae 0x10546f0871f886e 0x135c26c81970c76)) (q (w 0x9b416a813c9bc3 0x8c40e74deb84d6 0x342c6ed4e05846e 0x342e16a83070792) (w 0x1d626d4cda90279 0x12fc26582a1151e 0x376e20a8b96951f 0x381e25584bb0fbd))) (q (q (w 0x1f52129c2ed04a5 0x3782547c00d151e 0x65c4118a8f0fea 0x402547c8f7001a) (w 0x134c5474e09859a 0x3b40e74a8f91ee 0x19b4694882081db 0x382e0cb8a8f0cde)) (q (w 0x314662884930865 0x382c3e587e11bc1 0x23dc54781970cde 0xfee08a83fa832f) (w 0x65a6f0c9d508b9 0x1fac3e94197973a 0xa8c5f44e0b8f96 0x1dec628874e97d3))))))))) (q (q (q (q (q (q (q (q (w 0x1b403484730e52 0x105415680d101aa 0x314654784d30996 0x1054628869b1a59) (w 0x135c26c8005017e 0x134c0cb8be91c16 0x377a5f4ca8f0372 0x11cc28d4c5187da)) (q (w 0x1bc1ee872e9bbf 0xab406a80d108e6 0x23dc5f484d3151e 0x14696843687bb) (w 0x30dc5f4c0c9018e 0x6e420a84d909ae 0x360c705c8f707ba 0x2e740cb8a8f055a))) (q (q (w 0x18942aa8d6a9b07 0xab469487cb08e6 0x360c1ee8197151e 0x65e70584150f02) (w 0x14846c786270131 0x1e2204cc4150666 0x327a1eec12318b6 0x2d642254c9f8262)) (q (w 0xd8e029836296b3 0x1f4a694c3f71435 0x14ba6b5c7cd0aa2 0x27aa6c1c5210266) (w 0x23b43da49eb8666 0xc6c6964d8f882a 0x25564d089548637 0x5524d0cb97104d)))) (q (q (q (w 0x2240e74d2d83ce 0x14ec2b5853e9c17 0x38362cb81ce8ad7 0x73a4e1c2351385) (w 0x31345044cbb9976 0x19b42c785f50bee 0x77c29e4c4d8aa2 0x12cc32b41df9896)) (q (w 0xbbc4ea4e0f8c66 0x2842708c6670cc6 0x27b65d989ed1aca 0x206a04cc66d0131) (w 0x1f2a6b2c09916de 0x124c57c4e13847e 0x11cc30e85f50caa 0x196270ace130cda))) (q (q (w 0x385423984bf0ba2 0x17466b2866d1c26 0xccc2e882cd0f2d 0x8fc3e645d1973a) (w 0x17465ce8d650ba2 0x1eaa6b2cb6f0f69 0x1eb43db8d6513da 0x174620a8b9d0ba2)) (q (w 0x2fba4f6c5511711 0x147c2a64b89810a 0x2e243924bef8a76 0x1d9c08a82e101ee) (w 0x33c479896b0e8a 0x187c30e84931356 0x10b44f6866d0aa2 0x19b42a889aa9713))))) (q (q (q (q (w 0x2fbc19584329357 0x11cc3e5835702ca 0x124c20a8b891356 0x154430e858f0eea) (w 0x44a4d5c66d189a 0x23cc3da4b89971e 0x17464d585d097df 0x43204cc0990f21)) (q (w 0x16ec04685db079e 0x131c25982e10c7a 0x1dd44f6874101ea 0x2643cf858f0aa2) (w 0x10b433685d10ebe 0x1d622e8cd910133 0xd5c22584cb0a0e 0x17443388415097e))) (q (q (w 0xa9431040998132 0x7c407c45078c1a 0x1746272851283e3 0x256a4d5c2a501b1) (w 0x1c1413449ed82ba 0x36462d98dd09acb 0x32ea62ec63518b9 0x32ee32b859d171e)) (q (w 0x37462cd84c70ca1 0x312e32885fd1895 0x342a70acc9f04d1 0xb3c00284d305ea) (w 0x385e12488a29a17 0x14723f6c3ab0fd9 0x317432c4e1988e6 0x194262ec2e10caa)))) (q (q (q (w 0x135c38f47ed8fda 0x20744218e1b89b2 0x105431d8b9d0fc2 0x73c2d086589c3b) (w 0x284c2b545a185c2 0x258a2b5c0130246 0x145a424c59d1092 0x284e25f84731aba)) (q (w 0x208270fce1d082a 0x2eba710c4150f02 0xd5c13f8c73188e 0x2d643e54baf8b56) (w 0x2e745d7c357175e 0x284c70f84151c42 0x11cc4314a13882a 0x1e04421879d0996))) (q (q (w 0x33f2509c4151426 0x126c24a8d5b1a22 0x19bc7104c478862 0x96c4dc4c739426) (w 0x387267ecb8f039e 0x311c3934e1d8cde 0x1c9e2698ad9000a 0x38743938415175d)) (q (w 0x2ebe509866f18e6 0x1e72623c21d0e09 0x2ebc509866f173a 0x377c25d89109427) (w 0x2446239866f0a3a 0xd5c5b789db0f55 0x1e445ce87b50ff6 0x9a24edc0991426)))))) (q (q (q (q (q (w 0x99c6a44a13825a 0x18ec20a8e1a975f 0x352618384fa98e7 0x126c24a89c10cd1) (w 0xf2c26986851a16 0x3ba342c2cf05aa 0x1a1463940ef891a 0x1fd441a84151086)) (q (w 0x2644ed883d0f7e 0x1a1602e818c891b 0x1bb40b58aef1be1 0x210c26b8437065a) (w 0x20d420a83cb091a 0x20f43d387bf0fea 0x1fda246c09913b6 0x20d45d749c180ca))) (q (q (w 0x20f43d382290fea 0x123405f80c10132 0x266a5d7c9db0f7e 0x954510499b88ca) (w 0x31ce15088a89443 0x23d21eec12907b9 0x75c55e431f863e 0x2af63078d8491eb)) (q (w 0x35c2463c2a7118d 0xa840d44b35966a 0x342e2b18d4c8353 0x2eb20d3c563034d) (w 0x15946c84bad8aa2 0x22ee1be88ba9a9b 0x2f5a6b8c2f715fd 0x2994131431d863a)))) (q (q (q (w 0x299617288a684c7 0x14e45e3800f169d 0x180432b86070882 0xb9413e84c504ee) (w 0x11b42fc843c969f 0x271e33789c7096e 0x4ba533ca6714d9 0x2b6418e412f897e)) (q (w 0x29b61708cba863b 0x2eb65d085f71759 0x296617284bf14b1 0x105441987810f95) (w 0x2f1c6b78d68978f 0x206a5e3c26111c6 0x19b417289eb11e6 0x27ae21682ab175a))) (q (q (w 0x27425ebc8f31041 0x27ac5eb89d182ca 0xaac52c4bc7978e 0x262252ccbc70cde) (w 0x29645ce879d0556 0x18d47064a5993b6 0x2f1e17086550cb2 0x10542aa89a1032d)) (q (w 0x2dbc3c0881c9343 0x1e0620a81970f9e 0x15a42b38bcb0f71 0x29643c08415032e) (w 0x32961568ca48f03 0xaa40a48ca11189 0x376c41381968553 0x29643c089a10552))))) (q (q (q (q (w 0x17d430082988553 0x268626f89ce8f03 0xaa441a8a8f0919 0xaa43ea8833091b) (w 0x32860ee85c8939f 0x28765c78a1d1269 0x326621684451931 0x326465dc8f30f4d)) (q (w 0x273c1548823091a 0x376c2e2882c9933 0xaa441e8c99091a 0x113c20a8be8891b) (w 0x10541ab884309ae 0x12341e589cf106a 0x39408742a98552 0x273e41989da891b))) (q (q (w 0x2a4c09581650311 0x27ac41082290556 0x273c5ce879d0f96 0x1c9c41e49cf93b6) (w 0x1e9c15487bf0132 0x20cc47987d48e4f 0x208c3d3872713b7 0x1ac0694727939e)) (q (w 0x255e5258956939f 0x2a5a4f5c4010a31 0x29643df87a7175e 0x255a525ca59105a) (w 0x331a4abc2e5097e 0x12fc537810112aa 0x25564ab867105ca 0x1ae24abca4b0e4e)))) (q (q (q (w 0x243a35cc29d04aa 0x171404c4a4b9926 0x309a04cc72712ae 0x255e4df854f008e) (w 0x132c28c83e10d25 0x210c2d584bf17d3 0x1e9c04c883d082a 0x255a04cca590e4e)) (q (w 0x2ebc2d58c1706ae 0x19c441e87a70452 0x1c9c06080bf0132 0x2ebe52c82a90f7e) (w 0x1f5450889871989 0x1fd415484151066 0x19c441e87a70452 0x98452c87270132))) (q (q (w 0x263442e4099975e 0x20742698ad88553 0x35b2393c099032e 0x15542fa81971486) (w 0x1fac2398ca516d2 0xab439384ef0cde 0x8741e447278132 0xb9459a4a43844a)) (q (w 0x20d4547809894b3 0xc1c4a440998e4e 0x12ac26f85168e4f 0x26600680989293) (w 0xa842fb86050525 0x6dc1678d00951f 0x2da62118980966b 0x20a413781390f5d))))))) (q (q (q (q (q (q (w 0x20a620085148f5f 0x2ebe25784c10c79 0x324e09381250529 0x37c41888c470629) (w 0x32660438112988f 0x12ec61e4ca589ca 0xf3c0564cc58956 0x73a6b4c0870226)) (q (w 0x1ec6b14d6d840a 0x3f4080870501c6 0x37c26b1c0230d12 0x4a44904d85844a) (w 0x1c143d74d918bfa 0xc446c283169bb7 0x36140da87049b0b 0x92413541b5988e))) (q (q (w 0x36162008c3c988f 0xb5413781d3062d 0x32d408d82b89c1b 0x387602f86829c37) (w 0x63a3f1c1330fc5 0x7c1914e1f844e 0xd1419f83970036 0x14444d983749c43)) (q (w 0x1b9419e4e2387c2 0x18cc21089028dcb 0xbbc5874903898a 0xae2712c3170622) (w 0x312257c4af0982 0x1306002867d0d2e 0x389e260802b04d1 0x9a26b3c41d1acd)))) (q (q (q (w 0x10742264e298be2 0x130244ac4c1112a 0x5744844e2b8166 0x20c05442f985f2) (w 0x2a360648a8c9c5b 0x32d438e840504a1 0x19c423784b70a3a 0xc9c1918bc89c5f)) (q (w 0x6c00a801f072e 0x147465a871d080a 0x2f26338846f096e 0x194440d85730fc5) (w 0x26f43cb4e3196e6 0x38ce4d98796937b 0x30f2284c5090225 0xb341bc84bf196a))) (q (q (w 0x38de2628ac49c6b 0xa3a71cc2471375 0x2e343124e3b82f6 0x38f62f6844a971b) (w 0x280e20985ed1405 0x35a408588e90225 0xab400448e9810a 0x35a6626861c8013)) (q (w 0x31e623882ad18f1 0x2dcc32e86331c41 0x11c41558b8c8cbb 0x26f42ff8e30971b) (w 0x1104195891c9c63 0x195432c85ff0ae6 0x1782718ce31059a 0x38fe1ff88bf07b2))))) (q (q (q (q (w 0x9e2720c1651471 0xa746bd8b710076 0x14c26bdc46f04aa 0x73a721c135066e) (w 0x18d436f8b1917e2 0x2fc62a9858f0bfa 0x299c3de465d8cba 0x391e23885069c8b)) (q (w 0x22843ba85fd04e5 0x15442c78b73023e 0x9ce2388994823f 0x17423bac5bf0bc1) (w 0x14d461045d187fe 0xc9a29ac46d096e 0x69455a4995872e 0x24344dd8ad1065e))) (q (q (w 0x6c2610c5210266 0x275c5ac41b1847a 0x22124ebc16506ae 0xa0c428488582ca) (w 0x2d6606d89fd1086 0x2212724c44512fa 0x1e72725c133157e 0x392e7258e499c92)) (q (w 0x17c420d85b51841 0x3082726c843181e 0x90626b83830482 0x2b842f88cab1a09) (w 0x303c4fe88430b6e 0x393456e8ad91472 0x170431d84d317ce 0x13147184ae19c96)))) (q (q (q (w 0x3592570cae10f3a 0x32c613868b0262 0x5840b385f1083a 0x275c06d89fd1086) (w 0x206c3cf84d3104e 0x299c3da40cb95c2 0x2b862698b5893af 0x2c4a610c2170629)) (q (w 0x2b402c8d89150e 0x2f1c0f98235010a 0xf8c1fb84930e46 0x13fc27d8ce107c2) (w 0x134c3a187b90ec6 0x1943b54d658f5a 0xbf411a88e900d6 0x1c8c2628bc7130a))) (q (q (w 0x1e443a18d65022a 0x299c22287ab0ec6 0x387a5e3c0cb15c2 0x2f1c4eb4d6580c2) (w 0x299c3db49d78196 0x1942065c0cb13ae 0xbd461049d79962 0x359c17b8e14978f)) (q (w 0x327a610c247151a 0x30841348a8d15b6 0x2a3656c82471ace 0x38a256dc2c30215) (w 0x60e06d88430306 0xc5c1f082150bc1 0x44c38d4c2189fe 0x327e1e883cf0806)))))) (q (q (q (q (q (w 0x80c11a82990e49 0x49414c87669b13 0x327c2f08d8918ba 0xbac2d48c21022a) (w 0x134c33386631122 0x163c68c84411c42 0x18cc31385ff0bea 0x308645082cd16e6)) (q (w 0x27e611a8b4d13f1 0x308606584c51841 0x78464fc235039d 0x1843978087015a) (w 0xdac1b883e100b2 0xcac710874f06ae 0x30843ce877b0882 0x2dcc31986350bfe))) (q (q (w 0x1f2a610c4c50196 0x362617582f30532 0x32c61084c51141 0xb41ca8c268197) (w 0x9bc2f8824b10ce 0x2a343cb81331376 0x1e7c21587a49143 0x20ac4508e449843)) (q (w 0x134c5f382f11143 0x2f9c45083f5059a 0x32c1668c2109a6 0x1302178c0cb1c6e) (w 0x17a442148a19ace 0x2a1c3764be7938a 0x13fc6708df10776 0x134c18b821f0622)))) (q (q (q (w 0x1e9441887f1059a 0x2a403287148777 0x3c427583cf1316 0x2e3c4c2810b01ca) (w 0x21454687d3143a 0x299c1738c5d0f7a 0x4543ab8737098a 0x1e243d284d30776)) (q (w 0xbc406584450fe2 0x134c5f342f1859a 0x1e02178c2f10777 0x1f4c33382eb169a) (w 0x195426986271122 0xbc426984fb0926 0x60c1b847f18196 0x199c1958307141e))) (q (q (w 0x1ef42ff86270882 0x1fc42628a670caa 0xbc426987a5088a 0x312a0c1c3bb0196) (w 0x18444f185730abe 0x1f8c2ff8ae285e3 0xbc440d47e3937a 0x299c17387b50fc6)) (q (w 0x32c4108229059a 0xbc626281830f3a 0x2084114857313c5 0x196406581830f3a) (w 0x2dfa065c2f1098a 0x2614474818380d6 0x305c187879305d6 0x6c20180ac85e3))))) (q (q (q (q (w 0x39437e807700ca 0x3f44af810112e6 0x1fc603280d08fc7 0x26f602f8337149d) (w 0x2a362628a6f1089 0x2b8e2d6835d10ed 0x150a455c8ab1061 0xcac2b9812b0abe)) (q (w 0x18450d85cd031e 0x1a64228422b8456 0x150e42183570bda 0x18ec1f18a87196d) (w 0x2b6467080050132 0x1a6626984ff09f6 0xb3417883091b4d 0x13bc22282350fc6))) (q (q (w 0x1d7c2628b61010a 0x1a6408a87210e82 0x13bc06586110cf6 0x107402e867c85e3) (w 0x1bfc22583730052 0x29e425383511a22 0x1bfe11a88e88d33 0x13e434c83a11aad)) (q (w 0xbc400280990c76 0x38741b8469995b2 0x1074220832b1ab6 0x1bc41ab844b0826) (w 0x1434c83e307d6 0x13145438ad905e2 0xa7445d42f189a6 0x1f8e71388da8d33)))) (q (q (q (w 0x11c20e8a150d95 0x36c421854308a2 0x2d64178817f06ae 0x49467c802085e3) (w 0x7400980190246 0x1f4c61d87bc88a3 0x286e0638b5e942b 0x1cd62b185650e69)) (q (w 0xdcc1b580290679 0x2d343738d2a969b 0x130420e8b3e96b3 0xbc259fc35713f6) (w 0x91c3f142f189a6 0x2d7e1a7854e8fc7 0x10341d583a70a75 0x2dfe66f853a8757))) (q (q (w 0x1f2c40d88850f69 0xbc45e4881d0f3a 0x1e745a887ca910b 0x19c45334c2185e2) (w 0x1102442c8851842 0x305c10a8e3f1c42 0x18cc3388bb9059a 0x12dc2c78b6d0bfe)) (q (w 0x221661088851c5e 0x393419b84d90481 0xe8c6cc881d0fc2 0x18ec486813315a2) (w 0x309a120c2f10b82 0xcde42189fd083a 0x255c04180b10e51 0x1d3c17586610226)))))))) (q (q (q (q (q (q (w 0x27942ef40b18996 0x2c41878215030a 0x17c030872f066e 0x356c1b5837107c2) (w 0x2dfc1ab832b068a 0xbc4120881b0b1e 0x73c161810e8163 0x2b40f68085171e)) (q (w 0x1cbc26581ed815e 0x16402f8061066e 0x1dec13f8d5b06e2 0x309a161c74f06ae) (w 0x107456682690262 0x210c4fe85f10bda 0xcf41138db892af 0x1bc437d86e707fa))) (q (q (w 0xff61b9839b0dba 0x16403081ed0e5d 0x175c2ea82c307fa 0x1f842e080990162) (w 0xd5c120877b103a 0x135c26c84cb0e9e 0xbc413f82cd12ae 0x73c03c8d0c8163)) (q (w 0x2bc0568085010e 0x1dec02c80610e5e 0x7b61fe837080f3 0xf8403c85d703bd) (w 0x1104195836b06e2 0x17f42ff86350c66 0x206c2c780b10cae 0x1d3c1ab879d0482)))) (q (q (q (w 0x131417880cb0f6a 0x136426b81ec80f3 0x221441980788163 0x106c5ab81ec80f3) (w 0x2c605888430bda 0x32a03ccbc900f1 0x32e30880790cf6 0xd5c04c80b10f79)) (q (w 0x1e94541879e8163 0x2adc3998ab483bf 0xcbc2da84d70cc2 0x24346078e4d15a2) (w 0x7b63de882b0266 0xf84120c46f0a29 0x16ac5f386930996 0x12dc31d800503da))) (q (q (w 0x32c03c835703be 0x390435c87d283db 0xb0e1ab81df1056 0x2d442158d7b0f99) (w 0x1e41ab81df0586 0x1b720efc1ed0196 0x1b1c4f185cb073e 0xbcc682816f044a)) (q (w 0x11c42e82ef05ea 0x26fc2a78cd90bce 0x1e941e585ab1816 0x7b61ab87950f42) (w 0x11bc161cc2b06e5 0x174265833687fb 0xf84058851500be 0x148c25b82f107fa))))) (q (q (q (q (w 0x11bc00288ab06ae 0x2c414e80d48163 0x7b45a887d308de 0x77408b83168163) (w 0xe7c1c187650d76 0x278c5ef8cd90d26 0x2c411483cb0b56 0x18ec0f688ab000a)) (q (w 0x1e40ef852305e2 0x13414c40798196 0x32e21587d28163 0x171c66685770d91) (w 0x196c22385f283bf 0x7b62908c0f1b4e 0x7b21feca771421 0x7b651c83fd0502))) (q (q (w 0xe7c55a428185e6 0x37a35ccad506d6 0x9240b782bd000e 0x275436587050d62) (w 0x1ae419786ed0706 0x7446d384d70cb6 0x56c6c9881f05d6 0x28e43a781fd0b6a)) (q (w 0x20740bf8357181e 0x170431d87cb0ef6 0x1ac6178881b0502 0x296446082fd0e9d) (w 0x1f2c15086b10f6a 0x2894178881b0502 0xbc440d8079000a 0x1a2450d8b548d63)))) (q (q (q (w 0x1ae617682530da6 0x19a42f384490a91 0x16ac1798cdb0cca 0xa045e4882b0893) (w 0x2f2435842818d62 0x32c6e78d928d77 0x2fac0ef40cb85d6 0x289c66c835f0996)) (q (w 0x16ac54188b315c6 0x30920efc7d30f9e 0x32c0ef835f8542 0x32e25b846f02fe) (w 0x32c3e682a101a9 0x1e414086bb08de 0x313a065c6b1000a 0x17041ee84b70cba))) (q (q (w 0x2bb412d80ea83bf 0x316c36f853b039e 0x3ae6398a8f1182 0xbac17987cb0542) (w 0x163c2a982f10ef6 0xf844c780808503 0x1ca41b5808b0dbe 0xe641988d0d0bfa)) (q (w 0x240c4228d630202 0x337434484c5111e 0x2cd416682d50e0a 0x2d4c4fd84a50da2) (w 0x2074291817f048e 0x163c2a983570ef6 0x1d3c1408da70996 0x1dec075408185e2)))))) (q (q (q (q (q (w 0x3ae150858f0aa6 0x5141958bf30365 0xbec5c78b190a4a 0x2043e582a101d6) (w 0x1d3c1ab877b0aa6 0xbcc3e5408185e2 0x179c0ad885d0352 0x2f7c605854f0e5e)) (q (w 0x1d3c04088210b56 0x1e4178877b06ae 0x77a040c0050196 0xcc434440eb8ce2) (w 0xf843828cdd06d6 0x132c2238515027e 0x2d4c61b83571b4e 0xbcc25289fb048e))) (q (q (w 0x12943688b3505aa 0x4fe179824713f6 0x145468283e11bb9 0x26fc2a784cb008e) (w 0x1f4c3e785ab17ce 0xd7c1ab82f505de 0xdaa0d4c46f02fe 0x132c28a83e11366)) (q (w 0x11bc25b83571b4e 0x140bf813f0352 0x3ac291846f096e 0x20603c80cb0102) (w 0x89436e857f13c5 0x11c0b78d050d8e 0xd5c1e589bf0a9e 0xbd417785ab19b2)))) (q (q (q (w 0x5be1798d8a827f 0x231c410844908a5 0x32c04085230f6a 0x1ef20d4c2f100f2) (w 0x77e1798d8d1b42 0x16ac6058567027d 0x11bc0ef8a151b1a 0x3ac040800502fe)) (q (w 0x1e603c80cb0352 0x89416a839d13c5 0x32e17a830e8103 0x9ea075c5ff1519) (w 0xd142a0413f8a72 0x6844d741a982a6 0x32ec41141a188e2 0x6860d0807903bf))) (q (q (w 0x25f4140cbe70f49 0x206a178c4450f3a 0x5944798bd712b6 0x77c33682f117de) (w 0x23b20d0c0790342 0x4cc1ab84c51406 0x208c41687a70f7e 0x13144eb41df80f2)) (q (w 0x19b4178c32b0ae6 0x2f9c3e9853115a2 0x1f34290813309a6 0x300c3e587ab0f26) (w 0x206a0d0c1a103be 0x77e72488f31c82 0x2b421afc8f30f21 0x1e4c099890d05e2))))) (q (q (q (q (w 0x17040ef8d6b0f56 0x156c33684710a0e 0x1b6a0d0c1a10aba 0x1fba0efc22f0d0e) (w 0x372c416422f88de 0x1e4117866f05e3 0x299c0d0c1a11792 0x208c4ed87a6845f)) (q (w 0x1e411781a10cda 0x114c33d822e88a7 0x225c326843c8a73 0x11c415589a70bf2) (w 0x8bc229855b0a72 0x19c417841a18342 0x1e40d0822f0cde 0x8a45428a4e8343))) (q (q (w 0xbcc3c9422f87ea 0x20c41fa873485e3 0x14e60998bb088a7 0x6c00a801f0ded) (w 0x1a541eb81128aff 0xa3c265845f0ea6 0x2b6430782930c0e 0x19362b285691282)) (q (w 0x1976105805102f5 0x1ac602983d706c9 0x1aee602860708be 0xbac3a981130cba) (w 0xa8456c86650996 0x183c2b285690c9a 0x159c2a5464d8f9e 0x23bc21a454b8aca)))) (q (q (q (w 0x197632688108acf 0x370a364c0270311 0x15cc5ae46db82ba 0x1a0c69c84c08dbf) (w 0x139441446fb800a 0x13945ff85148e67 0x1d4e1d185888e6b 0x207e5ab83bd1c79)) (q (w 0x116422d84e906c9 0x5a60b48a269053 0xd941098019039d 0x84e1c784570d2a) (w 0x1ff2442c4ab0a2d 0x22ae23488979b1a 0x7b440048c188de 0xbcc4608807189e))) (q (q (w 0x221423784690ffa 0x43a0f6c6330956 0x194449081ef01da 0x18cc32a87730c66) (w 0x214030872a81db 0xbf4150811310f6 0xd5c1b980ed145e 0x1f1c3a5851907c2)) (q (w 0x11bc23487fd03da 0x3b644284ab09de 0x1eca0f6c20f0601 0x1c22255c7b10132) (w 0x460c0790132 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,1153058410315030697),(5,1491011),(6,8120885333),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(24,120960776110213),(51,779215654939140231),(60,139102516093015),(64,62125964148781),(73,999920074428244122),(76,16979255381),(77,34088887328785),(80,119989023840511190087385094),(88,9076653868811560231047),(101,4026925103),(107,15089819494550180372486),(109,6308945958),(115,105015038664851),(116,1126021967399051411),(117,9335133490566223519932),(118,9445872500154973249620),(119,1004404982089474194),(140,138554573168781),(141,9445872495206566863053),(142,17614319690372888063741565640026431525),(143,77380587629366377950445736),(144,1121528812662087849),(151,139103321890985),(157,10773132750418941878276),(158,10773348923201055662084),(159,8744788123567508594866),(170,810742502202318980),(171,454917444139106381),(172,1026915284316102788),(175,1135026966690889852),(180,60479917973551),(181,62126568210473),(183,62129789657143),(188,100067236446375),(189,95668787273862),(190,100067236438150),(192,2287666511357753499685),(193,756685011478978600),(195,1139543211976859812),(200,11208081478),(202,828762944132661311),(203,92915846799445),(204,8389255239),(206,626470506108656417141298733076),(208,1139536064345866327),(210,55531914371117),(211,279807395833728110513388732462),(212,8707894651364685815941),(216,72846340749786860317974664),(218,1819516378978623520),(220,92914571714612),(221,1806001728584532012),(225,68725315878991),(228,1567320846489067599),(230,68725651497020),(231,102266259734690),(239,277330607474187983474303238160),(241,101167216959525),(246,131404458836150),(248,130304745775258),(259,9482765963555997745204),(265,39549036111816285023933864605077831822),(277,614090803484090946724596883473),(279,508962289739964424),(287,3691421737),(288,1013431976714739920),(289,123709555384530),(296,981897982156128310),(297,1819512527802261548),(305,37480869804611960046108720),(312,68725584339004),(313,1153058409375506601),(320,1080956275854598184),(326,3726656680788855595061),(327,104465954168998),(328,8302030241950336450612),(331,101167217877125),(340,62129789452326),(348,981897982156111924),(349,67623992123440),(353,14496170054),(356,138555311210687),(357,9224227824150620029087),(366,37480611392548597437677612),(368,139100905914530),(369,103915996954786),(376,100066832932904),(380,30240126918697),(393,68727060865121),(396,80273342496835),(397,32039855016569794759639046),(398,1837520330114523198),(399,32039670540121858879045636),(400,9335174032860353724600),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(411,423386197352562692),(412,1085493419445690537),(414,11953940565911115702276),(419,125358554316997),(420,116561924366468),(421,125358017388676),(422,125358554259588),(428,2150145887743171664255145149112326),(431,6641584524604989694004),(433,117661570228367),(434,13826056326),(436,8388993063),(438,136904768684215),(439,140754200223913),(443,360325356336767013),(444,9445872500154570481852),(446,12349513891),(447,3726679202636424126496),(448,1966147),(449,15053020595190753755202),(451,923326993851793540),(453,68727664844845),(454,932334193106534532),(456,98967322140813),(457,986377388634980484),(458,391858250309730311),(459,119860593524899),(462,490925348289396781),(469,72544109497576526230200526),(477,7584096343),(482,4058707082415199346758),(484,1842030525603495980),(485,7584014415),(490,16040648878),(494,1139536611148849264),(500,123314603042287727034376258),(505,563003284902903825),(509,62128917299217),(510,47832917008406),(533,7584129111),(548,7584014391),(552,828759099802148880),(553,16107004001),(555,122060287959238),(558,60479448334398),(573,6308683817),(575,52232909922324),(582,122060489080991),(583,120960776315027),(584,9224385468831423414426),(593,262472305979671137239970709570),(594,47832917008403),(597,1139528367697461300),(599,9335047913926496256052),(608,378313914779222020),(638,436899747228942368),(641,136349106503793),(643,140754200232119),(644,9482639883112631492750),(658,1085493417432424617),(660,574468258824014915266424414372),(666,9445872513349582594261),(668,454917444138868777),(673,1324109973332344872),(674,549500182937878567),(677,876582),(688,55531042127949),(691,414377898989232148),(693,626467786025566783426163703971),(694,118209782210707),(695,9335115471767988977758),(696,53330475032593),(703,119860593524843),(706,13429788193594314358860),(707,13429788193594314358828),(708,13429734148748914294828),(709,13429788193594314162220),(710,13429788191944442740780),(720,77380587498742194661343394),(721,7305698876043176247431),(722,1135039063399170220),(723,633901471333153050184327233708),(734,16108085422),(735,16040706222),(738,1139543212245655733),(744,77380144799410672119701663),(745,636377351706831180215142916232),(748,990910679572619397),(753,55531042029576),(754,9445818456959310561485),(779,7584096297),(781,125906229469331),(790,563003834994483255),(796,12684083248),(798,981897982156013608),(803,68726725247036),(806,14429282358),(814,7181353014),(821,8744567407048492089396),(830,1751936540138848260),(831,53332153114694),(832,1769950938648330244),(833,1787965337157812228),(834,26391030841351),(835,1751958533056086060),(836,1823994134176776196),(837,3318039),(838,1842008532686258180),(839,115460868882579),(841,62129789599785),(842,13826056359),(844,16510279861),(845,47834259185671),(846,882795696649994373),(847,3350805),(848,3186967),(850,3252503),(852,1153060608666992819),(853,3350807),(855,68726725247029),(856,1630351),(857,14496702599),(860,17614035677212780807998507036902047748),(861,74357129229046807056924815),(863,3252517),(864,67623992074276),(866,3350821),(868,216195324652363781),(870,3350823),(871,1769972931565568044),(872,2028404387190916764624879892971526),(873,1783483730447679532),(874,14352044320389790793794),(875,1819512527466643500),(876,120960776331477),(877,2150098843603716459575852614696964),(878,14499618272979467206722),(879,130300517498933),(880,62126433837088),(881,68726724984891),(882,14315123807345938309124),(883,3252549),(884,3318085),(886,14942340130748496445506),(887,68723033915428),(888,14610298737421724516418),(889,3318109),(890,12282306695),(891,80273342496875),(892,2271892347914856037619194541916176),(893,309517049787010546424902369284),(894,756685010740740136),(895,596754806677513955429988835464),(897,1026900988382969956),(898,1819512527668027438),(900,954843394345042004),(905,1134987379439861884),(906,1080944183911415920),(907,963850593599782998),(908,819735405523927094),(910,139102919524565),(911,2515281263158676100723159224303636),(915,553977392339886100),(916,1008886589873487968),(921,8302025743848468373649),(922,8302025743848468627615),(926,68726255427661),(927,86871217586308),(931,16711876789),(932,968375087236792486),(937,13429734148748914237484),(938,9482765964655509372982),(942,7969961822626411634854),(944,136903694934163),(946,307042076661112988414421516332),(948,1107986125593821247),(949,810728206269186100),(951,1031448572636463213),(952,55531042119757),(954,77380144848943670279667886),(956,68726255394893),(958,68725181653069),(960,138001461469350),(962,454900949786730532),(963,101167217918013),(966,9445818460806795092077),(971,454900949786730537),(977,8188182583),(983,262473816140686350512724017158),(989,1013422079700615327),(993,1107986675685179539),(994,2150098844208105591415721020260358),(1000,88255274428409241223102468),(1005,8412544059460740776073),(1007,1117012568181407864),(1009,3099323250600973582342),(1011,77380144857964065217847501),(1012,70126147096801536703266948),(1013,136905372737705),(1014,77380587633869427754893521),(1015,77380587588826834210062549),(1016,12349218951),(1017,68727060865041),(1019,1116972980930379896),(1021,131953475838004),(1026,8389484597),(1033,105015844151461),(1039,47834192273478),(1044,9076770979996205572230),(1049,16980041909),(1051,6308945971),(1053,8389492795),(1057,6308946002),(1058,1139548160517644476),(1059,1107989974287311029),(1060,77380587552798587014054061),(1061,8389378110),(1062,11611185306),(1063,563009333223923780),(1064,6308913214),(1065,144296340263207871467024375518977994047492),(1066,108313439240333),(1067,5839028232),(1068,828761849185247365),(1069,43985163067409),(1070,8188207166),(1071,120960977666261),(1072,8117549289861515722885),(1073,1153060607929073880),(1074,1013432525396541492),(1075,51682885394454),(1076,138003475005653),(1077,9445872506202152960213),(1078,34088551882774),(1079,105015374364819),(1080,103364764524684),(1081,8744711522236567945300),(1082,1153060609405583580),(1083,7382802502),(1084,12950091770787864870978),(1085,977373484559269928),(1086,101712879058984),(1087,55531511914532),(1088,9335137996365948010692),(1089,8389509214),(1090,9445872500154973249752),(1091,1108009217821393055),(1092,60479448473670),(1093,12349415557),(1094,8389509182),(1095,122060555935891),(1096,8188051511),(1097,8389378103),(1098,28412966872744667989983236),(1099,963886876073820222),(1100,50583239294981),(1101,30240126828564),(1102,30240126607365),(1103,3691380768),(1104,28412966872745217745797124),(1105,262470492037476332793191841836),(1106,1153058408301519029),(1107,103366442524819),(1108,855785096552456327),(1109,8302012230844254158910),(1110,63777626210742465494925444),(1111,1153060609606779061),(1112,963872030854643752),(1113,7584071742),(1114,139102718173394),(1115,101708449873960),(1116,1842001935952134150),(1117,135252279746741),(1118,1153060609002676412),(1119,9335137992517187502287),(1120,9334710100518767632471),(1121,563000534983155748),(1122,1153058409173917865),(1123,1139543212245295273),(1124,1013428677844189343),(1125,6510305342),(1126,116010826260646),(1127,6308741171),(1128,1013432526134640680),(1129,46733808001044),(1130,101167351603294),(1131,118209849352246),(1132,4026982432),(1133,32989040254996),(1134,8389361724),(1135,8389492796),(1136,1121512867863625780),(1137,136901613240372),(1138,3691397158),(1139,486444291267928132),(1140,554661822141755223577640181896),(1141,8265105224756295360654),(1142,53332153090118),(1144,13221101638),(1145,53332152868905),(1146,37480832969660160073408558),(1147,6308946005),(1148,563003286044147789),(1149,32989040255012),(1150,67627213692964),(1151,101167352160420),(1152,139102919516319),(1154,9335097462319832735908),(1155,60477300727846),(1156,34088551882790),(1157,1013428677710028996),(1159,999899184512622734),(1160,76473745582598280105418804),(1161,8412697201091874013390),(1162,454892702644117542),(1163,51682885673030),(1164,8389492828),(1165,3691421734),(1166,486444289657053225),(1167,8855464076159572877366),(1169,62125158744072),(1170,68727664943149),(1171,563017031214342189),(1172,4612235519708495314993),(1173,55531511914516),(1174,55531511914578),(1175,414377898519330836),(1176,68727664771125),(1177,8389361717),(1178,8191178623127905386655),(1179,117658348167263),(1180,1026919676791791668),(1181,1026920776303419446),(1182,563017029805252677),(1183,846777897297813668),(1185,990895284665180300),(1186,1117016417478754424),(1187,6510313489),(1188,9445872500154771898527),(1189,130299711848496),(1190,563009333827764284),(1191,68725651431484),(1192,563000536661000252),(1193,55531042111558),(1194,1139536065151279272),(1196,22542538678277),(1197,508962286787174438),(1198,101167217918125),(1199,120958896709765),(1200,136901949841589),(1201,9335097462319832473764),(1202,51681207705638),(1203,436895898602676292),(1204,9335115471767049961634),(1205,53332488675360),(1206,1153060608667197628),(1207,118761551708253),(1208,454892702174330888),(1209,120958896824467),(1210,936845491127328910),(1211,68725651243059),(1212,8892267487367984693388),(1213,1031445275444158597),(1214,963862685744357416),(1215,563003285842878496),(1216,115460667596947),(1217,115461003141267),(1218,117110270582931),(1219,26391030702085),(1220,16711950520),(1221,114358941237381),(1222,8255291430),(1224,120960977436831),(1225,104464276152462),(1226,65894242622850078675615876),(1227,563017031214735452),(1228,1121531562716471465),(1229,122060220833975),(1230,136904097587413),(1231,1135011022027194523),(1232,9150598493085333971064),(1233,122056462196878),(1234,32988100558865),(1235,1121531562716496053),(1236,67077793366063),(1237,136903694672008),(1238,68725987008567),(1240,1121531562716569781),(1242,8302025743849005637831),(1243,118761685950660),(1244,136901949841586),(1245,454896551270432809),(1246,508962289739964421),(1248,9150242665829321703544),(1249,8892267488468435869832),(1250,8188207198),(1251,1139547610023633080),(1252,123314344747336099095494722),(1253,51132458647620),(1254,1135008823070654518),(1255,14496702597),(1256,62128245891113),(1257,120958896939173),(1258,4095582550115855319084),(1260,7933050312383834423430),(1262,118759605198983),(1263,7584186415),(1264,972878686260101287),(1265,7584186416),(1267,8255316038),(1268,414377900465856583),(1269,9445746397716005118097),(1270,4169419054460850004009),(1271,9445746394417134698655),(1272,9445818456959042117839),(1273,1153045214162190541),(1274,563017031214735420),(1275,62126970707985),(1276,596759036774116911270664585303),(1277,5838921735),(1278,6308945942),(1279,9076798001593969295398),(1280,1108009218291196117),(1282,846777897163235461),(1283,9335043388884110295199),(1284,9445872513900143747260),(1285,391847256133017638),(1286,131955623321684),(1287,131955757547591),(1288,5839142934),(1289,270245118056177705),(1291,124806919266468),(1292,77380587633861180880781517),(1294,8191178622027722645649),(1295,60478978449449),(1296,125906363785349),(1297,9335137992517053178015),(1299,7382802470),(1300,7583809595),(1301,101167351193639),(1302,136350045757525),(1304,563012082606710825),(1305,8892344050210917417096),(1306,120958896873605),(1307,6778568742),(1308,6778708006),(1309,118209849516195),(1310,1139534415280120018),(1311,7584071718),(1312,1130533264211607716),(1313,1842034377115516977),(1314,1135032458745126981),(1315,14430150852),(1316,860283745827127432),(1317,999899184713949326),(1318,8412706192896019570856),(1319,62128917086216),(1320,56826302738913760392159300),(1321,382843355748802580),(1322,563000534983155732),(1323,212945636320753039272520499204),(1325,62129185415209),(1326,1139540462862303411),(1327,508967237811044429),(1328,1130538760897487046),(1329,60479917973545),(1330,139100570427539),(1331,140754468642997),(1332,118209446625427),(1333,118209647992979),(1334,626473226191728011716364353695),(1335,1080994217999433916),(1336,9445872513899338105005),(1337,53332421550148),(1338,53332421550112),(1340,307041169708493863709275947074),(1341,307041169782294350802996265026),(1342,9261373529272213979198),(1343,53880767832105),(1344,9150589481488032718968),(1345,7584129094),(1347,6308978775),(1348,3691388975),(1349,18777495616068704296262747039990136876),(1350,9335178533160573640892),(1352,130299712094288),(1353,139100570427556),(1354,508960089911697440),(1355,454910295635566633),(1356,138553766846531),(1357,59928551669828),(1358,68727060865084),(1359,76168193357942347430658172),(1360,125358017388685),(1361,1026941675615436988),(1362,8389484636),(1363,76472675594855521109287045),(1364,68725651243067),(1365,8412706206640183353512),(1366,68727060865116),(1367,8187682863),(1368,1013428677844263047),(1369,6308634671),(1370,307042983687519092713074475052),(1372,1139529467276443844),(1373,563012082606833700),(1374,8191327264456402460838),(1375,7181475876),(1376,4698071081),(1377,247725470584791078),(1378,9445872508401713119420),(1379,68725651120160),(1380,454892702778163205),(1381,8389361723),(1382,6576857095),(1383,6778396719),(1384,7248584740),(1385,6577446991),(1386,7248584772),(1387,55531578957860),(1388,876638),(1389,855787845599879310),(1390,770107),(1391,6457121613859492298888),(1392,6510272567),(1394,6494042131301458346120),(1395,67076719501344),(1396,8389091360),(1397,37782953708079925550268453),(1398,108312969494662),(1399,29140078370836),(1400,1026940575633997924),(1401,3221610528),(1402,118761684983879),(1403,12684599388),(1404,55531511930965),(1405,67076719501374),(1406,7181475908),(1407,7382483003),(1408,8154384208672582598789),(1409,8154397726069541183630),(1410,8892262985418564313228),(1411,234198726703366148),(1412,1044936280432255139),(1413,2271899778577775274351287710793772),(1414,2271899778577775274351287710793789),(1415,1819512527466668073),(1416,981902380337037398),(1417,262471701406026817888745537580),(1418,50583642480708),(1419,1139547059999326328),(1420,1085469776657326242),(1421,6778552356),(1422,116004651442244),(1423,30239925542934),(1424,1026939476592181380),(1425,8892262976071775912072),(1426,7010591510949131485192),(1427,783720904035393691),(1428,14942340134597927993410),(1429,14610298741271156064322),(1430,136903963369685),(1431,55530035273769),(1432,1080987069898653895),(1433,6510329873),(1435,1108007568553951303),(1436,9297978721614351212598),(1437,6789217039383924539477),(1438,8892267488467496321164),(1439,391859350760759300),(1440,68726725247067),(1441,8389533758),(1442,120960037912721),(1443,8892267488468435869836),(1444,15089670863666976956420),(1445,68726255534157),(1446,11953940565911384195142),(1447,139102516609205),(1448,5838921769),(1449,3691397167),(1450,30239925387271),(1451,6577332303),(1452,17614299425299583302709274226899599426),(1453,88255311515560969450618884),(1454,68727664902197),(1455,13355565094),(1456,9335043388883439181969),(1457,8191327264457878913183),(1458,8191282197671789592710),(1459,8389533790),(1460,117109935038611),(1461,563012083211083824),(1462,9335178533710866424028),(1463,139104932864183),(1464,1139534415280120004),(1465,9445872513900143747292),(1466,6198822166328306073640),(1467,1108004270019068110),(1468,9076770962951963558023),(1469,130298906689604),(1470,62128917299232),(1472,9335174032860353593528),(1473,9335174032860353331369),(1474,14966907014),(1475,9076770979996205899910),(1476,8191178622027722645646),(1477,999917878961381477),(1478,1153058408100176040),(1479,860288145685758111),(1480,8412544059460740776068),(1481,6577184815),(1482,120960977641668),(1483,55531042127892),(1484,828762945139515479),(1485,1121496924476006559),(1486,6510272597),(1487,83722024154955344087973954),(1488,9335174032860353700024),(1489,12349218949),(1490,1108004270019092678),(1491,9445818464107209556049),(1492,9445818464103182475345),(1493,62128715882575),(1494,9335174030110769184952),(1495,9335047913926496157736),(1496,55531914567716),(1497,6778691620),(1498,123709823836373),(1499,97318054715526),(1501,6973648462321869226120),(1502,3691397142),(1503,6789217039383924580437),(1504,563003835330240562),(1505,118759605215365),(1506,1013431976446263501),(1507,3154452512),(1508,139104395993301),(1509,549493036112338997),(1510,12818284592),(1511,1085480221950484616),(1512,1108007568822436055),(1513,53330340872209),(1514,123709823819986),(1516,9335137994716412084412),(1517,990904630581084305),(1518,7248584771),(1519,7584202769),(1520,10847140417390111948806),(1521,999912929481842847),(1522,125906699329705),(1523,7584071767),(1524,77379554481023484290654249),(1525,1013431976714764369),(1526,16980304085),(1527,8264952040787253035049),(1528,633901773933556344464017268898),(1529,9194487876),(1530,14497128581),(1531,1108004270019068111),(1532,136355080077353),(1533,33539064520742),(1534,9076798001593970188423),(1536,118761551708365),(1537,136904768659639),(1538,968378385771675814),(1539,128106796458149),(1540,8187772975),(1541,7382777943),(1542,1013423728363954335),(1543,7382802519),(1544,490917101146767368),(1545,14496088132),(1546,136901815607474),(1547,4026982448),(1548,11878760503),(1549,5350195369497797820471),(1550,14765711573),(1551,12349415569),(1553,999917878962151559),(1554,15101239480),(1555,243207025469734916),(1556,1013430876934635615),(1557,1769481),(1558,118759605215367),(1559,8188207159),(1560,9335137996365948010660),(1561,67077793480751),(1562,8117526710835718258758),(1563,3691421718),(1564,8389533751),(1566,981901280825409620),(1567,2150098842696837627422493162651652),(1568,1121528813736091831),(1569,9187564043776003080376),(1570,508950742452011053),(1571,32989308690452),(1572,262470492037476332793527459884),(1574,76473745681695617137934504),(1575,9335178533710396661980),(1576,2515298597341762042045660530327618),(1577,86871083065377),(1578,2150175605558518084890695901233196),(1579,563003285440069692),(1580,117110136324243),(1582,9445872502353861918882),(1583,563017029805056045),(1584,1117015867253227704),(1585,68723436593188),(1586,123709958054086),(1587,563000534513369133),(1588,67077793103919),(1589,234199826416320516),(1590,8188076111),(1591,851277648030400656),(1592,16711876791),(1594,10846928735012546469897),(1595,2150158270771006118239627001348102),(1596,1139547611097374889),(1597,9482761497897642754217),(1598,136901480038463),(1599,136903493566660),(1600,14832083004),(1601,47832447107091),(1602,319784162389303300),(1603,828762948495548575),(1604,62128715710511),(1605,563017029335531597),(1606,1139547610023649464),(1607,139103322169557),(1608,116010826244260),(1609,135252279746723),(1610,59928753053766),(1611,140754200223925),(1612,999912929481711761),(1613,68726859505751),(1614,6308716599),(1615,8892168410377017901201),(1616,508967235126427693),(1617,9335083949869669654692),(1618,1013423728363823249),(1619,51681207705641),(1620,8412706206641659936900),(1621,55528894382125),(1622,131951059804241),(1623,53332488675408),(1624,138003474981060),(1625,7674633757517367353480),(1626,1153045214430691535),(1628,120960977199244),(1630,68725986992188),(1631,68725986992181),(1632,110016824881920224040419396),(1633,130298906443812),(1634,9335065932723455115348),(1635,1139548160517742780),(1636,1153045214564843725),(1637,1153054010859307213),(1638,62127776063527),(1639,2515298598550835422096582739853378),(1640,68727664771117),(1641,10256777048639016419346),(1642,999917878961823879),(1643,999917878961578119),(1644,7382720599),(1645,60477300727830),(1646,262472003526792244406432153644),(1647,124809335447748),(1648,53332622811168),(1649,9335174030110970544343),(1650,1121522215793647785),(1651,119311306784854),(1652,136903760986196),(1653,1121528263174127700),(1654,1139547611097129129),(1655,1135008822265348150),(1656,2150098843603716468584701136879620),(1657,1987839565565245217160819562946564),(1658,7305658338148032249991),(1659,8412679160296561352741),(1661,1134986279256858705),(1662,9187302803108221173919),(1663,72846488539933675269521582),(1664,2028404386586195586886435954900998),(1665,118759605215377),(1666,262460819745340580137078677510),(1667,8302025743299115614367),(1668,62129789739056),(1669,309519165997544756919495245870),(1670,1008926177124515936),(1671,6308732987),(1673,999917878962176183),(1674,999917878961954963),(1675,454892702778335252),(1676,1153060608667254963),(1677,15906603181),(1678,135252212621487),(1679,122060287959175),(1680,8707908163811694452869),(1681,67077793480783),(1682,135802035544228),(1683,5839142991),(1684,53330877685777),(1686,851279296895164548),(1687,68725584339012),(1688,1153060608667295932),(1689,68726255476821),(1690,828761848916770978),(1691,68725987008574),(1693,454892702644117512),(1694,499953988624900146),(1695,745559),(1696,34088551882793),(1697,7584096304),(1698,1139536064882180192),(1699,2150098843603458205158820479647748),(1700,436900847075975229),(1701,1643872141999194156),(1702,34156249986663390040768556),(1703,30239791325192),(1704,454896551270359060),(1705,122106119944511073196294188),(1706,123709890478204),(1707,5839126596),(1708,901179),(1710,14965989458),(1711,1135000024628928636),(1712,1135030259721887829),(1714,2751758353),(1715,51682885427219),(1716,5192923331459230677564811543740584),(1718,860289795288826018),(1719,139104798310581),(1720,7382458423),(1721,62128984088623),(1722,12282405028),(1723,945860937055060115),(1724,2535563672762327766641307690745916),(1726,9335065932723052249140),(1727,262463237744567271133242507268),(1728,810727104273874977),(1729,59380406329385),(1730,68010121088617062100770900),(1731,10773132750418941878293),(1732,9076806988449306116159),(1734,7584014398),(1735,8264952040789266448436),(1736,9445872501254350430382),(1737,104465886945446),(1738,7584071771),(1739,15101255864),(1741,9335183032362221281449),(1742,53331481591816),(1743,68725315854391),(1745,100067437764742),(1746,1842030525804879918),(1747,6308945982),(1748,262473513614020486333089488900),(1749,2535563670948496279326199804018734),(1750,68723168157744),(1751,495455339417051177),(1752,62128782958640),(1753,562979093835227141),(1754,55531041890345),(1755,68726725238869),(1757,16711950505),(1758,3136216737647807332357),(1759,62128917037073),(1760,62128917299292),(1762,62129655382057),(1763,68726725271643),(1764,68726724976693),(1765,1117024657037107287),(1766,70124486759215669168898182),(1767,11208007767),(1768,1153060609606852813),(1769,2150158270771006118243477641109550),(1770,14647012043646870560774),(1771,62126568210477),(1772,68727060545581),(1773,1000287592003346619396503273478),(1775,1153058408905818320),(1776,232759931020813208303278964780),(1777,436895898468458528),(1778,2292174755704676234238832587186220),(1779,999920623982592141),(1780,67103537242213454141571208),(1781,88255274419400942389723140),(1782,563017031214809165),(1783,6375989316),(1784,222108462866476),(1785,2535563671855448907461402672087084),(1786,62129789517886),(1787,277331515939669825596911108140),(1788,53880767938567),(1789,13355114537),(1790,999917878960906281),(1791,972895725401071657),(1792,1013428122047406121),(1793,12282306696),(1794,837766848812695697),(1795,9335169517714511872120),(1796,14765097021),(1797,6862963503626974257287),(1798,29140078297108),(1799,139104060399804),(1800,4501428941833227485228),(1801,1008906378532003881),(1803,2150158270771006118239079124811820),(1804,1153058408905801936),(1805,42540427871886548447792323661653246004),(1808,1031444175731146949),(1809,9482639884763442847752),(1810,1819512527600820256),(1813,378315014492176388),(1814,7674561686727914750087),(1817,66498890031566697129222185),(1818,633901772974222062693200330813),(1820,454896551404675113),(1821,7010591510958058045574),(1824,55531176124457),(1825,55531914207237),(1827,140754200207543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23be3bb80990ee5 0x1992481c33315a9 0x183c22d490d931a 0x2c4404c8c3c9243) (w 0xf3400d83649283 0x221626e888492af 0x2982431c4e310c5 0x26be328898f8bea)) (q (w 0x26ce26a85b10cd1 0x26fe16c82d119b9 0x284a4ebc67b0cb1 0x17fc53e49db85b6) (w 0x228444a49e58bea 0x228624b8382912b 0x25464a88acb1b55 0x280e213825d0179))) (q (q (w 0x284e192832708a9 0x285626b84d90945 0x286e3e480990f8d 0x3b2115c3f90455) (w 0x1c442c640ed89be 0xfc452f458d8792 0x11cc33988a487e3 0x36c5158da6914b)) (q (w 0x28ae26982a5144b 0x28be23986730a0d 0x28ae5178a2b0ffd 0x28ae5158ce918e1) (w 0x1ffa52cc2d7061d 0x31c42398ce90776 0x33fa515ca2b100e 0x1ffa52fc385074e)))) (q (q (q (w 0x2e5a530c09900f2 0x12aa29cc5390bda 0x23ba53bc7b300f2 0x2c22477c9c7191a) (w 0x8b42284a7d8aae 0xa9446b4451842a 0x64009801d0e32 0x2a1610a8dac91af)) (q (w 0x5943af82ad14fa 0x235c61c87151236 0x4c00e89a70ed6 0x29f6235860b0032) (w 0x155c3818e390df9 0x7461c87150aa2 0x2a3e16b80190026 0x1d8c1bec2ab06f9))) (q (q (w 0x29f646b8a7d151e 0x2a3e09182ab1525 0x155455bcd410df9 0xbcc00c8013003a) (w 0x156c2288d0895c7 0x1dec57187890b56 0x182c6468b810c46 0x64547876b08d6)) (q (w 0x114646b801d0026 0x235c547823f0ed5 0x6400982ad0dfa 0x29f43c78451003a) (w 0x235e570877a88a3 0xbcc6a0875f0fd6 0x18341528c9294fb 0x64009801d0e32))))) (q (q (q (q (w 0x11443bb8a7d151f 0x4c00c837d0ed6 0x235a53ec78b003a 0x11443bb82ad11de) (w 0x1e2c5478c390f1e 0xbcc55b8a7d0f12 0x641be876b151e 0xdf63c5801d0026)) (q (w 0x28ea228c29d1475 0x101c5e2478b8542 0x23be179871891af 0xb3416b827b0ec5) (w 0x112a51dc123024e 0x272a53ec41b08f2 0xe9425149cb8742 0x2ade5f6878e951f))) (q (q (w 0x14f243cc87909b5 0x128a571c1290246 0x16dc2da8b1309a6 0x2b8c3818c0f0b06) (w 0x190c53e83a50ae6 0x1e0c3b6862911ba 0x1e3c0068a3b06ae 0x4c00e80191182)) (q (w 0x2c2614189fc95c7 0x6446088df0f1d 0xcda59ac013003a 0x61402f830f0cc2) (w 0x1c542a986fd02ca 0x10c1b58ae30b86 0x15cc2a0832b06e2 0x4a40918a3b166a)))) (q (q (q (w 0x23043c783570efe 0x7400c801306fa 0x29f427884a2830b 0x179c2f686450896) (w 0xe7c3c1876d0a92 0x1504195836b103e 0x48c51d8b350ae6 0x1e3c006877f0252)) (q (w 0x4c00e80191182 0x13c437c433786ae 0x1914225806114fa 0x154c2f385ed0dfa) (w 0x170c0c287150a9a 0xdc41cf881f066e 0x15cc2a0832b06d6 0x4a4091877f166a))) (q (q (w 0x28ec1ab87830eda 0xdf457188c10f1e 0x61600c8013003a 0x124c27882410ef5) (w 0x343848a3b0c8a 0x64460878f07c2 0x9062658013003a 0x90453e85831625)) (q (w 0x207c31486450c86 0x28ec1ab87830eda 0x28e40fe85211696 0x64460878f181e) (w 0x9e2120c013003a 0xcde0918127054e 0x1ebc1b58029167d 0x10c2ae83370ed6)))))) (q (q (q (q (q (w 0x1844291824106e6 0x28ec3c1835715c6 0x28e40fe876d001a 0x23043c78185181e) (w 0xdf400c8013003a 0x113c20e86808b87 0x170c63a8cf30d8e 0x10c19b876b0f5e)) (q (w 0x9041b9836b0052 0x28e42ae81fd02fe 0x6142918521181e 0x1e3c1ab8a3b15c6) (w 0x743c1876d1182 0xdf430880190026 0x266c5c2845a830b 0x7f6232841f0c1e))) (q (q (w 0x9065ab835306d5 0x10f219bcc010695 0x119420f8a3b1902 0x6400e80130e12) (w 0x740098709156e 0x4c00e87170032 0x934451444f8032 0x11e42508217043e)) (q (w 0x305c472888d078e 0x1e3c179889311ba 0xa9c37e816505ca 0x49c13d8279059a) (w 0x113c3c1876d0246 0x4c38c8763030a 0x1d8c228801d0032 0x7400981850e2e)))) (q (q (q (w 0x163c2a044518032 0x15ac2af81290246 0x16d443c41238252 0x32fc25084990253) (w 0xb5c46e888d1096 0x1db41a481230f1e 0x98421686110f06 0x494307829905d6)) (q (w 0x113c6da877f024e 0x4c38b878b0dfa 0x3e22aec01d0032 0x102405580910206) (w 0x8a4010871500ee 0xba41878215044e 0x7140df863b05ae 0x64009801d0396))) (q (q (w 0xba61c282eb04c2 0x84055810301f5 0x741878215044e 0x382417580190026) (w 0xe9c1d983af0606 0x1574174878f0246 0x1e2c37e8db50efe 0x494093860f0532)) (q (w 0x1c5c30881cb038a 0x10b400c8013003a 0x295a091c261089e 0x49612380bf0182) (w 0x2ca418e88cb1bc1 0x22f4338877b05e6 0x49e1cc87830eda 0x1524174c3c11145))))) (q (q (q (q (w 0x16ac45985e70c5e 0x1e0c3b682f310ba 0x1c141e481270f12 0xb5c16782d50f1e) (w 0xe643c188db059a 0x4c38c824716a6 0x492093c01d0032 0xbcc1d7c91b02da)) (q (w 0x1c6422781270eda 0xdf40c284510246 0x49e00e80190026 0x113c3b683af11b5) (w 0x1144091871905e6 0x4c00e837d030a 0x85410943af8032 0x16fc3c485ab0b96))) (q (q (w 0x24428a867107c2 0x240426e888505fe 0x72c0e281bf072e 0x24625f801908d2) (w 0x24427089b508ad 0x172a048c469097e 0x16ac1f48a950616 0x334a0dfc7830eda)) (q (w 0x1c0c2b081c58832 0x228c3af81bf07ba 0x1db417988cb1a82 0x1a2c16782d50792) (w 0x2443bd8b530e0a 0x91c22782d70f1e 0xebc3c181230e32 0xdf40c28717024e)))) (q (q (q (w 0x114400c8013003a 0x28605f80a08123 0x1cfa048c3b90121 0xb5c3c783971202) (w 0x1c5c0938451075e 0x64009801d030a 0xd6c2a740138122 0x106421a401982da)) (q (w 0xf5c086401d817e 0xd92048c45716ca 0xb346404123879a 0xcb42bd884e824f) (w 0x6fe24b8b40830b 0x145a0e5c4b90885 0x12a428b42138752 0x2ed21bec4dd05ff))) (q (q (w 0x24a460b43978972 0x23221d7c62905e6 0xfa639f83dd88d2 0x1146009844f864a) (w 0x8943b58705061d 0x126c54588af0dda 0x13e42d986270926 0x232c4d986690cce)) (q (w 0x1c241fa884b0e26 0x132c232846b0cf6 0xc6437b845f08b6 0xe346868327064a) (w 0x17040098393070e 0xb40928c6a8abb 0x17a456684350866 0x217466d84f30bce))))))) (q (q (q (q (q (q (w 0x1c4c5f687091166 0x183c38c85ab111a 0xc642288d0d0aba 0x4c1c3838d0726) (w 0x183c477455d888a 0x138c6a18d0c8ac3 0xc941c9873f08be 0x4c1938387071a)) (q (w 0x15762ae85610612 0x34320c2c4a10309 0xe1c2ae846916fa 0x15ae0098393071a) (w 0x115a2bdc4cb1165 0x15ec00983250ad6 0x11a454a8d0c8b7f 0x89422b88a30e12))) (q (q (w 0x152418a83c117da 0x17ac2f3848116a6 0x2234389885d15fe 0xc9418c86f70b56) (w 0xe4c1c683870aba 0x15762df857b0026 0x16fe193832508bd 0x16fc307855d0e31)) (q (w 0x15aa2aec0130af6 0x158422d845f0996 0x4c19383250aba 0x10ee230843a8abb) (w 0x1c222b0c49d09f1 0xeec588456b801a 0xe4c1c3838d0aba 0x11b421f457b8026)))) (q (q (q (w 0x1c242e1c57b1a1a 0x2c4419383230372 0xe4c1c3838d0aba 0xa4a3b6c2610026) (w 0xc9c63f42c98592 0xb223c1c0130646 0xe4c2ae87831282 0x182414f838d070e)) (q (w 0x4c193860d04aa 0x274438c42c98652 0x2c443b686fd0592 0xe4c1c3838d0aba) (w 0x30e438942c98026 0xe1c2ae8b110132 0x1db60098393071a 0x157458886f7032d))) (q (q (w 0x4c1c98387071a 0x5542d28540832f 0x1e0e0f389d28b4b 0x141a3c4cd1b0a82) (w 0xbac5a1478b88e6 0x6f40bd82a5051e 0x1bf45188af10b4a 0x17043b68719032e)) (q (w 0xb243b583230652 0x157458880990e26 0x4c1c98387071a 0xc8c1c985c2832f) (w 0x4c1938387071a 0x302a0cbc1970e12 0x133427c42c98b56 0x11bc22145a587ea))))) (q (q (q (q (w 0x34384857b1a1a 0x157458881970fee 0xc8c1c98387071a 0x15ec68684b90026) (w 0x1574588800d0e12 0x4c1c98387071a 0x72a0cbc1970fee 0x16c444141cb88de)) (q (w 0x30409e455d9b62 0xb3c124826904d6 0x1ac03287168af7 0x1a403687168b87) (w 0x2e4c567830c8edb 0x18a416e430d8a42 0x301c21f42b7856e 0x25dc4dd47af9802))) (q (q (w 0x213e08a89a4903f 0x14d623685350fdd 0xcde238833718fd 0x1fbe1f5849f0a01) (w 0x110a457c2291a11 0x139c5e848c98076 0x24a61148a5891df 0x25de26184b10029)) (q (w 0xc5a4cdc4b50bc9 0x1bba4d2c1dd03ae 0x267c08046ef848e 0xe6c19e499f81f6) (w 0x19cc2a886248737 0x274e1f28c5093a3 0x144a51dc4dd17a1 0x269a52bc3ff0ce6)))) (q (q (q (w 0x12c421e49a788d6 0x15443368d6894b3 0x1a761a2869c94fb 0x23ac474820319e9) (w 0x11c406a48e98106 0x140255bc2a51517 0xae2567c49d0efa 0x2b8e24283cf0752)) (q (w 0x22443338c7d0f55 0x2bfe30384cb0c52 0x386a485c33f1215 0x19bc25b89111292) (w 0x1014432491188e2 0xa424a4c5170a3a 0x11cc4a4840507fe 0x377c25e8864966b))) (q (q (w 0x21962398949166a 0x1eda4a4c4cb11ed 0x2cd643287bd155a 0x2cfe20384010571) (w 0x141c5a0cc390f55 0x15445abc7bd08e6 0x1f0429a84aa96cb 0x115a5bfc55116ca)) (q (w 0x13846118ddf0246 0x189c6174b8588e6 0x35f415c859b0ca2 0xf3422b46518f82) (w 0x1942289c4e10a26 0x1f045bf8885170a 0x1eac2a887bd16ca 0x1ef2328c4730a0e)))))) (q (q (q (q (q (w 0x1eac17988651686 0x1d0a5b2c4730a0e 0x2d943e084ab1222 0x11cc328861d0c16) (w 0x19bc61c87c08ca3 0x194632886730f7a 0x352488c607110d 0x1946239865111c6)) (q (w 0x21861c484bd10c1 0x1ef45b2c67310c9 0x298c5b287fa96ff 0x1edc308887d11c6) (w 0xdb43d54a638ca2 0x1edc2398a2702ca 0x4ac5684b658ca2 0x2d943c8806d035e))) (q (q (w 0x1fec2ba8a2702b6 0x298c31286730f7a 0x298e32887b708e6 0x17e43058a3d0955) (w 0x298c3e0866f0c3a 0x6842554a6388e6 0x221c3a14b658f66 0x286453186150bfe)) (q (w 0x2d9428988850572 0x19443378989055a 0x1f0425f87c108e6 0xd3c63287b28c2b) (w 0x19443db8a830856 0x286426589c49433 0x386230ac6150c52 0x298e15c8a19880a)))) (q (q (q (w 0x2cd230ac61516fd 0x141628284930ca2 0x14143e084b70955 0x12f415c4505888a) (w 0x121428287b309c2 0x1ecc57c87b08a0b 0xae41a584dd0396 0x19cc28e8cb5080a)) (q (w 0x185432887b708e6 0x265c3de46158a0a 0x18a432887b70c2a 0x11cc57f843c8c2b) (w 0xb646f949978a0a 0x2dac54e85b105a2 0x1ec431489a90452 0x1edc2658615132e))) (q (q (w 0x18563d687b90ca2 0x1ecc4d4c4e30e85 0x1ec430a87910372 0x298a30acb7f132e) (w 0x19bc255888509c2 0x11cc28286150f82 0x265e30a87c11792 0x1fb408d86330571)) (q (w 0x1944239851d196a 0x18543e0866f0a0a 0x26a4255411b932e 0x46e30a87c10236) (w 0x1872282cb570f81 0x12ac305836f0ab6 0x141632884730a0a 0x141408d84b90a2d))))) (q (q (q (q (w 0x238a282c86508e6 0x1856308887d14b6 0x2e2c3d987fb181d 0x1edc08d86730f7a) (w 0x46e28284730ca2 0x21f2282c4b30571 0x1ef2328c17f0c22 0x111425583bb18f2)) (q (w 0x1ef21afc35f0f82 0x1f045d087ed8776 0x68467687ec90cb 0x1114255860d10ca) (w 0xd7c3d547ed8f82 0x131408f435f8fda 0x6841dd87bd0cda 0x19443e084450956))) (q (q (w 0x11ac414435f86be 0xa8c45482930c0e 0xbac17987ab0e86 0xa8e1af87b30c16) (w 0x222c4478c2d1425 0x1d8c249846b055a 0x132c1af87b30c16 0x16ac15186690e86)) (q (w 0xa8c1fa85008547 0x11ac1568d028547 0x2d1a255c1150e46 0x219603b87ed8812) (w 0xdba454c087121d 0x12ac15187bd0cda 0xa8e1af87b30f82 0xdbe3de87fb115d)))) (q (q (q (w 0x1eca255c2f30f55 0xdba457c35f08d6 0xa8c3c888af14fa 0x185431149978f82) (w 0x1edc1af87b30c16 0x265c151855b0f7a 0xa8e1af87b308d6 0x239230accc1172d)) (q (w 0x16544d74a13849e 0x115c27482b9098e 0xd3c1b845959202 0x24e43a18c2b0b2a) (w 0x19b44cb8bed0f62 0xd7c3d982a3115e 0x179415c42a38f82 0xd7e44289f11afa))) (q (q (w 0x16561ff84050571 0xa8e151811b0f69 0x27c466582910a2d 0x22be3078a008523) (w 0x15e44f181d315a1 0xfd42b082a2932f 0x298e12686da9403 0xd341d98035015d)) (q (w 0x390c18f4347868e 0x29f61fa85c6869b 0xae2500ca010f61 0x8842e64aff8812) (w 0x2cd624e87c08443 0x117a5abc25f0179 0x343d84b658c1e 0x2dfe234846f0f66)))))))) (q (q (q (q (q (q (q (w 0x1ac03289a30ed5 0x171a051cae30146 0x15cc3de8b858ff6 0x2e2c2018d809717) (w 0x117c07a85ff0ca6 0xf3457183e1021a 0x1fec5484b8b87a2 0x3d45c585f50ca6)) (q (w 0x100c08687bd0cf6 0x18441f081150e46 0x2b8c53b84ef07a2 0xf4624983e10a02) (w 0x1d0c1e884bf0f69 0x4321e8c3a90a0a 0x3e2091c1230106 0x83404f8301057e))) (q (q (w 0x48c086810f16ca 0xae424484870e86 0x27e1d48ae30806 0xf34264846508ad) (w 0x13bc04f840f071e 0x27e1e883a915c6 0x143c571850b0521 0x2f7a04fc09f0f6a)) (q (w 0x12b459f87230ff6 0x2d02091c09f0f7a 0x132420f84550c1e 0x48c2068b31071e) (w 0x27c3de83a915c6 0x1322091c3d10f82 0x142c206838f08ca 0xf441d4809f0246)))) (q (q (q (w 0x32bc25c87b4813f 0x27c3d9800d0f62 0x1efa04fc49307c2 0x48e3da809f0236) (w 0xa46305846b17a1 0xf841488caf0f65 0x1efc0918ae30926 0x28c069438f813e)) (q (w 0x13bc1c784c908e2 0xa8c31d83a90246 0x13f2051c09f0f7e 0x48c24983e1022a) (w 0x1c8c051874287a3 0x107c22a40a387a2 0x11c405187b30c16 0x48c27784c915c6))) (q (q (w 0x27c3df82a30c76 0xea41c782b9079a 0x28e3738b4c813f 0x352a091c5ab1be9) (w 0xe3e55a858b0b72 0xe3c4d985b3034d 0xe3e296853103b6 0x1efc53b8b7f06bd)) (q (w 0x2d521e8c7c10546 0x13a415c440d959a 0x45418a440f89ce 0x1e8c5b287aa88ab) (w 0x1d0a243c5e90826 0x103c22b448987ba 0x13f604382b88993 0xa62282c07d076d))))) (q (q (q (q (w 0x73c3a182fb04b6 0x183c3b182350476 0x44c0718812846b 0xcb44b3450b821a) (w 0x18c417a83c88a1f 0xdac1e186690cc6 0x162c26a83e30e22 0x17043dc87ad156a)) (q (w 0x33458f45b98c76 0x1b0c35187ab0276 0xd3c344868116ca 0xdac01584cb008a) (w 0x106421c84f906ea 0x126c3b885f10826 0x14b40ed85b902ae 0x29dc22287ad1762))) (q (q (w 0x18ec15187bf14e6 0x198c1e1836a82af 0x55a2dcc4d507c6 0x55e3db89390a42) (w 0x10f2373c0651c59 0x1ec420f8465095e 0xa8c3df8a7702ae 0x81c1e844af8c76)) (q (w 0x170431d84af0f6a 0x13541f184f8840f 0x146c04f851687a3 0xfc46b888a2895f) (w 0x16ac29089971ae6 0xdc4195843e8a37 0x119420f84c9069e 0x1b643a184c300b2)))) (q (q (q (w 0x132623280d308ca 0x36aa0ecc1d90a65 0x199c44182011a1e 0x138415c46d98c52) (w 0x2c9c086481389ba 0x19e04180670b46 0xc522d1c4b11971 0x146c667496783aa)) (q (w 0x1fec1fa8b431366 0x232c3dc87ad0f7a 0x265e42a81ca8a37 0x35b2548c2f30ae1) (w 0x444304ae3858e 0xe41d9834890c3 0x2c9e15687a88767 0x2cfe6f883a50dd9))) (q (q (w 0x78615f81e11ad9 0x6c603782ad0361 0x181c1a781910531 0x20620c8c45908ae) (w 0x1d2a5a0c80b001a 0x2b3c4514a2d945a 0x1c560cb8714959f 0x4322dfc4cb0b7d)) (q (w 0x20525a6c0e509be 0x1e6a491c79b1246 0x328a5aac7990132 0x143432b4b8b829e) (w 0x388429d450d8ca6 0x2dfe5bf87be9763 0x1ec43df800d0f65 0x202404c8816976b)))))) (q (q (q (q (q (w 0x2f5e19988e69773 0x12d625484b50c79 0x19240fb839f1145 0x2b1c56583170622) (w 0x13fc24b8c548c93 0x388a563cce109f6 0x34c257851500b2 0x18445da84b916fe)) (q (w 0x1ed431488910996 0x1f043d987ab135a 0xcc454d4bff94ee 0x1b5c4e586891232) (w 0x190a198c5b713aa 0x2a6e16c830f03ae 0x111c1268d3d0c59 0x12941fe84d70662))) (q (q (w 0x9fc00585651096 0xcc21fec9fb06ae 0x19846b388430836 0xd5c4fd83fd05ee) (w 0xcc613f800b0aca 0x272c48c839f1929 0x111e100888287fb 0x12dc662462d9096)) (q (w 0x269e30589a6980f 0xa42457c4e3115d 0x19bc29a429189ce 0x302e23780d28a6b) (w 0x2dfa0d8c5570361 0x131c2d04b7f8236 0x2fc60098bf08b43 0x144a2c6c5630b19)))) (q (q (q (w 0xec452f451388d2 0x297e5fb8b768763 0x1b62092c0050249 0x2a9432446d995b2) (w 0x8ae0bf822a8c93 0x14925bbcc170f91 0x267a294c1450a52 0x267a08cc1191a36)) (q (w 0x19d428e485590aa 0x12b426f85189843 0x30ee00a8714985b 0x1912625c0e501c2) (w 0x248438c4c51893a 0x1912490c325064e 0x200262ac62b08f2 0x378a62dc80f0132))) (q (q (w 0x79c01e4c6587d6 0xea41d3899f0202 0x31ce0e9852e83cf 0x31f625f82e50201) (w 0xa1a561cac30311 0x145a15ac2b50566 0xffc33a4c93895a 0x27ba64accb50a2a)) (q (w 0x2cf2651c4e30426 0x11fc43c4b3d8816 0xf7c10785bc995f 0x14522dec3610226) (w 0x220a65bc40109c2 0x73a65cc3bf077a 0xb5c18b43398672 0x181412d83389977))))) (q (q (q (q (w 0x1ea403c87988673 0x7ec100854e9983 0xdcc1cd8370998b 0x13342688a788737) (w 0x336e08a8500899b 0x267c39d8cfb0926 0xd1a679c1bd010a 0x79c1a1808f1c0a)) (q (w 0xf400783850682 0x23e0e7807b0286 0x140418884931c11 0x21c39d8cfb022a) (w 0x73c03d808f02be 0x11a45a0408f8f1e 0x23c412814388de 0x38c246811305e6))) (q (q (w 0xab442080d319de 0x3846af80d1054e 0x33cc412408f821e 0x57c03e899f097a) (w 0x44c04781bd011a 0x357c06882a7091a 0x209203ec10f01c2 0x20fc33a8dbf1992)) (q (w 0x2c6433b8774811b 0x1e3c0e7808d0b32 0xea47048310811b 0x1fc67782f3011a) (w 0x73c246808b0036 0x454071878f0112 0xab44208143104a 0x1cec6af80d101a6)))) (q (q (q (w 0x38403e87130106 0x188203ec113021e 0x137c17f40898556 0x23e271875a811b) (w 0xbcc6a08b271311 0xbfe522837483cf 0x11cc0f38c710fad 0x79c3a382a283cf)) (q (w 0x136418d41e788e6 0x394248434389ae 0x1cec166884e868f 0x1ea4068806b140a) (w 0x29c4388a9e8923 0x38c214868e8b33 0x20c0e7815f0e26 0x1d43c78085010e))) (q (q (w 0x1214086477580ee 0x100c0af80e501fa 0x166403b8775015a 0x2d4440c45998eb6) (w 0x270c201815f09ce 0xbac1878229107e 0x3dc03b810b0126 0x214166878f01e2)) (q (w 0xb3417180851836 0x404502c75b0f1e 0xf3c5254a458752 0x7840854a9f82be) (w 0x291454f80e501f2 0x18443c780d1055e 0x2a4053827f0f52 0x5345804a458eb6))))))) (q (q (q (q (q (q (w 0x38c07281cf02be 0x21c407c81010e26 0x1f20a6c78f05c6 0x2ba438c103020a) (w 0xb3407d83a91832 0x340924a9f81f2 0xbac4368909008e 0x168c242880b00fa)) (q (w 0xb3446d8a9f02be 0xabc43880f901f6 0x214068814d0f82 0x18443ad8083010e) (w 0xbcc0c0407d84fe 0xb3417187c111f6 0x1c4c3d480e101f2 0x1e3c03e806b00de))) (q (q (w 0x1f63ad8083010a 0x21020a6c25d1371 0x1ae20c0c1e7001a 0xbdc42946b996a6) (w 0x4b412388391a82 0x31c3fc81310266 0x1054123869b163e 0x94a429c7c10f52)) (q (w 0x1a2447d883905aa 0x350413687f90182 0x1f04123869b0f52 0x2c7a429c853082a) (w 0x91c3d48853018e 0x6046b048538f82 0xa7e14f86228303 0x13fc2808d9d0999)))) (q (q (q (w 0x20e439d8cfb022a 0x3843ad44cd8ff2 0x19438984230d1e 0x133602c842d099a) (w 0x21c603580650e25 0x123a0a7c14f04f5 0x34c43889b98972 0x2a7e15588410286)) (q (w 0x2aac303814f132d 0xb3425c843d0202 0x2a7c39d8227061e 0xa9c3d489cd05e6) (w 0x50e15588410286 0x53e21084a917a9 0x50e41281431849 0x12a621180e10d1d))) (q (q (w 0x14046ce83c114f5 0x33ec08a84ff06e6 0x16425488710e76 0x1fe441c875b01a6) (w 0x2912254c143085a 0xf3467a407d80fa 0x57c38980ad0412 0x3940708ae3039e)) (q (w 0x1dd40868113058e 0x1f403b807300ea 0x1e3c17985710e76 0x50c4e6875b019e) (w 0x11c442082a70f52 0xf4c67a42c78952 0x12c44b2815f02b6 0x41c62c80fd0e26))))) (q (q (q (q (w 0x23a40e7415f8996 0x42c07080e30e26 0x1d43ba8a0502be 0x1cec03e807700e6) (w 0x33c277878f0ae2 0x50c23289cd0eb6 0x11c442082a70f52 0x273417982c70952)) (q (w 0xb1e26680d082bf 0x57c23288190922 0xb1a1e9c4a90286 0x119440c81431116) (w 0x50e1e9815f0952 0xbfa0afc4d31449 0x1bc6af8cfb0c36 0x3440a1880b00b2))) (q (q (w 0x365c41242c7854e 0x60440c82c705ff 0xb1e0a1880b054e 0x10d420b84190635) (w 0x33ec66d43d38872 0x5c06888710e76 0x3640478cd68923 0x2064248882508d2)) (q (w 0x23e0a1880b0302 0x1f42248c2550e91 0xcd41a989c90d8a 0x33ec69483730666) (w 0xbfc39d87f91072 0x21c402684910fae 0x98404780d100b2 0x206400b82c70f52)))) (q (q (q (w 0x23e0a1880b0302 0xbfe03082271a9d 0x2cc21a9c46901a5 0xeb467a8a050b32) (w 0x44c05680a70412 0x1d6c0418a4b121e 0x21c414e847b0996 0x1ea400782ff0e76)) (q (w 0x23c4e68017058e 0xbfc39d887106a6 0x60440c80170f52 0x202c04782c7139a) (w 0x37f440c408f8286 0x202c16387a90302 0x132c65342ff8286 0xbcc16387a905fe))) (q (q (w 0x21c4039807c85ff 0x1cec3ad8a6b0e26 0xbfc23488251522 0x1ea404781811032) (w 0x1f60a1880b058e 0x1f5c4e6860f1175 0x202c0c0881900fa 0x11ac3a3407d8286)) (q (w 0x206403e8841011f 0x1f60a1880b0302 0xc7a0a1c679192d 0xccc21c8b97074a) (w 0x126425086f8858f 0x17b45a5834c85ff 0x31243558cd2869b 0x17c420b84190706)))))) (q (q (q (q (q (w 0x12a626487b088f7 0x237a266ca370f6d 0x18b20d2c583034a 0x1b646bc459989a6) (w 0x1eb43dc83fd0b6a 0x111453b87c1001a 0x17b41ab85490836 0x16d44488c768c5b)) (q (w 0x106c2f4835707fa 0x308c15c441b883a 0xadc15d46ab9476 0x14842d78d4d0be6) (w 0xe0c18f868d016a 0x254c53983c3058e 0x15e426487b10666 0x3714349805d0aee))) (q (q (w 0x1ee41fa822f137a 0x8a43e08a770f5a 0x29da05ac2a30f7e 0x1f0415187bf0912) (w 0xd3c61585e2856f 0x2d43da8b7f056e 0xa8c3df8a770952 0x132453b40b58f82)) (q (w 0x47429742b78f7e 0xc3c2f3862b0402 0x2dac1df86e313ea 0x15d46e287790452) (w 0x8061b3844a823b 0xaee2ba8daf16d5 0x6fc3d881cb0f69 0xaec3bc8d4d1b6e)))) (q (q (q (w 0xcac16882d91b8a 0x1eb43dc8ad5023a 0x12a205ac0b50aea 0xd04221411d893a) (w 0xaee11d8c9e837f 0x46c3da811d0545 0x188463d8622823b 0x46c30582a30c76)) (q (w 0x224c15143418ca2 0x8244f043c38996 0x1d7422d86070526 0x1eac1a0860b054a) (w 0x2d43de43c38786 0x12a616680f8816b 0x148c49c834f1825 0xf0e26487b10786))) (q (q (w 0x1ef462088930f55 0x132c08d87b51402 0xf0c3db82a30992 0xfd43fd85ca8547) (w 0x1ef4114811b0f6a 0x24b21e1c3410f22 0x13243d884590826 0x182c1e185510f6e)) (q (w 0x1eda1e1c2a3023a 0x10ca2d7c11d125a 0x182c22c8413023a 0x47626487b10546) (w 0x14fc3f4803301a5 0x180c2d7811d0656 0xd0430584590826 0x13243d883c30546))))) (q (q (q (q (w 0xa8e2f78a7e823b 0x46c5f74341963e 0x184443e811d0f66 0x46c6c7411d91c6) (w 0x47406a411b86ae 0x11c408d87b0823b 0x46e08e846b0f66 0x18a4269838b1c21)) (q (w 0xe0c2c48db6823b 0x269446f43c38e22 0x18ae03a89788b5f 0x81e3db82070169) (w 0x2d63db81570169 0x1fec09182eb0321 0x11a427183dd069e 0x1e42328c60f0b82))) (q (q (w 0x153c0ad8d9306de 0x22da371c5c10ff6 0x2d94303829306de 0x81a3a3c60f04fe) (w 0x22dc31387c11ba2 0x103c46a89c516ce 0x19ec13f84cb09d2 0x10b45da86510b82)) (q (w 0x3792103c7430236 0x26cc0e88d090a1e 0x121c1758b8f1196 0x1eb43dc87630e8e) (w 0x10b45da86510f6a 0x1d0c2e087fb1ab2 0x1b8a103c2070236 0x81c1a7812305d6)))) (q (q (q (w 0x10b45da86510f6a 0x2ea2103c7430236 0x55c481836b0cee 0x46c3da87b71272) (w 0x14941d88528890f 0x2e3c58c84870aa6 0xd3c216876305f6 0xec61508c8707aa)) (q (w 0x364c0ad83390999 0x1d8c1a783b10526 0x46c2168bb50c1e 0x22b219cc2a1190e) (w 0xce45b284271116 0x10b45da87630542 0x2cd449643398236 0x1c8a05ac7b7016a))) (q (q (w 0x6f41668a1d109e 0x1f043358a6d0cae 0x1d0c3b18493093a 0x20c3b543b18a46) (w 0x27c2a0897502a2 0x287411d87890b26 0x251c21987230656 0x180c21380b50762)) (q (w 0x1ef43b185ff0826 0x29a04fc743040e 0x2c141b2806500a6 0x14e50e80750476) (w 0x14c39183f710b5 0x1e4404f845f069e 0x1d0c3b187b50672 0x2ed430782070f7a))))))))) (q (q (q (q (q (q (q (q (w 0x1eda029c11b085a 0x246401980350ede 0x1aac3b580d3125a 0x221c3018413178a) (w 0x1f0423485150926 0x12bc68a85950ce2 0x1d0c02984691476 0x2ed430782070f7a)) (q (w 0x20a2029c11b085a 0x27e4e7876b084e 0x2d611e8bb70469 0x424067806f1c75) (w 0x27c05a80ab015e 0x102403b8b470dce 0x103c3da8b330e46 0x183c02984cb09c6))) (q (q (w 0x1d0c08d842d176a 0x3342029c2070f7a 0xff466e809f8946 0x199426c82f506ae) (w 0x1ee46ac888319b2 0x1f0431487b30f5a 0x1efc3d884c914ee 0x2d602984ef0236)) (q (w 0x46c3df862d1085 0x8d64df8d78840f 0xd5c1fe820709ae 0x1f0427787ad0f72) (w 0x1ecc08d87bf14ee 0x16dc02987b10992 0x106a05ac0b50b6a 0x27f406d88ed008e)))) (q (q (q (w 0x134c3dc87ad06ae 0x132453b87c10f66 0x46c3df80530f62 0x1f043d984d31106) (w 0x14c3d884c914ee 0x1ed2029c11b0f7e 0x1402029c053016a 0x7e42a740b58c92)) (q (w 0x81e662831503ea 0x127c27c839f0c81 0xec61e483c28673 0x24b21eac95918d5) (w 0x10e2207cb0b08f6 0xdd4022805f160e 0xfac19683fd0832 0x232c3d6840f0a1e))) (q (q (w 0x7743dc82f315f6 0x1ec424e86450c82 0x103e02987ab0c52 0x1ecc53b89ad10a5) (w 0x46c3df87ab0f62 0x17b44ff441b80a6 0x170420744878826 0x103e20d84450f22)) (q (w 0x17c420dc16511c9 0x284a257c0530f56 0xcd434b80c302ca 0x143c21a84330daa) (w 0x1ee43d687b1095e 0x1eac1e882f31196 0x5945fd433580a6 0xc54188821f05ba))))) (q (q (q (q (w 0x14c3d582f3178e 0x13cc65344af8f72 0x1eac1798335095e 0x1ed4207879100a6) (w 0xcd63c887b506de 0x8820e2c5f10389 0x26b43d942218afa 0x14c3da87ab0992)) (q (w 0x46c15b436f866a 0xadc1b787c0856f 0x1cf44ea42b7866a 0x8f42ee85530f6e) (w 0x2b2c4a386770e46 0x1ec43da82b70f5a 0x46c48c85730c76 0x191448c81dd0b52))) (q (q (w 0x22343fd84c90c52 0x143a19ac7b51196 0x1fec66786650bd2 0x13243d887ad0a46) (w 0xdbe3de83f51196 0x15dc496857908f5 0x1eac3d687b90f6e 0xf443d8844500a6)) (q (w 0xf441b784c90f7a 0x1f021b7c3350f6a 0x1a840e2440f82ae 0x305a257c5870e16) (w 0x111425781d703ba 0xdbc20785230b82 0x1ec402987ab066a 0x1612257c7b50992)))) (q (q (q (w 0x12bc28786d50e16 0xdbc2e0840f0a46 0xf443d887ad0f72 0xcd43da84c91196) (w 0x2cc566831a86df 0x5b4127831a881f 0x147c207828b050e 0x19ac19585530a76)) (q (w 0x24b421a84330f6e 0xadc02987ab0f72 0xc7a207c5c10f62 0xdac1b883eb004a) (w 0x11c18d83d30a8e 0x106414282870cca 0x1ee420785f10bd2 0x132446583d10f62))) (q (q (w 0xcd402987ab0f6a 0x1ef41fa8b84863f 0xc7e3da836f063e 0xc7e18f80530955) (w 0x19a43a184cb0225 0xbcc2d481ed0422 0x8460e380530f56 0x151219ac40315fd)) (q (w 0x35c41268bfb08f6 0x135459486d70c62 0x2ccc22a82230622 0x240419a8723022a) (w 0x8cc10885df0e86 0x11143d687b903e6 0x14c3d582f30936 0x1ec43da849d0f82)))))) (q (q (q (q (q (w 0x84615b831f0992 0xb844b48d9b0cad 0x124c15b87630422 0x1ec418f849d0f82) (w 0x1f040ab87b50992 0x1ed418f87b1093a 0x163c0ab42118992 0x55a1b7c49d0f82)) (q (w 0x1f041b782110aa6 0xadc18f87b1093a 0x1eaa0abc4c90f6a 0x55c17980530a36) (w 0x13243d8831f0936 0x55e3da80530f56 0x84602989ad0f55 0x1f0215bcb0901b5))) (q (q (w 0x46c3df8a770422 0x55e3da81570f66 0x2bc056807709f9 0x84619a823d00de) (w 0x29dc338846906bd 0xc7e0ab811b0f7e 0x3843b5806d01a5 0xae461182110122)) (q (w 0x55c25e8813095a 0x27941a340918e86 0x14542ca84250e86 0x1eac17981571352) (w 0x1652048c09100a6 0x212c265851510be 0x1ecc00687b10972 0x1eac17981570122)))) (q (q (q (w 0x1f0408d87bf00a6 0x2dfc0ab4091863e 0x1eac6fd83dc8423 0x1ecc3a1815700a6) (w 0x46c3df87b1001a 0x13245ff42b98f22 0x14c10880910572 0x55a048c11b0f7e)) (q (w 0x1efc0298bff0912 0x179c3d1411b8236 0x46c1a787fb0a92 0x14e02987ab0122) (w 0x24f2048c15d1585 0x594483411b8742 0x11841be415785e6 0x93417b82bc8423))) (q (q (w 0x3440042b98c62 0x17e434c42bd80f2 0x35403782ae85ef 0x23a4381431f81a6) (w 0x42c07180e1039e 0x1f3219ac0750efe 0xd1e3bf8b8f135a 0x1c0c21082c10179)) (q (w 0x2140418af1039e 0xb063bf810b010e 0xd7e26f84e515e1 0x1cc03b80750581) (w 0x139c57842c181e2 0x26b4417436f89d2 0x194056437d857a 0x108c1938af1079e))))) (q (q (q (q (w 0x2143bf8ca90842 0xafc1808085021a 0x3dc1608b8f03c2 0x1dc03a877f01e2) (w 0x2941ef42bf80e6 0x8241078057014b 0x39400d811306c2 0x1cc4b980fd0e06)) (q (w 0x1dc1b78085057e 0x21403b836f1bce 0x29602780a48583 0x29402b83cd0159) (w 0x8241078057840a 0x1c0c072801b0226 0x1dc6f3897301fa 0x29604282bf00e6))) (q (q (w 0x21403982050669 0x103e2588990841f 0x214032820f0159 0x2bc41e7835f0582) (w 0x29403b82bf081e 0xdf419b882c841f 0x1c0c4c284230f9a 0x2941af881b041e)) (q (w 0x1cc03b82c1101e 0x83e071810c814b 0x19459084230e05 0xdf4416847101a6) (w 0x42c3bf8b8f0f9a 0x206c107836f101e 0x73c07180fd0972 0x1cc03a877f014a)))) (q (q (q (w 0xafc2078af1010e 0x3441640a580ee 0x1c0a107c801101e 0x42c19a80e100ca) (w 0x1cc03b836f06be 0x1c0c2458b56857f 0x20c0828af1039e 0x1d43bf8087010a)) (q (w 0xafa160c07300ee 0x20bc03a82c1068e 0x20041af881b0132 0x1dc1b7880f014a) (w 0x97c07b82ca814b 0x73c381863701d2 0x21c042808315e2 0x1cc03b80750efe))) (q (q (w 0x3a60528113014a 0x73c0f6820900ad 0x243a02bc77f171e 0x1dfc5c78057038e) (w 0x2bc4072810c80af 0x3a4052807700ae 0x268c381405780ea 0x15e052807300ae)) (q (w 0x1c0c21482c50179 0x20c0818af1039e 0x3a402b8087010a 0x1dfc03a807700e6) (w 0x228c6348b0a80af 0x2964258665078e 0x20ba074c2ad183d 0xb34170849311ba))))))) (q (q (q (q (q (q (w 0x1dfc04280f901f6 0x2bc207bc0e100ae 0x121405583a9079e 0x1dfc07c80fb03c2) (w 0x38402b80f7021a 0x40e265889281ef 0x1f34501814d041d 0x121457884c30206)) (q (w 0xb844178087021e 0x1dfc070810b010a 0x3dc070805701f6 0x15e02b80e101f2) (w 0x298a07bc9e71389 0x60440540f9849e 0x26440341039032 0x7ec67841ed80f2))) (q (q (w 0x83e123886d0512 0x97e08783db0215 0xafe588800d1879 0x9ba160c04d051d) (w 0xb1616d88df03b6 0xb2e3a680990e95 0x203a19aca611019 0x7bc0f842bd857a)) (q (w 0x38920f7c84d0a7a 0x22120f8cbc70e0a 0x2d721a3c66f08ce 0x79c412435f8bd6) (w 0xdf604c880c86df 0x1f5a1d4cb290369 0xb641e443db97da 0xd7e1af826a884b)))) (q (q (q (w 0x207a214c4070c79 0x26ea22ace330926 0x2062244c249059e 0x1741a6448b9462) (w 0x30f21a6c33306ea 0xc9a255c4b3098e 0x12be06989cf00ca 0x13264cf80871775)) (q (w 0x11c41558c910879 0x544bb81be899b 0x13f616b8310837f 0x1a2228dc49709f1) (w 0x32ac12980c90056 0xa24641826904d6 0x91c13f800b1212 0xa26023812484a7))) (q (q (w 0xbcc61b891b04da 0xa241424525848e 0x1ffa144c247050e 0x3e4145437d86fa) (w 0x3e613f800b050e 0x84e23982131bbd 0x14a62ba83331299 0x27b468b816306b1)) (q (w 0x91c16782d5122a 0xd66114827f0016 0x29622bbc4df0e81 0x15c38a45878842) (w 0x165660a805280af 0x14a2eec8fd16b9 0xb3462b41438286 0x20022efc49d14a2))))) (q (q (q (q (w 0x1e62316c0990342 0x29ec27f46318666 0x23e04780528c6f 0x4fa324c0151329) (w 0x2324648413f8c0e 0x6c61d4651887a 0x78c55d466b803e 0x14a0f1c3330a52)) (q (w 0x6c32442e385c6 0x19262d88d0a8a53 0x1a6625984c70cd5 0x190a355c6d50dc9) (w 0x18721cec2db073a 0x37cc55646e38cde 0x15de2bb8c928dcb 0x84c6ef83ff0c79))) (q (q (w 0x30e448b87a50996 0x2641b784730aee 0x1e4a109c35709de 0x1e4a109c2130f16) (w 0x15de3d28c3918e2 0xdbc23982130ce6 0x352109c4ef0132 0x794690472390fa)) (q (w 0x1d0e67089d483cb 0x333a3a3cb8d00a5 0xfd41e884f9099e 0x1d761dd87a48e93) (w 0x14a3b1c46501a9 0x343cd427784ee 0x24623b7c7990ed7 0x12741fe8c51161a)))) (q (q (q (w 0x1dd626a84cf0c52 0x1de64af89730df9 0x33022d7c5af1be1 0x1b045ae477f801a) (w 0x53c31e478f85ae 0x10b443d8515080a 0x150a0a7c79d096a 0x2a1c36ec6dd0d8e)) (q (w 0x1e461cc87a10f2a 0x1e440cc8cb90585 0x2f243d4884b05e6 0x53c26584df0c7a) (w 0x53e3ce842d10f6 0x1792161c3dd0e81 0x12ee4f8863d0976 0x30022f2c4e114ad))) (q (q (w 0x1e62231c463083e 0x1ea416b8463197a 0x1e6431885de88c7 0x107c48945df8556) (w 0x1e7c2ef8389070a 0x14c23589a70aa2 0x1ea21c2c7a908c6 0x1544ec43898aee)) (q (w 0x1566898abd08ae 0xe161c2846b0711 0xcfc3cf897f0239 0xe643ca84c30886) (w 0x12ba08ec79b08e2 0x130c6008389891e 0x11c408e81150e42 0x4761c287a90ebe)))))) (q (q (q (q (q (w 0x1e641c28b9d0f35 0x2584029411d823a 0x273c4a38720870b 0x1d842748c230dfa) (w 0x1ea424e82910c7a 0x1e643a0846b023a 0x18f4274874088c7 0x2cb408e899d090a)) (q (w 0x13a431e446388c6 0x14a2bbc485091f 0x21f4545425984b2 0x1ea424989330bbf) (w 0x18442ef47918c22 0x188c29b8b908bbf 0x10f422185f90c0e 0x11c4266c4cd0ca2))) (q (q (w 0x14de029861110fa 0x9aa328c2a516f1 0xc5c0fb8e0d1c2e 0x1e843ca81f78622) (w 0x1eb624b84fa8f57 0x338426582d70f56 0x127c4b547ab8996 0x194417884fc8f63)) (q (w 0x1a7c06280230dfa 0x1eac05987b10706 0x1e843ca844d0f5a 0x181c2fc842d0996) (w 0x10f420984230772 0x12bc39040238f36 0x108c31e8023022a 0x14dc238843d0842)))) (q (q (q (w 0x4743d4875f0f22 0x2e743cc402388c6 0x118c3cd8023089b 0xe762f8839c8047) (w 0x88c3c8ca1d0e41 0x37c40e883170f57 0x1e843ca83b90dda 0x369c24f84970ebe)) (q (w 0x18f423885868f63 0x25f46d382f10f62 0x1e6c24e87990e82 0x1ea42318023023a) (w 0x1ec416b85368f63 0x1ea424e87990926 0x176401c84c88a6f 0x161c37e87790c7a))) (q (q (w 0x11c444786b30886 0x4542ef872104c2 0x124c24e87990a6e 0x1ea40118741023a) (w 0x11c439187a91266 0x118c3cd844d0c22 0x15615280548047 0x312a08ec47318e1)) (q (w 0x43c08988d70106 0x2abc2e5444d994a 0x1e440144c98b66 0x74c36045379072) (w 0xb544d2831716ba 0x1dc5a382e08bb3 0x288c6168c3d117a 0x12fc3b9840b0ce2))))) (q (q (q (q (w 0x3fc0f080aa8bbf 0x424083866b00ee 0x2ae399851509be 0x101c61e8901112d) (w 0xbac3b987330156 0x201a055c4bf100e 0x24043fe81099b1a 0xbac45546c185d6)) (q (w 0x101c6c24723900e 0x19ac03b86e68e67 0x30b428c873309ca 0x20c2ef84bf0a12) (w 0x1cca284c5df0e46 0x14260418509169a 0x144628880ed0e65 0x177c07286c1021d))) (q (q (w 0xb845ed866a8d83 0x4460888085010e 0x4440708aa70e29 0x177c3b986c10e46) (w 0x44628884bf0a12 0x132c2718be70ff9 0x177c40381110a13 0x177c28488068223)) (q (w 0x1424055844c8a13 0x14a055c5df0222 0xaac02941118282 0x9d613a80528283) (w 0x14a13cc27900a5 0x211c0294297852e 0x9ee13d80528557 0x14a13ec27d00a5)))) (q (q (q (w 0x51c02942a7854e 0xa6e14d8052828f 0x14a14ec29d00a5 0x95c029425584aa) (w 0xb7e16f805284af 0x14a0a4c14900a5 0x984157415382a6 0x5561308154855f)) (q (w 0x14a172c2e500a5 0x174c029444d927e 0x14464d880528a13 0x14a2e9c95d00a5) (w 0x285c02945df9176 0x1c8e53580528d83 0x14a399ca5100a5 0x293402947738fb6))) (q (q (w 0x1ec65f280528ef3 0x14a3d9cc9700a5 0x1a3c02947b590b2 0x1ede47f80528d1f) (w 0x14a30dc61b00a5 0x2cec02945c58b8a 0x1ef653380528f73 0x14a3dfcd1d00a5)) (q (w 0x2efc02947c19442 0x1f6e41980528fa3 0x14a0c3c18700a5 0x34d4029412f825e) (w 0x1fe669280528fd3 0x14a3fdca9300a5 0x231c0294813918a 0x20a65a78052903f)))))))) (q (q (q (q (q (q (w 0x14a419c95500a5 0x299402948439ade 0x214e1308c4c908f 0x14a0d4c1a900a5) (w 0x229402947878f0e 0x216e4d3805290b3 0x34b242fc261133d 0x229c029487b84c2)) (q (w 0xe46130839090fb 0x14a42ac26110a9 0x98408c48979716 0x229663e80528233) (w 0x14a248c49100a5 0x3244029407d80fa 0x22ae6ba8052914f 0x14a14fc29f00a5))) (q (q (w 0x98418f42f785ee 0x226044805284c3 0x14a09fc13f00a5 0x133402941e383c6) (w 0xcec4698ac880a7 0xcee20480ae863f 0x18a433281291095 0x32e40cc83728253)) (q (w 0x3046de826e8813 0x1704308822a899b 0x22ee5948b66915b 0x371c1598aaf1ba5) (w 0x223446f8d230b92 0x17263148ded1106 0x5ea462c9dd0e2d 0x36414a89dd0336)))) (q (q (q (w 0x95c16f827a918f 0x1096168842485bf 0x232636d86850d11 0x2482469c29d0555) (w 0x39043cc48d58026 0x1b8a46bc8090fd6 0x38e2371c8530aa2 0x235c3fe88851c6a)) (q (w 0x11cc33886e31002 0x1b8e40487eb0f32 0x1b8c04481411085 0x1b8e338880908e6) (w 0x282a151c2a30509 0x75c639485382ca 0x6240eb88de91af 0x60247ec12d05b6))) (q (q (w 0x244460241818132 0x19cc3d948ff8c1e 0x241e17b8d128f67 0x21fa151c1650545) (w 0x4b460849118266 0x27c4703851c9227 0x10e41d1847a922f 0x122c40a447b886a)) (q (w 0x1622490c66f0ce6 0x19145ae8939874a 0x2ca4563493d85ae 0x261c12586fa927f) (w 0x23f457789db02ce 0x13cc4258b130612 0x302463686ed03e2 0x237c46e83a5092e))))) (q (q (q (q (w 0xb5c3cd87dd1022 0x2b9c451494d8c52 0x5043fc808892ab 0x4746a787c892bb) (w 0x1cb43cd8059044e 0x44406806d0b86 0xb5c69888188023 0x15cc71c8961859a)) (q (w 0x11cc069496b9b06 0x2052008c4ef0022 0x1f245b7848b145e 0x203c3cd892112d6) (w 0x2486681872c8917 0x122e40b8dbb0915 0x205c24581411311 0x16ac179890c8917))) (q (q (w 0x59423989d1102a 0x1e6a4b5c78b0f92 0x1f244b58141047e 0x23124b5c79b0f16) (w 0xbac149828f04ba 0x1f24152860d1686 0x205431485ab0f46 0x25ac33786731032)) (q (w 0x205c245801108e6 0x186c3b685088023 0x19bc61c88188a13 0x339440a86250f92) (w 0x443f582ad0aaa 0x4640b84730916 0x56c08a81b10e59 0x44406891b09fa)))) (q (q (q (w 0x205c284881705e6 0x14456d41b18c76 0x37340d781e11632 0x5243b681b304ea) (w 0x1d3449987770c36 0x18143118ce9093a 0x9fc15681b10bee 0x205c2ab8011101a)) (q (w 0x6c665f87d080a3 0x203415689990ffa 0x78640b85570022 0x14413ac7d1101d) (w 0x205c156863b0cf2 0xcda245c011101a 0xab424587fd0f6a 0x203c0f085fb0bf2))) (q (q (w 0x18ec008867900a2 0x2f0c5904337902e 0x184c19b8cbf0ffa 0x14440781e10bf2) (w 0xab4008880d0cf2 0x9ca028c63b102e 0x32fc40a87fd0aae 0x4440688171872)) (q (w 0x25742fc87ae83c3 0x339c0048273066f 0x1ff440982748013 0xab402881e10012) (w 0x26008880d102e 0x9ac028c2f30511 0x15cc48141e1848e 0x784166865304e7)))))) (q (q (q (q (q (w 0x203c5c185f50cda 0x205c156842d175a 0x205c1568b831086 0x36fc074872c83c3) (w 0x20340f0881505e6 0x2440c88170022 0x24841168d0881d3 0xab42d58011101a)) (q (w 0x205c40c8c79102a 0x240748ce90ffa 0x32f43fe4009902e 0x243e488170242) (w 0x3a616b8011101a 0x203407483131029 0x1f24672880f0022 0x362074c8170012))) (q (q (w 0x132c49b888f0eda 0x124c681872d07f6 0x4844a389208243 0x3a440c8ced102a) (w 0x205c1568011101a 0x380a074c0090f92 0x243e4812180de 0x2470187c883c3)) (q (w 0xb8407380fc84eb 0x97414a829302e2 0x127440c82750eda 0x4440687770926) (w 0x3a4674860d055a 0x140400487c9102e 0x78439683f7022a 0x18342ef8011101a)))) (q (q (q (w 0x205c15680090f92 0x2eb4673862481cf 0x33a2074c66d0aa2 0x2e845c0880f1b6a) (w 0x183415280e70f36 0x185c40a41e1902e 0x4440681e104eb 0x1f220f0c0e70f36)) (q (w 0x39c3cd81e1047e 0x7844a6881883c3 0x7860738011101a 0x1de4095849310fd) (w 0x7840a082e50ff6 0x3a4407881701ce 0x19b407387470ffa 0x7840a088151032))) (q (q (w 0x33a402940e9902e 0x2034249849d0ffa 0x205c0a080e70022 0x14c57b859480a7) (w 0x1f22029c81703c2 0x14c12282550836 0x39c3cd80e903c2 0x3a6095827880a7)) (q (w 0x14c2e080591245 0x39c3e4879b02ca 0x78440b814101a2 0x39e30685de80a7) (w 0x205c0f0814100a6 0x786172827680a7 0x1c5c189c25916d1 0x1ac34e43fb8e9a))))) (q (q (q (q (w 0x3594396441b82a6 0x4ac0a987170fe2 0xfea245c27d10fa 0x2034427872d0fe2) (w 0xb340a980d508de 0x2f4c40644fd8916 0x1cb411380d508de 0x2062284c7170fe2)) (q (w 0x1104327849311ba 0x96428483450352 0x13f436088a704f2 0x3420d4c48b059a) (w 0x1e6c27ec61b0eda 0xb3424541a98352 0x122c3d8879a8917 0x964074448b859a))) (q (q (w 0x34402c85c30316 0x13f43cd816501d3 0x1cb41138b768317 0x13f43cd848b0316) (w 0x1640c6418b84fe 0xbac147815b01a2 0x2052284c227061e 0xa3c114820d167a)) (q (w 0xb8c078815b031e 0x4ac02c85c30d1e 0x318417b827701d2 0x9543bb87b701a2) (w 0x62c3e485090e5a 0x6a424584fd0f36 0x332074c0530c22 0x23941458049049e)))) (q (q (w 0x1b4c35281650546 0x4cc49c418b85e6 0x6a60db8c631b92 0x83616b84b91049) (w 0xa8e21184210a51 0x13442d6835d1111 0x122e2d783108843 0x12e43a084e51929)) (w 0xe5c3cd80790c22 0x9a3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(4,963863237043601463),(5,1491011),(6,8120885333),(8,123709420404822),(9,163),(10,119860593524869),(12,7382425607),(13,119860593524871),(14,50583239565331),(15,119860593524883),(16,657604719426961424),(17,1135044006570106920),(24,120960776110213),(40,387356300889464853),(41,14362280022),(42,9187478466586318659752),(43,72543961608327426376499300),(51,549705225506508933673727885447),(60,139102516093015),(62,16912449588),(64,62125964148781),(68,1153058410315055156),(70,9445746396066469290143),(71,16711868468),(72,247725470450524196),(73,999920074428244122),(76,16979255381),(77,34088887328785),(79,20771662150583261886877354782817271853),(80,14647097636781151133702),(81,14647165200672978731078),(82,170161456398450072011575910210939197538348),(85,9335065927772095520852),(88,9076653868811560231047),(90,309514329667076999896671682592),(101,4026925103),(107,15089819494550180372486),(109,6308945958),(115,136901547188276),(116,1031441974760751156),(117,9335133490566223519932),(118,9445872500154771431508),(119,1004404982089474194),(123,7584071750),(124,32038821863774984626946052),(129,138552828133500),(132,1080980464640622654),(136,95119098552372),(140,1135039063399301173),(141,68727664648261),(142,16711950519),(143,77380587629366377950445736),(144,12282306705),(145,7583875134),(146,25995041347460474903633926),(147,14832607357),(148,309517049897745089800708833342),(151,139103321792564),(157,10773132750418941878276),(158,10773348923201055662084),(159,8744788131264694026292),(160,16711622708),(161,9298280541413258747956),(163,92919806599220),(164,125905424130100),(166,136901949841555),(167,596751481836263022028282060840),(169,125905155432500),(170,774711505958502453),(171,7382425641),(172,1026915284316102788),(175,101167351472215),(180,60479917973551),(181,62126568210473),(183,62129789657143),(188,100067236446375),(189,95668787273862),(190,100067236438150),(192,8322211925),(193,756685011478978600),(194,68727060734029),(195,1139543211976720436),(197,32039707321007369217212457),(200,74357129233564151049543790),(202,828762944132661311),(203,80273342496881),(204,8389255239),(206,626470506108656417141298733076),(208,1139536064345866327),(210,68726255534125),(211,279807395833728110513388732462),(212,110016861775403971802210345),(216,828731057691697237),(218,1819516378978623520),(220,92914571714612),(221,1806001728584532012),(223,981903480318443653),(225,68725315878991),(226,10256777061285279285303),(228,1567320846489067599),(229,15101239492),(230,68725651497020),(231,102266259734690),(236,486444289657118765),(239,277330607474187983474303238160),(240,139100570402868),(241,6788964831207721967668),(242,8560320682279919001733),(243,138555177050236),(246,1139542655241158743),(247,1044961022799356058),(248,1819512527131058208),(251,2150158270771006118242927549612052),(254,118211795673222),(256,423386199232225349),(259,4698005536),(262,9298154425771694202933),(263,2150098843603716500109897387622404),(264,1153045214363574485),(265,9187491950988330967080),(272,563012081197359145),(277,9150666050372171538449),(279,508962289739964424),(282,170158797678759939629068915253836423643182),(287,3691421737),(288,6577315908),(289,123709555384530),(296,981897982156128310),(297,32040260853936719080628262),(298,12282388532),(299,12550823988),(300,12013690932),(303,113812205461658),(304,1117011467058683957),(305,37480869804611960046108720),(312,68725584339004),(313,15905628245),(314,1080981564823355433),(315,103366442500148),(316,101167016476724),(317,103366039732276),(318,103366442385460),(320,1080956275854598184),(324,3173222820734921252885),(326,3726656680788855595061),(327,104465954168998),(328,136903896260767),(331,101166680678452),(333,101717107875892),(334,12416639028),(335,9187586561773535682612),(337,117112150016204),(339,12416524340),(340,62129789452326),(341,1107989974287310900),(343,1116994424628641845),(346,33539064520726),(347,51682885492791),(348,32989308706842),(349,1085469776657268881),(350,1139536064412590180),(351,8043744303019680432249),(352,855785096552194183),(353,1013428126947278888),(354,68723033874452),(355,269902968825057839341090422788),(356,7584104535),(357,139102583947422),(366,37480611392548597437677612),(367,12550701108),(368,139100905914530),(369,103915527094324),(370,16980090932),(372,2150170653798176453410861072367660),(376,100066832932904),(379,14161469492),(380,30240126918697),(383,20771459326487225480858085001590751248),(390,55529364119584),(393,117108659871796),(396,80273342496835),(397,32039855016569794759639046),(398,1837520330114523198),(399,454910295165534213),(400,9335174032860353724600),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(408,563010982155575340),(410,1139533865389334624),(411,77380440046402190100308020),(412,563017030140936269),(413,8892253978218370007176),(414,11953940565911115702276),(416,38486598295574),(417,32040039493021579400593414),(419,1139547610023682263),(420,116561924366468),(421,125358017388676),(422,309517050082190010890668589097),(425,15101255816),(428,279806489139340872196783775785),(431,563009331076177940),(433,117661570228367),(434,13826056326),(436,8388993063),(438,136904768684215),(439,138555176222816),(443,360325356336767013),(444,9445872500154570481852),(446,1139533865390080096),(447,3726679202636424126496),(448,1966147),(449,15053020595190753755202),(450,136901949841460),(451,923326993851793540),(452,8117540287063864393873),(453,68727664844845),(454,932334193106534532),(455,1382797305294131241638663877734593204490584122),(456,92370050850869),(457,986377388634980484),(458,391858250309730311),(459,15101255893),(461,11953940565910712549380),(462,563017029201076269),(468,279806488991811963850456473632),(469,72544109497576526230200526),(471,68727060529207),(472,170159794802593252241393799204344600838188),(473,14228693133),(477,7584096343),(481,67793163363561775000773786327532978220),(482,4058707082415199346758),(484,1842030525603495980),(485,7584014415),(488,6510313551),(489,3911124121526621863942),(490,1918646052142780162054),(493,968391030087843894),(494,123709488152735),(500,8302003215950633025668),(504,508967237811183693),(505,563003284902903825),(509,7896165803944456142900),(510,8389238854),(516,8389255176),(518,53879761158151),(519,120410818969759),(525,1031441422388076596),(528,62128917241935),(530,1842040974185308206),(532,68010121075104611535298600),(533,7584129111),(541,8302025743299115630788),(547,68725785485359),(548,7584014391),(550,846777897297674292),(551,8302003196159423725700),(552,1013428123457339524),(553,16107004001),(554,65289853135170858488602665),(555,122060287959238),(558,60479448334398),(561,9298280527665604337704),(573,18112881605794428115308804302784790548),(575,52232909922324),(579,1108007568552910886),(580,55529297059881),(581,1819522976048447520),(582,122060489080991),(583,67405658192317795200655400),(584,968375087236694068),(593,262472305979671137239970709570),(594,47832917008403),(596,10335911997),(597,1139532215988371540),(599,972893528861589649),(602,8302030245798761267240),(605,5192923329040788679467652812701736),(608,378313914779222020),(612,67077793251375),(614,46733271146501),(616,68010047306143264962191400),(641,136349106503793),(642,8707854109071898083461),(643,140754200232119),(645,999896435129573518),(646,9335178530961349091516),(647,53332018872397),(648,1121531562716569652),(649,1153045214430683343),(653,563003286044237904),(658,387356300889464868),(666,1139547611030364373),(667,558512881428783188),(668,454910295165706260),(673,1324109973332344872),(674,549500182937878567),(677,876582),(686,68727060684848),(688,563003286044188752),(691,414377898989232148),(693,7822077086474584399959),(694,118209782210707),(695,9335115471767988977758),(696,53330475032593),(699,67405768872782237457965096),(701,88255274563521079140515880),(703,119860593524843),(706,13429788193594314358860),(707,14698610901),(708,13429734148748914294828),(709,13429788193594314162220),(710,37480722248663321169739820),(716,68725987008559),(720,9445872489157440684194),(721,120410818732172),(722,508960090381574231),(723,633901471333153050184327233708),(732,67076719501380),(734,594278322173007958098501025927),(735,74356870735914802328141919),(737,963850594338021462),(738,1139543212245655604),(740,4612194985665668923458),(744,77380144799410672119701663),(745,101167016550452),(748,68723033874464),(750,563009333827641380),(751,135252279746612),(753,55531042029576),(754,75264524615085071064031439),(778,901257829432690476438627319828),(779,7584096297),(789,1085481871016599694),(790,1139536061325410391),(792,954855486757838888),(795,20605184110272661353157096541172285472),(796,12684083248),(798,981897982156013608),(803,68726725247036),(804,309519166071417308204323258414),(806,14429282358),(808,9187586552975228027015),(814,7181353014),(821,131956026753228),(830,1751936540138848260),(831,53332153114694),(832,1769950938648330244),(833,1787965337157812228),(834,26391030841351),(835,1751958533056086060),(836,1823994134176776196),(837,3318039),(838,1842008532686258180),(841,62129789599785),(842,13826056359),(844,139104328851662),(845,47834259185671),(847,3350805),(848,3186967),(850,3252503),(852,1153060608666992819),(853,2150183033198864486649485104529412),(855,68726725247029),(856,1630351),(857,14496702599),(860,2150150839503513282226380119097348),(861,74357129229046807056924815),(863,3252517),(866,3350821),(868,216195324652363781),(870,3350823),(871,1769972931565568044),(872,2028404387190916764624879892971526),(873,1783483730447679532),(874,14352044320389790793794),(875,1819512527466643500),(876,37782400256209871622914109),(877,2150098843603716459575852614696964),(878,2150168177918503742550628370923560),(879,130300517498933),(880,62126433837088),(881,76473450434695295748702263),(882,20771479608898339994623588610886451244),(883,936836143399403655),(884,3318085),(886,14942340130748496445506),(887,68723168157732),(888,14610298737421724516418),(889,3318109),(890,12282306695),(891,80273342496875),(892,2271892347914856037619194541916176),(893,309517049787010546424902369284),(894,756685010740740136),(895,596754806677513955429988835464),(897,1026900988382969956),(898,1819512527668027438),(900,954843394345042004),(905,1134987379439861884),(906,131951194325124),(907,963850593599782998),(908,819735405523927094),(910,139102919524565),(911,2515281263158676100723159224303636),(913,118208171499572),(915,553977392339886100),(916,1008886589873487968),(921,56826302378620841930293300),(922,8302025743848468627615),(926,68726255427661),(927,86871217586308),(929,274852008640873321896727642144),(932,307043285955912530960495247426),(937,13429734148748914237484),(938,9482765964655509372982),(942,1080956276055924776),(944,136903694934163),(945,14430150840),(946,307042076661112988414421516332),(948,1107986125593821247),(949,963862687354888232),(950,963863238788849750),(951,963886879765110824),(952,55531042119757),(953,8412544057810801991732),(954,2535578531065482733678795216699458),(958,68725181653069),(959,756672915240050728),(960,138001461469350),(961,14765367461),(962,454900949786730532),(963,101167015632948),(964,1031448574247338157),(965,140754200305847),(966,9445818460806795092077),(967,68726724927524),(968,549700692145392866504550449168),(971,454900949786730537),(977,8188182583),(981,4503148070055058362405277883801640),(982,563003286044237856),(983,1049457474729033893),(985,1121528813467656244),(987,101167352021044),(988,6788964824610048221236),(989,1013422079700615327),(990,140754468642868),(991,135252212572212),(992,125906363392052),(993,1107986675685179539),(994,2150098844208105591415721020260358),(1005,16980041780),(1007,1117012568181407864),(1009,3099323250600973582342),(1011,77380144857964065217847501),(1012,828757999954968628),(1013,136905372737705),(1014,8892253977669553758348),(1015,68725986926624),(1016,12349218951),(1017,68727060865041),(1019,1116972980930379896),(1020,135802035404852),(1021,139100570288180),(1026,8389484597),(1039,1139543212245196852),(1044,139102516609076),(1049,1139536065151172660),(1051,6308945971),(1053,8389492795),(1058,1139548160517644476),(1059,139100570148916),(1060,77380587552798587014054061),(1061,8389378110),(1062,11611185306),(1063,53330340814865),(1064,6308913214),(1065,47832917008425),(1066,9298149913381074763829),(1067,5839028232),(1068,1121528813467394100),(1069,136904768675892),(1070,8188207166),(1071,1135028063920291893),(1072,123708816736389),(1073,9445872500154570563743),(1074,1085480221883490449),(1075,51682885394454),(1076,138003475005653),(1077,9445872506202152960213),(1078,34088551882774),(1079,105015374364819),(1080,1134987380178100348),(1081,8744711522236567945300),(1082,1153060609405583580),(1083,7382802502),(1084,262472306053458114634320543810),(1085,851272699623800885),(1087,55531511914532),(1088,9335137996365948010692),(1089,8389509214),(1090,9445872500154771898583),(1091,1108009217821393055),(1093,12349415557),(1094,8389509182),(1095,122060555935891),(1096,8188051511),(1097,8389378103),(1098,3468379745205874638852),(1099,9335083949869669654580),(1100,50583239294981),(1101,30240126828564),(1102,30240126607365),(1103,3691380768),(1104,1010196854899879905402200621122),(1105,262470492037476332793191841836),(1106,139103321554996),(1107,116010826104884),(1108,8191286713917142982801),(1109,12282265652),(1110,1031390842704961553),(1111,1013428127954034847),(1112,963872030854643752),(1113,7584071742),(1114,139102718173394),(1115,101708449873960),(1116,1842001935952134150),(1117,122408351430964669846224962),(1118,1153060609002676412),(1119,9335137992517187502287),(1120,9334710100518767632471),(1121,563000534983155748),(1123,74357535061916729759645870),(1124,67294317385454969782232824327218282500),(1125,6510305342),(1126,116010826260646),(1127,6308741171),(1128,1013432526134640680),(1129,135252682399796),(1130,7969961794035753451574),(1131,55531914272813),(1132,4026982432),(1133,32989040254996),(1134,8389361724),(1135,8389492796),(1136,1121512867863625780),(1137,136901613240372),(1138,3691397158),(1139,486444291267928132),(1140,554661822141750711180980191367),(1141,8265105224756295360654),(1142,53332153090118),(1143,1108005919353659551),(1144,13221101638),(1145,53332152868905),(1146,37480832969660160073408558),(1147,6308946005),(1148,563003286044147789),(1149,32989040255012),(1150,562979093499682854),(1151,8302003211555069804703),(1152,139102919516319),(1153,7248584789),(1154,9335097462319832735908),(1155,999917878961954868),(1156,34088551882790),(1157,1031448024223228109),(1158,7382482982),(1159,999899184512622734),(1160,454914145603985449),(1161,490921499461754888),(1162,454892702644117542),(1163,5192923331156999191128809966010488),(1164,8389492828),(1165,3691421734),(1166,486444289657053225),(1167,8855464076159572877366),(1170,68727664943149),(1171,563017031214342189),(1172,563012079989465129),(1173,55531511914516),(1174,55531511914578),(1175,414377898519330836),(1176,68727664771125),(1177,8389361717),(1178,8191178623127905386655),(1181,1026920776303419446),(1182,110016861820450416187842604),(1183,67294702850284430108386867537387028512),(1184,9335034403677772824780),(1185,990895284665180300),(1186,1117016417478754424),(1187,6510313489),(1188,14965989461),(1189,130299711848496),(1191,68725651431484),(1192,20771337597365468786936038550950920238),(1193,55531042111558),(1194,20272877111325525395355467232955432992),(1195,119860794851527),(1196,22542538678277),(1197,508962286787174438),(1199,120958896709765),(1200,77379960331966627763953717),(1201,9335097462319832473764),(1202,51681207705638),(1203,34088954470432),(1204,9335115471767049961634),(1206,1153060608667197628),(1207,118761551708253),(1208,454892702174330888),(1209,120958896824467),(1213,1031445275444158597),(1214,963862685744357416),(1216,115460667596947),(1217,115461003141267),(1218,117110270582931),(1219,26391030702085),(1220,16711950520),(1221,114358941237381),(1222,8255291430),(1223,138003206561990),(1225,104464276152462),(1229,9445818456959042101453),(1230,136904097587413),(1232,9150598493085333971064),(1233,122056462196878),(1237,136903694672008),(1238,68725987008567),(1239,77380587570808037050081478),(1241,62128917176382),(1242,8302025743849005637831),(1243,118761685950660),(1244,123709555384467),(1245,454896551270432809),(1246,508962289739964421),(1247,309517049860838085356178350126),(1248,9150242665829321703544),(1249,8892267488468435869832),(1250,8188207198),(1251,1139547610023633080),(1252,123314344747336099095494722),(1253,6241755206),(1255,14496702597),(1256,9187564042126735638712),(1257,307043285808320561773151920194),(1258,4095582550115855319084),(1259,76473708756679523212951740),(1261,562979093835259945),(1263,7584186415),(1265,7584186416),(1266,138003206561854),(1268,414377900465856583),(1269,9445746397716005118097),(1271,9445746394417134698655),(1272,9445818456959042117839),(1273,1153045214162190541),(1275,62126970707985),(1276,596759036774116911270664585303),(1277,5838921735),(1278,6308945942),(1283,9335043388884110295199),(1284,9445872513900143747260),(1286,131955623321684),(1287,131955757547591),(1288,5839142934),(1290,262472306053471625983361122370),(1292,9445854494552758124749),(1293,1139528367697477686),(1294,8191178622027722645649),(1295,60478978449449),(1297,9335137992517053178015),(1299,7382802470),(1300,7583809595),(1301,136903426236500),(1302,136353670217815),(1303,136905372737719),(1304,563012082606710825),(1305,8892344050210917417096),(1306,120958896873605),(1308,6778708006),(1309,1108009218089877719),(1310,1139534415280120018),(1311,7584071718),(1312,1130533264211607716),(1313,1842034377115516977),(1315,14430150852),(1316,860283745827127432),(1317,999899184713949326),(1319,62128917086216),(1321,382843355748802580),(1322,563000534983155732),(1325,62129185415209),(1326,1139540462862303411),(1327,135254427492562),(1332,118209446625427),(1334,626473226191728011716364353695),(1335,1080994217999433916),(1336,9445872513899338105005),(1337,53332421550148),(1338,53332421550112),(1340,307041169708493863709275947074),(1342,62129789829217),(1344,9150589481488032718968),(1345,7584129094),(1346,97315168116789),(1348,3691388975),(1349,16711852216),(1350,9335178533160573640892),(1351,269902968640626434002379194434),(1354,508960089911697440),(1355,454910295635566633),(1356,138553766846531),(1357,68727664525357),(1358,68727060865084),(1360,125358017388685),(1361,1026941675615436988),(1362,8389484636),(1364,68725651243067),(1366,68727060865116),(1367,8187682863),(1368,1013428677844263047),(1369,6308634671),(1370,307042983687519092713074475052),(1371,16711852215),(1372,1139529467276443844),(1373,563012082606833700),(1375,7181475876),(1376,4698071081),(1378,9445872508401713119420),(1380,454892702778163205),(1381,8389361723),(1383,170158797699029968320838334887631020982304),(1384,7248584740),(1385,6577446991),(1386,7248584772),(1387,55531578957860),(1388,876638),(1390,770107),(1391,6457121613859492298888),(1392,6510272567),(1394,6494042131301458346120),(1395,67076719501344),(1396,8389091360),(1397,37782953708079925550268453),(1398,108312969494662),(1399,29140078370836),(1401,3221610528),(1402,118761684983879),(1403,12684599388),(1404,55531511930965),(1405,67076719501374),(1406,7181475908),(1409,8154397726069541183630),(1410,8892262985418564313228),(1411,234198726703366148),(1413,2271899778577775274351287710793772),(1415,1819512527466668073),(1416,981902380337037398),(1417,262471701406026817888745537580),(1418,50583642480708),(1419,1139547059999326328),(1421,6778552356),(1422,116004651442244),(1424,1026939476592181380),(1425,8892262976071775912072),(1426,7010591510949131485192),(1427,1135044007711178792),(1428,14942340134597927993410),(1429,14610298741271156064322),(1430,136903963369685),(1431,55530035273769),(1433,6510329873),(1435,1108007568553951303),(1436,9297978721614351212598),(1439,269902968529932452162961924140),(1441,8389533758),(1442,120960037912721),(1444,15089670863666976956420),(1448,5838921769),(1449,3691397167),(1450,1139528367697362984),(1452,17614299425299583302709274226899599426),(1453,88255311515560969450618884),(1454,68727664902197),(1455,13355565094),(1456,9335043388883439181969),(1457,8191327264457878913183),(1458,999917328870719671),(1459,8389533790),(1462,9335178533710866424028),(1463,139104932864183),(1464,1139534415280120004),(1465,9445872513900143747292),(1466,6198822166328306073640),(1467,963870381587267632),(1469,130298906689604),(1470,62128917299232),(1472,9335174032860353593528),(1475,9076770979996205899910),(1476,8191178622027722645646),(1479,860288145685758111),(1481,6577184815),(1482,120960977641668),(1483,55531042127892),(1484,828762945139515479),(1485,1121496924476006559),(1486,6510272597),(1487,83722024154955344087973954),(1488,9335174032860353700024),(1489,12349218949),(1490,1108004270019092678),(1491,9445818464107209556049),(1493,62128715882575),(1494,9335174030110769184952),(1495,9335047913926496157736),(1496,71335183677961896652873934),(1497,6778691620),(1500,1139547059529613432),(1502,3691397142),(1504,563003835330240562),(1507,3154452512),(1508,139104395993301),(1509,549493036112338997),(1510,12818284592),(1511,1085480221950484616),(1512,1108007568822436055),(1514,123709823819986),(1515,59380406648917),(1516,9335137994716412084412),(1518,7248584771),(1519,7584202769),(1520,10847140417390111948806),(1521,999912929481842847),(1523,7584071767),(1524,77379554481023484290654249),(1525,1013431976714764369),(1526,16980304085),(1528,77380587638373577205080233),(1529,9194487876),(1530,14497128581),(1531,1108004270019068111),(1532,136355080077353),(1534,9076798001593970188423),(1536,118761551708365),(1537,136904768659639),(1538,968378385771675814),(1539,1139534415615606868),(1540,8187772975),(1541,15101239432),(1542,1013423728363954335),(1543,7382802519),(1547,4026982448),(1550,14765711573),(1551,12349415569),(1552,76171477301769818336854224),(1553,999917878962151559),(1554,15101239480),(1555,243207025469734916),(1556,1013430876934635615),(1559,8188207159),(1560,9335137996365948010660),(1561,67077793480751),(1562,8117526710835718258758),(1563,3691421718),(1564,8389533751),(1566,981901280825409620),(1567,2150098842696837627422493162651652),(1569,9187564043776003080376),(1570,508950742452011053),(1571,32989308690452),(1575,9335178533710396661980),(1576,563017030140862524),(1577,86871083065377),(1578,68725852823612),(1579,563003285440069692),(1581,1139536064413335652),(1582,9445872502353861918882),(1583,563017029805056045),(1584,1117015867253227704),(1585,68723436593188),(1586,53332018831392),(1587,563000534513369133),(1590,8188076111),(1591,851277648030400656),(1592,16711876791),(1594,10846928735012546469897),(1599,136903493566660),(1600,14832083004),(1602,319784162389303300),(1604,62128715710511),(1605,563017029335531597),(1606,1139547610023649464),(1607,139103322169557),(1612,999912929481711761),(1613,68726859505751),(1614,6308716599),(1616,508967235126427693),(1617,9445746394417134674079),(1621,55528894382125),(1622,131951059804241),(1623,2150173131189781296628164591108116),(1624,138003474981060),(1625,7674633757517367353480),(1626,1153045214430691535),(1627,8302025743849005637777),(1628,8389271631),(1629,68723033899040),(1631,68725986992181),(1633,130298906443812),(1635,1139548160517742780),(1637,1153054010859307213),(1638,62127776063527),(1639,2515298598550835422096582739853378),(1640,68727664771117),(1641,10256777048639016419346),(1642,999917878961823879),(1646,262472003526792244406432153644),(1647,124809335447748),(1648,53332622811168),(1649,9335174030110970544343),(1651,119311306784854),(1652,136903760986196),(1653,1121528263174127700),(1658,7305658338148032249991),(1659,8412679160296561352741),(1662,9187302803108221173919),(1664,2028404386586195586886435954900998),(1666,262460819745340580137078677510),(1667,8302025743299115614367),(1668,62129789739056),(1669,309519165997544756919495245870),(1670,1008926177124515936),(1673,999917878962176183),(1674,999917878961954963),(1675,454892702778335252),(1676,1153060608667254963),(1679,122060287959175),(1681,67077793480783),(1683,5839142991),(1684,53330877685777),(1687,68725584339012),(1689,68726255476821),(1691,68725987008574),(1693,454892702644117512),(1695,745559),(1698,1139536064882180192),(1699,2150098843603458205158820479647748),(1700,436900847075975229),(1704,454896551270359060),(1705,122106119944511073196294188),(1706,123709890478204),(1707,5839126596),(1708,901179),(1710,14965989458),(1714,2751758353),(1723,945860937055060115),(1727,262463237744567271133242507268),(1731,10773132750418941878293),(1732,9076806988449306116159),(1736,9445872501254350430382),(1738,7584071771),(1742,53331481591816),(1743,68725315854391),(1745,100067437764742),(1746,1842030525804879918),(1747,6308945982),(1748,262473513614020486333089488900),(1753,562979093835227141),(1754,55531041890345),(1759,62128917037073),(1760,62128917299292),(1762,62129655382057),(1764,68726724976693),(1765,1117024657037107287),(1767,11208007767),(1768,1153060609606852813),(1770,14647012043646870560774),(1771,62126568210477),(1772,68727060545581),(1773,1000287592003346619396503273478),(1780,67103537242213454141571208),(1781,88255274419400942389723140),(1782,563017031214809165),(1783,6375989316),(1784,222108462866476),(1785,2535563671855448907461402672087084),(1787,277331515939669825596911108140),(1788,53880767938567),(1789,13355114537),(1790,999917878960906281),(1791,972895725401071657),(1792,1013428122047406121),(1794,837766848812695697),(1797,6862963503626974257287),(1798,29140078297108),(1799,139104060399804),(1800,4501428941833227485228),(1801,1008906378532003881),(1804,1153058408905801936),(1808,1031444175731146949),(1813,378315014492176388),(1818,633901772974222062693200330813),(1820,454896551404675113),(1824,55531176124457),(1827,140754200207543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695792 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5c3cd84ef029d 0x10f20a7c74109a2 0x12d422183a70546 0x184461044fd89a2) (w 0x53c26884b500f2 0x11bc27e83970f36 0x12d6022868c829f 0x1dfc0a78b990f39)) (q (w 0x1dfc4d68793116e 0x1b72268c14f0f3a 0xce442587a1056e 0x18a416b88dd092e) (w 0x1dfc0a7879d09a2 0x25f43148c6d0f2a 0x53c3ce877f088a 0xade5748954829f))) (q (q (w 0x232a268c4cf0f59 0x2c2c3438b29088e 0x16241e8870b0e1e 0x139c24744478c7e) (w 0x119420f896e891f 0x18a4498814f0f36 0x183c14e85de89fb 0x347c3918aec8a13)) (q (w 0x9ec44884cb0e82 0x17ec31488dd059a 0x18f4284879317ee 0x30044b78a470b0e) (w 0x53c3cd841f08ca 0x130c5a244fd89fa 0x13f45f687a88a53 0x1e9a0a7c14f0f36)))) (q (q (q (w 0x1e74468814f133a 0x53c3d38bed08c6 0x18a43d1879288c7 0x1e9a2cac5ab09fb) (w 0x4762ca814f023a 0x1e9c339846d0a2d 0x4743d284b9029e 0x19bc25b8516823b)) (q (w 0x1e9c236811d03ce 0x47c0d0411d829e 0x8c3ae84c50cda 0x118c3cd811d0f3a) (w 0x2f9a08ec14f0f4e 0x118c3cd811d0996 0xf3c1ec85da8b2b 0x15442c7811f175e))) (q (q (w 0x16543d2866d023a 0x1e6c0d0814f0f4e 0xbc442543cf88c6 0x1ea408e84cb07b3) (w 0x53c3d38e47079e 0x165433982808b2b 0x132c1e780230f3a 0x1e9c231879b023a)) (q (w 0x183414f411d829e 0x34140408254829f 0xbc4179804b180a 0x56c0fd85eb05d6) (w 0x2b744e2866901ee 0x1e6c2d587a1147e 0x12e08e87990302 0x12a040c2cf188d))))) (q (q (q (q (w 0x19b408f404b96ce 0x11cc1b683d881ef 0x3dc3d480230f3a 0x3de02587a50aa2) (w 0xf7447f87350d29 0x212c17582f10e82 0x1e64006879b08d2 0x199a08fc7a7023a)) (q (w 0x1e74628849d1a92 0x4743cc8629023e 0x15bc53a8742823f 0x7ee16682d5060e) (w 0x1c841ad8bf31385 0x88c21880a112d2 0x27540fb86f103a2 0x1e543af87a1077e))) (q (q (w 0xf843d2811d0f32 0x9a40e98da883ef 0xc5c0fb86630bd6 0x29d427d84ff19c2) (w 0x1e6456e87a10e82 0x219424741f7823a 0x1d7c17382e1143a 0x1e640c0879b0f52)) (q (w 0x2dd40854281823a 0x1e045b0808502ee 0x1c84140865712be 0x7ec26681f7022a) (w 0xbac17a82f10fb6 0x1d043d487a50ebe 0x1e5408e879915ba 0x1c84140879282ef)))) (q (q (q (w 0xc4413581150512 0x189c32b82cd05ca 0x1d040bb8667119e 0x1e640c087a90f4a) (w 0x221c3a04177823a 0x19c45b688750bfe 0x1e6c2c781770f3a 0x3dc08f81810f52)) (q (w 0x1e94291811d0f32 0x774223404b8096 0x127448c83390566 0x3de314884b18a2) (w 0x47e4518df30399 0x47a0bbc2f51911 0x14620e6c8df0afa 0xfd42b041f78ce2))) (q (q (w 0xa7e0e988fa83f7 0x1c2c0eb8d090b09 0xd241cc86d50eca 0x15cc29d853d0076) (w 0x254031403b8a46 0x1a4421c8a4f004a 0x1b3c24d8c65065a 0x342468581d7199e)) (q (w 0x1e543d0801914fa 0x4743cc83f50b56 0x11ac02a40198f26 0xd6c03140198032) (w 0x293c1b58025012a 0xcb463286910872 0x75c66786cf0936 0x135453e8d091a16)))))) (q (q (q (q (q (w 0x1e543d083f5099e 0x1562d5811d0f32 0x172c2e381d70d9d 0x21e426d83ed0e0e) (w 0x256234851480c7 0x11143ca87a100c5 0x287417840638b56 0x1c842a4851f0f12)) (q (w 0x132c3af83f906ce 0x11e458a832b0e82 0x1e6402584810cca 0x47a159c5ab023a) (w 0x171c0eb858d060a 0x120433282b30b96 0x1e543d0806306f6 0x148c02580550b56))) (q (q (w 0x14ea031c11d0f32 0xcac28f85c70ae6 0x18c6f78ad307ca 0x16ac2e0804b0abe) (w 0x182c2338a3a80c7 0xbac0c882f0823f 0x132c1e085ab0246 0x10a20c8c60b08ce)) (q (w 0x136c23b8515196e 0x1c1c3ce84450996 0x171c39081d70d9e 0x119c3d08bdf0b96) (w 0x119c0c88beb0f3a 0x148c02a879d00c6 0x1562d5804b0996 0x3422031c2ef1451)))) (q (q (q (w 0x26320c8c5ab043a 0x75e2d584c9199a 0xef41f682b310f1 0x11143ca87a103ae) (w 0x12c03180550322 0x195c0fa863880ab 0x1ea4313898d0b1e 0x1e9417a888d0cca)) (q (w 0xb92031c5b700aa 0x228c18781d304d2 0x17a432b850f059a 0x1e8433285eb0c4e) (w 0x75e08e87990f2a 0x319445181d10f55 0x1e543af87a10612 0x1c82159c11d0f32))) (q (q (w 0xacc18b81150502 0x56c5af42b3859a 0x195c2ff878116ca 0x75c17582f10566) (w 0x75e3a0863b1ab2 0xace19683eb06d5 0x44c5c781d113aa 0x17fc5b2834f0d62)) (q (w 0x454111831486cf 0xdee4b383108447 0x8145e789571385 0xdcc02c81130602) (w 0x88c390837b09ea 0xd3c35882b31146 0x132c3ca87a108be 0x1354267811d0f32))))) (q (q (q (q (w 0x1d7c1b386610e82 0x133c08e87990f2a 0x132c2ff85f50e82 0x7142a288e4840b) (w 0x22dc2ef4223849a 0x6dc2bd82230f26 0x2cac36186a5040a 0x117c1a782b31652)) (q (w 0x17d42ff86330c6a 0x111426587950f42 0x198432d811d0f32 0x159c1448792840b) (w 0x45439082e50502 0x195c166831109e6 0x132c0eb8661040a 0x18ec08e8799088a))) (q (q (w 0x148c3a084d5099e 0x1e942c780630096 0x11a425d41d780aa 0x1e7462786330ce2) (w 0x75e02a87a503ae 0x943448d53160d 0xfac64583750832 0x7741e98b0b065a)) (q (w 0x31443ba891906b6 0x18a426784d5093a 0xdd41ad8dd4840b 0x10cc3be83fd0832) (w 0x24643a985890872 0x153c63a83728447 0x27541e083bd0f46 0x88c25084791be6)))) (q (q (q (w 0x1b3c36987110d8e 0x18a416882d9084a 0xa060ad8c048447 0x1984178854f04aa) (w 0x18a41628a9b05d6 0x37dc1e38d588603 0x10c418043679616 0xd9c43c83c11bde)) (q (w 0x237c62a88dd0942 0x75c3d482050446 0x1e543d0805500c6 0x12c291811d0f32) (w 0x7d44c6404b888a 0x945834055955e 0x10e420c806386b6 0x143c1f582b306ea))) (q (q (w 0x1daa0ebc49d065a 0x7d608e87990096 0x8c3ce82130f31 0x4745aa81f50f4e) (w 0x88a025c04b0f36 0xf5c48781f30b56 0x13f4449874107ba 0x237416b89070f26)) (q (w 0x4743cc87950f42 0x138402584930a46 0x18f425f87a908d2 0x7ce02584bd095a) (w 0x1e6400682130f4d 0x7cc3cd41f5823a 0x16dc44641f383ea 0x88e6f886d70427))))))) (q (q (q (q (q (q (w 0xc06484804710d9 0x12c1dfc4931265 0xf3e2f58c66878f 0x75c11188bb088d) (w 0x18a446e891919a2 0x1e543d081d79596 0xf1c02584930a46 0x7cc3ce811d0f32)) (q (w 0x6446ac8018878f 0x132c0c0879b0b56 0x18f41dc84f9099e 0xf1c3d484b3098e) (w 0xfd402584930a46 0x7cc3ce811d0f32 0x17dc3018b368033 0x171c3a4803b0566))) (q (q (w 0x1e543d0855f0b56 0x133c26581810f36 0x124c29183c709f2 0x1e742e083f50096) (w 0x6408e879903e6 0x12cc263863d0772 0x661e387a90096 0xdcc0a8805b0f21)) (q (w 0xfc1ad8793064e 0xcac05082890a82 0x104c2138433086a 0x163c3ca875f08be) (w 0x6043cd80190f4a 0x1d0426583c70f52 0x1e64025849309f2 0xee0f9879d023a)))) (q (q (q (w 0x1c84497805b0141 0x3cc2a080a90256 0xdcc086832b00b2 0xd3c1e683d706d6) (w 0x1e942c787950076 0x12cc263863d0032 0x1d0426583c70f52 0x1e64025849309f2)) (q (w 0xee0f9879d023a 0x153463a81c51795 0x147c22f834f06e6 0x6043cd803b0c06) (w 0x2ca436584cb078e 0x13e43d08b2b0d4a 0x4743cc804b0926 0xee0f9879d0f2a))) (q (q (w 0xea02dc0a107a5 0x16c18087930c1e 0xee43ca87a11656 0x1ea425984c70c7a) (w 0x13e41e381810f36 0x4743cc804b0926 0x1e4a01dc1f30f3a 0xd3c2a38b651212)) (q (w 0xec28782b30826 0x13e426586610cb6 0x16dc0f9879d0926 0xf1c0c0879b0096) (w 0x1bf201dc11d0f32 0xfc054c98b1346 0x2cac3a0805b010e 0x1e643ca87a10996))))) (q (q (q (q (w 0xfac1f083b9023a 0x2a201fc3f70e42 0x13a404383df06c2 0xf841fb87210e82) (w 0x6043cd85a90076 0x12c25984c70c7a 0x7cc3ce83c70f52 0x152201dc11d0f32)) (q (w 0x198c2f385e913d2 0xfe08e8799007e 0x1645b282af01a1 0xc6c28783750826) (w 0xf4c02d80bf1656 0x1e543d0834f06b6 0x12cc263863d0772 0x124c27c84cf0996))) (q (q (w 0x16a054c11d0f32 0xdcc2a78b2b0086 0xfc27c80a90566 0x124c3ca87a10076) (w 0x18f41dc81f30f3a 0x1ea402584b3098e 0x1e641e381810f36 0x11ac671403b823a)) (q (w 0x1e9401d8551007f 0x1e640c0879b0032 0x661e387a9023a 0x243c07981831491) (w 0x15dc0438113021a 0x251c3a087210e46 0x640c0879b0926 0x4743cc81f30f3a)))) (q (q (q (w 0x12c25984c70c7a 0x1ea43ed83c70f52 0x230a00cc019078e 0xb5c3578c570a56) (w 0x2ab43d4403b893a 0x643cf8493097e 0x277c69186e48097 0x15d431489251076)) (q (w 0x17341fa89d28153 0x60e2bc822517ae 0x1b4c5cb80a10fb5 0x5dc5d582f1008a) (w 0x3564334837506d6 0x18c42d883e51bde 0x643cf80a90f52 0x1e843ca811d0f32))) (q (q (w 0x2c5423c86628323 0x172c10e81a70c5e 0x1e542d58d590b8e 0x643cf811d0f32) (w 0x12c4688094834f 0x69c1f083f50f3a 0x1e7c08e86310322 0x22dc3fd404b8032)) (q (w 0x11e409581371122 0x60c5eb85330c5e 0x2a43d4804b0af2 0x1e6431887950f42) (w 0x12e00c879f023a 0x2d2204ac0c1063d 0x10e41c1802b04ce 0x16042c1887f14e6)))))) (q (q (q (q (q (w 0x127448c88dd07a2 0x18c43ca87a10f52 0x4743cc80190f3e 0xdd4022867c8153) (w 0x4ec3b882b30d7a 0x4ee0158419156a 0xf4443f892d03ba 0x14ca0c1ca7311ce)) (q (w 0x272455a86c51b0e 0x2dec32b41918936 0x7620d3c6270bce 0x1c2c30a41c583ba) (w 0x69c2dc86d50322 0x29cc31d84930936 0x10e20c8c1c5059a 0x60e31d81910306))) (q (q (w 0x14c455a85e70b71 0x2ad429641918a66 0x10dc2f485ed0b72 0xa3424d819104ce) (w 0x29cc31d81c50306 0x126c55a89028307 0x162c050870c8323 0x179c1b5852d06aa)) (q (w 0x126c0c885b907c6 0x1e4c15c820e83b3 0x1a8c5b280df019a 0x132c05086810d5a) (w 0xdd427c834f008a 0x2ad420987710566 0x76447383d1125a 0x294c05f8785026e)))) (q (q (q (w 0x11143ca87a1012a 0x1e6400c879f14e6 0x4ec49640df823a 0x29cc47383d10872) (w 0x6440d385b88277 0x29cc31d813b0926 0xb944818b1b03b6 0x1e543d0818301be)) (q (w 0x12c00c879f0c62 0x2a431d811d0f32 0x11a444284ba8153 0x1e7c2c087a90ce2) (w 0x1e7402587a50032 0x4743cc89030152 0x2ad206fc0190f3e 0x294c21b82d7082e))) (q (q (w 0x10bc4a78ab48323 0x11f455a41a7882e 0x69c2198aeb0be6 0x76c0c8826704ca) (w 0x178c1a782c28323 0xe0c3628b5b004e 0x6440c387a91a5e 0x2b5458d82410256)) (q (w 0x1e643ca87a10a42 0x643cf811d0c62 0x2a43ce804b0f4a 0x32e41b5401981be) (w 0x7d43cd40278332 0x1dbc3d3404b8032 0x2d54025879d0046 0x27aa00cc11d0032))))) (q (q (q (q (w 0x264371402389ca 0x2a626e87de8097 0x9fc00588c90dad 0x476055872a81bf) (w 0x27ca0c3c2ad138d 0x17443ef81a7880a 0x12dc338871d0eb2 0x61c237882d1b96)) (q (w 0x112440341878012 0x2ee43f580090132 0x72c3fe4009830e 0x22d20c3c32b0666) (w 0x1ff4422846f0bfe 0x204413582c7059a 0x15640d641dd8ae6 0x108c33882150eda))) (q (q (w 0x11bc51e886b16ee 0xa220f9c611096e 0x1ff405086d305da 0x30fc133815b03e6) (w 0x15cc095813903ba 0x61c56a8b1b0482 0x2c2908b53081a 0x4bc1238cab04fe)) (q (w 0x61e0048811057a 0x11bc21e8bc901d5 0x107450840eb897e 0x9fc00586b90506) (w 0x77425284c083bb 0x23ec129813913f6 0x14dc1238cab11b6 0x30f209cc0990c76)))) (q (q (q (w 0x19c451188bd01da 0xb3425f8c0f141a 0x26403c82cb0272 0x4bc00482bd030e) (w 0x18b452d88068013 0x4404c81a10096 0x62008c0090032 0x4400482bd1c82)) (q (w 0x2b5c47a80de8097 0x24405f8359059e 0x38e41468095123a 0x91c67b85391956) (w 0x20cc19988110032 0xaf431d804b0ffa 0x2052025c0110012 0x3aa048c2291792))) (q (q (w 0x1e40488b77059a 0x2400c827f0096 0xc2442940098022 0xb34122827a8023) (w 0x4ac179830f050e 0x201a008c011031e 0x12e04c85c50456 0x2aa008cc370021)) (q (w 0x24603c82cb0132 0x4b409882cf0db5 0x12c0c7818d0fc6 0x324048872b044e) (w 0x9fc0058011018e 0x14dc03c86110012 0x287a008c0990c76 0x19c420585e10b52)))))))) (q (q (q (q (q (q (q (w 0x89c0f688730e56 0x148c31d82150452 0x12e04c80790012 0x17434186b7022d) (w 0xc54008806100be 0x2c02582f3094a 0x301a008c4ef04fe 0x19c45ec8a0917e2)) (q (w 0x12c09188068097 0x641ab830f059a 0x1e404c80090022 0x91c368405f85e6) (w 0x1caa048c27f0016 0xa9c403822d183e 0x148c4fd8091103e 0xc24252830b00f2))) (q (q (w 0x24008801900be 0x12c084405f8132 0x17c1798311059a 0x2403c80110032) (w 0xbdc5ea40118132 0x356417a8cdc8097 0x16ac5a18b671bda 0x28a02fc629124a)) (q (w 0xf12048c6f10df2 0x28e65c85b509b2 0x12d2055c5ab0551 0x961ba836b004a) (w 0x18e1ba806306d5 0x1f1a06fc0e114d1 0x24643eb40eb9672 0x1f1c00687c88213)))) (q (q (q (w 0x4e65f38816825f 0xb5c46e869b0df5 0x367c05f80c1082a 0x1cb20c3c2d711b6) (w 0x14a0d0c72b0132 0x21456f41dd8c22 0x31bc101829883e7 0x1f9c2f085530576)) (q (w 0x1d345118b11080a 0x199c33182eb0b52 0x346431386330c6a 0x163c3bb8b7310ea) (w 0x288c3a641f58ce2 0x7d444887c88407 0x2c4420281f70996 0x2dcc31386330406))) (q (q (w 0x1f220fac671097e 0x2f62101c0e9053a 0x1f220fac1f5097e 0x83e0fa80090fb6) (w 0x33dc15081710529 0x21d468c878505c2 0x203c3bb89610cb2 0x19c41078273097e)) (q (w 0x1ff419980090f92 0x7d60fa880f1792 0x122c2128aaf15e5 0xfcc26886ed0706) (w 0x62107c629022a 0x322c1d841b38366 0x5260a48018843b 0x1c22115c25904f1))))) (q (q (q (q (w 0x2834684422d8f72 0x32e461a4253900e 0x28ac404426589b2 0x1a603480188507) (w 0x62146c46b0ec1 0x4cc2ee41af835e 0xae629c80188553 0xaee27484e71a19)) (q (w 0xc5c177821f0791 0xb0e5e38da50622 0x38aa176c39f0b19 0x21b4180802b8056) (w 0x1264250812885e3 0x1ce4006872a863f 0x2e3c59243598e5a 0x9543db85d30256))) (q (q (w 0x34402c80130032 0x1bd4384439f853a 0xe7c3b6888b001a 0x354234846f01a2) (w 0xe7e17b8983053a 0x95416085d3171d 0x2e3c3fc82aa8763 0xec43fb82970066)) (q (w 0x34417b8983073e 0xa5e009829d1312 0x9543b98a2d01d1 0xe7e234846f053a) (w 0xa5c3a581b90e99 0xa7406a846908de 0xa744c480d5073e 0x6e614e80d1052e)))) (q (q (q (w 0x1fa214bcc530e9d 0x34401987f90f7e 0x1ca21cfc013053a 0x34417b83b11306) (w 0x6e43a78013053a 0xc240c743c5873e 0x1bc1fd80191a6e 0x1cb21e3c05900ca)) (q (w 0x4541cf83c71732 0x11943ed807d01a2 0xa74455812b01aa 0x16fc42543c7878a) (w 0x1efc15582eb1aee 0x9540328c610c1e 0x39c17b80d10026 0xf663ed807d053a))) (q (q (w 0xa5c1d889830041 0x34417b83c707b2 0x4c14e83c5022a 0x1c5a0dcc39f0372) (w 0x20c085439f801a 0x9961a882648763 0xd463e480791435 0xabc5d187f10e31)) (q (w 0x12bc22c43c5911e 0xf1e447846b0c16 0x944104836119e9 0x21403b80650226) (w 0x257c5b081010e32 0x223c1e383c505ca 0x3ea104c9010ece 0x195a1b0c077020e)))))) (q (q (q (q (q (w 0x11ac15743c59482 0x4043f880d305ca 0x29c08580e31c0a 0xd8403b80650106) (w 0x1d9c48084e904a2 0xb940f982ae814f 0x273c4af806b08d6 0x38438c43619746)) (q (w 0x29c5b080fb06c2 0x13a412880770ece 0x1dc4ab40a79202 0x82403381f31966) (w 0x2d840328901014e 0x11c43ea40678ece 0x34c0338a1b06a2 0xe2445a406780ca))) (q (q (w 0x286c1a887d508e2 0x7cc5b040fb8ece 0x82438c806f00e6 0x19c07d80a7111e) (w 0x12cc12840678ece 0x19c3a240a7898e 0xc041e940a7814e 0x93434340fb8512)) (q (w 0x239434b8217043e 0x58c02e80c3031a 0xa2a003c0070002 0x3ec003816507aa) (w 0x2641e882f30afe 0x58e26284aa800f 0x183c22f810509d9 0x7ce2a98880820b)))) (q (q (q (w 0x1e5c53981c503b1 0x4cc15c833310fe 0x71600c8319032e 0x2c4a104c0130645) (w 0x1da2128cae709a2 0xb1c48142b98c1e 0xd865f687128647 0x1e43ef84711571)) (q (w 0xc9c10483610e2e 0x4c1c38393071a 0x41431543618e26 0x16fc27c83e1109a) (w 0x84080860f0926 0x5542928d650e32 0x64095887b0722 0x1c540f9858f0a82))) (q (q (w 0xc9c19282090652 0xd8438481811282 0xe1c1c984ef0e26 0x1c22082c013071a) (w 0x4143818361038a 0x1c641798124838b 0xacc0908375008a 0x251c0c880210ee2)) (q (w 0x149c0ed81d907a2 0x604481878514a6 0x65c37b818314e6 0x5fc08287030666) (w 0xd843848319038a 0x9cc38140218e26 0x12fc4c78b73135e 0x84394867108d2))))) (q (q (q (q (w 0x250438483250e2a 0xe1c389839306c2 0x14da010c013071a 0x13a461141058302) (w 0x49627182ba8243 0x37da0c1c60d0ca1 0xb5c3c341918ac6 0x5a62db8168838b)) (q (w 0x6020ecc5631615 0x30456441f39b3e 0x1560fc805484e7 0xd7a0fcc5b30c91) (w 0x127417f42bb85ae 0xd7e3148c0885ff 0x28a1bac86f1aed 0x158c16340a386ba))) (q (q (w 0xd7604585bc858f 0x1894156c2ad0031 0xe462ab80188713 0x6211bc2370031) (w 0x44400c42398472 0xf1e2aa80188223 0x621e9c5530031 0x8cc00c423d847a)) (q (w 0x8c611880188467 0x620cfc19f0031 0x1b400c406f80de 0x51e0a3801880db) (w 0x62150c2a10031 0x66c00c429b8536 0x5c60b880188337 0x620b9c1730031)))) (q (q (q (w 0x52c00c4145828a 0x68e0d180188297 0x620c9c1930031 0xa9c00c417582ea) (w 0x6ae0d58018854f 0x5e200cc1ad0031 0x5fc0bd417982fe 0x5660bf815882f7)) (q (w 0x157a0aac17f02a9 0x5fc2ad41ad82fe 0x1c60bf807087ab 0x2920bfc17f055d) (w 0x2bf41c740a58ac6 0x4ee199813a855f 0xe341c9844f1281 0x1c4c1b08013070e))) (q (q (w 0x1c4c01087da871f 0x179c28782ae87b3 0x22444288add0cd2 0x4ea157c2f30666) (w 0x3434249892b000e 0x1c1728656800f 0x16fc2fa8b1b03b6 0x1c644818573055e)) (q (w 0xe3c6868a7307b2 0x840cb83190666 0xe1c1c683931282 0x1c2438187130026) (w 0x9340c5400786c2 0x2a24157c8e50277 0x1bdc0b28189043e 0xf4c2a0812b0132))))))) (q (q (q (q (q (q (w 0x163c29d83610e12 0x1c4c19482090e2a 0x183c3df438f800e 0x9543048635039e) (w 0x225c1c787190c1e 0x841048329000e 0xe341c98941064e 0x1c4c009838706c2)) (q (w 0x132c07b8124800f 0x343424e81d68043 0xc9418c86f707ba 0x1c1c68393070e) (w 0x1c2439f852303af 0x1c541e981651236 0x3dc17c820486c3 0xc6437b83dd1a1a))) (q (q (w 0xe1c1928007032e 0x1c62102c38d0726 0x845b242f986c2 0x65c18c86f705f2) (w 0x148c1c38327064a 0xbe639f8709000e 0xb6e16d891311bd 0xc9c1048465087d)) (q (w 0x1c2217cc2f906c3 0x1bdc0fe8b650042 0xe1c00381970632 0x75a010c327064a) (w 0x860108719040a 0x148c01083610e11 0x52429f40218e7e 0xca41048cbf032f)))) (q (q (q (w 0x4ac3c741d7800e 0x1c245d8853f0ae6 0x1c1c6839303ae 0xca410482f9032e) (w 0x75c1ee872883af 0x8639f83250042 0x14ec29f81eb02a9 0xc9c104844083af)) (q (w 0x124c49841eb8026 0x7ae003862903d6 0x92c01683950981 0x26ec3cb826f0be2) (w 0x1746bf41fd8266 0x95414e8276840b 0x9dc4d6871884ef 0x291c38b846f0e52))) (q (q (w 0x8240098327087e 0x124c57b800703d6 0x4c19380070882 0xf4c0cb41eb8412) (w 0x1c0f5822c832f 0xca40cb8703054e 0xafa0cbc7150412 0x1274116c72907d2)) (q (w 0x1c0f58709032e 0xe341c98387064a 0x114438b41978026 0x18a15fc1eb0ad6) (w 0x4d405b80c3173e 0x21fc699892b125a 0x1ca439e849d0666 0x1c2437b8319057e))))) (q (q (q (q (w 0x2de0cb800703d6 0x2dc3818021073d 0x2de0f587090026 0x1c010803b0e05) (w 0x7ac384839f0043 0xe341168013016e 0x4c19283870726 0x11cc621403b83d6)) (q (w 0x1c5a05bc2ad0722 0x32fc061c85b173a 0xc9c63f87090722 0x2dc39480130412) (w 0x1c38a803b0fee 0x1ca45ce8708826b 0x11ac23984710e2e 0x1c0a0cbc03b0fee))) (q (q (w 0x1c640eb82d71c72 0x82400382a50282 0x4d401d87f70652 0x31fc65f870883d7) (w 0x1ca40098209064e 0x65c0f586250ce6 0x1c01d87f70e2a 0x1ca463f87090186)) (q (w 0x1c540f586250ce6 0x1fdc00983270412 0x116a061c1970076 0x4c19283270c16) (w 0x65e0cb803b0fee 0x1c0c0cb8a390e2d 0x59438a80c30aa2 0x7ae01d87f7026a)))) (q (q (q (w 0x2be442c849d0e51 0x65c0f587170e32 0x8240038c7f0e12 0x15443818013064e) (w 0x1c5401d87f70186 0x7ae16b8a96832f 0x8240f58c7f0e11 0x15443818013064e)) (q (w 0x65c00387150186 0x1e01d87f7026a 0x2d201dcaaf03bd 0x13ec28083bd18aa) (w 0x30e349883e816b 0x4d622280110669 0x228a0cbc23d0675 0x127c26a84f10992))) (q (q (w 0x8cc0e741df8c52 0x81448a42098472 0xc09e420592e2 0x1a2c34380cd0d7a) (w 0x9b438282cf05aa 0xa24143816d04d6 0x236a09ec247050a 0x1f0c003422d85ae)) (q (w 0xa8403680690336 0x2a627080a88337 0x7c00d8015000d 0x7e23385e4802b) (w 0x552142c41f0875 0xdc0aa42bf83d2 0xbe646f8818806f 0x375a18cc069000d)))))) (q (q (q (q (q (w 0x1bc06c432585aa 0xca616b8454864f 0xa5e2138983052d 0x188430e83d50559) (w 0xd8666a817a8677 0x181c2118183000d 0xe1e37088208307 0x44a1c7cb871749)) (q (w 0x48a1c9c4570d62 0x291a1cac8b315ea 0x132c4b2439f868a 0x18921dec1651bfa) (w 0x2260a08089066e 0x1eba19bc14704f9 0x53e0a788ab0306 0x2e921c7c41f071d))) (q (q (w 0xd44db43df809e 0x53e3e0814e87d3 0x1ca412e8dcf0529 0x1834156806900da) (w 0xfce15680d487db 0xfee0d98da3035d 0x10361c882390365 0x5f403482ad01a1)) (q (w 0x8e40d5417d837a 0x30e441042398722 0xab43e5817d0472 0xfcc23887ff0302) (w 0x2a0c1e3881a82fb 0x8e441086790c3e 0x180c4c142398c1a 0xfb440d85930a7a)))) (q (q (q (w 0x2d0c4108391081a 0x5d4394814d05d6 0xd5c156817d0472 0x1ffc0c0844506fa) (w 0x5363a783f308e2 0x9640e78173000d 0xab43bd827904ae 0x61e0c3818082fb)) (q (w 0x5f211cc17119f9 0x11c43ff881d030e 0x53411c87cb07e6 0x206a0bec77b0e9e) (w 0xe441e388211506 0x8ac0038069035e 0x95e0be8357055a 0x11c43ff8c390301))) (q (q (w 0x2a140d5425987e6 0xab412c88210722 0xfcc23887ff0302 0xa3a12bc25702fa) (w 0x5f412b87cb171e 0x1d3c156877b029a 0x5f65d9881a829b 0xa3c5c78145828a)) (q (w 0x95e095877b0f96 0x3840718e0b000d 0x602087c10f0226 0x5240be42598dde) (w 0xfcc23887ff04b2 0x8e212cc14d0256 0x9643e58257028a 0x1dec3a7814d0256))))) (q (q (q (q (w 0xfcc23887ff055a 0x4ac0a5817c828b 0x5141f984710ffe 0xcac1fc8d568297) (w 0x6cc11b81e50e5e 0x5362068821078e 0x10340bec239035d 0x5f20d7c2ad0722)) (q (w 0x10ac40d83c7029a 0x1dec3a781af1042 0x52c0a2806d055a 0x2084215881a829b) (w 0x5341fd8391078e 0x514007806d0296 0x504073400f855a 0x10dc4ac8b0681cf))) (q (q (w 0x284434d80c70636 0x59469f841503e6 0x51454587fe828b 0x20740a080e70f96) (w 0x1b7c41240e7801e 0x179c2a88ba10a7a 0x2cfc5a141458a3e 0xdf20a5c8dd16ba)) (q (w 0x135c0a58825156e 0x5144108be70796 0x111440e87e10bce 0x8fc3e582a50c1a) (w 0x20820a2c00f01ce 0x2f043ff414b8592 0x15445d08c03104a 0xa9430681450296)))) (q (q (q (w 0x3c073823f0f96 0x9a440d812b025a 0x51600780e71376 0x52e0c1897b07a9) (w 0x300c238843d0cda 0x20941be84c51c8e 0x8fc3e5814505ae 0x516222800f01ce)) (q (w 0x34414a804d02f5 0xa94306874f1736 0x39c11f87cb048a 0x48a007c145001e) (w 0x6e2073c5ab032a 0x48e5748acb0352 0x1c3c091809f0445 0xd5c69f83fd0dda))) (q (q (w 0x17c051800d0c52 0x2d443e5881d0fc2 0x208c2228335104a 0x8245d3409f801e) (w 0x275402182b106e6 0x303c1c58be10b52 0x7641ab86291472 0x128c48c8cd10ae6)) (q (w 0x34fc1fe83830d9a 0x18a43bd827f06ae 0x208433b80a3001a 0x209440e87e100be) (w 0x11140078823066a 0x2a6c198409f813e 0x1f2c17981238f46 0xcd44128629013e))))))))) (q (q (q (q (q (q (q (q (w 0x3e0078823088a 0x226a04fc1490f6d 0x311a017c02f005a 0x8ac003414585a6) (w 0x536034806d0346 0xc820bec3a50321 0xbd410941838722 0x220c5c982e8832b)) (q (w 0x14844ea866510ee 0x4dc29741af8c52 0x4440d941378b06 0x6ac0b9804d039e) (w 0x6ae4cd801482e7 0x6aa0f2c9f10029 0x6ae23089f10422 0x23604684e50029))) (q (q (w 0x1a4036c06d000d 0xa6c0ba849080d3 0x7ce007880c82eb 0xc8a108ca430705) (w 0x148419980950482 0x91c5a98095827a 0x10c401242138512 0x7546224025817e)) (q (w 0xb5c24e80b48447 0x29e0538724816b 0x6ca11cc8051071 0xb7c119817300da) (w 0xa9c11583d30fd2 0xa5c034406d8292 0xa9c074417380de 0x8ae04380148367)))) (q (q (q (w 0x8ce017889d149d 0x95e0a281910575 0x96629e860504f5 0x36214bc2670869) (w 0x8dc057429b80d2 0x59c34242b180ea 0x1741aa83728577 0x10c41bb42c987ca)) (q (w 0x28d413d42df84d2 0xc864c3889885d3 0x93e12784190be5 0xc52191c6c90319) (w 0x642198c9290372 0xd5632286430942 0xc6a1bbc15b0d09 0xb4c554437d80ba))) (q (q (w 0x87c16c831687a7 0xfb61dc88a287cb 0xbc611682f10ddd 0x65a1fcc6370a01) (w 0x7646e4419780ee 0x1a7c37543fb836e 0x107c2328c00881b 0x10a654a83a88847)) (q (w 0x10a4405442f8e96 0x10a65be842f1202 0x10a441f89010ead 0x77c5be442988a6) (w 0x201c11282ef11ba 0x2d418b83111006 0x1423b842905ae 0x114c24d83a8844b))))) (q (q (q (q (w 0x10a65be83f50a02 0x283453e83a50751 0x2df428084530852 0x3692214c3f5000a) (w 0x37c4188831500aa 0x10ee012842f9c1a 0x31941c186ed0a02 0xee641883b914ea)) (q (w 0x21c50e8a4b0159 0xf84656806f0562 0x4c26587570772 0x21c4c580208773) (w 0x4c274888f06ba 0x124c1f08cad0eae 0x201c1dc84fb09fe 0x89400a80050852))) (q (q (w 0x2df422983a88043 0x89600280210732 0x14040128831085d 0x29d426a83831652) (w 0xd761cc8831000a 0x85450e889f0fa5 0x1bc03b80af0562 0x1d5c1ae83e1195a)) (q (w 0x1d5a10ac0130996 0xb840e780ff01c6 0x2bc41f8231046e 0x124c24e806f00ee) (w 0x13fc27d83e1195a 0x841128807042a 0x10ec1c140218026 0x2ca42808c6514ea)))) (q (q (q (w 0x2be26a8c65000a 0x15a42b287a30c99 0x342057c0af01ff 0x22a405342158542) (w 0x1d143eb87251386 0x3ee17980fa844b 0x1c92112c2150449 0x1bc034871b0ada)) (q (w 0x111405a80fb044a 0x13541fb83e10996 0x3fc00280af09e2 0x2acc18a40af8042) (w 0x2d63768b131be2 0x9a42f7835b1bf1 0xc5c06b843103a6 0x13ec05a82d51c1a))) (q (q (w 0x29d427f83e30706 0x2bc56c80b598ca 0x83c01d40af800a 0x18a465d85d915d2) (w 0x3fe0598dea8077 0xc06641d38d06 0x1af43538ad503a6 0xb3c34381bb0da6)) (q (w 0xc541bd83111512 0x1f1c1238bbd05e6 0x36741d28045042a 0x1a453c83a11396) (w 0x142228493111e 0x133c26a84cb1006 0x8ac05642258e96 0x1bc11e822b979e)))))) (q (q (q (q (q (w 0x251c1f0872b046f 0x202c48082250a02 0x200c00285c10076 0x2d82112c74b09aa) (w 0xec3a5880b1386 0x4c03788030b82 0xfdc1f184930e56 0x89427f84fb07c2)) (q (w 0x860108005015e 0x2f3c11584030029 0x252c32c403b847a 0x1c92057c2cd0616) (w 0x852033c7d700ce 0x11c109422580de 0x91c5de891b05e6 0x1c6c11287448427))) (q (q (w 0xac60348214847b 0xa84307829304ba 0x19a40e889d48617 0x19c18582eb171e) (w 0x2b6456e8213047a 0x124c27984950936 0x32fc08a8005088a 0x292c6f442138026)) (q (w 0x29c033806f010e 0x29c27487d70e4a 0x5cc10a435d8fae 0x111407d823d06ba) (w 0x19720b9c11509de 0x8f62b485650f46 0x32fc10983d102e5 0x5ce0108445047a)))) (q (q (q (w 0x1a8c21c802f0d01 0x141808cd30512 0x1caa017c01d048e 0x201a109c115044a) (w 0x1bc480803b1166 0x224c3a5872b1016 0x896279811505e6 0x3fa1aec2f31451)) (q (w 0x16ac34486bd07e2 0xd7436b86871146 0xfd41198325199a 0x202c480803b100e) (w 0x11c46582f100de 0x246c179874b0e56 0x1f644018115177a 0x1f1c11283d1048e))) (q (q (w 0x860b980210426 0x11e33187270cd1 0x21427483ab1315 0x212462e8a1d02aa) (w 0xd240eb40ff8026 0x131c2748a1d02a2 0x359439b80ff0d32 0x1cda07fc0130256)) (q (w 0x19ac69484e91932 0x258c482832b171e 0x1d5c48080ff0a7e 0x185c00984ef0fa6) (w 0x184433d8021035a 0x3d453840ff89de 0x43417e8d91171e 0x13a45b286b10226))))) (q (q (q (q (w 0x1f4c3ab89010cd6 0x4c2fe8dd10c06 0x19ec01080ff0c2e 0x2d1207ac4ef0c22) (w 0x3fe0eb8349098e 0x20fc2d583f50185 0x30e65f802101ea 0x30c30b8db51055)) (q (w 0xae446740c38042 0x9457740f5848a 0xf040ff88a282e7 0xb3c16a837308fe) (w 0x2ccc632809d04ce 0x15c46b2806107ee 0x27608a8227109e 0x13a407887ed0029))) (q (q (w 0xbf40428a1d0216 0x4c48082e105ce 0x18ac2748b8883af 0x7fe0098403010e) (w 0x21c0868a4b1605 0x19c05384e90806 0x2743a287d70e4a 0x14222865d197e)) (q (w 0x2722061c0c30042 0x84e26a84f30586 0x16d44ea81731391 0x26320b9c49b092a) (w 0x11c18385eb05be 0x13dc0b986690cc6 0x11e10980b515ba 0xfac27a82c30705)))) (q (q (q (w 0xdc1e24173899e 0x4042fe83b30f12 0x82c35d40378cae 0x82e30782fd0226) (w 0x8961b5837d06e5 0xd6c22f831b1639 0x133c0b98225069e 0x5ce1e8801d0996)) (q (w 0x1bc458782bb00b5 0x16c35642258dda 0x120c18480dd0576 0x89420b862f1196) (w 0x2d456e84f907d6 0x11c00e83d102e6 0x111432e8021000a 0x5200ec0c30c1e))) (q (q (w 0x7fc0eb805b968a 0x52061c901016b 0x24040ff80c3098e 0x111411e80468187) (w 0x3ea023c021000a 0x11c222823d07a2 0x38c12f401d803a 0x37630b8806808f)) (q (w 0xcac69480c30e55 0x2004439880b078a 0x345c16682d70256 0x843a5826b04da) (w 0xfe207dc5c1003a 0x1841fb8ae71b3a 0x18ec061872b022a 0x24f20b9c8030e96))))))) (q (q (q (q (q (q (w 0x5cc40582d71aa2 0x1417a83c90e22 0x2bbc2e0801d1006 0x5cc40541d78042) (w 0x233c279831105ae 0x3ec2f5824903ae 0x1400e80dd0926 0x2ccc39540fb8042)) (q (w 0x1d2c0b980c30cbe 0x5ce00e8021000a 0x5cc2b880b50e55 0x74010874b1202) (w 0x276c4dd8190816b 0x2564102819082e7 0x92c602815b11fa 0xbac1778173048a))) (q (q (w 0x75e3148b5d05ae 0x75c42584f30621 0x202c16b849f06be 0x3742e080fb016a) (w 0x744018021000a 0x86468440b58926 0xcf42dc40dd8b66 0x1c3c09881d90dd2)) (q (w 0xb4c0d48c631376 0x18a40db82491b92 0x1f1a07dc497093e 0x171a05ac01d016a) (w 0x7442b988a30b62 0x5c417081cf0cae 0xa4c147860104b6 0x4c17a82ef05d6)))) (q (q (q (w 0x26cc37681b482e3 0x36920d4c49b092a 0x844334830f0b66 0x126c24a89b31392) (w 0x13cc45941b789e6 0x111413f865d0352 0x12542498171000a 0x9fc32e860f0936)) (q (w 0xa8400283f5088a 0xa3403489aa82e3 0x5c60b8883d08d6 0xab40ebc28d0535) (w 0x6da102c46b03ff 0x6a60d484f3193a 0x6a40dbc2050fa9 0xbcc0db41a98016))) (q (q (w 0x5c60b884530352 0x5c60b882051079 0xfa0d4c2ad064d 0x2754334403f8722) (w 0xbcc04087051652 0x2d4a0dbc8db05aa 0x1fd441a81b7048e 0x125424d8171007e)) (q (w 0x23641338524836f 0xea0dbc445036e 0x1ce43ac806f1202 0xfc0db8211822a) (w 0x5c401f87d502e2 0x866175830a836f 0x30c39c821b0629 0xc4210dc7590432))))) (q (q (q (q (w 0x19a2112c8351b4a 0x892119c4d50b6a 0x86411989c90436 0xfc3fa8835036e) (w 0x5c401f821102e2 0xfdc11b8738807f 0x2fb4404417187c2 0x1bcc0da41b7807e)) (q (w 0x33a430e41b5894e 0xfc222866d0722 0x365210cc1b70c16 0x171a0dac1b5099e) (w 0xfd440181b5074a 0x1cac67481a8836b 0x6d208ac445022a 0x86450688070c76))) (q (q (w 0x2fb401f81b7022a 0x4561c88ce2807f 0x107c2228ce70879 0x127440484930353) (w 0x20220dac03f1082 0x11ac0eb41a98352 0x33a40ff41b7964e 0x6dc24e81b5088a)) (q (w 0x3aa01fc03f036a 0x6a45968283047e 0xfc249863b093a 0x20245f688408353) (w 0x2e8c00341b58352 0xb9c0aa41b78fe2 0x20f430b803e83af 0x1ce41098b328433)))) (q (q (q (w 0x1d643fa88350186 0x210410c803f036a 0x8fc3ea41b58352 0x6d601f81b50427) (w 0x31c210cc0c30425 0x28ac3e3421b88d6 0x202a119c23f044b 0x8cc2498bed165a)) (q (w 0xf5460187cc846f 0x6a411b803e8493 0x8fc3e94237836a 0xfc30b825b8436) (w 0x19c3a2426d836a 0x154411f893b1a52 0x124c3368ce30a0e 0x86c3eb428388d6))) (q (q (w 0x8dc141823f051b 0xfc0d481b504da 0x47c0d38014807f 0x69e233801f0ce6) (w 0x6a6175873516c5 0x11ac2838e130229 0x286400a41158cda 0x19b408a801f068e)) (q (w 0x4561798394803f 0x6d611f821b0f95 0x7fe01f846b03fe 0xe9c1bc81d71481) (w 0xcec430859b1ba2 0x182c70c8513002a 0x119c3378863068e 0x7c0ff8c8d055a)))))) (q (q (q (q (q (w 0x5200fc03f0926 0xd920ebc401080e 0x138c1ee89b51a3e 0x1d12136c467046f) (w 0x86c13687571872 0x7c1b78493034e 0x5200fc1ff007e 0x19c42718ccb117e)) (q (w 0x195c10582e0834f 0x4c68985ff0cea 0x82e234823683ff 0x245c28b84050151) (w 0x82c3ac40a98ce2 0x65e03781968437 0x124c01f821b1045 0xa8406a401f803e))) (q (q (w 0x86e1188ae4807f 0x8c641f849d100d 0x8de26184b10029 0x762136cb050fbd) (w 0x10e43208417065a 0x4c0e74283886a 0xa6e00982e0839f 0xe3215cc01305c5)) (q (w 0x4c4b442d38026 0x24e009809285bf 0x24d2170c013171d 0x4c2d042e38026) (w 0xc960098a6c85e3 0x2872193c013140d 0x4c5b0433b8026 0xd1e00984ae867b)))) (q (q (q (w 0x1b2087c013021d 0x4c104406d8026 0x117c358810c8027 0x1fda104c42701c2) (w 0x2b403983cd19ea 0x243c52580e11492 0x13a40438c99021a 0xa6c4a182f08693)) (q (w 0x2c5c3ef80770436 0x1ce4480806f0692 0x246c6df884102b6 0x20243ea82f3197e) (w 0x824158407788ca 0xbec30782f11502 0x2102104c30b05fa 0x1dc104821b9266))) (q (q (w 0x1f5203bc83d003e 0x208c03b803f022a 0x1d6430b867b107a 0xd1a03bc823107a) (w 0x1402104ca5f084e 0x7c108890102e2 0x1d620b8c01f0436 0x7c4a387390432)) (q (w 0x7c3ac81710436 0x1a203bc82300ee 0xf741a986b11346 0x2ac20b8c07709c6) (w 0x12fc054421188d2 0x5c60b887588153 0x27ba10cc4e30725 0x12f425f89570cea))))) (q (q (q (q (w 0x183c51d820b07ba 0x11a40b8823f0faa 0x24ca0b8c75900ee 0x5c40548841003e) (w 0x63203bc07708d2 0xb4a02ac16100aa 0xbac1c940a98242 0x82e102807682e3)) (q (w 0x255a0dac6170369 0x86e1ee89ef1946 0x1d12158c23f0415 0x11ac5b7866f0436) (w 0x24cc0f3411f823e 0x82c0da82b1023e 0x1dc12d801f00ee 0xe44311411f8416))) (q (q (w 0x6d6235860b055a 0x8fc4a382090e49 0x6d60da846b0c16 0x2e0413f89330519) (w 0x11ac30581b5054a 0x11ac339821a836b 0x3004092420b8522 0x6d4235841f133a)) (q (w 0x15446da881a8437 0xdba12dc46b19c6 0x1ffc12d828d9266 0x6d410582050436) (w 0x1d3c33981aa8417 0x1f1c6da87cc8357 0x338c2838551047e 0x6ac146846b0cda)))) (q (q (q (w 0x47c10281b50416 0xeda00fc01f00ee 0x303203bc07f0b3e 0x2a3c321411f85fa) (w 0x3420d5c62911ba 0xf5c1b141938326 0x1a406841b591d6 0x7c1dd8816840b)) (q (w 0x2b8440b420b907a 0x8a4198421b803e 0xbbc47c88a284b7 0x220c28d85b304b6) (w 0x96e1fa8629124e 0x81615089850409 0x8da035c06b1381 0x2f3c136428d9646))) (q (q (w 0x9b62d1885f0476 0xcf2148c2fd0dfd 0xa3413642b1898a 0x20c071810a84db) (w 0x1d43fb82e1039e 0xa44158826d00e6 0x19fc404898500d6 0x2ccc3ac873906ae)) (q (w 0x205c10d87d509a6 0x82e10584ef003e 0xea10dc0851325 0x1dc087403b80de) (w 0x61c40440778a0a 0x302c4dc8068821f 0x82c411826d88de 0x24e0728092851b)))))))) (q (q (q (q (q (q (w 0x205c41a828d021d 0x854087c7d5003e 0x7bc51c882c851b 0x66c149815b05c2) (w 0x2f42fc8603119a 0x974150875901c2 0x205c087828d00d2 0x43e10980bd803e)) (q (w 0x24e4d080930fbd 0x10542198d3f0635 0x261403585028337 0x1d64605810f107a) (w 0x7be404820b1046 0x19d409c85ab17d1 0x7bc05e883d0132 0x82c411801f102e))) (q (q (w 0x7c40b8181077e 0xffc28a409983de 0x20b419f89a10126 0x12e40e58d3b0eb2) (w 0x2f4113806108de 0x24e10588230132 0xf409cc32b06e1 0xa3c03d8151019e)) (q (w 0x44c045817b000e 0xb8c447806106ae 0x20b43ac811f09ca 0x43c105882303d6) (w 0x2f404988090302 0x89c5e6801f102e 0x7c40b818105ae 0xf605e80931012)))) (q (q (q (w 0x10142c8813900ed 0x205c1ab848d0fbe 0x82c4118099003e 0xb5c5e640778eb2) (w 0x2524404407b8302 0x44e00f88170126 0x18403b803d0e69 0x6040f5807b105a)) (q (w 0x205c1058823044e 0x20243ac8113003e 0xb5c64080bd0126 0x205c04988090302) (w 0xd1c21e403d803e 0x208c03bc46f1372 0x8ec519407b8416 0x223c19d806b00ea))) (q (q (w 0x202420a87591aba 0x7c40b810f00f6 0x82c411803d0e72 0x18ac19d407b8132) (w 0x25143ac89a1010e 0x1ce4205807b097a 0x82c4118099007a 0x391c515403d821e)) (q (w 0x135c68589e280f7 0x2d0c17a82ef0796 0x772049c22917ce 0x7c0f9803d0776) (w 0x2f60a5836c8133 0xfcc05e88f30fa5 0x201c2628ceb116a 0x60404c8821107e))))) (q (q (q (q (w 0x2f600f803d03ba 0x22087c53503cd 0x11cc3378389078e 0x89411f8113844a) (w 0x60405e81e7021e 0x2f601e801f03ba 0x14a087c47107e5 0x33ac1f9411f8776)) (q (w 0x4e604c803d085a 0x23cc0a5cc710fa5 0x7c0f980530272 0x10b401e809919d6) (w 0xf41568c248273 0x1e0c0aa41518272 0x388465a86190a7a 0x10f4301858712f6))) (q (q (w 0x4640aac46d0972 0x12e40e58c250492 0x18ec0a88a31047e 0x5ee09c803d017a) (w 0x5543e98e411055 0x72c6128119054a 0x12e405e863b02a2 0x5ec40a803d0272)) (q (w 0x283c33f4119803e 0x208400f8815100e 0xfca04cc0990232 0x4e601e809908e6) (w 0x1409c80930179 0x1d1205ec01f00a6 0x61c0a541398f16 0x46440384731062)))) (q (q (q (w 0xf405e801f102a 0x266c04640998132 0x23623684b90a2e 0x89205ec10f0079) (w 0x7c02980bd15c2 0x17c447640bd807a 0x14c26989fc821f 0x36cc6134119803e)) (q (w 0x52c0b380da8297 0x23cc26988ed083a 0x46400f805306ae 0x1f5c262806681b7) (w 0x14c2698b3311e6 0xf42388c71003e 0x19c08780da80cf 0x7c02980bd06ae))) (q (q (w 0x36e479822480cf 0x23cc2388c710e89 0x2f401e80db00ce 0x2d62033c01f00a6) (w 0x2dc04c40bd89e2 0x43e01e801f03e6 0x1ec3a286730119 0xf404c8673047e)) (q (w 0x7c03381f3021e 0xf411980b680f7 0x19c0f9807b0132 0x14c5ce8067803e) (w 0x2dc0f9407b803e 0x26401e801f00f6 0x2bbc49e408d847e 0x137c09c410f8c52)))))) (q (q (q (w 0x147465a8405002a 0x19cc249808d0a2e 0x7cc01e84730132 0x60201ec01f00f6) (w 0x7c02980671266 0x2e6c463401f807a 0x328201ec2a50c1a 0x1354331406783aa)) (q (w 0x74403407b8b62 0x13cc12d408d803e 0x1ec00282d711ba 0x125c2d2407b8c52) (w 0x46608e874a8133 0x249c0e682c90f89 0x4760a281850c52 0x202a09cc901034d))) (q (q (w 0x6320a2c01f003a 0x52e3148aaf06d2 0x5462b28c9b1039 0x4620aac3510fad) (w 0xa7c60b411980f2 0x144015416785aa 0x30dc11688fb0602 0x4da028c2d705e6)) (q (w 0x272c05e41378a42 0xd5c4fe8a11129e 0x20da0bdc01f001a 0x295413580bd817a) (w 0x61e00f800d06ae 0xac68080bd1185 0x2cc00f800d06ae 0x69e002817b030e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,67),(3,9798992004),(4,1139536065151549495),(5,1491011),(6,8120885333),(7,15033172055),(8,9335065928869056536631),(9,132503634845736),(10,14631420108),(12,8560081975006121230376),(13,119860593524871),(14,7933054781343073476661),(15,983093),(16,968390474627194920),(17,9445746396615620681873),(18,123616096532843496311529493),(19,8389255236),(21,378322711207911430),(23,3394588265863916740661),(24,120960776110213),(27,626468994951359376458110115881),(29,1085487367635214376),(30,9187528006180072210591),(31,14497013800),(35,113812205691039),(37,1013430876733104180),(40,68725248548917),(41,14362280022),(42,3154452488),(43,72543961608327426376499300),(45,990911778614902929),(47,563012082942533698),(49,360325357074817042),(51,62129789444141),(52,9799016488),(53,1116972981668618360),(54,132506519502888),(55,9731907624),(56,648593671881523241),(59,123709823819921),(60,139102516093015),(61,453123837479753733323520024609),(62,16912449588),(64,3959857172),(68,1153058408301764660),(70,8855405545856218964021),(71,16711868468),(72,152464114680003253823547980636583344226320),(73,563012081667293225),(74,17614015441844596417731140677137498118),(76,563012082338586711),(77,34088887328785),(78,32040113270980228550041617),(79,1031425482018947112),(80,14647097636781151133702),(81,8389320783),(82,20771662158012111048373215666358403116),(83,1139523967636652048),(84,7969961827572535935108),(85,7583809574),(87,77380587498691610012000289),(88,9076653868811560231047),(90,64987584768762458457686069),(91,136905372737576),(94,17614299425298978839799464712886304819),(97,9335137987017011617937),(101,4026925103),(107,15089819494550180372486),(109,9187433365160512356393),(110,62128916914217),(111,118209446666387),(115,101167351603270),(116,1031441974760751156),(117,9298113876332685008950),(118,9445872500154771431508),(119,1004404982089474194),(122,968374536339439667),(123,309518863655454435263457697858),(124,32038821863774984626946052),(125,2535578528345141326566107820498985),(127,42041541452770861791899890202081402921),(129,138552828133500),(130,68177841971287),(132,1135007168904003638),(135,110016861775407819690156052),(136,95118829191208),(137,76473745582601580787171368),(138,118761685131319),(140,9335065877739484119056),(141,68727664648261),(142,20771479608893503590287783352301068308),(143,117655798161505),(144,972895730904850567),(145,563017029469585463),(146,1004420928095117408),(147,14832607357),(148,309517049897745089800708833342),(151,963886880704634934),(154,1139477232621379639),(155,68726255165485),(156,9335137992517053243551),(157,32039707307494371311845417),(158,2150183031989975488453863365001256),(159,8744788131264694026292),(160,16711622708),(161,9298280541413258747956),(162,9298127403626053509173),(163,90718635196456),(164,125905154768936),(165,68722631188488),(166,1049439877441421352),(167,9187509991783576035380),(168,123153691795543),(169,125905155432500),(170,963870384137904182),(171,7382425641),(172,1026915284114505769),(175,101167351472215),(177,139103053660244),(179,3691421741),(180,6778445871),(181,62126568210473),(183,62129789657143),(184,999917878961758271),(185,20771459333908819869865572055300554793),(186,968374534258720808),(187,7584071727),(188,100067236438057),(189,2535563673971511854177169537671190),(190,33853944789828779494457388),(191,1116994424627699753),(192,8322211925),(193,9335174032860353331240),(194,68727060734029),(195,20771337617174625109464412147880992788),(197,32039707321007369217212457),(200,33853944789819433645621292),(201,101166278287400),(202,1024047),(203,132504909652008),(204,8389255239),(205,32039928812557137747263494),(206,626470506108656417141298733076),(207,97317853143080),(208,1139528367697166352),(209,128104178720808),(210,68726255534125),(211,170158797759894528896732437289994434183174),(212,68010268698602297825157183),(213,309517049897745088701331423292),(214,136355549880361),(215,309517050082212525039575056428),(216,828731057691697237),(217,1031441968183803944),(218,1008923977631383711),(219,12349227153),(220,12281348129),(221,1806001728584532012),(223,981903480318443653),(225,68725315878991),(226,101167016157245),(228,1567320846489067599),(229,15101239492),(231,12483674284),(233,65968862002038673569294988111352217604),(235,123709689569425),(236,277331515718263861816842534956),(238,16711860310),(239,20771479608897131437806422644989837356),(240,139100570402868),(241,6788964831207721967668),(242,77380144799409572608139468),(245,563005484463202345),(246,1139542655241158743),(248,1819512527131058208),(249,15034138720),(250,1139543211977130070),(251,9335137992517187502288),(252,37783101327077308130410554),(253,563012082338611285),(254,3726634162240425992233),(255,42706479996454681702985015209460424863),(256,423386199232225349),(257,1031441968183820340),(258,117110270582824),(259,4698005536),(260,135254427492497),(262,9298154425771694202933),(263,4612163453319438155793),(264,123709488226439),(266,12282036264),(268,1013428677844123807),(269,855780147139338385),(270,1393962651314563488336662372927397546437230636),(272,563012081197359145),(273,62127776178221),(274,136903425425462),(277,72845824349043035328356488),(279,508962289739964424),(280,9298239993615932465245),(282,170158797678759939629068915253836423643182),(283,14832804046),(284,16912310325),(286,876630),(287,3691421737),(288,6577315908),(289,123709555384530),(295,549493036313665555),(296,20771662150583564265870175633685184544),(297,1080980465311711280),(298,12282388532),(299,309518863433985395795408814100),(300,8707908163811157508148),(303,113812205461658),(304,1117011467058683957),(305,37480869804611960046108720),(306,990909024399188047),(310,15101239336),(312,68725584339004),(313,454910295165779973),(314,1080981564823355433),(315,12617965620),(316,101167016476724),(317,103366039732276),(318,103366442385460),(320,968378385771675687),(321,20771662165439751357913012604575776788),(322,1013430876867567812),(324,3173222820734921252885),(327,104465954168998),(328,596754806677482430232597241992),(331,3394583760614954803237),(333,16980091054),(334,12416639028),(336,12416639016),(337,117112150016204),(339,12415565864),(340,563009333827641385),(341,1107989974287310900),(342,16711622696),(343,32039707307491622398533670),(344,1139527815391338641),(345,53332018831430),(346,33539064520726),(347,20771662150583564118296223044008771616),(348,12685000756),(349,3221561351),(350,1139536064412590180),(351,743171462944694313),(352,855785096552194183),(353,1842030525267910688),(354,68723033874452),(355,32946955209650384962371588),(357,139102583947422),(365,562979093499682824),(366,37480611392548597437677612),(367,1139540462862188716),(368,105015642783903),(370,16980090932),(372,990895284060987444),(374,37480722248666069948809260),(379,14161469492),(380,1135024761089998908),(383,2535578531065224425210870703341584),(384,34088551882759),(390,55529364119584),(393,117108659871796),(396,80273543823400),(398,1837520330114523198),(399,309517049897758600600194924606),(400,414377898183827461),(401,26391030841349),(402,76473782494107423305220255),(403,1139531663682142367),(404,7969952775289411379241),(410,1139533865389334624),(411,846777893941313576),(412,563017030140936269),(413,999899734134218897),(416,38486598295574),(417,32040039493021579400593414),(419,118761416966289),(421,125358017388676),(422,309517050082190010890668589097),(424,1139528365683712054),(426,2535603291679657116643798167175212),(428,1117010369560313872),(431,8389099567),(432,8191327264455731241001),(435,18611402986109135232007232859446558764),(438,136904768684215),(439,138555176222816),(442,115461540135059),(443,91812442480647),(447,3726679202636424126496),(448,1966147),(449,15053020595190753755202),(450,136901949841460),(451,8855446014477700767776),(453,68727664844845),(455,1108004270019092614),(456,136905372803112),(457,999917878962012319),(458,118761685131326),(459,15101255893),(461,11953940565910712549380),(462,563017029201076269),(463,125908511531141),(471,68727060529207),(472,855771350710755463),(477,7584096343),(478,972895721173213225),(481,67793163363561775000773786327532978220),(482,76473265985273360310304932),(483,136904835899432),(484,1842030525603495980),(487,563017579560869933),(488,6510313551),(489,68725651234869),(490,131957033566249),(492,824239005151297660),(493,968391030087843894),(494,123709488152735),(495,9076770979996406718599),(498,68722496970784),(500,972895731307323525),(502,512539216119123464608542998572),(509,2535578529251724983796537707946037),(510,8389238854),(516,8389255176),(518,2662677),(519,120410818969759),(525,1031441422388076596),(528,62128917241935),(529,14430150861),(530,1842040974185308206),(533,7584129111),(550,846777897297674292),(555,122060287959238),(558,60479448334398),(573,18112881605794428115308804302784790548),(579,1108007568552910886),(580,55529297059881),(596,10335911997),(608,378313914779222020),(644,14429904948),(645,999896435129573518),(646,9335178530961349091516),(648,1121531562716569652),(660,117111747215505),(668,454910295165706260),(673,1324109973332344872),(677,876582),(686,68727060684848),(691,414377898989232148),(694,118209782210707),(695,9335115471767988977758),(707,14698610901),(716,68725987008559),(721,120410818732172),(723,633901471333153050184327233708),(737,963850594338021462),(738,1139543212245655604),(740,4612194985665668923458),(745,101167016550452),(748,68723033874464),(751,135252279746612),(779,7584096297),(789,1085481871016599694),(803,68726725247036),(814,7181353014),(832,1769950938648330244),(834,26391030841351),(835,1751958533056086060),(836,1823994134176776196),(837,3318039),(841,62129789599785),(844,139104328851662),(845,47834259185671),(848,3186967),(852,1153060608666992819),(853,2150183033198864486649485104529412),(857,14496702599),(863,3252517),(871,1769972931565568044),(873,1783483730447679532),(875,1819512527466643500),(876,37782400256209871622914109),(880,62126433837088),(883,936836143399403655),(886,14942340130748496445506),(889,3318109),(893,309517049787010546424902369284),(898,1819512527668027438),(907,963850593599782998),(911,2515281263158676100723159224303636),(913,118208171499572),(921,56826302378620841930293300),(926,68726255427661),(938,9482765964655509372982),(945,14430150840),(946,307042076661112988414421516332),(958,68725181653069),(960,138001461469350),(964,1031448574247338157),(966,9445818460806795092077),(971,454900949786730537),(985,1121528813467656244),(988,6788964824610048221236),(989,1013422079700615327),(990,140754468642868),(991,135252212572212),(992,125906363392052),(994,2150098844208105591415721020260358),(1005,16980041780),(1015,68725986926624),(1016,12349218951),(1017,68727060865041),(1020,135802035404852),(1021,139100570288180),(1026,8389484597),(1044,139102516609076),(1053,8389492795),(1058,1139548160517644476),(1059,139100570148916),(1061,8389378110),(1063,53330340814865),(1066,9298149913381074763829),(1067,5839028232),(1069,136904768675892),(1070,8188207166),(1073,9445872500154570563743),(1075,51682885394454),(1076,138003475005653),(1080,1134987380178100348),(1087,55531511914532),(1089,8389509214),(1090,9445872500154771898583),(1091,1108009217821393055),(1094,8389509182),(1095,122060555935891),(1098,3468379745205874638852),(1101,30240126828564),(1104,1010196854899879905402200621122),(1105,262470492037476332793191841836),(1106,139103321554996),(1107,116010826104884),(1109,12282265652),(1110,1031390842704961553),(1111,1013428127954034847),(1112,963872030854643752),(1113,7584071742),(1114,139102718173394),(1115,101708449873960),(1116,1842001935952134150),(1118,1153060609002676412),(1120,9334710100518767632471),(1125,6510305342),(1129,135252682399796),(1130,7969961794035753451574),(1131,55531914272813),(1133,32989040254996),(1134,8389361724),(1135,8389492796),(1136,1121512867863625780),(1137,136901613240372),(1138,3691397158),(1139,486444291267928132),(1140,554661822141750711180980191367),(1142,53332153090118),(1143,1108005919353659551),(1144,13221101638),(1145,53332152868905),(1146,37480832969660160073408558),(1147,6308946005),(1149,32989040255012),(1150,562979093499682854),(1152,139102919516319),(1153,7248584789),(1155,999917878961954868),(1156,34088551882790),(1157,1031448024223228109),(1158,7382482982),(1159,999899184512622734),(1160,454914145603985449),(1164,8389492828),(1165,3691421734),(1167,8855464076159572877366),(1172,563012079989465129),(1174,55531511914578),(1181,1026920776303419446),(1183,67294702850284430108386867537387028512),(1184,9335034403677772824780),(1187,6510313489),(1192,20771337597365468786936038550950920238),(1193,55531042111558),(1196,22542538678277),(1197,508962286787174438),(1199,120958896709765),(1202,51681207705638),(1206,1153060608667197628),(1209,120958896824467),(1216,115460667596947),(1217,115461003141267),(1218,117110270582931),(1219,26391030702085),(1220,16711950520),(1221,114358941237381),(1222,8255291430),(1238,68725987008567),(1241,62128917176382),(1242,8302025743849005637831),(1244,123709555384467),(1246,508962289739964421),(1247,309517049860838085356178350126),(1249,8892267488468435869832),(1251,1139547610023633080),(1255,14496702597),(1256,9187564042126735638712),(1258,4095582550115855319084),(1259,76473708756679523212951740),(1265,7584186416),(1266,138003206561854),(1275,62126970707985),(1276,596759036774116911270664585303),(1288,5839142934),(1290,262472306053471625983361122370),(1297,9335137992517053178015),(1299,7382802470),(1303,136905372737719),(1309,1108009218089877719),(1310,1139534415280120018),(1315,14430150852),(1316,860283745827127432),(1321,382843355748802580),(1326,1139540462862303411),(1327,135254427492562),(1335,1080994217999433916),(1337,53332421550148),(1338,53332421550112),(1349,16711852216),(1350,9335178533160573640892),(1356,138553766846531),(1357,68727664525357),(1358,68727060865084),(1360,125358017388685),(1361,1026941675615436988),(1362,8389484636),(1369,6308634671),(1373,563012082606833700),(1375,7181475876),(1376,4698071081),(1378,9445872508401713119420),(1381,8389361723),(1383,170158797699029968320838334887631020982304),(1384,7248584740),(1385,6577446991),(1386,7248584772),(1387,55531578957860),(1390,770107),(1392,6510272567),(1396,8389091360),(1399,29140078370836),(1405,67076719501374),(1421,6778552356),(1424,1026939476592181380),(1428,14942340134597927993410),(1431,55530035273769),(1433,6510329873),(1441,8389533758),(1442,120960037912721),(1448,5838921769),(1449,3691397167),(1454,68727664902197),(1459,8389533790),(1464,1139534415280120004),(1482,120960977641668),(1484,828762945139515479),(1486,6510272597),(1489,12349218949),(1494,9335174030110769184952),(1500,1139547059529613432),(1507,3154452512),(1508,139104395993301),(1512,1108007568822436055),(1516,9335137994716412084412),(1518,7248584771),(1519,7584202769),(1521,999912929481842847),(1526,16980304085),(1529,9194487876),(1530,14497128581),(1531,1108004270019068111),(1532,136355080077353),(1534,9076798001593970188423),(1538,968378385771675814),(1541,15101239432),(1543,7382802519),(1547,4026982448),(1550,14765711573),(1554,15101239480),(1556,1013430876934635615),(1559,8188207159),(1560,9335137996365948010660),(1561,67077793480751),(1563,3691421718),(1566,981901280825409620),(1575,9335178533710396661980),(1581,1139536064413335652),(1583,563017029805056045),(1584,1117015867253227704),(1585,68723436593188),(1590,8188076111),(1602,319784162389303300),(1605,563017029335531597),(1607,139103322169557),(1612,999912929481711761),(1613,68726859505751),(1614,6308716599),(1623,2150173131189781296628164591108116),(1624,138003474981060),(1626,1153045214430691535),(1627,8302025743849005637777),(1631,68725986992181),(1633,130298906443812),(1635,1139548160517742780),(1637,1153054010859307213),(1640,68727664771117),(1641,10256777048639016419346),(1647,124809335447748),(1653,1121528263174127700),(1658,7305658338148032249991),(1667,8302025743299115614367),(1668,62129789739056),(1669,309519165997544756919495245870),(1674,999917878961954963),(1679,122060287959175),(1683,5839142991),(1684,53330877685777),(1687,68725584339012),(1689,68726255476821),(1691,68725987008574),(1693,454892702644117512),(1695,745559),(1698,1139536064882180192),(1699,2150098843603458205158820479647748),(1706,123709890478204),(1707,5839126596),(1708,901179),(1714,2751758353),(1731,10773132750418941878293),(1732,9076806988449306116159),(1746,1842030525804879918),(1747,6308945982),(1754,55531041890345),(1759,62128917037073),(1760,62128917299292),(1762,62129655382057),(1772,68727060545581),(1773,1000287592003346619396503273478),(1785,2535563671855448907461402672087084),(1789,13355114537),(1791,972895725401071657),(1792,1013428122047406121),(1799,139104060399804),(1800,4501428941833227485228),(1801,1008906378532003881),(1808,1031444175731146949),(1818,633901772974222062693200330813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695792 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127c1b583a30c8d 0xe7447641cd87d6 0x34fc0d541e78c52 0xb5c00f800d0146) (w 0x1a5c0a586868357 0xb426080c500ba 0x9a413787970496 0x5f2016c13318c6)) (q (w 0x3ec1e9414b85de 0x342cc86d701f7 0x154451417d803e 0xff404883fb00c2) (w 0x4cc63181ae80ab 0xff4376817d00aa 0x7c0068d3f0146 0x184048405586ae))) (q (q (w 0x15409b82db03ce 0x3469f80a307fa 0x301202ac357003e 0x13a464c409185c2) (w 0x5f65fe8006826f 0x24320d7c1051021 0x5862db816105ea 0x232c0fc81df1231)) (q (w 0x22820efc88d1096 0xf3c62f41e7893e 0x46c2c08ad483df 0x20141c0805e8417) (w 0xb1412b42138b82 0x7cc0fa8818845b 0x8ce102874c83eb 0xac135423b8f92)))) (q (q (q (w 0xac4396424984d2 0x91c064824884af 0x9ac015828684b7 0x312015c8fb048e) (w 0x4020839b081a 0x2f40f740018166 0x61c00081a70492 0x141ab817b039a)) (q (w 0x1e4102875a8003 0x34fc4514041803e 0x2b7400080a30b06 0x166419c82d716ba) (w 0x10b400284d30472 0x6314801f00f2 0x212c2b183a51429 0xb5c00288df11ba))) (q (q (w 0x6aa05ec42d05e6 0x1400080bd0f9e 0x8344b980688003 0x11bc01580d3059a) (w 0x1d6c269816d03e6 0x5541798da71212 0x7c03c842d0002 0xae1508b988003)) (q (w 0xac0f982a11849 0x600080410002 0xe9423c84f30251 0xc4446f88dd1096) (w 0xbcc16b8811000a 0x62020c0010476 0x195442280130b9e 0x4ac2f98627151a))))) (q (q (q (q (w 0x226c07185230a42 0x2ec07e806903a6 0x3344b980030166 0x30dc12380050e9a) (w 0x246c0ad82f30602 0x40208819098a 0x1c14369868b0d7e 0xc0412482cd059e)) (q (w 0x10b41798167186e 0x41238b531022 0xc11981548007 0x600f80010082) (w 0x3461b82d704b5 0xe00f8001025e 0x40c0aa8ae10269 0xe0008003003e))) (q (q (w 0x140d540138056 0x7c009800d1006 0xa840af40138002 0x12fc0fb40198006) (w 0x1bb436585430996 0x6841f083ef07ce 0x1402c806f06e6 0xcd469f81af04fe)) (q (w 0xd5c07381ed0032 0x40c00f80030542 0x2502009c0010026 0x19c425f8ccb1446) (w 0xa8400980d08033 0xc7c32240038006 0xb5c65f8629000a 0x43fe881105e6)))) (q (q (q (w 0x223c3a640138006 0x18a4322849300d2 0x132c068800305ae 0xc00987c90542) (w 0xbfc04b83708027 0x35c218802506b6 0x16d42ec82c50706 0x4c4418b671c22)) (q (w 0x1432284a10932 0x18a43fe82d71022 0x1172009c0030002 0x36944ea8b29063a) (w 0x236c0408ddb0936 0x232c144813d005e 0x59c40887fd000a 0xbcc180824716a6))) (q (q (w 0x1c7a012c0010006 0x18bc56986d30142 0x22cc6ac85e70bd2 0x7d440a85ab10ba) (w 0x4c4088005004a 0xc041238b5302ce 0x400187fd05e6 0x18442778c60804b)) (q (w 0x940aa82a10002 0x342015c01f0026 0x40c5ef81a100de 0x16ac01281550542) (w 0x4c01581f5102a 0x600f80010006 0x31b410782610e49 0x1194308862900a2)))))) (q (q (q (q (q (w 0x4222823d000a 0x17ec06f4003803e 0x1d6c0698a5f00d2 0x2fb4000841f08ca) (w 0xa12001c0030002 0x341c1a783e111e2 0x2374249874507ba 0x111402882d70f96)) (q (w 0x83421e40138002 0x30dc180824917da 0x1194216824705e6 0x4c1ed8001083e) (w 0x2001c0010006 0x38d2009c0030042 0x9244038671110a 0x91c3ff8469022a))) (q (q (w 0x202c1448094804b 0xae0008301088a 0x18bc01781c90e3d 0x1a243798419049e) (w 0x4f429082731bb6 0xc0401580250512 0x91c1798c3716a6 0x8f40098003000a)) (q (w 0x218a012c001088a 0xe4c17583950eaa 0x1f2c234874509c6 0x400980250fae) (w 0x4a427181a8804b 0xe9423484930e8a 0x1f1c3e588dd04e2 0x1402882d716ba)))) (q (q (q (w 0xc3148001088a 0xe01288050026 0xc15087630041 0x85400140138002) (w 0x42b680688043 0x11a43a780210006 0x40098003007e 0x7411f87c68003)) (q (w 0x2001c01f0002 0x5fc3b14013847e 0xc00f80010c22 0xc70980008007) (w 0xe3c1ef80d28007 0x6fc46a40218c1e 0xa012c27f130a 0x15b446a40218042))) (q (q (w 0x251c39589cf0d66 0x7c00e827f016a 0xc010801d0e96 0xae3a78021803e) (w 0x107c1ef8bf70049 0xc3a012c60f11de 0x362403f81070952 0x89c3038091180a)) (q (w 0x13400a872f08b6 0x4843598d1f009e 0x34c30788ef0002 0x56c2c98090805f) (w 0x22b40c685411042 0x206c11380350066 0x181c301872f00e2 0x183c52f82091b6a))))) (q (q (q (q (w 0x34c02c801f0002 0x34c01287ff005e 0x8601580210006 0x9600082170195) (w 0x51406186170119 0x3422015c00105ae 0x3704114816b0cc2 0x23740a280c3011a)) (q (w 0x2d44a3872b0056 0xc13f801d0e96 0x7c000802108ca 0xb845f18326803b) (w 0x166c2ce8125002a 0xae4808001006e 0x54196841707d9 0x124c2638439086a))) (q (q (w 0xb5c41289010056 0x9fc32e8005059a 0x1ffc29c881b088a 0x30c412402b8002) (w 0x1b84113810f0e5e 0x1c440158387062e 0x9fc32e8bc70586 0x14e45778081088a)) (q (w 0xaa017c0010ffe 0xa02015c00102c2 0x89c187868505d6 0x1b3c12286b5022e) (w 0xac012826b0f8a 0x140408aef005e 0x4222827f0cba 0x8a46a3402b8e9e)))) (q (q (q (w 0x359439780c31042 0xb541678267104a 0x9fc32e800505ae 0x2fc22280010006) (w 0x119400e87ff0182 0x7ac1aa402f8042 0x1cbc06188250c52 0x1b841778227043e)) (q (w 0x941c38311062e 0x15741aa40358002 0x4a417783091be6 0x9c446f88dd074a) (w 0x4002862903d6 0x89c15d403f804a 0x1b3c05086b5022e 0x197400080050da6))) (q (q (w 0x1063ff844504fe 0x89c41080c30e5d 0x104177830f02d6 0x9fc32e803f104a) (w 0x1d3c01a8001004a 0x24201ac4450ffe 0x9a40c4824502b6 0xd40e8812d043e)) (q (w 0xc3a7802b005e 0x8400e800108ca 0x1401287c48007 0x35200ec00115de) (w 0x7c000861102fe 0x16a010c00308d2 0xb7a015c469196e 0x6c0e081c7076a))))))) (q (q (q (q (q (q (w 0x5c1088d1f01de 0x40407e802b00e2 0x1d6a00bc4bf0062 0x4166801705ae) (w 0x11a4069860f1476 0x1d6c08e810e802f 0x9bc09980050e96 0x2bbc01286870e16)) (q (w 0x204222827f0cba 0x8a41bb401b8002 0x674657875701ea 0x159c195832d0392) (w 0x12fc3a5875114a6 0x4cc380801b0c76 0x9bc135801d0376 0x13bc002808115de))) (q (q (w 0x94222827f0cba 0x664376401b8002 0x10c401f837103e2 0x237c46e82db074a) (w 0x143a5875b04e2 0x111413f865d09de 0x400b801b00b2 0x8423480d3072e)) (q (w 0x313c3ab401b8006 0x1d440ad88ad0f02 0xc3c69d818d05d6 0x7600f8001044e) (w 0x12fc00e82090e35 0x16430780170036 0xc234802101a6 0x202c14b8d64802f)))) (q (q (q (w 0xc424984bf0e76 0x6e00082cd05ae 0x145400a84050ce9 0x7c30889b50a2e) (w 0x7627183dd08d2 0x1eec39d82eb0135 0x7424984bd11ba 0x11a43078a3b0002)) (q (w 0x192c0ff401d87ba 0x12fc09c88630062 0x1c1a3801b003a 0x221c0278d150826) (w 0x5c1ee88af09c6 0x34c307801f0c22 0xe00184690042 0x7c3a680790eb5))) (q (q (w 0x25cc2e140178006 0x7c03c84c50e5a 0x4c0aa401b8006 0x14200ec01f0006) (w 0x79a010c01d135a 0x23b40e180491172 0x5cc2f8824b10ce 0xce4177849703f2)) (q (w 0x326c26988dd11be 0x142cc86291a6e 0x2012c2d70002 0x943e4402b83fa) (w 0x7400188050042 0x7461281f2803b 0x4001861102fe 0x4c097401d803e))))) (q (q (q (q (w 0x4e00e8003003e 0xc00ec1f51029 0x1cb400d80ac8043 0x34a404585d50bae) (w 0xcac7108c3107b2 0x4041e285fd0072 0x44b688451c1e 0xc40c84c50b1e)) (q (w 0xa42017c013130a 0xa6c427872d0b86 0xc0f98001059a 0x32c401c82be8063) (w 0xc44228101005e 0x4c2628017130a 0x1ff440c858f0002 0xa42017c00303e6))) (q (q (w 0x359439682570036 0x4c00b89850062 0x4cc00180011032 0x7c000802f057a) (w 0xc40a87fd1032 0x7cc30b80008037 0x6e00d802f8006 0x4cc17e83250579)) (q (w 0x7c000818f002e 0x13414c80130006 0x181c0038c0b00b2 0x22d44348bf50bf2) (w 0x11bc00981cb1372 0x8a43fe8819096e 0x13bc01080010006 0x1404e401b8036)))) (q (q (q (w 0xd600181f30002 0x10b401bc0370001 0xb8410d40398b1e 0xc6173829b0062) (w 0x97c07085c301a5 0x21c201862b05c2 0x383c01c84c71282 0xd40d084750062)) (q (w 0x10b440886110596 0xc62c7801f0006 0x4c0188db50579 0x206400d801f0002) (w 0x9d400040318006 0xc6001803103e6 0xd600f88ad0001 0x15cc1f08c290add))) (q (q (w 0x8a42d589e30d26 0x143201cc4bf0002 0xe407f85730bfa 0x8a430881ad13c6) (w 0x257c00f842d0002 0x1b9c0034039897e 0x75c07080f11316 0xcec04284df0216)) (q (w 0xe4173829b05c2 0x4c16580350342 0x10b427781f50042 0xc400188190036) (w 0xb540bb86d28073 0x14e43cb82630142 0x63c02183331222 0xaf4099895b0912)))))) (q (q (q (q (q (w 0x206440880050072 0x7c00d80030452 0xc427780210002 0x261c02e84c08037) (w 0x5cc10f82db0496 0x3ec24f822d0322 0x141af88dd11be 0x10b429182d70002)) (q (w 0x160c01640218036 0x10b4010880f0552 0xb5c00188110002 0x32fc3fe40218036) (w 0x7cc00d80030042 0x1ec37040218006 0x2044009800105ae 0x8400181f30036))) (q (q (w 0xa6427283028043 0x13428a81bd0382 0xd1c60583ff10aa 0x17e430382a30e2e) (w 0x242c1a2843d1372 0x11bc25c81cb0006 0xc61948000805b 0x10f415186751969)) (q (w 0xc4407890b005a 0x7c30884b908de 0x4c010801b0c76 0x90437d402d8006) (w 0x30421885ef0086 0x5cc16d88fd017e 0x18ec17c8355045a 0x4a4177862903d6)))) (q (q (q (w 0x237424c84a106be 0x400287fd05ae 0x8427788110036 0x342a018c003005a) (w 0xbbc01882290aba 0x1264250835f0252 0xb43fe82f911ba 0x1401084ef05ae)) (q (w 0x18ec00188110002 0x11c0e7401b8036 0x21c201862b05c2 0x103c29480148043) (w 0xb841d88006805b 0x3942d1807500e6 0x337c3c44031930a 0xc42758e210676))) (q (q (w 0x21c41488021046e 0x5c59989850e76 0xc0f9801309a6 0xc600f801b00f2) (w 0xe600081331ac9 0xb443882910041 0xb340018017130a 0x20bc01c873b0056)) (q (w 0x1e400680130062 0x215a00bc01f0036 0x1e4000873b00c2 0x72c195801f0036) (w 0xe62c38e208063 0x5c25c80770061 0x7c00d8079107e 0xcac4fb8000802f))))) (q (q (q (q (w 0x12e403b40318396 0x5c01780310e76 0x5e00f801b00f2 0x7ca017c065000d) (w 0x4c13f8003004a 0x7c00d80790472 0x1402a4025802e 0x1e400082390063)) (q (w 0xfe00b801f0036 0x17e430380b11815 0xd144dc843d000e 0x10625c81cb08de) (w 0xfc0e5832b13ed 0x15a021c0250002 0x1cc43a886b3139e 0xca400980410086))) (q (q (w 0xbac2e0802508de 0x400b803f1252 0x962c78037002f 0x42c03280e11181) (w 0xa6c17080850522 0x7c00d800305ce 0x16ec4fc40378026 0xdc01281630042)) (q (w 0x11d459981a1139e 0x4c26988070c22 0x202c00181f30596 0x7c00d800d002e) (w 0x303c69f89d48027 0x6c0028ad70043 0x369a012c0010266 0xb5401284fb060e)))) (q (q (q (w 0x2b7400988010056 0x5c00181f309a6 0x4e00f801b001a 0x4c416688950f89) (w 0x2f6426582bb025a 0x12fc00c82271aca 0x3b440180050232 0xc00b80010596)) (q (w 0x7c338801b001a 0x201c405800102c2 0x7c00d800d002e 0x102c3c640198026) (w 0x2fe40d08c0f15a2 0x6440081331aca 0x184440380130ce2 0x5c40580010006))) (q (q (w 0x4e00f801b001a 0x40f9822904a5 0x5c00180130b82 0xe00f801b001a) (w 0x202c08c80350025 0x7c00d800d002e 0x10ac40040038006 0x3400b80130006)) (q (w 0xc2001c01f0036 0x5c00080031006 0x84c00f801b001a 0xef2000c01b0006) (w 0x2fb403e400385e6 0x1fe45fb40138002 0x107c2328149054e 0xc8c34040178002)))))))) (q (q (q (q (q (q (q (w 0x3340c586a3043e 0xa2c1ad824d0172 0x59456085b711ca 0x66179800502ae) (w 0x3a414e8155035e 0x4c03e80790366 0x19ec3de401b8002 0xb94422401f89de)) (q (w 0xb9409f40258002 0x1fea015c001004a 0xc600082a70292 0x11c4044403591e6) (w 0x1f5201bc0010cda 0x401b80350fb6 0x7e000801f006b 0xde0008471029d))) (q (q (w 0x23cc01b83bb0fa5 0x14c0188035003e 0x28f4434802a803f 0x7cc23784b716e2) (w 0x1f4009801b003e 0x43de40138002 0x542428bd08037 0x5c2328c1d0ff2)) (q (w 0x40d94015854e 0x40a48014802f 0x7e00b80158846 0x4a015c00100d9) (w 0x7ca01ac01f135a 0x7c222803504da 0x4c2328dfe803f 0xde4088018806b)))) (q (q (q (w 0xc4a01ac01f006a 0x2d4401a403f8002 0xa4355401f803e 0xd5c1b98d57039a) (w 0x1f4c1fa84210132 0x7cc166802b0f9e 0x22dc13688ab04fa 0x524009842d0a46)) (q (w 0x5400b80050002 0xa60008202802b 0x1d1401c87230151 0xa4523839f08ca) (w 0x428440358002 0x7c01480350073 0x23a40bc8cf4806b 0x106a020c1b500ca))) (q (q (w 0x10400340438002 0x2ccc01f87250086 0x34dc26982eb0e8a 0xd400a844503e6) (w 0x215a00ac01f0026 0x72c19580d300b2 0x5601a801508de 0x57a00fc1270095)) (q (w 0x11140f98001053a 0x9da01ac035002a 0x228a00fc001003e 0x28c69f83fd15d2) (w 0xd201fc357040e 0x4e0098015003e 0x216a00ac3970f91 0x2a411b40358002))))) (q (q (q (q (w 0x420f843d0e46 0x10e1ab83408083 0xa9a023c00104b1 0x1fec03e40498002) (w 0x13600080490292 0x237407583af0461 0x9f4166804f8c76 0x52402680010026)) (q (w 0x146000802b0092 0x62a02ac8030031 0x2a94314819519a2 0x1f402a849d1596) (w 0x18a02ac0010026 0x1df4645832d0832 0xb64267828303b2 0x23741e8862901ee))) (q (q (w 0x1f1c07587cf0212 0x2c009852300aa 0x144000807d0b82 0x15e11e801880ab) (w 0x33c4a3822b0e49 0x297c2eb84930baa 0x181c3548a5d008e 0xb94707827b0bf6)) (q (w 0x11e00087450b1e 0x100c274850b0159 0x1c94053808300ca 0x4ac0a98d65000e) (w 0x15c3a28723008e 0x11e02880550002 0x6da02ac0010ff5 0x3ac4a387250e46)))) (q (q (q (w 0x211c0db405b8002 0x3594392805d8002 0x1d1402d80550256 0x144023801300ae) (w 0x11c01b87c8808f 0x2b2c0fc403780a2 0x11e24e8919111a 0x11ea030c05700a1)) (q (w 0xacc15a8321190a 0x2bc3b282dd0926 0xfd406e8dc50446 0x19600082290c76) (w 0x17fc274815302f9 0x194c34c827b0bea 0xb9439189d70d52 0x133c05240698002))) (q (q (w 0x8845658501060e 0x18a402781fb030a 0x15cc034807d01d6 0x1f4c3a283f51b8a) (w 0x19ec03087c70052 0x13bc00580130a46 0xde000803700a2 0x16ac61781651319)) (q (w 0x4c479812e809f 0x14601b802b088a 0x111400987fb0205 0x18600082a70292) (w 0x4c03089ad025d 0x88c16e4061888a 0x57460b8c9d07ea 0x4140f6822912ca)))))) (q (q (q (q (q (w 0x4c4d682f30206 0x1a600084d3088a 0x184034800d0f8d 0x146009803700a2) (w 0x4c0288b9d1011 0x23845d64037806e 0x403e8013100e 0x18623580d480a3)) (q (w 0x1440c0808f00a5 0x14600080370c22 0x3a400980db00d9 0x40a0855110b6) (w 0x50442d80e9173a 0x1a600080370aa2 0x201c5ce814300a5 0x4c028863b00d2))) (q (q (w 0x401b861109de 0xdc000808e80a3 0x14401b8611023e 0x1460c081dc806f) (w 0x1f45a88e010ff9 0x400985c500da 0xe234800280d3 0x4c01b80690ffd)) (q (w 0x1b623989d080d3 0x1a60098069100d 0xaaa037c00104f1 0x413d40738002) (w 0x1de000827c80eb 0xb9203dc00104a9 0x4458407f8002 0x20e000844c8103)))) (q (q (q (w 0x238a042c0010709 0x415c408b8002 0x23e0008510811b 0x1c8a048c0010ba5) (w 0x439940958002 0x26600082dc812f 0x1ee204dc0010b89 0x43e0409d8002)) (q (w 0x28e00087da8143 0x1fe2052c0010bbd 0x442340a98002 0x2be00088a4815b) (w 0x22aa058c001114d 0x403e40b58002 0x2e600082f680fb 0xa7205dc0011051))) (q (q (w 0x40a040bd8002 0x30600081e2817f 0x1eca061c00103c1 0x448340c58002) (w 0x33600081488197 0x51a031c00100c5 0x40dc40d78002 0x12e000804a81bb)) (q (w 0x22206fc0010221 0x43df40898002 0x38e000814c81c3 0x9da04fc001013d) (w 0x419b40e58002 0x3a60008d8681cf 0xba2076c00102e9 0x446940ef8002))))) (q (q (q (q (w 0x3c640e80188003 0x60403e80370136 0x205207ac04d00d2 0x13407a88210006) (w 0x1360348181006e 0xac01b800f01e1 0x34c4e7802e81e3 0x239454d813a805f)) (q (w 0x18a417981570b6e 0x3d60b2854b001a 0x2fca07bc0bf13a1 0x1a6c06380d30686) (w 0x20d41ab80430896 0x1bea021c41501ee 0xd0c0cd843712b2 0xd5c06480c70896))) (q (q (w 0x11cc6938a11106a 0x14c021841502ca 0xac078800301ea 0x1b2015c069009a) (w 0x93410e4043817e 0x6540cc8a9b0be2 0x59456082f311ca 0x9c41b3406d8c52)) (q (w 0x31e1e1842511be 0x322c2a380a9090d 0x16d454d80c707fa 0x212c44684cb0b6e) (w 0x2c291862905e6 0x32602480cd1062 0x3341e380a9011d 0x32400b408f8092)))) (q (q (q (w 0x1a4047883d001a 0xac01b8821009a 0x20c4291806c802f 0x2c026802b002e) (w 0x2604003401780d2 0x199a015c5fb0bf2 0x18a026c62f08f2 0x46c3be82830832)) (q (w 0x16d406384a11916 0x18a4446884b1536 0xbac10c874480d3 0x26c03e819500d2) (w 0x11a43e7800b0a46 0x1f2c3e980130f8e 0x1f52036c017006e 0x4c036812f0086))) (q (q (w 0xdc00b87cb0fa6 0x1f4018804f002f 0xc600b82f31686 0x10e234804901a9) (w 0x2ee2036c36f1081 0x2fc4c440118022 0x11a40b88394811f 0x1f2c00b874509c6)) (q (w 0x262200bc0370062 0x5c09787d50116 0xdc01887cb0026 0x5c150809e802f) (w 0xde17580848063 0x172c4f1806705d9 0x148c3708bc71ab2 0xc400b822901ba))))))) (q (q (q (q (q (q (w 0x28c00b40678b56 0x26e01c8016810b 0x26c00b827f0051 0x85c10f814a8053) (w 0xc5c46f831111ba 0x2f40428103038a 0xc403d80130a46 0xc600b809b01ba)) (q (w 0xb84160802b0149 0x343ac809101a2 0x5c05e80a100f6 0xc402f80668057) (w 0xa400988030fb2 0xae014802b0027 0x60401580371685 0x5c01480310026))) (q (q (w 0x1f46ff87448027 0x30740248465098a 0x5e3a5874d0ec6 0x119402083e901a5) (w 0x58c5a28c3c8053 0x1f1a015c07f1202 0xc64068403180ae 0x15404a80d7006f)) (q (w 0x102410740418092 0x344395880b00b2 0x12404a81b70082 0x2c01488030062) (w 0x204400c80808053 0x168c5508b948063 0x1cb401d81970962 0x20643148afb041e)))) (q (q (q (w 0x4c17988110176 0x205440880310032 0x2c01487c90ffa 0x1fbc49f86d68053) (w 0xa601480168063 0x12201dc4c51545 0x1d8c09284571bf6 0xea02cc42308ca)) (q (w 0x203201dc01300fe 0xa43e587ff00b2 0x39c0034017802e 0x16606b806e8053) (w 0x23d202fc039002d 0x14bc46b832f0062 0xc3418b82ef1636 0x9fc32e85210622))) (q (q (w 0x4ac40787dd01ba 0x4c07282cd016a 0xa8403d80c28063 0x5c02f803080cf) (w 0xc401c880c8063 0x20ec0ef4017802e 0xd2a018c5751bb2 0x291c211846517ea)) (q (w 0x3cc524405f8026 0x21c067890f021a 0x17401784e9026e 0xac03f8ac5012a) (w 0x1cac00580311016 0x17043a582f31b7e 0x4c40088030f8e 0x5c2e0867b00be))))) (q (q (q (q (w 0xc400d807c8057 0x4c179880f1022 0x19ec01587c90ffa 0x6e00b800b0b82) (w 0x1ffc40684650229 0x6e00b801b0f96 0x56c00082eb0155 0x183c03d80bd052a)) (q (w 0x1f2015c01b002e 0xb343708a9d00ce 0x4c40780dd01ca 0x5c00d802b0063) (w 0x4ac6618a5c802f 0x25c02a80c30926 0x1d4400dc07f0666 0x1f2015c0130092))) (q (q (w 0x1d44024802b0362 0xae3a280570026 0x169a02ac04100f9 0x34406f819f0346) (w 0x19dc16685a900ee 0x18ec24e88dd111a 0x5c01582f300aa 0x27202ec0130092)) (q (w 0x20ac020807d0462 0xac216804900ba 0x16a02ec013002e 0x17402dc0490082) (w 0x17600b802b085a 0x270c487405f80ae 0x19e20184e9010e 0x1b645e384f50699)))) (q (q (q (w 0x1cf40138951125a 0x29c03e80eb11ba 0xbc0db80cf00ce 0x24ec6948a730e4a) (w 0x1f34005842d012a 0x17402f87d30026 0xae00b823d0056 0x3a466986a10d79)) (q (w 0x21fc2f8841903b6 0xccc219843911ce 0x17e39e812880bb 0x174026804100fa) (w 0xbcc40e881b0083 0x34cc02f404d8026 0x1d3c00c804c80bb 0x2c01587cb103a))) (q (q (w 0x6c03e4019802e 0xbcc4658751008e 0x15200dc0130092 0xbcc465801b008e) (w 0x3e405980628037 0x88c4a98045058e 0x8bc4de83331b8a 0xc5403e806507ea)) (q (w 0x6c114816b008e 0x8f400585c10cf6 0xbcc46580191366 0x16c3a2401b802e) (w 0x64216801b0c2e 0x1043a7401b802e 0x4c179881b047a 0x2c00d87cb009e)))))) (q (q (q (q (q (w 0xdfa005c019002e 0x75404c40198936 0xdd404680288037 0x183c00080e10172) (w 0x6a014c0ed0542 0xc4456e884b1566 0x1ec14982eb062a 0x6e05e80dd0c1e)) (q (w 0xf9446e82d1159d 0x28c03e402b893a 0x6c26a802b0083 0x37453a8bc7000a) (w 0x5c13f865d0052 0xdd4003401b8016 0x2f45d180b90fe2 0x1cbc30780e10002))) (q (q (w 0xbac0148315044e 0x6c06e860f0002 0x39c01b40078016 0x2e024807f015a) (w 0x10b400581b10205 0x2e0098049101e 0x1c00b8057101a 0x127466882b68037)) (q (w 0x640208a750c52 0x203c3ee800b178e 0x4c40680dd1022 0x5c003801b0f92) (w 0x2e0098750800f 0x1a00bc0bf000d 0xd200bc01700c2 0x5c0ee401987aa)))) (q (q (q (w 0x5e5708007800e 0x55200dc9ad000d 0x1f422280298146 0xac05187d48057) (w 0xae00b800700fa 0x4c0248b990f99 0x69419c8020806f 0x134c290884b05de)) (q (w 0x1401b80218c52 0xae00b80070056 0xac15680bb00f9 0x60c2fd80c2806f) (w 0xab401b8103100e 0x1c222802b00a2 0x4c02c8b20806f 0xab431185f90bf6))) (q (q (w 0x222020c4710722 0xac0208ceb0cf2 0x10621680370c76 0x89200dc01b006d) (w 0x6c0208007173a 0x165c0ac401b8056 0x181c012807501de 0x1fc262803b0bfe)) (q (w 0x1c03c883d0026 0xd42012c01b00fa 0x111408180a3002e 0x1c0c080251012) (w 0x16641f28250802f 0x9626986290672 0x9406e80210f99 0x1400389ad02a2))))) (q (q (q (q (w 0x5e00b801b0026 0x2a2a010c8f3000d 0x5c00d80210116 0x134c47b80da8043) (w 0x8400b801b000e 0x20b415e882e802f 0xeec00b401b8026 0x3c0034017800e)) (q (w 0x351409c4007802e 0x1c3a8801309de 0x20bc009882b101e 0x2fc4e3400f8026) (w 0x3c222801b18b6 0x3e0098007105e 0x16dc1cb80691001 0xbcc41387e5111a))) (q (q (w 0x4c003880f001e 0x6e0218006802f 0x11a442584cb0195 0x183c00082eb000e) (w 0x203c00b87cd001e 0x9b4003400f8026 0x344008b51002f 0x352010c013001e)) (q (w 0x843e68025817a 0x1c006880108de 0x1f32010c013001e 0x1c51780b716a2) (w 0x3c010882d0026 0x2052007c0131056 0xae5e48021991e 0x15940b28169055d)))) (q (q (q (w 0x18a41c582f3111a 0xac03e8017001e 0x323c0fa402b800e 0x86277807d0042) (w 0xac010801f0029 0x22140f2401f800e 0x11a403f88bd0ce2 0xc00340218ce2)) (q (w 0x13bc00e80038036 0x84003402b800e 0x8405187d28043 0x13bc03e801d0056) (w 0x13bc02e401d800e 0x20440078021800e 0x82015c2f30ffa 0x64c05440379022))) (q (q (w 0xdc1758073051e 0x4bc3fe8049001e 0x7c002801b0056 0x37fc00e402b803a) (w 0x8611e8020806f 0x1cf40138d2f0705 0xbd417783c91276 0x18a41c587c70042)) (q (w 0xd82013c013047a 0xa54175884b0996 0x183c05e800101c2 0x9c003846900f6) (w 0x140038469006e 0x3c015801d003e 0xac07a801c8003 0x9e00f80010ffa))))))))) (q (q (q (q (q (q (w 0x56c5138d3313a9 0x1cf401082eb051e 0x4bc06e80bd15d2 0xe2c00087fd004e) (w 0x18a400f800f000a 0x38c06c4001803a 0xf741a78b2e803b 0x3c00380c50eb2)) (q (w 0x6441e401f8036 0x7e009801b003e 0x1c23480250fa9 0x8406280188043) (w 0x4c003801b003e 0x48a000c00100a6 0xbcc008807d0c52 0x1c0248c25088a))) (q (q (w 0xe2c01f40118002 0x37403e80198c52 0x200c008812f0146 0x340028445184a) (w 0x40078049000e 0x6e61280068023 0xccc1ab8bf301a1 0x20240248001001e)) (q (w 0x3842008c011002e 0x82c0ca8d3f046a 0x4003800d09de 0x7e00786290716) (w 0x1c03e84450011 0x111403e80290026 0x2012c0010043 0x99400f402796a2)))) (q (q (q (w 0x1f3c00080070972 0x4401280bd004e 0x3a00fc01b000a 0x4bc06e80010032) (w 0x1400f8803004e 0x44012800d088a 0x7a40ac400f8002 0x4c08080ef00ea)) (q (w 0x445a887d48033 0x6a00fc00f0002 0xcc054401b817a 0x1ec160829300e2) (w 0x941758314804b 0x3742228359044e 0x944c1806a804b 0x6c3ac80b901a2))) (q (q (w 0x44000801f017a 0x181c00c4001801e 0x40478006801f 0x22008c04f0003) (w 0x279466340198026 0x17046aa807f14de 0x1c3a684690002 0x1f43a2801305e6)) (q (w 0x1c00180188037 0xeb4208401980fa 0x145401789b5015e 0x11a41ee84bf012a) (w 0x1c00c87c909c6 0x6c03e80010b82 0x1ff423785168033 0xb4416c84931be6))))) (q (q (q (q (w 0x24642d985b10996 0x15d4446884b05f2 0xbcc001880f1022 0x18ec33a8005000e) (w 0x4c00085c10032 0xb646f987c68007 0x542d985b105a2 0x247c48c85c911be)) (q (w 0x42e080070cba 0xc0098019000a 0xc01880008007 0x1f32001c0030072) (w 0x72002c0130022 0x170405f803507aa 0x184402984670002 0xe00980070006))) (q (q (w 0xa008c0110f8d 0x5600085ab02de 0x200200cc0210005 0x4c001800d002e) (w 0x1c94011802c801b 0x124c16687450fe6 0x247c097891911be 0x111400380150f9a)) (q (w 0x42e086750006 0x4c30880190c76 0xc1410085cc802b 0x2b5c2f689bf1096) (w 0x30cc55d8abf0a5e 0xc00c85750c52 0x4ac041401b8002 0x2f7446f82cd0036)))) (q (q (q (w 0xa8400685751232 0x3600a80190002 0x40068a990125 0x4c00c863b0006) (w 0x560028016801b 0x2004c0090fa9 0x2aea00cc0030856 0x110c058832b0256)) (q (w 0x11b400084b90486 0x1114004401b800e 0x4c003800d0006 0x12e400782428013) (w 0x11bc0368a9d059a 0x5400684ef0012 0x260008017000e 0x2fc4e3801b00d9))) (q (q (w 0x1c00684ef0012 0x44c4044009802a 0x1c277818100da 0x3e0068003088a) (w 0x20b42ba89031011 0x240078001001a 0x2624003400f8026 0x278a007c00f0092)) (q (w 0x6042ba80158452 0x400180090022 0x1a002c00f000a 0x202425b80050096) (w 0x1c277818100da 0x2022001c00d0006 0x1415080170182 0x4001800d105a)))))) (q (w 0x42ba80150026 0x4c006882d0006 0xe00c800a8003 0x1c239803d06d9) (w 0xc000800500f6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h51 h52 h58 h59 h63 h64 h74 h75 h76 h78 h80 h96 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4116,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1144 21),Z2046,(R u121 Z2941 121)⟩,⟨(R Z296 u69 69),Z1355,(R u37 Z2290 37),Z3319⟩,⟨(R (R u78 (R Z723 u74 74) 78) u80 80),(R (R Z1601 u96 96) u127 127),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩,⟨Z990,(R u37 Z1882 37),Z2770,Z4006⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4137,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1195,(R u121 Z2096 121),(R Z3101 u122 122)⟩,⟨Z385,(R u76 Z1428 76),Z2346,Z3422⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1678 1) 37),(R u57 (R u51 Z2490 51) 57),Z3900⟩,⟨Z1028,(R u37 Z1910 37),Z2799,Z4028⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4165,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1230 u96 96),(R (R Z2168 u74 74) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z479,(R u85 Z1478 85),Z2372,Z3493⟩,⟨Z920,Z1756,(R Z2592 u122 122),(R Z3963 u15 15)⟩,⟨(R u85 Z1062 85),(R u37 Z1969 37),Z2859,Z4048⟩⟩,⟨⟨(R u36 Z160 36),Z1288,Z2250,(R u63 Z3231 63)⟩,⟨(R u78 Z645 78),(R u78 Z1536 78),Z2413,Z3598⟩,⟨(R u51 Z943 51),Z1809,Z2700,Z3983⟩,⟨(R u85 Z1104 85),Z2011,Z2909,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4121,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1166 85),Z2053,(R (R u121 Z2945 121) u122 122)⟩,⟨Z343,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3325⟩,⟨Z770,(R u32 Z1614 32),Z2467,Z3756⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1891 101),Z2776,Z4010⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4143,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1200 32),(R u121 Z2109 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z401 u80 80),Z1435,Z2356,Z3428⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1704 65) 101),Z2551,Z3905⟩,⟨Z1036,(R u101 Z1933 101),Z2806,Z4032⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),Z2188,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z532,(R u85 Z1488 85),Z2376,Z3501⟩,⟨Z924,(R Z1760 u100 100),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179),(R Z3968 u15 15)⟩,⟨(R u85 Z1068 85),(R u37 Z1974 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4055⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u76 Z2256 76),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z651 78),(R Z1548 u96 96),Z2426,Z3639⟩,⟨(R u51 Z954 51),(R u36 Z1822 36),(R u37 (R u21 Z2720 21) 37),Z3989⟩,⟨(R u85 Z1108 85),Z2019,(R u57 Z2924 57),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4127,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1171 85),(R Z2060 u100 100),Z3052⟩,⟨(R Z352 u69 69),Z1389,Z2325,Z3352⟩,⟨(R Z774 u80 80),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2478,Z3817⟩,⟨Z1016,(R u101 Z1896 101),Z2791,Z4017⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4154,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1214,Z2135,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z406,Z1447,(R u78 Z2362 78),Z3449⟩,⟨Z897,(R u36 Z1725 36),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3910⟩,⟨Z1040,(R u101 Z1937 101),(R u63 Z2814 63),Z4039⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1254 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨(R (R u76 (R (R Z612 u74 74) u75 75) 76) u80 80),(R u32 Z1504 32),Z2387,Z3519⟩,⟨Z928,(R u36 Z1770 36),Z2684,(R Z3973 u15 15)⟩,⟨Z1076,(R u101 Z1988 101),Z2897,Z4060⟩⟩,⟨⟨(R Z190 u100 100),Z1316,(R u76 Z2265 76),Z3304⟩,⟨(R u78 Z705 78),(R u32 Z1558 32),Z2437,Z3665⟩,⟨Z967,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101),Z3995⟩,⟨(R u85 Z1112 85),Z2025,(R u57 Z2928 57),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1189,(R u57 Z2074 57),Z3096⟩,⟨Z372,(R Z1393 u75 75),Z2335,Z3415⟩,⟨Z830,Z1659,(R Z2485 u80 80),Z3868⟩,⟨Z1022,Z1905,Z2795,Z4023⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4158,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1221,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3155 u127 127)⟩,⟨(R u1 Z420 1),(R u21 Z1458 21),(R u78 Z2368 78),Z3473⟩,⟨Z903,Z1729,Z2586,Z3915⟩,⟨(R u21 Z1057 21),Z1958,(R u63 Z2826 63),Z4044⟩⟩,⟨⟨Z141,(R u121 Z1271 121),(R Z2219 u75 75),(R Z3210 u122 122)⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),(R u32 Z1515 32),(R u63 Z2399 63),Z3525⟩,⟨Z932,(R u36 Z1774 36),(R (R Z2694 u100 100) u115 115),(R Z3978 u15 15)⟩,⟨(R u21 Z1081 21),(R u101 Z1998 101),Z2904,Z4081⟩⟩,⟨⟨Z289,(R (R Z1338 u74 74) u122 122),(R u37 Z2278 37),(R (R Z3314 u96 96) u127 127)⟩,⟨(R (R u78 (R Z718 u74 74) 78) u80 80),(R u63 Z1571 63),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨(R Z984 u115 115),(R u37 Z1874 37),Z2766,Z3999⟩,⟨(R u21 Z1133 21),(R u36 Z2030 36),(R u121 Z2937 121),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4118,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1156 85),Z2047,(R u121 Z2942 121)⟩,⟨Z331,Z1358,(R Z2299 u173 173),Z3321⟩,⟨Z764,(R (R Z1603 u96 96) u127 127),Z2462,Z3747⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),Z2771,Z4007⟩⟩,⟨⟨⟨Z35,Z4138,Z35,Z35⟩,(R u32 Z1196 32),(R u121 Z2100 121),(R Z3102 u122 122)⟩,⟨Z386,Z1429,(R Z2351 u14 14),Z3424⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),Z2541,Z3901⟩,⟨Z1031,(R u37 Z1911 37),Z2802,Z4029⟩⟩,⟨⟨(R u1 Z91 1),(R Z1232 u96 96),(R (R Z2169 u74 74) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z480 u12 12) u14 14),(R u85 Z1481 85),(R u78 Z2373 78),Z3495⟩,⟨Z921,Z1757,(R Z2593 u122 122),(R Z3964 u15 15)⟩,⟨(R u85 Z1064 85),(R u37 Z1970 37),Z2862,Z4051⟩⟩,⟨⟨(R Z162 u12 12),Z1294,Z2252,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z647 78),(R u78 Z1543 78),Z2415,Z3613⟩,⟨Z944,(R Z1813 u100 100),(R u37 (R u21 Z2710 21) 37),Z3984⟩,⟨(R u85 Z1105 85),(R u36 Z2016 36),Z2910,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4122,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1167 85),Z2057,(R u121 Z3028 121)⟩,⟨Z344,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3326⟩,⟨(R (R Z771 u75 75) u80 80),(R u32 Z1620 32),Z2472,Z3810⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1892 101),Z2777,Z4012⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4144,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1201,Z2112,(R u57 Z3111 57)⟩,⟨(R Z403 u80 80),(R u76 Z1436 76),Z2358,Z3430⟩,⟨Z883,Z1712,Z2560,Z3907⟩,⟨Z1037,(R u101 Z1934 101),(R u63 (R u51 Z2811 51) 63),Z4034⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3199⟩,⟨(R (R Z533 u12 12) u15 15),Z1496,Z2382,Z3505⟩,⟨Z925,(R Z1761 u100 100),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179),(R Z3970 u15 15)⟩,⟨(R u85 Z1069 85),(R Z1983 u167 167),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4056⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u76 Z2259 76),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z656,Z1553,(R Z2429 u127 127),Z3641⟩,⟨(R u51 Z955 51),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101),Z3990⟩,⟨(R u85 Z1109 85),(R u36 Z2022 36),(R u57 Z2925 57),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1180,Z2064,Z3084⟩,⟨Z353,(R Z1390 u75 75),Z2329,Z3355⟩,⟨(R (R Z775 u75 75) u80 80),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2482,Z3823⟩,⟨Z1018,(R u101 Z1898 101),Z2792,Z4018⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4155,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1215,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),(R u78 Z2365 78),Z3469⟩,⟨Z898,(R u36 Z1726 36),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3912⟩,⟨Z1041,(R u101 Z1938 101),(R u63 Z2815 63),Z4040⟩⟩,⟨⟨(R u65 Z127 65),Z1256,Z2201,(R Z3206 u122 122)⟩,⟨(R (R u76 (R (R Z613 u74 74) u75 75) 76) u80 80),Z1507,(R u63 Z2388 63),Z3521⟩,⟨Z929,(R u51 (R u36 Z1771 36) 51),Z2686,(R Z3975 u15 15)⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),Z2900,Z4061⟩⟩,⟨⟨(R u78 Z284 78),Z1325,(R u76 Z2268 76),Z3307⟩,⟨(R u78 Z706 78),(R u63 (R u32 Z1560 32) 63),Z2439,Z3666⟩,⟨Z968,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2753,Z3996⟩,⟨Z1129,Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4133,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1190 32),(R u57 Z2076 57),Z3097⟩,⟨Z373,Z1422,Z2340,Z3417⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),(R Z2486 u80 80),(R Z3897 u15 15)⟩,⟨Z1025,(R u37 Z1906 37),Z2796,Z4024⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4159,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1224,(R Z2164 u122 122),Z3158⟩,⟨(R u1 Z421 1),(R u21 Z1462 21),Z2369,Z3475⟩,⟨Z904,Z1732,(R Z2588 u122 122),Z3916⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),Z2842,Z4045⟩⟩,⟨⟨(R u36 Z148 36),(R u121 Z1274 121),(R Z2220 u75 75),(R u63 Z3225 63)⟩,⟨(R (R u76 (R Z617 u74 74) 76) u80 80),Z1518,(R Z2404 u15 15),Z3545⟩,⟨Z936,(R u51 (R u36 Z1775 36) 51),(R (R Z2696 u100 100) u115 115),(R Z3979 u15 15)⟩,⟨(R u21 Z1083 21),(R u101 Z1999 101),Z2906,Z4082⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z1339 u74 74) u122 122),(R u37 Z2281 37),(R (R Z3315 u96 96) u127 127)⟩,⟨(R (R u78 (R Z719 u74 74) 78) u80 80),Z1591,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3690⟩,⟨(R Z985 u115 115),(R u37 Z1875 37),Z2767,Z4000⟩,⟨(R u21 Z1140 21),Z2031,(R u121 Z2938 121),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4119,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1157 85),Z2051,(R u121 Z2943 121)⟩,⟨Z334,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3322⟩,⟨Z765,(R u32 Z1608 32),Z2464,Z3749⟩,⟨Z995,(R u101 Z1889 101),Z2774,Z4008⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4139,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1197 32),(R u121 Z2102 121),(R Z3104 u122 122)⟩,⟨Z392,(R u76 Z1430 76),(R Z2353 u14 14),Z3425⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),Z2547,Z3902⟩,⟨Z1032,(R u37 Z1913 37),Z2803,Z4030⟩⟩,⟨⟨(R u1 Z92 1),Z1235,Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z481 u12 12) u14 14),(R u85 Z1484 85),(R u78 Z2374 78),Z3496⟩,⟨Z922,Z1758,(R u51 Z2607 51),(R Z3965 u15 15)⟩,⟨(R u85 Z1065 85),(R u37 Z1971 37),Z2863,Z4052⟩⟩,⟨⟨(R u76 Z172 76),Z1296,(R u76 Z2253 76),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z648 78),(R u78 Z1545 78),Z2417,Z3632⟩,⟨(R u51 Z945 51),(R (R Z1814 u100 100) u115 115),(R u37 (R u21 Z2716 21) 37),Z3985⟩,⟨(R u85 Z1106 85),(R u36 Z2017 36),Z2911,Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4124,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1169 85),(R Z2058 u100 100),(R u121 Z3029 121)⟩,⟨Z346,Z1372,(R u101 Z2317 101),Z3327⟩,⟨(R (R Z772 u75 75) u80 80),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2473,Z3813⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1894 101),Z2778,Z4013⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4145,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1202 32),Z2117,(R u57 Z3112 57)⟩,⟨(R Z404 u80 80),(R u76 Z1440 76),(R u78 Z2359 78),Z3445⟩,⟨Z894,(R u36 Z1723 36),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3908⟩,⟨Z1038,(R u101 Z1935 101),(R u51 Z2812 51),Z4036⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1248 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3200⟩,⟨(R (R Z534 u12 12) u15 15),Z1500,Z2383,Z3506⟩,⟨Z926,(R Z1762 u100 100),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179),(R Z3971 u15 15)⟩,⟨(R u85 Z1073 85),(R u101 Z1985 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4057⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2261,Z3301⟩,⟨Z660,(R u32 Z1554 32),(R Z2432 u127 127),Z3661⟩,⟨(R u51 Z956 51),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u101 (R u85 Z2742 85) 101),Z3991⟩,⟨(R u85 Z1110 85),(R u36 Z2023 36),(R u57 Z2926 57),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4129,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R u57 Z2067 57),Z3087⟩,⟨Z370,(R Z1391 u75 75),Z2330,Z3357⟩,⟨(R u32 Z797 32),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2483 u80 80),Z3854⟩,⟨Z1020,(R u101 Z1901 101),Z2793,Z4020⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4156,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1218,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R u1 Z414 1),(R u21 Z1452 21),Z2366,Z3470⟩,⟨Z899,(R u36 Z1727 36),Z2579,Z3913⟩,⟨(R u21 Z1044 21),(R u101 Z1941 101),(R u63 (R u51 Z2823 51) 63),Z4041⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1265 121),Z2217,(R Z3207 u122 122)⟩,⟨(R (R u76 (R (R Z614 u74 74) u75 75) 76) u80 80),(R u32 Z1511 32),(R u63 Z2390 63),Z3522⟩,⟨Z930,(R u36 Z1772 36),Z2688,(R Z3976 u15 15)⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),Z2902,Z4062⟩⟩,⟨⟨(R u78 Z287 78),(R Z1336 u122 122),(R Z2270 u100 100),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u78 Z707 78),(R u63 (R u32 Z1562 32) 63),Z2444,Z3668⟩,⟨Z970,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2764,Z3997⟩,⟨(R u21 Z1130 21),(R u36 Z2028 36),(R u121 Z2935 121),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1191 32),(R u57 Z2080 57),(R Z3099 u122 122)⟩,⟨(R Z378 u136 136),(R u76 Z1423 76),Z2341,Z3418⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),(R Z2487 u80 80),Z3898⟩,⟨Z1026,(R u37 Z1907 37),Z2797,Z4025⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4162,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1227,(R (R Z2166 u74 74) u122 122),Z3166⟩,⟨(R (R Z455 u74 74) u75 75),(R Z1470 u157 157),(R u78 Z2370 78),Z3488⟩,⟨Z906,Z1737,(R Z2589 u122 122),(R Z3961 u15 15)⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),(R (R Z2854 u115 115) u127 127),Z4046⟩⟩,⟨⟨(R u36 Z151 36),(R u121 Z1277 121),(R Z2221 u75 75),(R u63 Z3226 63)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1525 u14 14),Z2409,Z3557⟩,⟨Z941,(R u51 Z1782 51),(R (R Z2697 u100 100) u115 115),Z3981⟩,⟨(R u21 Z1085 21),(R u101 Z2000 101),Z2907,Z4083⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z1340 u74 74) u122 122),(R u37 Z2284 37),Z3317⟩,⟨(R (R u78 (R Z720 u74 74) 78) u80 80),Z1596,(R (R Z2459 u64 64) u176 176),Z3692⟩,⟨(R Z988 u115 115),(R u37 Z1878 37),Z2768,Z4001⟩,⟨(R u21 Z1142 21),Z2035,(R u121 Z2939 121),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4120,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1158 85),Z2052,(R u121 Z2944 121)⟩,⟨Z335,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2307 101),Z3323⟩,⟨Z766,(R u32 Z1609 32),Z2466,Z3752⟩,⟨Z1001,(R u101 Z1890 101),Z2775,Z4009⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1199 32),(R u121 Z2106 121),Z3105⟩,⟨(R Z400 u80 80),(R u76 Z1434 76),(R Z2354 u14 14),Z3427⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1703 65) 101),Z2548,Z3904⟩,⟨Z1033,(R u101 Z1932 101),Z2804,Z4031⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1239 57),Z2183,(R (R Z3182 u64 64) u190 190)⟩,⟨Z528,(R u85 Z1487 85),(R u78 Z2375 78),Z3500⟩,⟨Z923,(R Z1759 u100 100),(R u51 Z2613 51),(R Z3967 u15 15)⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4054⟩⟩,⟨⟨Z173,Z1305,Z2255,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z650 78),(R u78 Z1546 78),Z2421,Z3635⟩,⟨(R u51 Z946 51),(R u36 Z1819 36),(R u37 (R u21 Z2719 21) 37),Z3986⟩,⟨(R u85 Z1107 85),(R u36 Z2018 36),(R u57 Z2923 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4125,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),(R Z2059 u100 100),(R u121 Z3041 121)⟩,⟨(R Z349 u69 69),(R Z1388 u75 75),(R u101 Z2320 101),Z3328⟩,⟨(R (R Z773 u75 75) u80 80),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2475,Z3816⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1895 101),Z2790,Z4014⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4146,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1205,Z2124,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z405 u80 80),(R Z1442 u96 96),Z2361,Z3446⟩,⟨Z896,(R u36 Z1724 36),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3909⟩,⟨Z1039,(R u101 Z1936 101),(R u51 Z2813 51),Z4037⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1251 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3204⟩,⟨(R u76 Z611 76),(R u32 Z1501 32),(R u63 Z2385 63),Z3517⟩,⟨Z927,Z1765,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),(R Z3972 u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),Z2896,Z4059⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u76 Z2262 76),Z3302⟩,⟨(R Z670 u69 69),(R u63 (R u32 Z1557 32) 63),Z2435,Z3663⟩,⟨Z957,(R (R (R u36 Z1841 36) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101),Z3992⟩,⟨(R u85 Z1111 85),(R u36 Z2024 36),(R u57 Z2927 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1187 32),(R u57 Z2070 57),Z3095⟩,⟨Z371,(R Z1392 u75 75),Z2332,Z3412⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2484 u80 80),Z3866⟩,⟨Z1021,(R u101 (R Z1904 u69 69) 101),Z2794,Z4021⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4157,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1220,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R u1 Z415 1),(R u21 Z1456 21),Z2367,Z3471⟩,⟨Z901,(R u36 Z1728 36),Z2583,Z3914⟩,⟨(R u21 Z1046 21),Z1957,(R u63 (R u51 Z2824 51) 63),Z4042⟩⟩,⟨⟨(R Z139 u75 75),(R u121 Z1268 121),(R Z2218 u75 75),(R Z3209 u122 122)⟩,⟨(R u76 (R (R Z615 u74 74) u75 75) 76),(R u32 Z1513 32),(R u63 Z2394 63),Z3524⟩,⟨Z931,(R u51 (R u36 Z1773 36) 51),Z2691,(R Z3977 u15 15)⟩,⟨(R u21 Z1080 21),(R u101 Z1997 101),Z2903,Z4063⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1337 u74 74) u122 122),Z2276,(R (R Z3313 u96 96) u127 127)⟩,⟨(R u78 Z717 78),(R u63 Z1566 63),Z2450,Z3670⟩,⟨Z979,(R u37 Z1873 37),Z2765,Z3998⟩,⟨(R u21 Z1131 21),(R u36 Z2029 36),(R u121 Z2936 121),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1193 32),(R u121 Z2093 121),(R Z3100 u122 122)⟩,⟨Z383,Z1424,Z2343,Z3420⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1677 1) 37),Z2488,Z3899⟩,⟨Z1027,(R u37 Z1908 37),Z2798,Z4026⟩⟩,⟨⟨⟨Z88,Z4163,Z88,Z88⟩,(R Z1229 u96 96),(R (R Z2167 u74 74) u122 122),Z3178⟩,⟨Z469,(R u85 Z1475 85),(R u78 Z2371 78),Z3491⟩,⟨Z908,Z1755,(R Z2591 u122 122),(R Z3962 u15 15)⟩,⟨(R u85 Z1061 85),(R u37 Z1961 37),(R (R Z2858 u115 115) u127 127),Z4047⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1280 121),(R Z2222 u75 75),(R u63 Z3227 63)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1532 78),Z2412,Z3560⟩,⟨Z942,(R u51 Z1785 51),(R (R Z2698 u100 100) u115 115),Z3982⟩,⟨(R u85 Z1103 85),Z2009,Z2908,Z4084⟩⟩,⟨⟨(R u78 Z293 78),Z1341,(R u37 Z2287 37),Z3318⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1600 u96 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩,⟨Z989,(R u37 Z1879 37),Z2769,Z4002⟩,⟨(R u21 Z1143 21),Z2045,(R u121 Z2940 121),Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
