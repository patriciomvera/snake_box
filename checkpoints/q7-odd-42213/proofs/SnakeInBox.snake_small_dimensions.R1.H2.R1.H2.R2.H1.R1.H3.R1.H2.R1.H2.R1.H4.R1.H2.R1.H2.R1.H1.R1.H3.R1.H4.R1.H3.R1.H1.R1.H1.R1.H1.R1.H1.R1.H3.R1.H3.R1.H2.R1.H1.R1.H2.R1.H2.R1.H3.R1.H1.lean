import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2733157 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094124083) (lf 131407143297191) (lf 57349)) (node (lf 237573) (lf 6912794631) (lf 679987) (lf 237573)) (node (lf 1026919682362613892) (lf 123709085556881) (lf 141304224751841) (lf 1026919682362613892)) (node (lf 12819226791) (lf 1135028616763637916) (lf 3211615) (lf 12819226791))) (node (node (lf 13221601413) (lf 4094074925) (lf 1941613) (lf 13221601413)) (node (lf 12282159239) (lf 745549) (lf 140754200232120) (lf 12282159239)) (node (lf 127005875314855) (lf 47834259308566) (lf 3227925) (lf 127005875314855)) (node (lf 11879653521) (lf 15101321431) (lf 100065222246416) (lf 11879653521))) (node (node (lf 1140924421) (lf 1135011022429913260) (lf 69826438291503) (lf 1140924421)) (node (lf 990895282853224602) (lf 14832771277) (lf 2072701) (lf 990895282853224602)) (node (lf 8560081976655523119240) (lf 8255152219) (lf 3309863) (lf 8560081976655523119240)) (node (lf 4094074917) (lf 123710025212121) (lf 1490998) (lf 4094074917))) (node (node (lf 13892722831) (lf 4228358193) (lf 16040960177) (lf 13892722831)) (node (lf 55528894308389) (lf 14027448519) (lf 69827176546398) (lf 55528894308389)) (node (lf 11879686309) (lf 68725987057741) (lf 3162439) (lf 11879686309)) (node (lf 105015777091735) (lf 55531914428452) (lf 138552827412566) (lf 105015777091735)))) (node (node (node (lf 1204357) (lf 12819341499) (lf 1071984270166769830) (lf 1204357)) (node (lf 1237015) (lf 127008023109831) (lf 2056371) (lf 1237015)) (node (lf 30239321546759) (lf 1728595) (lf 3162371) (lf 30239321546759)) (node (lf 16040452239) (lf 53332690001999) (lf 3178861) (lf 16040452239))) (node (node (lf 2617434119) (lf 8389107757) (lf 1639370194458083372) (lf 2617434119)) (node (lf 188425) (lf 1794253) (lf 8523849851) (lf 188425)) (node (lf 819750800968704134) (lf 119311441649815) (lf 3227927) (lf 819750800968704134)) (node (lf 3557187603) (lf 140202699612375) (lf 117658213859356) (lf 3557187603))) (node (node (lf 2751602697) (lf 4228341815) (lf 16040911055) (lf 2751602697)) (node (lf 855771900466610318) (lf 13758931085) (lf 68727664771132) (lf 855771900466610318)) (node (lf 483373) (lf 14967087323) (lf 3244331) (lf 483373)) (node (lf 103366442524850) (lf 9445746397716005191888) (lf 126456051843126) (lf 103366442524850))) (node (node (lf 360297316978098184) (lf 491568) (lf 17248886961) (lf 360297316978098184)) (node (lf 10773132750418941878276) (lf 16040845519) (lf 1153061709118554334) (lf 10773132750418941878276)) (node (lf 11611185293) (lf 12839366271999406604316) (lf 3195211) (lf 11611185293)) (node (lf 828762948696850582) (lf 1044961022799544484) (lf 136354877866086) (lf 828762948696850582)))) (node (node (node (lf 73733) (lf 12550824091) (lf 128108608659625) (lf 73733)) (node (lf 5838659591) (lf 126457663250566) (lf 137454121795762) (lf 5838659591)) (node (lf 56628540137479) (lf 14698602707) (lf 3252619) (lf 56628540137479)) (node (lf 3288703017) (lf 69825364418639) (lf 3211631) (lf 3288703017))) (node (node (lf 13355786375) (lf 95509714816837451367415836) (lf 15906676909) (lf 13355786375)) (node (lf 12550643867) (lf 5436448837) (lf 8523833403) (lf 12550643867)) (node (lf 26940786663461) (lf 999917328870719638) (lf 3244315) (lf 26940786663461)) (node (lf 12282405043) (lf 14967038159) (lf 98967321215016) (lf 12282405043))) (node (node (lf 92918464454791) (lf 8523341871) (lf 16040714415) (lf 92918464454791)) (node (lf 999903581216882830) (lf 6376005711) (lf 139104127525053) (lf 999903581216882830)) (node (lf 12483674284) (lf 16846151899) (lf 3178801) (lf 12483674284)) (node (lf 1499191) (lf 6913040483) (lf 1835104) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 1459221259950268420) (lf 1153052362329948336) (lf 7674638256168252833928)) (node (lf 125905692598437) (lf 53331750412305) (lf 1148555359906676926) (lf 125905692598437)) (node (lf 3288719399) (lf 139103322218715) (lf 3342667) (lf 3288719399)) (node (lf 136901614297269) (lf 61029808136231) (lf 139654889193596) (lf 136901614297269)))) (node (node (node (lf 565253) (lf 4094124085) (lf 16712016101) (lf 565253)) (node (lf 10256777044238822162438) (lf 5369282628) (lf 141303956054201) (lf 10256777044238822162438)) (node (lf 100617059377319) (lf 1761367) (lf 3326211) (lf 100617059377319)) (node (lf 11879702673) (lf 140202833862875) (lf 3342703) (lf 11879702673))) (node (node (lf 13356032135) (lf 103915996946589) (lf 139104127590573) (lf 13356032135)) (node (lf 6241624093) (lf 7315497029) (lf 17114816731) (lf 6241624093)) (node (lf 26391030841352) (lf 16644833497) (lf 3326245) (lf 26391030841352)) (node (lf 12282388627) (lf 53332690051153) (lf 1474612) (lf 12282388627))) (node (node (lf 95118293049477) (lf 12819292335) (lf 1144045712428351662) (lf 95118293049477)) (node (lf 1351717) (lf 5302181903) (lf 1139548160517701820) (lf 1351717)) (node (lf 3288702989) (lf 1810525) (lf 3350935) (lf 3288702989)) (node (lf 30239925518358) (lf 55531981545509) (lf 2064508) (lf 30239925518358))) (node (node (lf 14161240211) (lf 5839118407) (lf 1007699) (lf 14161240211)) (node (lf 99517413499013) (lf 15101206735) (lf 17249067257) (lf 99517413499013)) (node (lf 7449468967) (lf 123709890863261) (lf 3178845) (lf 7449468967)) (node (lf 136351858475188) (lf 60480052314150) (lf 136351858475188) (lf 136351858475188))))) (node (node (node (node (lf 155653) (lf 8254890043) (lf 1071984270166999238) (lf 155653)) (node (lf 434205) (lf 56630687948871) (lf 67076786634802) (lf 434205)) (node (lf 1368103) (lf 14027432081) (lf 17249050849) (lf 1368103)) (node (lf 11745419407) (lf 1826911) (lf 3277151) (lf 11745419407))) (node (node (lf 13221798021) (lf 4094074909) (lf 68726792429645) (lf 13221798021)) (node (lf 14429642887) (lf 745551) (lf 136904768684216) (lf 14429642887)) (node (lf 127004935774343) (lf 51682885550102) (lf 3277077) (lf 127004935774343)) (node (lf 1466419) (lf 140202833862863) (lf 1179664) (lf 1466419))) (node (node (lf 2751537157) (lf 1135011022429913244) (lf 1648378493358686254) (lf 2751537157)) (node (lf 990895282651873420) (lf 15906513101) (lf 68726792364093) (lf 990895282651873420)) (node (lf 8560118009301034123400) (lf 6376087635) (lf 3326247) (lf 8560118009301034123400)) (node (lf 32988906012708) (lf 123709890961617) (lf 117659958689846) (lf 32988906012708))) (node (node (lf 11745222791) (lf 4161241136) (lf 16040927409) (lf 11745222791)) (node (lf 55528088969221) (lf 14966972615) (lf 69827176546366) (lf 55528088969221)) (node (lf 12685025453) (lf 53332555702301) (lf 3227975) (lf 12685025453)) (node (lf 101717107859607) (lf 59380406452260) (lf 139652339056726) (lf 101717107859607)))) (node (node (node (lf 1204359) (lf 12685107355) (lf 1071983720075411622) (lf 1204359)) (node (lf 3691175955) (lf 127007486173319) (lf 1859795) (lf 3691175955)) (node (lf 56628540153895) (lf 6107619411) (lf 3187075) (lf 56628540153895)) (node (lf 8781505959783715618958) (lf 69825498701911) (lf 3309933) (lf 8781505959783715618958))) (node (node (lf 4764917767) (lf 8389107741) (lf 1639378441399271468) (lf 4764917767)) (node (lf 180232) (lf 1794255) (lf 8389615707) (lf 180232)) (node (lf 1035923583082487942) (lf 999917878962176198) (lf 3277079) (lf 1035923583082487942)) (node (lf 3959873587) (lf 14967070935) (lf 125354795368476) (lf 3959873587))) (node (node (lf 139273) (lf 8523341883) (lf 16040911023) (lf 139273)) (node (lf 999903581619568790) (lf 15906611405) (lf 68726725247036) (lf 999903581619568790)) (node (lf 163831125229612) (lf 14832853203) (lf 3260715) (lf 163831125229612)) (node (lf 101167217918116) (lf 9445746397716005191840) (lf 138550679928886) (lf 101167217918116))) (node (node (lf 6493974569610265067656) (lf 1613893) (lf 1153052362330144976) (lf 6493974569610265067656)) (node (lf 10773348923201055662084) (lf 14966972559) (lf 1153061709118554302) (lf 10773348923201055662084)) (node (lf 15906349229) (lf 12839492374438441861148) (lf 3244363) (lf 15906349229)) (node (lf 855785096552431766) (lf 1062977070777794724) (lf 138553901154406) (lf 855785096552431766)))) (node (node (node (lf 4630585349) (lf 16845856923) (lf 16712016103) (lf 4630585349)) (node (lf 5838921751) (lf 5436399685) (lf 2039929) (lf 5838921751)) (node (lf 10846928735012546469894) (lf 14430134419) (lf 3260675) (lf 10846928735012546469894)) (node (lf 3288670225) (lf 12913153249393756520526) (lf 3244399) (lf 3288670225))) (node (node (lf 13355835527) (lf 103916399665309) (lf 16980484301) (lf 13355835527)) (node (lf 14698127515) (lf 6241787981) (lf 17114833147) (lf 14698127515)) (node (lf 26940786647049) (lf 136904298930391) (lf 3178789) (lf 26940786647049)) (node (lf 12550840499) (lf 17114587351) (lf 1376296) (lf 12550840499))) (node (node (lf 92918464454789) (lf 12819325111) (lf 140203773452495) (lf 92918464454789)) (node (lf 10805813393) (lf 7449747535) (lf 1153060609606910172) (lf 10805813393)) (node (lf 1417261) (lf 14698569883) (lf 3211569) (lf 1417261)) (node (lf 34638307581975) (lf 15504023779) (lf 1867876) (lf 34638307581975))) (node (node (lf 188435) (lf 125907840311429) (lf 1153052362061512880) (lf 188435)) (node (lf 99517145063557) (lf 6510223437) (lf 141304359002361) (lf 99517145063557)) (node (lf 4228259887) (lf 123709890977949) (lf 3162451) (lf 4228259887)) (node (lf 136901614297257) (lf 60480052543558) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 11074084997) (lf 4094124061) (lf 15638241449) (lf 11074084997)) (node (lf 12282159251) (lf 4698177544) (lf 136904835801273) (lf 12282159251)) (node (lf 96218610196615) (lf 52232641470535) (lf 3350935) (lf 96218610196615)) (node (lf 97318390276241) (lf 15101321435) (lf 3252619) (lf 97318390276241))) (node (node (lf 1122313) (lf 139100905971885) (lf 139104127393965) (lf 1122313)) (node (lf 103914386186381) (lf 7315628109) (lf 17114816699) (lf 103914386186381)) (node (lf 26391030824968) (lf 1794139) (lf 3162407) (lf 26391030824968)) (node (lf 12550824083) (lf 6510329948) (lf 117659824472116) (lf 12550824083))) (node (node (lf 1216014783430647814) (lf 140200551833775) (lf 16040960233) (lf 1216014783430647814)) (node (lf 29140078370853) (lf 7449862223) (lf 1153060608667254972) (lf 29140078370853)) (node (lf 7315267629) (lf 68725987057755) (lf 3227973) (lf 7315267629)) (node (lf 34088551759894) (lf 59930162274341) (lf 2080894) (lf 34088551759894))) (node (node (lf 945853788618670227) (lf 6912860231) (lf 1007667) (lf 945853788618670227)) (node (lf 125906229502117) (lf 123709085573265) (lf 141304358969569) (lf 125906229502117)) (node (lf 7449600047) (lf 139103322218653) (lf 3277149) (lf 7449600047)) (node (lf 136351858475176) (lf 131407277777095) (lf 136351858475176) (lf 136351858475176))))) (node (node (node (node (lf 141838207991812) (lf 4228341811) (lf 1071984270166999206) (lf 141838207991812)) (node (lf 434181) (lf 56630687883271) (lf 2056419) (lf 434181)) (node (lf 30239724216359) (lf 15101206673) (lf 17249018081) (lf 30239724216359)) (node (lf 16040452263) (lf 53332690034775) (lf 3318163) (lf 16040452263))) (node (node (lf 2617319431) (lf 8389107765) (lf 68726792429613) (lf 2617319431)) (node (lf 14429905047) (lf 181425459019852) (lf 1153058409375531192) (lf 14429905047)) (node (lf 127005875364007) (lf 119311441748167) (lf 3293461) (lf 127005875364007)) (node (lf 3691421747) (lf 15101321423) (lf 100066027552796) (lf 3691421747))) (node (node (lf 73733) (lf 1135011022027194524) (lf 1648386740299874350) (lf 73733)) (node (lf 990895282853224588) (lf 14832738501) (lf 68727664902236) (lf 990895282853224588)) (node (lf 8560118009301034107016) (lf 8255168603) (lf 3162411) (lf 8560118009301034107016)) (node (lf 103916265447589) (lf 123709890961569) (lf 123157516910646) (lf 103916265447589))) (node (node (lf 13892968591) (lf 507964) (lf 17248936113) (lf 13892968591)) (node (lf 55528894341157) (lf 16040714439) (lf 69827176415294) (lf 55528894341157)) (node (lf 15906250925) (lf 68725987057693) (lf 3293511) (lf 15906250925)) (node (lf 855785096552530086) (lf 1062977070778040516) (lf 126458870415456) (lf 855785096552530086)))) (node (node (node (lf 9798992004) (lf 16845873339) (lf 15638257893) (lf 9798992004)) (node (lf 5838659603) (lf 127008023044231) (lf 1859763) (lf 5838659603)) (node (lf 56627600613383) (lf 5839151123) (lf 3195139) (lf 56627600613383)) (node (lf 1450033) (lf 69825498701903) (lf 3342701) (lf 1450033))) (node (node (lf 4765048839) (lf 68723570810925) (lf 16980484325) (lf 4765048839)) (node (lf 1270046982634954770) (lf 14631420108) (lf 8389615675) (lf 1270046982634954770)) (node (lf 1035927981531652230) (lf 999917878962176150) (lf 3293463) (lf 1035927981531652230)) (node (lf 3691405331) (lf 17114587355) (lf 138548935098396) (lf 3691405331))) (node (node (lf 2751602697) (lf 4228309039) (lf 17114718415) (lf 2751602697)) (node (lf 999903581619568782) (lf 14832738445) (lf 141304224768189) (lf 999903581619568782)) (node (lf 1433773) (lf 16846135515) (lf 3309867) (lf 1433773)) (node (lf 103366241173668) (lf 9445746397716005126304) (lf 139650191573046) (lf 103366241173668))) (node (node (lf 7674638256168252850316) (lf 6778626117) (lf 1153052362330144944) (lf 7674638256168252850316)) (node (lf 10773348927599370608644) (lf 1712209) (lf 1153061709118423230) (lf 10773348927599370608644)) (node (lf 8707709976289488437388) (lf 12839492372788972978204) (lf 3260747) (lf 8707709976289488437388)) (node (lf 855784546461073558) (lf 1892455) (lf 139653412798566) (lf 855784546461073558)))) (node (node (node (lf 106501) (lf 9224227824150620029082) (lf 15638257833) (lf 106501)) (node (lf 47832446984211) (lf 4765294601) (lf 141303956185305) (lf 47832446984211)) (node (lf 10847144907794660253702) (lf 14698569875) (lf 3293443) (lf 10847144907794660253702)) (node (lf 11215841098488869093392) (lf 12913288357382577635406) (lf 3285391) (lf 11215841098488869093392))) (node (node (lf 11208417415) (lf 139100906021045) (lf 16980484269) (lf 11208417415)) (node (lf 14698111123) (lf 7315529805) (lf 16980599003) (lf 14698111123)) (node (lf 26391030841380) (lf 15034163414) (lf 3195173) (lf 26391030841380)) (node (lf 12148170899) (lf 17114587343) (lf 117659019165736) (lf 12148170899))) (node (node (lf 95118293082253) (lf 140200551866551) (lf 140203773452463) (lf 95118293082253)) (node (lf 15100813469) (lf 6375989319) (lf 1153060609606910140) (lf 15100813469)) (node (lf 3288703013) (lf 16846119067) (lf 3227955) (lf 3288703013)) (node (lf 34088551858214) (lf 15436906723) (lf 1884262) (lf 34088551858214))) (node (node (lf 679955) (lf 13691822212) (lf 1153051262549885104) (lf 679955)) (node (lf 125906229469349) (lf 53331750395921) (lf 17249067261) (lf 125906229469349)) (node (lf 7449485359) (lf 139103053766813) (lf 3277139) (lf 7449485359)) (node (lf 136901614280873) (lf 60480052543526) (lf 136901614280873) (lf 136901614280873)))) (node (node (node (lf 13221568645) (lf 8389107771) (lf 136904835899561) (lf 13221568645)) (node (lf 14429642899) (lf 5369282568) (lf 140754200363224) (lf 14429642899)) (node (lf 127005338443943) (lf 51682885648454) (lf 3326223) (lf 127005338443943)) (node (lf 11879686313) (lf 123710025162959) (lf 3187075) (lf 11879686313))) (node (node (lf 2751537159) (lf 139100905971869) (lf 1957999) (lf 2751537159)) (node (lf 846764701413228684) (lf 3984911095072614285324) (lf 16846119099) (lf 846764701413228684)) (node (lf 101716705222823) (lf 6376104027) (lf 3211559) (lf 101716705222823)) (node (lf 837769598330101906) (lf 6510329936) (lf 125356405981236) (lf 837769598330101906))) (node (node (lf 9731956871) (lf 17114325175) (lf 17248936173) (lf 9731956871)) (node (lf 55528357437477) (lf 7449731087) (lf 2089087) (lf 55528357437477)) (node (lf 7315234853) (lf 53332555816989) (lf 3293509) (lf 7315234853)) (node (lf 101717107957927) (lf 59380406698052) (lf 123159664394326) (lf 101717107957927))) (node (node (lf 237587) (lf 6912925767) (lf 811091) (lf 237587)) (node (lf 125906229436549) (lf 14027448465) (lf 17249067233) (lf 125906229436549)) (node (lf 11879702695) (lf 139103053652125) (lf 3293533) (lf 11879702695)) (node (lf 136351858458792) (lf 128108608413863) (lf 136351858458792) (lf 136351858458792))))) (node (node (node (node (lf 1106053) (lf 8254906427) (lf 1044962122311188646) (lf 1106053)) (node (lf 1243022086335774724) (lf 12027736550504854511622) (lf 2056403) (lf 1243022086335774724)) (node (lf 56628003282983) (lf 1008921229322190992) (lf 1157564759124410592) (lf 56628003282983)) (node (lf 16040583343) (lf 69825498701915) (lf 3342687) (lf 16040583343))) (node (node (lf 4764803079) (lf 4094009373) (lf 68726792233005) (lf 4764803079)) (node (lf 118209782145159) (lf 1695949) (lf 2056315) (lf 118209782145159)) (node (lf 127005875298439) (lf 122610110881991) (lf 3162391) (lf 127005875298439)) (node (lf 3959857203) (lf 17114603743) (lf 1277980) (lf 3959857203))) (node (node (lf 2751537157) (lf 1564735) (lf 17114718439) (lf 2751537157)) (node (lf 10805797015) (lf 15906480325) (lf 68727664902204) (lf 10805797015)) (node (lf 385069) (lf 4501428942933745877018) (lf 3195179) (lf 385069)) (node (lf 846777897163571364) (lf 123709622460577) (lf 125356540198966) (lf 846777897163571364))) (node (node (lf 927837190414786694) (lf 507952) (lf 17248919761) (lf 927837190414786694)) (node (lf 55528894275589) (lf 13893165199) (lf 69826371108926) (lf 55528894275589)) (node (lf 12684992677) (lf 68725718491165) (lf 3162443) (lf 12684992677)) (node (lf 855785096552530070) (lf 1062977070778040484) (lf 139653010145376) (lf 855785096552530070)))) (node (node (node (lf 1089541) (lf 16845889723) (lf 136904835916005) (lf 1089541)) (node (lf 3691175943) (lf 117661570228358) (lf 1728691) (lf 3691175943)) (node (lf 56628540203047) (lf 1522266157846519826) (lf 3227907) (lf 56628540203047)) (node (lf 3288719401) (lf 69825364451415) (lf 3162479) (lf 3288719401))) (node (node (lf 11208302727) (lf 68723570810909) (lf 15906676941) (lf 11208302727)) (node (lf 10537361555) (lf 1679437) (lf 8523833435) (lf 10537361555)) (node (lf 1384489) (lf 999917878962077846) (lf 3326231) (lf 1384489)) (node (lf 11289668611578937106450) (lf 140202699579599) (lf 139648446742556) (lf 11289668611578937106450))) (node (node (lf 335881) (lf 8523341879) (lf 17114718383) (lf 335881)) (node (lf 999903581619536014) (lf 5436465223) (lf 141304224522429) (lf 999903581619536014)) (node (lf 1532077) (lf 14967070931) (lf 3326251) (lf 1532077)) (node (lf 103366442524836) (lf 9445746397715736690848) (lf 1753174) (lf 103366442524836))) (node (node (lf 7674638256168252850312) (lf 6778560517) (lf 1071986469257216176) (lf 7674638256168252850312)) (node (lf 99517413531813) (lf 6510223439) (lf 1153061708313116862) (lf 99517413531813)) (node (lf 1433647) (lf 12839492374438441746460) (lf 3293515) (lf 1433647)) (node (lf 101717107974313) (lf 56631493189671) (lf 139654620758136) (lf 101717107974313)))) (node (node (node (lf 303109) (lf 1548349) (lf 136904835915945) (lf 303109)) (node (lf 47832446984199) (lf 5436399625) (lf 141303956185273) (lf 47832446984199)) (node (lf 10847144912193109417990) (lf 119861130453138) (lf 3318163) (lf 10847144912193109417990)) (node (lf 11879702697) (lf 123710025195735) (lf 3309935) (lf 11879702697))) (node (node (lf 13355901063) (lf 139100906021021) (lf 15906480301) (lf 13355901063)) (node (lf 1286173) (lf 6241755205) (lf 16980598971) (lf 1286173)) (node (lf 22542538801160) (lf 16644776150) (lf 3309861) (lf 22542538801160)) (node (lf 12550856883) (lf 1843297) (lf 125355600674856) (lf 12550856883))) (node (node (lf 112710479126669) (lf 17114325179) (lf 131407143362735) (lf 112710479126669)) (node (lf 15100813457) (lf 7449731143) (lf 1153060609606779068) (lf 15100813457)) (node (lf 4094042157) (lf 9224371956933029675162) (lf 3277117) (lf 4094042157)) (node (lf 34088551858198) (lf 1876069) (lf 2031736) (lf 34088551858198))) (node (node (lf 14161207443) (lf 1630279) (lf 1007715) (lf 14161207443)) (node (lf 125905424130181) (lf 6510223377) (lf 141304359002337) (lf 125905424130181)) (node (lf 4228243495) (lf 139103322218701) (lf 3342675) (lf 4228243495)) (node (lf 101717040857256) (lf 56631426072614) (lf 101717040857256) (lf 101717040857256)))) (node (node (node (lf 11074117765) (lf 68723570860085) (lf 16712016041) (lf 11074117765)) (node (lf 118209782145171) (lf 5369266184) (lf 140754200363192) (lf 118209782145171)) (node (lf 100616656707719) (lf 51682885648406) (lf 3178773) (lf 100616656707719)) (node (lf 11879686289) (lf 140202833862871) (lf 3219847) (lf 11879686289))) (node (node (lf 73735) (lf 139100905906333) (lf 69826438291535) (lf 73735)) (node (lf 990879889489084556) (lf 14027432133) (lf 1144052860663316666) (lf 990879889489084556)) (node (lf 8560118009301034123428) (lf 6241869907) (lf 3227943) (lf 8560118009301034123428)) (node (lf 1482805) (lf 6510313552) (lf 139650057355316) (lf 1482805))) (node (node (lf 11745239183) (lf 17114325167) (lf 16040960209) (lf 11745239183)) (node (lf 29139809902597) (lf 4058707078566841466894) (lf 69826438225983) (lf 29139809902597)) (node (lf 7315365933) (lf 68725718605853) (lf 3342661) (lf 7315365933)) (node (lf 105015777091751) (lf 59380406698020) (lf 125358687682646) (lf 105015777091751))) (node (node (lf 434195) (lf 5839052807) (lf 811059) (lf 434195)) (node (lf 810742502202318980) (lf 15101206733) (lf 17249050873) (lf 810742502202318980)) (node (lf 12819243183) (lf 1008927827197264028) (lf 3342685) (lf 12819243183)) (node (lf 4228358203) (lf 127008828350631) (lf 4228358203) (lf 4228358203))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x73a2f9c27d0639 0x79a2fac0f90472 0x3cc0e745f78362 0x17ee25484e48bf3) (w 0xc8a2fec47909c9 0xd841dd45ff84fa 0xb2416280c28c03 0x181624684048c07)) (q (w 0x2aa303c48709d1 0x11ec0eb46098096 0xab2306c4e50c17 0xc7a307c3a50736) (w 0x6940eb46118902 0x13cc25984d28c27 0x176421685d28c2b 0x18661e883f28c2f))) (q (q (w 0x135a30dc59f0ad1 0x97c0a8461d8966 0x1886279849c8c3f 0x79a311c25d03d5) (w 0x11e4270462584ba 0x1352314c31d0c4f 0x93c272462b8966 0x18be27b861c8c5b)) (q (w 0x14b2318c42d09b5 0x16142b745178a2e 0x14b60a582a50a9a 0x18a2319c1b50391) (w 0x135a16cc2d905ba 0x146c2a742dd842e 0x8f426b454f8296 0x14a62cd85288c53)))) (q (q (q (w 0x136a297c51b0a5d 0x54231ac37d0866 0x7d424f463784aa 0x18ee25784e48c73) (w 0xf2231ec4b506ad 0x15340a5463f86ee 0x19062fe831e8a9b 0x1322321c18d04d1)) (q (w 0x93c0ea46458952 0x19260c985a28c8f 0x70a325c4bd0921 0x77c068422f845e) (w 0xa9430d85908c9b 0x18b2328c4430c9f 0xe2c329c64708f6 0x195e25984e88cab))) (q (q (w 0x142a4859b0a1d 0x8d411d81508cb3 0x196e10984be846b 0x19760da849100f6) (w 0x72a32fc1a50385 0xe2c18e46618362 0x199612782668cc7 0x199e059837506ad)) (q (w 0x752334c47f03a9 0x8fc0a8466b834a 0x146c28c4237846e 0x146e0da807a8a33) (w 0x724129816702a1 0x19b60d885f70396 0x32337c1b70921 0x13122fcc5f90c66))))) (q (q (q (q (w 0x93c33546718952 0x19d625a84908ce7 0x19de24e83270669 0xab233cc3fd076e) (w 0x11cc23682e1086e 0x4a40a8813d0cf7 0x12e425d8181093e 0xe433c84e909de)) (q (w 0x13ba33cc40107fa 0x19de1db81df0cee 0x596239816508d5 0xff433c8677093d) (w 0xc9c27446778802 0x19f6193849c8cf3 0x34c037467f89de 0x1a0e171828e8d03))) (q (q (w 0x1a160be813d0251 0x542341c68309dd 0x89413446878976 0x4a40f885bb0d13) (w 0x16ee239818d027a 0xb842dd817d08e5 0xff42008039051e 0x1a2e04983228b77)) (q (w 0xa3c346c2e108e5 0xe4094817d0d1f 0xc2432d84908d23 0xaac17180d1063a) (w 0xb9c2608277051e 0x77c0f181dd051e 0xffc01c838b0d22 0xc261fe84010b76)))) (q (q (q (w 0x7c42d780830b7d 0x5f40a881290162 0x19322d7c47302ca 0x16bc0be812903c6) (w 0xb9c17082e308e6 0x100401c8309051e 0x4f4347430987fa 0xff420080390612)) (q (w 0x170433985b88613 0x16be081812103ea 0x16ee24881a30c8d 0xb0c15680d106aa) (w 0x6040be847308da 0x40c09485c10306 0x1540b580c28b7f 0x12f41aa834d02a2))) (q (q (w 0x11b42d182c3055a 0x1a240c6819308e6 0x169a061c0830b4e 0x30c2dc42c38106) (w 0x4940ee81f10922 0x10041fe80390b7e 0x176c2d785b307fe 0xa2419283270652)) (q (w 0x19dc1fe849d0612 0x12061c3fd093e 0xa6a184c5110a1e 0x2c40654327809e) (w 0x143e15f8274869b 0x143a288c4210989 0xf9c23785af8046 0x1936188864a8b7f)))))) (q (q (q (q (q (w 0x16622dfc5bf07c9 0x167c286465b8a9e 0x19de22180050b22 0x18b4271808f071a) (w 0xae4262469183b6 0x138c0ba82668d27 0x1a5e0d881c68d2b 0x52a34cc11d02a1)) (q (w 0x7c433046598cb2 0x15262a4814a8d37 0xa9234ec47707b9 0x8cc0a8456b8ad6) (w 0x7d42fc869f8472 0x13e427f85f08bf3 0x12cc33c849c8d43 0x4a425b866e8cf3))) (q (q (w 0x5940be813d02a2 0x10b41f346a388e6 0x1a9e05882148d4b 0xf9a354c1f10bed) (w 0x12d42dd46ab8872 0x58c26d45bb855a 0xe435182c10cf6 0x12dc15681510876)) (q (w 0x13fc24f46a3896a 0x1abe23d84e48d5b 0x2d432e46b18c8e 0x344007800d0626) (w 0x5bc0c181810d22 0x191c0d6847b09ba 0x93c08181db0112 0x142c2848004801f)))) (q (q (q (w 0x3460278136816b 0x7220b7c0930641 0x6c40f885098d3e 0x197619a84a28a17) (w 0x13c2348c0890645 0x49428546b384ba 0x1ad604780aa8a17 0x13aa35bc0b30559)) (q (w 0x10cc2dd46b98966 0xc942ed85c108da 0xe4081868d051e 0xff424e83ff0802) (w 0x6040be81250d72 0x92c32d45bb8802 0x1384272817b0886 0x69432385da8d1b))) (q (q (w 0x19e42e085b90d77 0x4840fa813d0d1e 0x127c20080390206 0x1a8c248413d87fa) (w 0xedc19a8289064a 0x7741ff840107fa 0x16ec09e80390252 0x4f61fe849f093a)) (q (w 0x4da2ddc1a503b1 0x13fc09e467981c2 0xc8424081d8827b 0x1a8e02780aa8d1f) (w 0x176a35ec38b0775 0x30c27c86bf8c8a 0x4f42ec822b06ca 0x17e608e85f88d83))))) (q (q (q (q (w 0x40c3298383001d 0x13e42ed86550b9e 0x30c1ff810307da 0x17e4094813d0bb2) (w 0x1b042d3850b0b82 0x894263400f8072 0x16fc33c85d28a17 0x89421084c68b7f)) (q (w 0x194e2ed84a90bf3 0x190c2df465589f2 0x40c02782250caa 0x16e41ff840107fa) (w 0x4f42ec80c3001e 0x170427c86ba87ff 0x30c1ff85b30242 0x4f408185d90b72))) (q (q (w 0x24c347400f801e 0x4f617b83bc8187 0x1ea1ffc04f0cf1 0x95c27845bf815e) (w 0x19560d181ca8c87 0x84610982110921 0x1602109c19304d1 0xe542c0c2a50c36)) (q (w 0x82e1058240872b 0x912120c4bb0c85 0x18b2121c243029e 0x12ee1c582458952) (w 0x60430dc67f0d05 0x1a1a321c0390252 0x13a233fc4b90cf6 0x190c08e867f074e)))) (q (q (q (w 0xe420083fd0d0a 0x171434585dc8d07 0x19fc27483830d06 0x47401c868504ee) (w 0xff4200800f0c86 0xecc33f84e88d07 0x1a14321811d0d06 0x190e20083fd0072)) (q (w 0xe432181df0c35 0xff424f840107fa 0x7c424f43fd8bb6 0x32c17386b68c37) (w 0x179a065c60f019e 0x13e41fe800f0a0a 0x8ac13443fd87fa 0x190e14483348c1f))) (q (q (w 0x19fe190847d07e5 0x127a341c05f00dd 0x101a342c4130a0a 0x31235bc40f07a6) (w 0xe5c19546bb80aa 0xe9c27646c18622 0xdc01c81e88d87 0x10fc220852c8d8b)) (q (w 0x1b2623e83f68d8f 0xf3a365c3d30809 0x102a366c2f9073a 0x62a367c43d04ee) (w 0x4940f246d180be 0x1b5636483208da7 0xc8236bc42d09a9 0xc420346d984fa))))))) (q (q (q (q (q (q (w 0x1b7624284ea8db7 0x1236fc48d0395 0xe7c19745198a32 0xf4c20684068dc3) (w 0x1b9602f80ce8dc7 0x72a12dc25b0c6d 0x6040f4463781fa 0xfd2373c1b10bee)) (q (w 0xe7c19646e987a2 0x40c12381ea8dd7 0x1bbe10684908ddb 0xfda378c01f0189) (w 0x1bd613e86f387a2 0x19b237bc4a709b1 0xf4c201466d8dce 0x1bee25484e28df3))) (q (q (w 0x13bc276844f0d0d 0x111c120861f0dfb 0x54412b84ec8dff 0x35406547018d0e) (w 0xb661c882d88197 0x1228ac5150009 0x144c002450d8a1a 0x144e2a2814a800b)) (q (w 0x52a2a2c5470295 0x15540d7414b8a96 0x151e2b382a4835f 0xa922a5c5690549) (w 0x15bc15245558ada 0xa962b882a48acf 0xc3a2b4c575061d 0x15cc187456d8aee)))) (q (q (q (w 0x149e2ce8526861f 0x158229dc59d0a75 0x16742c745618b3a 0x144e2ce85128adf) (w 0xc3a2a3c59d0a8d 0x167c29a430f8b3a 0x14362cf850c8a6b 0x152a2a2c59f0a89)) (q (w 0x166c290454b8b3e 0x14fe2cd853e8a43 0x158a2adc59b0ab5 0x166c0d745638b36) (w 0x162ca8004835f 0x15520a5c5950295 0x161429245558b2a 0x15762c2855c8a4b))) (q (q (w 0x15f22b2c5850ac9 0x161428a45718b0a 0x159e2c285668a2b 0x14e228ec5590a39) (w 0x15642a145398ab2 0x156609084068a87 0xf840ad82b90a59 0x9fc184457387be)) (q (w 0x15d618f8323061a 0x195a2bbc4b10c59 0x43432c457d8766 0x12cc2764585820e) (w 0x165604583088b1f 0x1ba22cdc3870c75 0x14ac04c459d8216 0x6cc353459f800a))))) (q (q (q (q (w 0x38c0d586588c77 0xef2381c13703aa 0xc44333470589be 0x1ea1d5c4b50756) (w 0x2bc0da8313013a 0x6d6002852a815f 0x14ae021803d0a31 0x14640d5808b03ad)) (q (w 0x37408481050a9e 0x199e09d813901c6 0x1c1e04581ad03ad 0x14ae383852b0ccd) (w 0x163a333c3870775 0xf6424147098766 0x1c2e24081d687b3 0x155a386c3b309e1))) (q (q (w 0x148a118c2310296 0xd743334557800a 0x1c3e08583f68ccf 0x1452165c2cb09ad) (w 0x11ec0ea471180fa 0x1c5608481d88e27 0x13222cac08f0b29 0x41409c4717895a)) (q (w 0x5cc0ba84e28e33 0x7340d881fa8e37 0xa409b471d839e 0x163a38fc03d0156) (w 0x1c8e27a872184ba 0x1c962a385890855 0xa72393c15b056a 0x56c392472984ee)))) (q (q (q (w 0x5c4389871a8e4b 0x4c40ea471382e6 0x1cae1ee83e308fe 0x1b42396c15b0855) (w 0x195a368c12504b2 0x1734223872f89ea 0x14bc15247318b92 0x153a297c71f0132)) (q (w 0x63c13282a50496 0x1cd609282348e67 0x55438e82170e65 0x2ac039852f01b2) (w 0xb44097804f05e6 0x1464152452f870e 0x93c395826f0e67 0x2ac3938073011e))) (q (q (w 0xb44297804f05e6 0xf6c193452f870e 0x149c04c871f0056 0x1cc0ad842b0b12) (w 0x163a293c04f0156 0x9bc0da472789ea 0x1cc38f83e30132 0x15220dac04f0156)) (q (w 0x17b2102c205035e 0x61411a472b8e6a 0xac1ec83268e6b 0x85c13282050b3e) (w 0x6d406c80e30e3a 0x6441ca8343068a 0x2ac0398527031e 0x4bc0df804f05e6)))))) (q (q (q (q (q (w 0x2d20dac52f05a2 0x1674143832704de 0x15842b7818f088a 0xb440ad842b0b12) (w 0x13c055808f00e6 0x153410d8086868b 0x99400285150a46 0x4dc1f181d304de)) (q (w 0x9242a6400580e6 0x4c407187030a2a 0xd140c78191000a 0xbcc0558073011e) (w 0x6fc29781b5009e 0x138a002c3bf0776 0x11fc1fb41b58886 0x5cc0b881da868b))) (q (q (w 0x138c21e8470872b 0x13040c682610a0e 0x131421084a909ba 0xbb41db84a90c8a) (w 0x55c26543d9877e 0x1c5a293c4250857 0x1674143452f843a 0x41378099064e)) (q (w 0xac434e84c48adf 0x15bc043469d8846 0x1cc25584c90456 0x111402780ab0a5a) (w 0x149428b85650b32 0x1a74168854d0a9e 0x6fc0c7852f077e 0x155c04345258a4e)))) (q (q (q (w 0x141ec85248a4f 0xf6606c871c800b 0x172a002c0050775 0xac1fb45258e62) (w 0x5d40b886e88aaf 0x15be1e883de8acb 0x1a7616a82db07e5 0x38c05580730a31)) (q (w 0xa42ab47038266 0x1c5e1d985f08aaf 0xf72398c44708e5 0xbbc2b5473787a2) (w 0xadc15d83e28e73 0x73424484d68e77 0x1c9615d87248e7b 0x1cc2cf802b0539))) (q (q (w 0xee409980e30156 0x92c2c881b48e7f 0x15bc23b852d0a96 0x19523a0c73b07be) (w 0x1cfc0e8864703f6 0x1c943a080d90262 0x14097833d071a 0x163232ac191031e)) (q (w 0x1d06396873f8a9e 0x14b21aec35d010d 0x148c1ae874385de 0x85c132824b0296) (w 0x38c05580730e3a 0x4bc0df80d90266 0xef41598191031e 0x1c94125859a86bb))))) (q (q (q (q (w 0x11dc34645238e82 0x148e29183df0ade 0x92c23b874107bd 0x148c16984e709c2) (w 0x19541de835d0566 0xd760c8818f000a 0x148e12584b109c9 0x13ba32ac2bb07b9)) (q (w 0x17ac38b8725888e 0xf442ab45eb8be2 0x17c412e85ea8e2f 0x17c627a85cc8bd7) (w 0x7b439587350e19 0x99412385f10362 0x176438e8217099a 0x224097859f0e2e))) (q (q (w 0x2ac07180d900e6 0xecc29245f18266 0x1cd435c45258b9a 0x99412381ed0e56) (w 0x17ac0d8873d042e 0x2242cf87170a4a 0x38c06c83590be2 0x1409980ab00e6)) (q (w 0x15bc08b435d86ba 0x14342c6853d0e5a 0x149609b80730a32 0x14922f5c21704c9) (w 0x1a8c39d871f009e 0x14ec08b4525831e 0xf8439683d10b12 0x10c00c813707c6)))) (q (q (q (w 0xd7438f873b0a4a 0x15221aec18f000a 0x73c10b82650492 0x2ac045808f0612) (w 0x63c06c813301c6 0x86c29345258322 0x14542a6824904ca 0xc9a29dc191031e)) (q (w 0xdb41518287850e 0x16242c585610ae2 0xf8c08580810e5a 0x14ec0218019026e) (w 0x1c7c39d86a30116 0xd740e881fb0a4a 0xa8e002812f037e 0xe341de82d309c1))) (q (q (w 0x1496125826486bb 0xac14e82ef0a8d 0x1cc04385270a3e 0x6fc09980e30156) (w 0x4ce1b2835b06c2 0x3228fc0730a4d 0x145c04c453b8046 0xf841e881170a82)) (q (w 0xc0218019026e 0x1c7c1b281bf0a3e 0x22c29340038d46 0x74c26182648a2f) (w 0x10c00c813707c6 0x1c7c00186a30a2e 0x4cc1b281bf031e 0xe2e980050546)))))))) (q (q (q (q (q (q (q (w 0x4da002c03d0d69 0x56c2154133802e 0xa8e22384f083a7 0xf8e07180430275) (w 0x4ea215c4470811 0x91c27243d987b2 0x145e05281ec8987 0x13921ecc12f07b1)) (q (w 0x12c4271451f871a 0x17c622686568ac3 0x8ec386c4350c55 0x18417e806c8e3b) (w 0x187627a861c8e3f 0x9a410b804f07b1 0x162c21440038006 0x166422143d98ace))) (q (q (w 0xe00185ce8b17 0x1532395c21d0a49 0x99a396c18f0322 0x494202473584a2) (w 0x13d438e473b8896 0x1d161dc829e8e7b 0x9923a3c2f3077d 0x1d123a4c21d0492)) (q (w 0x108c2624745809e 0x99c0c781910a5a 0x93c254838d070e 0x1214278474b8a5e) (w 0x1c7412d84ec8e9b 0x14b23a7c4b309ea 0x9bc14d47518a46 0x1d561e883e08ea7)))) (q (q (q (w 0xfda3abc10b026d 0x42c1e8859d05ae 0x1d6e21e84e08eb3 0x2243aec277065d) (w 0x195c0c387008ebf 0x72238ec71d0b1e 0x112c20447618bd6 0x8d421a84d48ec7)) (q (w 0x7c43b0476582a2 0x29435482470362 0x1012354c0030b82 0x13e422384e9090a) (w 0x121420147618826 0x111c007876789d2 0x1d8627c84130ec2 0x1da6274843d0dd1))) (q (q (w 0x1a7c3b5c25f0df9 0x4dc06c81cd0472 0xd9411584c88edb 0x1dbc3b685a68edf) (w 0x17643b48489094e 0x1d842ea810b0e3a 0x159a38ec5d309f2 0x13943b4c38d070e)) (q (w 0x4e4132821d0e5a 0x1db612784a904da 0x1d1627287450e95 0x93c254874b8eda) (w 0xe342cb81b48edb 0x93c13682450ed2 0x1db408287450952 0x1d2a0dac4a9049e))))) (q (q (q (q (w 0x93c25481b50216 0x143818136836b 0xe1c2b5452b8a56 0x166c2b54597871a) (w 0x1c0e2cb83bd05de 0x76c137826d0b2a 0x14ac1524745849e 0x1d2e179829e8a57)) (q (w 0xe341c3852b0e8a 0x14ae12786b1049e 0xef23a2c5950155 0x1d14381476d85de) (w 0x1c0e127826f04da 0xe342cb8563050d 0x424381810b0e96 0x10f427342878a56))) (q (q (w 0xbb4133818d08e6 0x104c14383bd0ac7 0x13fc295810b0baa 0x176c12781b50bb2) (w 0x13c00185d30e3a 0x6ac0ea42878d52 0x1c0e1d985da8a57 0x1ac4381471d849e)) (q (w 0x10aa358c3830e3a 0x175427c84130cfa 0x13fc2b1467d8bb6 0x6d420985d9077a) (w 0x1c74081867d0baa 0xe0c00186b10216 0xa1c354804f0ba6 0x13fc11e86348007)))) (q (q (q (w 0xa1e0528624836b 0xbd41df45638362 0x19f61b283ba8c4b 0x1aa6198848b080d) (w 0x4a2306c24f0c19 0x6162038403030a 0x1382358c3130019 0x17c036471d8952)) (q (w 0x97c27547458332 0x964369474b889e 0x1dc6254876e8da7 0x2aa001c0030b9d) (w 0x8a41344773807e 0x1dde2b282668eeb 0x1de6136842307b9 0x7523bdc69d0779))) (q (q (w 0x7623bec24d021e 0x152428a85950222 0xb3c1f9477f8a9a 0x1dee3bd878185a6) (w 0x11123c1c2770531 0xd942d347858b22 0x1e1e1d4832a86cb 0xfd2074c15d01d1)) (q (w 0x129c23b84f1087a 0xff420247898992 0x1e2e26e840307fb 0xfec3c6c2e50521) (w 0x1e3e127826487f7 0x13a23c8c42d09a5 0xbc36d43fb87f6 0x1e4e21783ea8db7)))))) (q (q (q (q (q (w 0x17ca3cac4130945 0x3ec1f346c98d92 0x104c24f47978862 0x100c00784048f33) (w 0x1e6e1e983e6801f 0x13e43cec419093d 0x103c1e983e48f3f 0x1e8e09386b68f43)) (q (w 0x4aa3cec4ff0f39 0xf4c00747a5806a 0x103c24f47a7881e 0x23404885188f53) (w 0x15ac15285750f57 0xb6616c82de8aeb 0xeea16fc0a103d1 0x9a23d6c35b070a))) (q (q (w 0x12420e9c22903a6 0x113c27747af87a6 0x1ece18283cc8f63 0x13ba3dac44709d1) (w 0x13ba3dbc44d0746 0xed427747b9874e 0x12cc3a547bb889a 0x1ef611282648e97)) (q (w 0x138a3dfc4130939 0x103c24e47c1849e 0x1f1627d849c8f87 0xcb23e3c0d7079d) (w 0x12723e4c32b006e 0xf2a24ec3330a0a 0x93c0eb47cb81aa 0x7141f347cd834a)))) (q (q (q (w 0x1f461c183c88f9f 0x11c23e9c4870f91 0xe5c31e417f82fe 0x1f3604987cc8c7b) (w 0x1f223e3c3a70f8d 0x105c25147d58622 0x1f6611281c28faf 0x15e181805700e1)) (q (w 0x1d2a3edc23d0c61 0x9740f6474b89ea 0x10b427a84d28fbb 0x5e422247df8966) (w 0x1f8e27c849e8fc3 0x7a23f2c0390521 0x104c35647e78242 0x17c61d185f08fd3))) (q (q (w 0x3fa29fc53f022d 0x95c31d47eb82d2 0x18ee0a886870d3e 0x1ac20cfc19f0332) (w 0x1ac6197832d051a 0x8dc225819708d9 0x65c0a147ed89b6 0xcf415247ef823a)) (q (w 0x8c07f47f18576 0xf9c1f281670fe7 0x10b431884d3090a 0x5e4089416789fe) (w 0x18f23fac3f307ee 0x1ae231ec3710622 0x18440eb47f784b6 0x8240a846118126))))) (q (q (q (q (w 0x1fe626b84d302d6 0xcc23c3c3110f0d 0x19e033828905d6 0xbae127838b0c81) (w 0xc7a320c1250d95 0x3ec35546278c4e 0x7ee09781fa8d57 0x1ae2365c2470e11)) (q (w 0xae414c4709888e 0x1fee209849c8573 0x9d23fec41f0fc5 0x121c19847ff858e) (w 0xe2c270480189e2 0x4743b148038952 0x201604483308ec7 0x1014403c2e5051d))) (q (q (w 0x1e2e223878a9013 0x198a405c1f30945 0x20361ae82cf08f2 0x123419186cf0c4d) (w 0xe2c0f581e50112 0x204627c8798901f 0x9d23c5c4130f15 0xbfc23a48138046)) (q (w 0x63423648158866 0x1c2627a8708902f 0x1d8a3f7c4150fdd 0x10543f64763882a) (w 0x59e20c81668fdb 0x1f6a388c0810e21 0x155c32c47db86f6 0x70c0b981ff00e6)))) (q (q (q (w 0x69433581d9026a 0x55c0e148198216 0x42c0d28819026a 0xf409b48198022) (w 0x13f43d9481b821a 0x20760f9849e8f67 0x18a625a83750c51 0x136a40fc41f0d59)) (q (w 0x7c42504821858e 0x209616288129047 0x9f4186808d0641 0x207620f881c904f) (w 0x752414c3370795 0xfd20ffc1ff0402 0x9f41f942018cd2 0x44a415c3d10cd3))) (q (q (w 0x23418f482d804a 0x20c61888330905f 0x25604a81ad03b1 0x3b2419c15501d9) (w 0x115427840ed8a66 0x20de1cf8330906b 0x20e617f83790799 0x13821a1c3430ad1)) (q (w 0x138a2b4c4af071e 0xe44296460b8c16 0x13dc390483b871e 0xef415983ba8e43) (w 0x6341768474907b 0x210620e880a907f 0x2072421c4ff0bb1 0x150408a484589fe))))))) (q (q (q (q (q (q (w 0x15542bd48478a2a 0xb5c13f86768af7 0x11ba33bc5f30cc6 0x145429b445988b2) (w 0xb14410453781d6 0x50c00d813e9043 0x212624484d28037 0x151e2a3857906d1)) (q (w 0x14de0e180170a6d 0x15e6091828d080d 0x212e1c483850ad5 0x75a426c1750885) (w 0xa3a427c1a50126 0x103420248518062 0x2156085866a90a7 0x79a42bc10b0271))) (q (q (w 0x10223d2c1e50f4a 0x9dc348485984ee 0x216e205869183da 0x1fce1f387f307c9) (w 0x24c385c70b02dd 0x217e199828e90bb 0x1612430c5fd0be5 0xef20d4c1a70352)) (q (w 0xd1432348638716 0x9f436443458216 0xa1404b86d48d93 0x219612e86c28dab) (w 0x9a2433c04f0275 0x12a426341c18382 0x1fd428a854090d3 0x21ae1ad86c68a83)))) (q (q (q (w 0x19a2436c0e10385 0xf822f9c5f308fa 0x149a334c0e304de 0x3a41ee486f8032) (w 0x1fc39940e987c2 0x69e0d381c287bb 0xf861c6843f09c1 0x21c606e81910275)) (q (w 0x16fe0dc809b0b7d 0xbcc14f82b7077d 0x9b432a83be90e7 0x14342a9465585e6) (w 0x21d60ca8045007e 0x153a2b0c24b0ac1 0x424184487782f2 0xcf426241098a92))) (q (q (w 0x87c26344c58956 0xdc1474879895a 0x944125854c90f7 0x21fe08181da90fb) (w 0x1d0a440c47707e9 0x42c364474386b6 0x1d1e1b087469107 0x19aa312c3610c49)) (q (w 0x1b52098c2630262 0x5ec1fa46d58222 0x7413a488582ee 0xf4440c8136910f) (w 0xe9c390481981c2 0x146414283208e43 0xd0424143218f56 0xb5e16b871c8683))))) (q (q (q (q (w 0x1c223d9c3a70f65 0xf4055488984ba 0x109621284c6807b 0x4dc09d8171022d) (w 0x1f6e28187da822f 0x4e2256c4ad098d 0x76a419c1371066 0x9fc28c488b87e2)) (q (w 0x8a4212427f854a 0x115412f86b8884b 0x12b610e84ac88ab 0x120a29fc53f0a91) (w 0x49c203488d8406 0x4ce0088132911f 0x4ea08bc53d022d 0x111c37c489182b6))) (q (q (w 0x87c0d34893881a 0x7e00f87ea834f 0x87e1e9844710a5 0xf923f5c10b07f1) (w 0x2e41324853881a 0x214e1e988528173 0x1532446c1ab1119 0x5dc37d4895849a)) (q (w 0x10c41f3489782f2 0x1ec244cc41b01e2 0x227611a889b84be 0x153244fc47b0385) (w 0x20d2450c2190442 0x10f4277483584be 0x13d444e861c9147 0x227610e82648c3b)))) (q (q (q (w 0x94e12c825302a1 0x229629e83d10fe9 0x39611080e50385 0x229e04d80a10019) (w 0x98a159c2b30531 0xf32454c4e3109a 0x22b628188ab85f2 0xd36129834d02a1)) (q (w 0x101a457c71b04c5 0x128a404c4171012 0x141440e44a3883a 0x107c0cb801a9163) (w 0x67442881429167 0x15640c382e502a2 0x12340f584170c0a 0x14b2428c1e9036e))) (q (q (w 0x105c24f48b582a6 0x22e62258404916f 0x1e421d2c3a51159 0xb1413a48bb8a06) (w 0xfa43ff83e6917b 0x6cc07781508fff 0x22fe34f81c9039e 0x23061b983790559)) (q (w 0x1c02461c4b30d85 0xbb43c1476b8ed6 0xd261a4837e8f07 0x1a660a886991171) (w 0x2142457c251115d 0x48440448518242 0x231608181d89013 0x9d239fc73f0851)))))) (q (q (q (q (q (w 0x9640f648c785fe 0x202605088089193 0x22da3e5c3a70f95 0xa0c39948b783e6) (w 0x93432c4285850a 0xa3c20547338492 0x225612488949197 0x54221cc4390c55)) (q (w 0x7b424681b71172 0xbdc14e48cd84a6 0x21460f98850919f 0x234619a81f30941) (w 0x9d2469c75b001d 0xb841e648d5800e 0x3841ef42e385c6 0x10e438048d787a2))) (q (q (w 0x97e2c7825f046a 0x7b409286a702a1 0x10d40a8443984a6 0x12dc39d84db11b3) (w 0x54246dc4d7090a 0x66434148dd84ae 0x2334050828e8333 0x35409283a50812)) (q (w 0x93c42a4683846e 0x8fc22787f691bf 0x114423547f7846e 0xf9c0b0847488d7) (w 0x5841f348e18fe6 0x92c36348e38fe6 0x187a472c4e509c2 0x1cec0a8461f84ae)))) (q (q (q (w 0x23a624284b711cf 0x8dc11f844b0d05 0xf9c41088128d07 0x13fc36b848507ca) (w 0x1e6a410c419085a 0x129c469479b881a 0xbc41de48d3890a 0x23ae28a88a085e3)) (q (w 0x8dc0a8843b09b5 0x232609288c88877 0xc5a476c0db0385 0x8541a9c07906a6) (w 0x232a477c1b70cde 0x19603280630312 0x17c20c4c3a91061 0x140c40a45f189ee))) (q (q (w 0x1ece06b87b2902b 0x1fda3a0c15b0e81 0x60c03247f789ea 0x60e09382de80cb) (w 0x1efa16fc6c50f45 0x95c3b247a3866a 0x136c25b88d88ecb 0xfaa25bc23709ae)) (q (w 0x12240f6483184ea 0x94c372834c9197 0x18761d3861c869b 0x12cc22a87650e11) (w 0xb2c31546e589ea 0x12602480aa8597 0x1faa12fc4f304bd 0x24c055462b887a))))) (q (q (q (q (w 0x1efa46cc04f0ecb 0x91c27348f189fe 0x1024246843d03da 0xc7c13b8089080e) (w 0x10e2331c38b0cc6 0x236a21cc4d5086a 0x17442d3837b0d06 0x1a0e048831e89ab)) (q (w 0x62a46dc87d04c9 0x22242ed406580ca 0x23d610c872c91e7 0xab247bc6d3046d) (w 0x1a421bbc37106ee 0x91c21e84090c0a 0x198c23c85fd09c2 0xdec2d344798716))) (q (q (w 0xab41cd88288cc7 0x140c3f684330d23 0x153247cc0d506ee 0x79210dc21b044e) (w 0x10f4123840b091a 0xc8c31385fd04ee 0x216442e431f863e 0x21fc049860b087a)) (q (w 0xbec15646278126 0x764016832285f7 0x1d6c42d402d812e 0x130c2428489094e) (w 0x70409d44c3894e 0x1d6e09284b68383 0x35418c83a511f1 0x18d442488f690b3)))) (q (q (q (w 0x7f41d286910866 0x169c33180d510b2 0x20c18c85c10ba2 0x212609084788d23) (w 0x203c26b82470bd5 0x130e1c5875b0986 0x130a2f5c4151091 0xeec1ac85eb03fa)) (q (w 0x1a441c585c10b4e 0x9b413f44c38106 0x1742136c29f053a 0x19da13fc4c30a06) (w 0xc2c2b4859b04a2 0x20f414fc2ef0aea 0x1fc042838b077a 0xa7e1c5829e8987))) (q (q (w 0x45a13fc4c304fd 0x22437641178a1a 0x19de158829a8987 0xf213fc27f0b71) (w 0x2443b9403d8122 0xbae04982ea8d23 0x1bb612784150c4d 0x13c2c888710a89)) (q (w 0x6ac08285bd0886 0x76c3058391081a 0x16c4306862703ae 0xfb43e6824f0dda) (w 0x135213fc27f0126 0x8dc21c44d58632 0x234c09281dd03c6 0x104c27f87e908f2))))))))) (q (q (q (q (q (q (q (q (w 0x104c26a838b04fe 0x9fc2e085a709fe 0x1cb213fc7cd0106 0x9a413284398496) (w 0x9fe13f85b888f3 0x211a26ac7f70c69 0x23cc2e045b182ee 0x1ed412383830c22)) (q (w 0x176c25984f50e12 0x199c39c427f84fe 0xc722dec83d077a 0x139e2fe84e70d9e) (w 0x162a04bc0970e29 0x40c37a458b8a9e 0x183624286d68bfb 0x226a313c3990f69))) (q (q (w 0x10f42f946cf876a 0x42c13e80c28e2b 0x19fc12388a28187 0x1f3a39cc09310ba) (w 0x1e743188167090a 0x59e20c842d0f22 0x1ce43adc3830645 0x42c40c47398126)) (q (w 0x1eec36788dc8ee7 0x1f3e21e882a8d9f 0xd8e1798363077d 0x21c23fbc18f04cd) (w 0x1d642224047808e 0x1dea2cec5910b3a 0x1c4410d475987a2 0x1fde12887f6901f)))) (q (q (q (w 0xdb240cc27d064d 0x20341de436d8af6 0x644134457b8716 0x5ec2214227844e) (w 0x41c222444389c2 0x14641f983f70b32 0x1e1218dc30d0636 0x20ac37a854b02f2)) (q (w 0xefc41f826887e7 0x138636b8359042e 0xa7414c801304e1 0x21403f85188027) (w 0x1e1604285148533 0x12cc21684e10fbd 0x9f4127885c89c3 0x20ae10b878e901b))) (q (q (w 0x99413487110871 0x20fe05081ec8873 0x20ba3a9c0450ea5 0x209c2a0430d861a) (w 0x49c41f454184fa 0x6542898550905f 0x2126185831c907f 0x9fa14fc669053d)) (q (w 0x86c1324859837e 0x159c43e87f710b7 0x218c17782f30cce 0xccc3e2487f844e) (w 0x234e05286ea8f8b 0xcc237cc4490df1 0xce419748dd8522 0x416082810891e7))))) (q (q (q (q (w 0x1e04168847d0639 0xca4362828e8213 0x101420381e90892 0x4142ca81d88f03) (w 0x4160d2807f010a 0x4a2374c10f0dd1 0x23de20284030072 0x20414e827904d9)) (q (w 0x22ec02585d300fa 0x12d419d85a70b46 0xcba136c2ed06e2 0x12c31e80c70e52) (w 0x9b417685a30b9e 0xf241e580d501ae 0xeac41440c786e2 0x9b61b8849301aa))) (q (q (w 0xcee2498337018d 0x8d40f688c90fc9 0x20c2dc84d70362 0x93c2e080a50662) (w 0x994123858f0bb6 0xcec18885a705ba 0xdc425a82ab04da 0xb7601c81ec84db)) (q (w 0x1fca19dc04b0b45 0x100a0b4c3e702d2 0x32229c4530512 0x1ca6053863d813e) (w 0x1dd2008c0110155 0x14bc2a447758322 0x103c201482983a6 0xe410f48bb87a6)))) (q (q (q (w 0x8b447648939126 0x9401383f691db 0x99a013c7170156 0x9432c4395872a) (w 0x76c00880ab0356 0x96383839503ae 0x9b21cac5050f7d 0x103c1f4426d8736)) (q (w 0x1dbe3b785a691f3 0x1b6416d80850635 0x1bd4086867f0646 0xf4426e881d0b66) (w 0xc6e2e984fb04fa 0x9741d3889b0f49 0x16e40d881f1103a 0xc6e1f684fb0636))) (q (q (w 0x97436185fd1195 0x13ec2e9831b0112 0x9741d387248637 0xc6e18d85d509f6) (w 0x202a2fec3190f45 0x13e42fe46c3882e 0x23442d945fd8baa 0x1f3c27547258632)) (q (w 0x97405580891196 0x1c9402786f50206 0x174c18d85fd09f2 0xbcc1e8829e8637) (w 0x13c055808d077a 0xc6c2ed85d30716 0x17f620f880a853f 0xcd42fe829f0b65)))))) (q (q (q (q (q (w 0x1a3214fc319076e 0x12a43ba886305de 0x6fc13f85d90716 0x7c43ca45fd8baa) (w 0x1b0c2d985fd0b72 0xedc19a85d50bb6 0xa7e18d829f0632 0x20c2dc81f10d09)) (q (w 0x79409285088bfb 0x11d2284c1b103e2 0x64c2d183050bf2 0x12a4070813b031a) (w 0x9fc2ec84130a0a 0x60c00645f98b72 0x94c34f85f50c66 0x6c40f885090da6))) (q (q (w 0x17f42d385f90307 0x1744027831b0bb6 0x11c218dc5d3053e 0xc1446b84210f9e) (w 0x4ec0c681930b46 0x4ee02780e10a0a 0x142605580890cd9 0x175409d85b903e2)) (q (w 0x17442e9804f0636 0x22c42e8413b853e 0x4ee09d85b3053e 0xa7e00d819d04a5) (w 0xc6e15382bf08b1 0x4d222cc0030b69 0x37606e856f02b6 0xaca2dac42d0f35)))) (q (q (q (w 0xaec2a342b3856e 0x16062c083928a8f 0x1b5a2fac24f0c15 0x16022fcc4b309ea) (w 0xb5429645fd887e 0x62614881888c17 0x13bc243844d11b9 0xb84148463389da)) (q (w 0x1b0e05287dc85c3 0x1454185838f0d05 0x214041807f06d2 0xb8c14743698ae2) (w 0xd36052834c85c7 0x99a1c7c3970f91 0x1fc2864397912a 0xf4444287768a1b))) (q (q (w 0x122426681c88ae3 0x11401f8540899b 0x1a0e14486f88a83 0x1b4e20c842f07c9) (w 0x197a36bc3890645 0x2144754725844a 0xb94174832e8eef 0x1d5e02787568f2b)) (q (w 0x184c0ec81770efd 0xfc01480aa8c27 0x1dfe0d288c48053 0x57e0af815b04d1) (w 0x219a35ac03f0d69 0x82c06247a38322 0xac413840bf817e 0xbe428283c8818b))))) (q (q (q (q (w 0xac61e988f88417 0xff61e983fd1175 0x234a398c4fd0e61 0x13ec4328333090e) (w 0x1d1618187448f4b 0x323e4c0a50fcd 0x28e35880a3013a 0x992358c2ff0559)) (q (w 0x1b7400747cf82ae 0xd4e1a982108fbb 0x22ec202803905c5 0x12fa01cc40f07a6) (w 0xd56108849106aa 0x1e1e3c387d50521 0x116022803f0611 0x56020801500d1))) (q (q (w 0x10626c845d09ad 0x1a622683af0e5d 0x13921d7c40d0d05 0x34c1a644438886) (w 0xf4c2088578869b 0x6e404f81e88823 0x1e3c0ab82668af3 0x16f2341c24f004a)) (q (w 0x17403645bd8b2e 0x960ab802480db 0x13b43fc81870cad 0x9c32c47d58966) (w 0x9d22b2c3d10aca 0x1432010c0210592 0xb3c08442c9810a 0xdbc150836a8213)))) (q (q (q (w 0xc5618a864a859f 0x6c40e481e30a35 0x19040c381ec86d7 0x201c2034187824a) (w 0xdbe189800b07a6 0x6c410481df0391 0x17dc0e287fe8413 0x121c00483d311de)) (q (w 0x101203bc0770626 0xf4c03b820906de 0xb9404f828e80ef 0x2c203840503da) (w 0x6c403b8491041e 0x844106836b07a6 0x6c41e980770922 0x82611585a680ef))) (q (q (w 0x3ec1f3816b0399 0x54404d818682d7 0x6c41e9807702d6 0x54418b86ee80ef) (w 0xa3c21882ab039a 0xb9600380fd07ce 0x23a402088bd07c9 0xdc0c38235085a)) (q (w 0x6c40938407080a 0x1dc00683d30d56 0x173c40185d08083 0xa3c203436b8bb6) (w 0x8d4092864108ae 0x10400380fd039a 0xdac2ec81b107a6 0x49c172800c8083))))))) (q (q (q (q (q (q (w 0xf4c20284030c82 0x111c147c0770362 0x6c41e9816a85cb 0x117422f83c882d7) (w 0xd2c154827507ca 0x83c2488317069e 0x7c40f683370082 0x49c20386c5006e)) (q (w 0x10f403b81b107a6 0x54403b800d051e 0xf22093c16b05ca 0x1244156834f0696) (w 0x834224845d08be 0x9cc0e68041066e 0x18dc1f483e703e2 0x544172812701fa))) (q (q (w 0xa3c21e81b107a6 0x21ec203404182d6 0x1040928457030e 0x10614781b107a6) (w 0x342093c0fd0019 0xa3444740d18206 0x9cc22482ac830f 0x49c1f441ed801a)) (q (w 0x5ac0a8864d03da 0x6c42038403024a 0xf4c020818700ee 0xab432688e6824f) (w 0x3407e83e904e6 0x61c03b81b102d6 0x104093828907a6 0x1de18886748083)))) (q (q (q (w 0x1942020c40d0081 0x138c0ba82db067a 0x142c15d826309ca 0x49e11286450952) (w 0x14b20b5c1930c1d 0x9942658173056a 0x7b60e9852f04d2 0x3541d286350559)) (q (w 0x214c41285b4841f 0xaec327428f885a 0x12a432284c71152 0xb6c25484c9067a) (w 0xff2154c6fb0bf6 0x1f8430c42e5881e 0x1d0c1de434f8de6 0x196a1b5c83d0776))) (q (q (w 0x131a1b7c84d0e26 0x98e114826302b6 0xacc33882b50571 0x2c605880cc8567) (w 0x1be2066c4f50e19 0xc441c742b5881a 0xe3e1be843a8573 0x1b5a163c2c70635)) (q (w 0x13c2a0427984f2 0x10140be88f68637 0x12e431343fd88de 0x96c37e443b89fa) (w 0x1a1c0be840488af 0xe9c3da417d890a 0x12ac19e84c888df 0xf7e0aa83de867b))))) (q (q (q (q (w 0x1b4c156828b0569 0x143c1fe428b87a6 0x1e6c1e980fd01ea 0x12721fec40d10a6) (w 0x7d43eb44918832 0xb5616a82d68957 0xb4e16982d10e39 0x12340db889902a1)) (q (w 0x5dc0bd83f885af 0xa74062829a82ef 0xf2c16083ce818b 0x1c1c103848282f7) (w 0x144c05a81ab00ea 0x5c0ae80e90a66 0x1d61e887550e6e 0x2ce059837306ad))) (q (q (w 0x252074c1210f01 0x111c3ee415d8206 0xeb4276420789f2 0x130c19143578972) (w 0x9f41c588610d92 0xf2e0d881e88647 0x23c3328713101d 0x2132261c78f0d06)) (q (w 0x147c08a85430b32 0x8c410181ff0ac2 0x87428f836e822b 0x55c12784a90df6) (w 0x23c3bb8157022a 0x1c1c33287130d06 0x456261878f049e 0xa720ffc8770b31)))) (q (q (q (w 0x164c2a580450cee 0xfea101c4450b22 0x6c006436f892e 0xfee3b687508037) (w 0x1db21c2c3851091 0xc6419a44458712 0x13960af8868892f 0x14360a886870cdd)) (q (w 0x1006198840109e1 0xefa287c02102d9 0x5d41fc41ed83da 0xfe60bb826702e2) (w 0x76a28dc24d0a25 0x93c08583450ebe 0xe8e1d188aa868b 0x16f228fc2b70d25))) (q (q (w 0x4cc293454190e6 0xf4c20687968a87 0x2042ca86a28b23 0x18fa2a0c04f0a82) (w 0x4c432f45bd8a06 0x118623088e28bef 0x2ca172c44705c9 0x69430940b38736)) (q (w 0xa9442582f08737 0x115e1cf845685e3 0x21aa307c83d06d9 0xa3c0b3461386c2) (w 0x189e01188c682cf 0x11e21eec08507b9 0x3a223cc7f71142 0x103c39d81f305ae)))))) (q (q (q (q (q (w 0x68c3ec40e987a6 0xb5e06c80410b72 0x26c0f382470f79 0x8c16b82df001a) (w 0x117424c83e507ce 0x16e420783d3001e 0x16bc23a42d78082 0x104074846107ce)) (q (w 0xb7e20783d3001e 0xcd218ac3150559 0x10bc0a882ad0c9a 0x1cec1db82df0862) (w 0x103c1e9800f0892 0x194c3d042df85ae 0x16e41e9878b05be 0x34c2d442df8082))) (q (q (w 0xcc401822f00d6 0xafc18381870db6 0x5a429d80d90bb6 0x10c41f283e708ea) (w 0x6dc0ee81510d6e 0x1ea416f81a30372 0x1e2c21e83b705ae 0x3a423084490e76)) (q (w 0x16e420783d3001e 0x12fa019c5d90082 0xc4c3d7832d06a2 0x61c394853b0372) (w 0x53c2ed88030b9e 0xf941f387f30046 0xcc42087c308ba 0x10f4020878b0bb2)))) (q (q (q (w 0xce20783d3001e 0x2142035c07f0a6d 0x21140b341699012 0x170401981dd89fe) (w 0x3a607488408067 0xad2117c2730559 0xdcc05882ad05ce 0x9ce25e88ee8163)) (q (w 0xf0405882430702 0x2c602083d3078a 0x2c416180d5017d 0x5442e8833304a6) (w 0xac43698431003e 0x1cec02085b90f42 0x7e0ee83d3081e 0x2c61f3862711c1))) (q (q (w 0xf0c1e3845f0071 0x9ca15ac5050666 0xba420382ad03be 0xf3401c82e30486) (w 0x10420783d3017e 0x3541214039800e 0x11cc0c68688817f 0x103c25e822f0892)) (q (w 0x1ada139c0410b72 0xc5c0ef82ab10be 0x2fc13987af042a 0x8434281dd0072) (w 0x9d40038009036e 0x5441a982b5085e 0x10428280b10862 0xf4c199840f0e76))))) (q (q (q (q (w 0x12f41a587ae8073 0x19bc10680bc817f 0xf1405f83170702 0x6dc00483530072) (w 0x10c4217815104ea 0xccc28280210162 0xf4c207873b0082 0x176400f85d103ba)) (q (w 0xe542e8400983ba 0x3a401985c10012 0xca40b440098b82 0x7940f5848d0ab2) (w 0x105c405812103e6 0xce0df81f6803f 0xfea01cc2290a9d 0x1af43fb860106b6))) (q (q (w 0xc2dc40b18716 0x2fe09d85ce817b 0x111c36e40e98012 0x1274074413b8f16) (w 0x3a62e084130ba2 0x2c20b4c0e10fb1 0x21f43de40b18eea 0x1a44042807f0a2a)) (q (w 0x22dc2e041dd884a 0xdd41be82ac83bf 0x19e40148116842b 0x38403f8085009e) (w 0xfb42e985b3022f 0x186c2dc81df0012 0x11e20efc4130b82 0x2ac03982738f0a)))) (q (q (q (w 0xad602785b90d22 0x10220eec1dd0b6d 0x6a16bc4490512 0x104c007818708ca) (w 0x7cc2bc81df01d2 0x6e3e4848d0b82 0x16e40c3c1170ba5 0x3a400483ed0006)) (q (w 0xa7c00642df8b66 0x214404d80a1003e 0x170409081f30826 0x17040f981210036) (w 0x210c0ef401b85be 0x17042f5801a803f 0x12a40ee409b81d2 0x7c00482b50136))) (q (q (w 0x170204dc01b037e 0x9e434640a18306 0x16ac212866d0112 0x19f4254838b07da) (w 0x26c2dc81f10142 0x2400d838b003e 0x16e2004c5c101d2 0x242ed401b8cda)) (q (w 0x59a004c1df09f2 0x11741f3401f89fe 0x2860d281688137 0x17da051c3b30145) (w 0x59e12780e9844a 0x6942fb80970e65 0x1e2c0b385da812f 0x81c2ed41678012)))))))) (q (q (q (q (q (q (q (w 0x1f520b4c247049e 0x12a43e0418389e6 0x77e146840883bb 0xac214fc4590bb9) (w 0x174207ec0fd045e 0x16e42ec829f0976 0xad600185b28563 0xe5415883190ba2)) (q (w 0x13e42ed84ab11e2 0xac600485b90f7e 0x772122c2450bb1 0x243d382df887a) (w 0x17643df84f90bb6 0xe542e888f10562 0x176c16f80088563 0xac419985d085bf))) (q (q (w 0xb9e40281da85c7 0x102420181030916 0xc1e19a82b085d3 0x176a18bc1f50d09) (w 0x24123824f0276 0x243b285ce8697 0xc5c2d94351809e 0x16e417185d106a2)) (q (w 0x81c17585da85c7 0x243cc849b040f 0x2218bc2e30562 0xac418b8495040e) (w 0x844301420785c6 0xebc156828b0d3e 0x16440a881b30c9a 0xcd43d3844b0b72)))) (q (q (q (w 0xf4c17183b70562 0xa2c24386a68517 0x16440a881b30d3e 0xb8c3d3844b0b72) (w 0x34108807a8517 0xa2c0c283250652 0x5440d9864d01fa 0xf4c209800903a2)) (q (w 0xcd41d785b90b22 0x1e9c22583b70562 0xb8c2dc82b505c6 0x2bc006407b840e) (w 0x1fbc4598031066a 0xedc158811d0ec6 0xb8c03d85b903ea 0x3409181de8063))) (q (q (w 0xc445f40fd882e 0xc603d85b903ea 0x3cc19a80af01f9 0xedc158800f0dbe) (w 0x16e40fa841705c6 0x3c22588be801f 0xa7a007c5b903ea 0xac42dc84970766)) (q (w 0x1374172800f076e 0xb7c03dc2e30ec2 0x3f43d382b481fb 0x1764171800f0b72) (w 0x11241d882e8801f 0x18a419a82ad0c86 0x16e400784ff036a 0x91c17183b70562))))) (q (q (q (q (w 0x3e01880090826 0x176c007838b0c21 0x24018824700f6 0xedc183400f85c6) (w 0x7742ec403185c6 0x1ec17285da80f7 0xb8c3d3843d0012 0xc418c8003003e)) (q (w 0xe2d982e30b72 0x176c42187710b4d 0x7d4171800f1022 0xc20b85b90c72) (w 0x6fc13f85ce8007 0x19cc004400f8006 0xeac156401f8006 0x8543f680318866))) (q (q (w 0x7440fb80830b4e 0x1fa400181bf0012 0x7c08182d709fe 0x1d8200fc00f0826) (w 0x174400f85db0e06 0x3e478800f0666 0x7e34c81bb0629 0x176203dc0f70135)) (q (w 0x3640e1400f801e 0xd2c132409b87ce 0xf4c001822500f6 0x7a03dc7a7081e) (w 0xf4c1d78899085e 0x26c208800d081e 0x89400481a500f6 0x103c1e9800f0006)))) (q (q (q (w 0x7c0b385b2803f 0x7e007800307a6 0xa03dc1690011 0x105c03d409b8f7a) (w 0x174c05085b30136 0x3c00f80030012 0x7e081842a801f 0x173c00787fb0ba1)) (q (w 0x1ee112878e801f 0x69447681050a91 0x243e680028137 0x213a07bc00f0bb6) (w 0x13e4001813b048e 0xe07b800f0012 0x146a004c1f50b71 0xd643d9400f8492))) (q (q (w 0x11c4253851081ef 0x7242dc40fd89d2 0x48e272887c820b 0x16f209dc39d0415) (w 0x5fc275416785fe 0xecc3b54169889e 0xaac1d4878682ff 0x6d61ad83ba830b)) (q (w 0x1eea0ddc4ad0a59 0x55444f41c989f2 0x8840af82690a16 0x77e18082fa83bb) (w 0x16e20fac2390b71 0x3bc2dc40f981f2 0x6f60df81bc81df 0x16e20e3c1c70b71)))))) (q (q (q (q (q (w 0x7c42dc41cb8396 0x7360e685b883e3 0x16e20e7c1cf0b71 0x7bc2dc40f381e6) (w 0x6c60d885b883df 0x16e20d9c1b30b71 0x3d42dc41f78466 0x3ee07d85b881eb)) (q (w 0x7e20fec1bf03f9 0x6fc07f41f9837e 0x4060df810081ff 0x16e20dfc1bf0485) (w 0x8f42dc41c5838a 0x84611d85b8840f 0x16e2119c6970b71 0x1a6c2dc42398d3e))) (q (q (w 0x8d611a85b88477 0x16e211ec6e70b71 0x2bc2dc42438dbe 0x9fe3a785b8815f) (w 0x16e2145c73d0b71 0x19842dc429f8ac6 0x67e0cf85b88563 0x16e215ac7db0b71)) (q (w 0x18ec2dc42df8c52 0xb9630e85b885c7 0x16e212fc25f0b71 0x14242dc42e98dca) (w 0xc0641185b885f7 0x16e2183c4cd0b71 0x1042dc43158f2e 0xc5e1fe85b88083)))) (q (q (q (w 0x16e2192c3cb0b71 0x1c4c42d43298b22 0x17521a5c24f0cca 0xa721a8c5d70006) (w 0x31216ac2d305aa 0xafc1f5435387e2 0xb8a15fc42f08ea 0xfa21bac2390d76)) (q (w 0x87401c42438486 0x14543a984288073 0x1534262858906fb 0x6ac15986c70a26) (w 0x76c0eb83f10222 0x17ec38386fb0882 0x15342c6837c8223 0xcf4262821d0072))) (q (q (w 0x1d2159c2b30b02 0xa84262842904de 0x16242c185150726 0x6ac289814b0a9a) (w 0x23c15983f10c8e 0x110421f880d0222 0x1c1c25482630df6 0x824132414b8bf6)) (q (w 0x4bc1db814a84df 0xd7c2fe42b3849e 0xd7e32286fb0bf6 0x8ac1af83670c89) (w 0x21a419e854686bf 0x19a42ca43678c8a 0x10a41e8814b0222 0x16341c982a1098a))))) (q (q (q (q (w 0x87401c85490b0e 0x98c1af8367044a 0x1bec2fd843f0882 0x93c18c83b70952) (w 0x52e06a88388223 0x1752150c8d90b9d 0xd7e2d9880d0dda 0x1c3a1bec5cf0542)) (q (w 0x2aa1c0c1d508fe 0x56c1ef43938676 0x12e41d484e8872b 0x10f440b8266873b) (w 0x93c15987c10a0e 0x130426e841b0926 0x184c2e843c18952 0xacc3e084ad0452))) (q (q (w 0xace33884a9098e 0xd121e0c3c10842 0x4442fd83830672 0xd16127837d0926) (w 0x162c02787130e31 0xaa416d8229043a 0x16cc1a285fb0df6 0x1c4c13342a9849e)) (q (w 0x87425482630b16 0xb6c13780b706ce 0x17ec09781150df6 0xf0210ec2a9049e) (w 0x93c1a285b30f7a 0x108c1594263843a 0xe1c11482250d8e 0x1bec2fd8265113a)))) (q (q (q (w 0x98c15485d10ba6 0xdf4127821d0222 0x87602080bc8223 0x1faa114c10b0701) (w 0x98e11482471146 0x52154c0db1121 0x560ca805b05ea 0x1fc23c881b0a29)) (q (w 0xaec214405b810a 0x894264850b0567 0xd163b4836a85eb 0x1cac2a7858d05e9) (w 0x12a402d80db0fee 0x1fc38b859e86cf 0x237c1b386a3010a 0xdae1ae852c86cf))) (q (q (w 0x69c43c80e10565 0xdc16e42b38292 0x10c407d83ea806f 0x133c235823485bb) (w 0xf0601e82988703 0x1eda091c12304c9 0x3e40e643c389fa 0x3ec0e640f983ea)) (q (w 0x56c395836a878b 0x22bc134836106b6 0x12a411286450a16 0xdae1c381b482b7) (w 0x99a1e3c2510d29 0xc4405943cb8f9e 0x1c441a540b38972 0x1b0415c82908623))))))) (q (q (q (q (q (q (w 0x5c444042b98666 0xaac15c41718e36 0x110437d42b98006 0x5fc11b80cc8697) (w 0x230c2ed40cd8e96 0x9f442e8247049e 0xf7e004881e879b 0x12d431681df0fa1)) (q (w 0x18bc26b85db094e 0xc443e385da87cf 0xdc433181df0d6a 0x24c30485a307ce) (w 0x140c1ef83370b9e 0x35c0ef81988623 0x2ac1c9826d0076 0x1ff20ccc093046a))) (q (q (w 0x93c2eb85db0012 0x140c0cc821704ca 0xe9c3d841998622 0x91c12785e309ee) (w 0x85c0cc823504ca 0x14041e641998622 0x77e2eb83510b9e 0x1fc2ea82490735)) (q (w 0x39c42c8093109e 0x39e0d280e50cbe 0xe9431a826d0559 0x169c33180d50a06) (w 0x173c07382170446 0x39e0cc81df0ba6 0x6662e780c306a1 0x39e07382a10b65)))) (q (q (q (w 0xb4c21f839105b1 0x3f61ac80fc83bf 0x2d2150c24f024d 0x1e4a05ac08b011e) (w 0x167a117c2ad045e 0x206c13942d38056 0x20840e2879c85b3 0xa9c155837e838b)) (q (w 0xaae19a8620854f 0xa9409183c70071 0x12a4312836b0ace 0x5160a285b28247) (w 0x16ca07ac0f50b65 0x40c34743118946 0x24c201840504ee 0x76c13b801e86d7))) (q (q (w 0xdac3a6824710ba 0x162a00fc4470126 0x11ec35787c105b6 0xb2e25982ca86d7) (w 0xe8a1b8c33d0369 0x13f422b439189fa 0xe6e22086e88727 0xdd20b8c17502e1)) (q (w 0x13441c0417581a6 0x77e14181de86eb 0x16ca013c3d1004d 0x66c2d94283883e) (w 0x6760ce85b28337 0x16ca077c0ef0b65 0x106c2d94381883a 0xf1e20a85b28747))))) (q (q (q (q (w 0x16ca0f9c1f30b65 0x65c2d941a18342 0x14e02985b2832f 0x16ca028c0510b65) (w 0x7bc2d940f381e6 0x46608c85b283df 0x16ca08dc11b0b65 0x4842d9411d823a)) (q (w 0x3c607885b28243 0x16ca08fc11f0b65 0x4fc2d940098012 0x50e0a185b2827f) (w 0x4a20a0c1410b65 0x4bc0954129825e 0x3fe09780fe8257 0x7f2080c12f0201))) (q (q (w 0x4bc01941fd825e 0x99c01282648067 0x8b41548868804b 0x8b607a83e8825f) (w 0x4a2154c121080d 0x89432241818302 0xd8421384ca879b 0x146428a82a5112a)) (q (w 0x21403f86b504f2 0x1cb4159882884f3 0x163403f85150612 0xace1e0803d010a) (w 0x20a40ca836105e1 0xb2418485190aa6 0x8941b8808500fe 0x20fa178c7bd02e6)))) (q (q (q (w 0x5e41b543c18e36 0x6ae0eb81db0356 0xefc168833d03d9 0xc842cc41d78776) (w 0x9f41f9834f0616 0x10940d542d1904e 0x6ae254824f0f82 0x168c27e83050f8d)) (q (w 0xc1619b85db0ba2 0x5060ce80f10281 0x100c2058129078d 0x4a63da8447090a) (w 0x54207cc48901f1 0x1cca190c19d032e 0xae0ec866b0056 0xab219ec4f509a9))) (q (q (w 0x14140bd86cd0572 0xccc09d417b8666 0xdae1d085ce8277 0x31202ec05d0255) (w 0xfbc2dd412b8abe 0xf7e23e809302de 0x139a1f3c8590ba9 0x7ac0f48247091a)) (q (w 0xc7e090831f0112 0x15140d3801701d5 0xc4c2df40eb8a6a 0xfa608c8150834f) (w 0xac21f7c2830fc5 0xf1c0a142b181ea 0x225429541438242 0x1cfa1fdc1910e5a)))))) (q (q (q (q (q (w 0x11dc26343fd8576 0x101e14186ac8807 0x182a1a5c2510695 0x138c30c871d110a) (w 0x102625483d10d8e 0x134c11a82c102d1 0x5a625984330596 0x512165c29111e5)) (q (w 0x46c017815101de 0x98c1c18882805f 0x3bc09f440f84fa 0xf1c08e88b88823) (w 0x8060858200823b 0xf9435288151025 0x1e4410684850642 0x8361d1842d0c62))) (q (q (w 0x3d41ba860d0d49 0x8c07f43758746 0x10b402083168047 0xe8c07a83ea81ff) (w 0xa7408482d08827 0x9f418d87790ea6 0x7fc1a7410987a2 0x5f20ffc6f30c32)) (q (w 0x596223873102ca 0x10f40448607106d 0x98c10081db04ee 0x4fa0bec39f0216) (w 0xbe4156402f805e 0x102c01a883685a3 0x121422386070252 0x11c2094c39f0f6a)))) (q (q (q (w 0xa2415682ff086e 0x17c02e41298252 0x8ce077823280bb 0x7bc08f80a70649) (w 0x7bc1088232814f 0xa260f7829e8467 0x121c3e9878d0655 0x138214fc4ed09de)) (q (w 0xab218dc4f50746 0x1a40c2832582d2 0x1174278432b89ea 0xb74242817f0c3e) (w 0xe8c1d9822d0826 0xb7619f8340845b 0x14b41b682490171 0x2e60d280e505ba))) (q (q (w 0xa4c10c87410e6d 0x91c30c826504ce 0xe0c397858f087a 0x195405c83bf0776) (w 0xc6c2e983d10ef6 0x6943be84f50982 0xd9410481d68173 0x9941ca889481cb)) (q (w 0xa942b3803904d2 0x19541c283f283af 0xc6c22285d307a2 0x6ea18dc27d09ba) (w 0xfe41c283f307b2 0x9f40ee8747088a 0x169c19e85c08377 0xcac15680830172))))) (q (q (q (q (w 0x2e60c285d500d2 0xe0c044875d119d 0xcae09e86090096 0x154c2a5875901d5) (w 0x7741b88173032a 0x3ae11287bd0d12 0x8bc181806d0019 0x8b4010871f055a)) (q (w 0x860d083a301ea 0x74c0ff829300e9 0x75c1ad852f077e 0x174c1e885710ef6) (w 0x1ad405780d30042 0x168c07582890b82 0x17643a380e50656 0xce426e81850172))) (q (q (w 0x4a010c5d50926 0x156c2f981ed0772 0xa942b582030072 0xfe43a3838507e6) (w 0x209c18d84450bb2 0x175401085cf04fa 0x6fc0b6401389ba 0x4e00985d08043)) (q (w 0xdda036c1670559 0xab203ac7d50be2 0x2e627e83c306ae 0xe42075c0610559) (w 0xab417c844d01fa 0x13f406a814b0166 0xdcc16840b3873e 0x3540a587cb079e)))) (q (q (q (w 0x232a07ec3a709fa 0x2944328633023e 0x17041cf84fd04ba 0x13f403a411f8026) (w 0x1ad43884075873e 0x2cc2d3826f112a 0x17640bf8153033a 0x4c27e811f00ea)) (q (w 0x1214161831480eb 0x219444d80fd0e02 0x4242e983a3074e 0x1ce42e087210bb2) (w 0x1d42e7827d066e 0x13f426e84930baa 0x10c441840138026 0x46c031818a80eb))) (q (q (w 0x187c006844f032e 0x18e07780f305c6 0x15f2059c0e50bb1 0x181436140fd89ea) (w 0x114c35841098242 0xe7c3da848502ca 0xab208dc43b09fa 0x1a427a8169073a)) (q (w 0x5960d981c6823f 0x34c02a819b00e1 0x474242883480ab 0x13f42f8832480e3) (w 0xf1c223810882cf 0x16543bf41098026 0x9240c68549027e 0x1ef413481dd049a)))))))))) (q (q (q (q (q (w 0x1c9406c801703f2 0x170407e85d9044a 0xf1c22384930212 0x2443ad41098026) (w 0x77412382f10e9a 0x1764344822504ca 0x10ac202885904ee 0xf1c22385d10242)) (q (w 0x4fe08485cf0026 0x1fc2dd802d0b61 0x24c4278383010a 0x4fc2e081a5003e) (w 0xf1c1f681090b9e 0xc8433d402d8026 0xe9c12086ff0ece 0x13f421d83c7088e))) (q (q (w 0xb6009802d0213 0x168c233805300a9 0x8e419587b502da 0x54403180f900b2) (w 0x2bc05180710642 0x124c19c87030482 0x46c2e884dd01ca 0x111c08f85d9078e)) (q (w 0x104202ac013005a 0x79412a825b0642 0xf1c0d881ef0242 0x4c01682e880b3) (w 0x1eb41c1857480c7 0x4400f84450e8e 0xf1c03185d90126 0x1642e080550b9e)))) (q (q (q (w 0x4242e88013005a 0x23d413240118026 0x155c2cf401384ce 0x13c43ca82ca803f) (w 0xcbc243848f006e 0x123c200402d865a 0xa1c05284890c46 0x15637881cc806f)) (q (w 0x193202cc1f50789 0x14cc41940638366 0x1c609980b50152 0x15142ce800f01d9) (w 0x762051c24d0492 0x71a05ac1ad00e6 0x22440040e581f6 0x8a40ed843d04ee))) (q (q (w 0x602076c10b0402 0x23b2084c21f1126 0x31c036411b834a 0x1b61cf84fd0be2) (w 0x17e408f844f0469 0x12e41d482a2818f 0x42418b842f055a 0x4a2084c447075e)) (q (w 0x53427e84470876 0x1ef402c80bc823f 0xcb4123825b091e 0x1a8c19c8089005a) (w 0x1c8c2ec83190926 0x1dea016c5d10022 0x166296873f0806 0x1744391802d0165))))) (w 0xb626e87030b82 0x1c9c21e82470401 0x1298e5e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2040039),(2,3691323399),(4,136901613223976),(7,213859239911468),(8,17113751592),(9,222105509994537),(10,413828221588305785956144592261692193292293),(13,101167351906356),(15,31133455804254404632264708),(16,623993112917222048522187145269),(17,887303695665373225),(18,4161200150),(19,6913040391),(20,319495),(21,175804110264123776173214941188),(22,9408875428665898246198),(23,574460400068223070638363279400),(24,1139541012282720413),(25,101717039816745),(27,77077544396111991228793015),(28,224858516987950),(30,5838807047),(32,127008962437172),(34,26642366473),(35,55528357437445),(36,2751643665),(40,79723788034088),(41,79723788017704),(42,66497856856305024539598900),(43,7563957791726800871560),(44,20771276769945814265133601449715286060),(45,572013781081989156),(46,1035919733248090153),(49,1017933926738911284),(50,589329282504815951789214261414),(51,571993285661066193087746924678),(52,140204712845519),(53,30225359338372845508296710),(54,1148557008301654231),(56,3689596541311469797399),(58,8560320686677697003652),(59,1139534965237276850),(61,69827377422389),(74,47832447107091),(75,215419702752330950350376943620),(77,4611947257445902303273),(80,563005482449936425),(81,2555838644750814296743873064771588),(83,968374534258720808),(87,118208037281844),(88,572025878663061545),(89,16912711777),(90,3691298835),(92,140202833707198),(94,1026874047126208553),(95,136904500232375),(97,56630687752233),(98,1459221259547115524),(99,1148557008570081332),(101,8301953676907440742550),(102,1153061709319692445),(104,11207516196),(110,463926289976598566),(114,8449455563655936843828),(115,1139536065151549495),(116,562984041973194793),(117,119860458823823),(118,631416523351488244371067166761),(119,95118829191208),(120,125905692565544),(121,90718635196456),(122,125905154768936),(123,140202833223773),(124,1130498624762978356),(125,125905692565556),(126,140204713033943),(127,1139541563112464436),(128,1026911433608568873),(130,103366442500148),(132,77077544427637188082434089),(136,69827377963063),(138,572013234279079976),(139,459422690953306153),(140,100617059360808),(141,562980193548214313),(142,127008761045032),(143,77077544409622789573968045),(144,127005875298344),(145,572025878662987793),(147,572025878998401077),(148,9408979010350299406377),(149,1837523628246237188),(151,4686035973815725793288),(152,2287666511357753499685),(153,2751774725),(157,1121520017039089871),(158,6510329873),(160,8560320669634796781608),(161,8523224525002375233576),(162,8560118009300698333224),(165,1153045214564819101),(173,69827377766453),(174,91815059841043),(175,892973),(178,846779546632224820),(179,1148557008301670452),(181,68722228437009),(183,47834259308599),(184,69825900978223),(186,9408830365177941729332),(187,56629546967087),(189,1121520017173307552),(190,633902377437118297076432035881),(191,140754602877100),(193,1148557009912316124),(195,1026876793757802537),(196,77077507489113046001041542),(203,11879702568),(204,117655797686313),(206,11879686184),(207,1148515222295814196),(208,11879456808),(211,118209782194323),(212,31131795439656287464644612),(213,4686036000757518884886),(215,14646976032994075500562),(216,12282388532),(217,12550823988),(218,68725987065947),(221,4649142513159587422261),(222,837769598262722613),(224,29140279697416),(226,1139547610291675188),(227,846777896962129972),(228,140204444344510),(229,101167016476724),(230,103366039732276),(231,103366442385460),(238,8389042221),(239,572025879065714767),(247,101717106917416),(248,136901614297140),(249,136901614297128),(251,103916399468596),(253,136351858475049),(254,136351857418281),(257,38085258900412034638528530),(258,19042574141505591390339090),(259,139100905775156),(260,10470006845),(261,9187491980684071469263),(262,9445872502354197839912),(263,77380587521268441283002525),(264,139100905906228),(265,4026867729),(266,139103053660317),(269,222105442828317),(270,8523219974117707382825),(271,140203236565158),(275,3020234781),(278,9408870920117192917032),(280,37478951172067865758367772),(281,1139511322648936488),(282,139100905914420),(283,139100905914525),(284,103915527053364),(285,136901479923764),(286,828762948495392820),(289,8560320682280388689972),(290,138546988695607),(297,12819292332),(303,9408979025202163466292),(305,77380661294669605875671081),(310,1153060607929049209),(313,571986292485799942),(316,2535541388028121125324484298317846),(319,1148557008100057140),(321,16712015912),(322,31133160660864922755940356),(325,140204712501300),(327,139103724937437),(332,27447959558),(335,77380661330763833635692734),(336,572025878998343733),(337,1148555359436914878),(338,224306412503116),(339,123160135065756),(340,8560329705973257527336),(341,9408979025202364809430),(344,1031425482018947112),(345,4612077860735315984425),(346,1139536614906896436),(348,136904298946775),(351,9445777926760680521892),(353,1278005),(355,76775349870719781284741294),(356,26374217734),(359,1567320846489067548),(361,3173159765939943784452),(362,69827377618952),(363,1044962121573064870),(364,4685936894623655165970),(366,53882311630898),(367,1153060607525888052),(368,126457864577158),(370,1148557008301686836),(371,67103316034428391863541798),(373,69825498636343),(378,13429792702690895503404),(381,101167351103496),(384,1153058408301518900),(386,1117010363788558352),(387,1157564209300963380),(388,218254266122244),(390,6308945939),(391,1751949738842415122),(392,1121522215793655848),(394,1044961022799355956),(399,69822255308792517060386856),(400,12483698728),(401,6789226047682825166935),(403,4698177577),(404,127008962355252),(413,1179657),(417,1801492083522560018),(418,1002769819828053696521164931116),(420,1008928926910218396),(421,69827377815599),(422,8191322743263783526545),(424,983142),(425,97927087029895066489520132),(426,9372081020809457844379),(427,140754602909886),(430,69827176439887),(431,69824827285544),(433,6510190621),(435,4686036001306268049449),(436,122408425141372623522463797),(437,15101321302),(438,4575211414528572620828),(439,631424987086797864001653383302),(440,68725987041340),(442,633901773121809521683376537640),(443,139103322218702),(446,14362337335),(448,136904835899432),(450,53332421566534),(455,9445872489157440684189),(457,1148541614467506348),(458,55531914272813),(459,222105040191532),(461,572013784303329327),(465,15638241320),(466,1139534415548506272),(469,139102919516317),(471,127008962699471),(480,38387896039554180803002384),(481,140202833731774),(483,15638257704),(485,507949),(486,69827377725493),(494,405366852517535750),(495,463925193283657781),(496,572024229798355023),(497,55528558764037),(499,139095066730549),(500,837770147548946472),(503,140204444155944),(509,1819484489316114470),(510,4021840619162602684460),(511,55528894308390),(515,139104932528168),(516,314474552710833739215743172652),(519,9445881440274957656105),(530,68727664844845),(540,571990140776587270),(545,13503588686185123004494),(554,1153061709319823535),(567,1153061709118496993),(584,136904567431383),(603,1153060607593136285),(609,8523276317),(645,68727664902197),(646,9408857406568660320428),(647,8707750515283405938852),(650,222652312633348),(651,968378385771675814),(652,224851335888900),(654,3350799),(655,68727664648261),(656,3252501),(657,8523595835),(658,8523317307),(659,234202574994063364),(660,3252503),(662,3320765255823988736044),(668,3350821),(671,30829748465705265861550086),(672,572010482681323549),(673,1918646052143115681798),(676,217707194990636),(678,222105241501740),(679,224854020571180),(682,220458121805900),(686,3318085),(688,8523726907),(690,31133566358615309953417220),(691,222657145061452),(692,69826371084375),(694,1837518131762454546),(695,59380540940324),(696,6913040431),(697,250093509938992619872183500836),(699,69825297080375),(701,69825498636367),(706,31131979875570177766735876),(709,4095636594410358423596),(714,218256749289476),(715,1783495277937418316),(717,69825498669118),(719,3173083187703512612868),(730,139103724937380),(735,115461003124883),(762,69826370789398),(763,279256165937225769),(767,56631157776406),(771,1153061708313116883),(775,37480279499793302372859932),(778,1148557009912430812),(779,15905816676),(783,17114325164),(789,1076416940488450089),(790,69827176415287),(793,633902377621617324592161013894),(794,1153060606586618013),(798,968374535333134468),(802,69827377725500),(803,69822679760934),(804,9664077865),(811,1153061709319880926),(814,1121523865598214328),(817,139103322218524),(818,8523276336),(819,69825498669085),(825,69822679785510),(830,68725987065885),(831,495452589698629654),(832,7674638254518985408648),(833,8523276310),(837,51682885550135),(838,4686022489958167199788),(840,712711),(846,56631426277455),(848,141303955308668),(849,335894),(850,1139538264443338916),(852,70126220933327874010955926),(856,123709689569486),(857,1148555359906676919),(858,450567),(860,1153061709319880894),(862,69825498677335),(863,139646366089276),(869,1153061709319692351),(871,140754602811564),(872,8781690611216795689105),(874,56630687752199),(876,56630687973398),(880,9408852906269715513494),(881,127008962560166),(885,9408852906269715611798),(890,56631627538470),(891,1139540462862303355),(894,1153061707239112876),(895,1153061707843354796),(897,14967038078),(898,572018182081609791),(899,4161200147),(900,140204712976574),(901,391851654649405462),(904,27179327494),(905,69822679752751),(906,131398552502359),(909,69827176046639),(912,140204712927415),(913,140204712902839),(914,68723168157732),(917,8523849787),(922,8523218991),(923,59380540940356),(925,1044962122311065775),(927,4021840609816753848364),(930,923334141616988300),(931,8389402701),(932,8389091383),(934,1148548762098712766),(939,56628540153892),(948,1824027674583752780),(950,6510329935),(951,85770296574049),(953,463926290647785513),(954,8388976681),(956,68726255534157),(961,14027382852),(964,631416522428858306711823810598),(967,8523317303),(968,1153060609606852828),(973,129757876101284),(974,139104932896952),(975,140204444524728),(977,3020234788),(978,1148554809278390455),(981,224855966539780),(982,68725987041367),(985,140202833838225),(986,1153061709118496990),(988,1153061708313141438),(990,8389115957),(994,1148554809748234455),(998,69824827285557),(1004,68723033915428),(1007,140204712960220),(1010,126457663250599),(1016,1837528577726980174),(1018,88859848212345678522023942),(1019,8523210793),(1031,33538191892486),(1036,56630687858729),(1040,139104932896956),(1043,6912925715),(1045,12684615735),(1046,10846928735012546469897),(1047,1040435979809603719),(1049,88255274414892394825711620),(1053,38386900045993434027507756),(1054,6510329933),(1057,17249017980),(1059,30829305680793252013326340),(1063,47832917008437),(1065,129757876101316),(1066,463904850171043881),(1067,463901001410486280),(1074,1153061709118447799),(1076,69827377856572),(1078,454896551270432809),(1079,310776963470082054),(1080,55528357437448),(1081,6510190600),(1082,14811038588914363713847305),(1086,222109872152620),(1087,572010484828807197),(1091,13691822217),(1092,140204712976567),(1093,4095641094161963606038),(1094,441397847553171511),(1098,222105577119788),(1099,69827377356839),(1101,140754602934447),(1104,222105442885678),(1106,118478530806414892184436742),(1107,12282159236),(1110,9335065933273747808416),(1114,6382978816356022435886),(1116,1044962122311000230),(1120,123709890871453),(1124,1040432131183337622),(1125,1130507972356915350),(1126,8560329682332012560534),(1130,13691822215),(1132,5838921769),(1133,222109872128044),(1138,38387896242240906133602348),(1142,562979093835259945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733157,get4 s2733157 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733157 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x26e12682490135 0x5e3ab80170145 0x215c09a80430145 0xd843c440438216) (w 0x10c130837100b2 0x93404d80bd07ae 0x42c26e82470492 0x392021c0110eea)) (q (w 0x2f430f82170346 0x1ef4076826503aa 0x4a42ec81fb0086 0x42c0e883190926) (w 0xb426e87030022 0xaca016c5d50ba2 0x10e1128269031e 0xb439185d90b9e))) (q (q (w 0x209c43740598022 0x16404dc03d1032 0x174439180b3016e 0x4401685cf0baa) (w 0x1c5435c40598b82 0x9742ec84f50706 0x13740dd40a38baa 0x170402c80a30baa)) (q (w 0x26c01685d10b9e 0x1641c180a30cfa 0x173c2ea85d10b82 0x103a02cc011005a) (w 0x4402c85d509ea 0x4ca04dc02d0b9e 0xfec1cb40a38216 0x394051851481cb)))) (q (q (q (w 0x1b5408580950eea 0x175404d85d90022 0xb601685cf00b2 0x99412381fd006d) (w 0x22242ec82250926 0x173c10e8011005a 0xde00885d1005a 0xb444485d90086)) (q (w 0x11a403240598022 0x3e4286873b024a 0x1d3424385bf001a 0x974359882f09de) (w 0xdc18c80590362 0xb444480b3088e 0x137438140378ba2 0x173c021801080b3))) (q (q (w 0xb444485d900b2 0x42021c5c1006e 0xf8c2934065843a 0x67c36840958326) (w 0xc3404a85a302ea 0xeec1ac8065007a 0xe0c02180410ba6 0x222405980b7006e)) (q (w 0xb422385d10022 0x111c07e40378b82 0x162425382f48087 0x4c4123800f0546) (w 0x1c94112811b01c2 0xb402185d900b2 0x169a007c011006e 0x17dc1568223071e))))) (q (q (q (q (w 0x91c12b83ad076a 0x13d4384865708aa 0x57410f4043888e 0x38406f85d3012e) (w 0x176439282250236 0xb400785cf0086 0x2f2007c011006e 0x173c01b81d10212)) (q (w 0x442e8800f005a 0x3e01b801111b2 0xb600787210bb1 0xd6413487b30c91) (w 0x89443284a70992 0x4400784fd005a 0x59c1cc827e805b 0x132407b85a2806f))) (q (q (w 0x52c2d3820902d6 0x219412e84a70172 0xdc2ec801109fa 0x3c1d3800f005a) (w 0xddc3ef402d8b82 0x1dcc12385d30786 0xdda01bc01110aa 0xdc14582e50d9e)) (q (w 0x175201bc5d909fa 0x1764259803708de 0xde016800f09fa 0x2d43dc802b0c55) (w 0x1c9408d824701be 0x3c27e81a510aa 0x44016810b006e 0x5fc0a980168057)))) (q (q (q (w 0x13f401584dd02fa 0x5e008802d001e 0x98c00b827d0b9d 0x4400784fd074e) (w 0x5840e34017805a 0x122408f81fb02c6 0xae27e83a70f6a 0x173c04980490609)) (q (w 0x1bfc12380e90056 0x175422383a70f72 0xb40e88037002e 0xedc00884dd0926) (w 0x21d2007c00f09fa 0xd419840118096 0x1c442a640178fca 0xb602781c08057))) (q (q (w 0x22c28a88950025 0xb435180050322 0x3ac0374005810a 0xbf40d086808027) (w 0xab401d833b00c2 0xdb41d582af10e6 0x176a016c0b70bb2 0x4a01ac00f02b6)) (q (w 0x1702009c0d300ae 0x342ca83130b7e 0x14402980ab010a 0x165c0d080130076) (w 0xbb417b82f30b46 0x176401683ab077e 0x176c1c68387006a 0x69c006402d801e)))))) (q (q (q (q (q (w 0x18b402880530b82 0xdb41d584af0026 0x176c05b815b0bb2 0xbb41dd883d001e) (w 0xbbc2d181a1077a 0xb0c01683bd027a 0x2ec3a282ac8027 0x17c1a680c90762)) (q (w 0x29411b823f04b2 0x1cfa016c3ab01a6 0xfa201ac8ed10da 0x79c0f58153036e) (w 0x10e1d98182806f 0xc603480310c29 0x1261b6838d0ed9 0x114423687370c2d))) (q (q (w 0xadc15d83ab055a 0x93c2cd8049055e 0x170401883510bb6 0xa0c25b81f3032e) (w 0x13041ac84ff080e 0xc616185d7016e 0x127a024c02907ed 0x7cc1f7404b8702)) (q (w 0xc0c19d829c80a3 0xbbc13d843708ea 0x7241ab852d055a 0x13e4123824d0492) (w 0x5fc0ce87bd02a6 0xd8414180510b82 0xd442ed84f906b6 0x54c47240598bae)))) (q (q (q (w 0x7ac0db811902a2 0x12a43de824703ce 0x91c01b887c80bf 0x29402f87690f7a) (w 0xd8403d85c103e6 0x175c02c835106b6 0x3c428783ea806f 0x79a02cc19d0862)) (q (w 0x17e1298151036e 0xc601880370bb1 0x18cc24380171195 0x97405281c909da) (w 0x174a00bc4f90006 0x170401980a10f3e 0xd9c2ed8703002e 0xc42eb831906a2))) (q (q (w 0x1a9401183e4806f 0x9ca011c791090a 0x10c2ed40618052 0x38402d40658bb2) (w 0x8a02dc35900ca 0x16c2e986170832 0x176442184b7029a 0xdc2eb835106b2)) (q (w 0x5a011c2c30062 0xae435840178766 0xbfc1b583c88063 0x4ec28282b9055a) (w 0xde2e883330632 0xe7c1e4820b0061 0xda018c33309f6 0x8e2eb802306b2))))) (q (q (q (q (w 0x3540a588ad0559 0x170201bc5030742 0x7aa02dc35110aa 0xf72032c05f0232) (w 0x4e2037c27b0502 0x221a045c10702e2 0x3c40a283eb058e 0x2560a6819d0862)) (q (w 0x176a016c02d1041 0x8942ec40978f1e 0x26e04b82171042 0x26c20381f30b81) (w 0x94c05280648143 0xc2e581f3012a 0x89435f40658832 0x19604d80a100ca))) (q (q (w 0x84c161802d0b45 0x1e740198821042e 0xf342ec402d80ca 0xb601680658bb6) (w 0x1454450810f0ce5 0x21403f878f012b 0x1fc04a409b8d6a 0x175404b86b5010a)) (q (w 0x101c0f980030b82 0xb62032c0650bb6 0x175403f85d301c2 0x8c032802d0006) (w 0x1aa011c5db0bae 0xf5c0a98059042e 0x170435a817f034a 0xa0c27c879f03e6)))) (q (q (q (w 0x2c04e8188805b 0xb041bf8077037a 0x53c0ce843508ea 0x7cc034817f019a) (w 0xedc27c84070086 0x2e00183d50506 0x1fc28a88950f79 0x10e35a85d9010a)) (q (w 0x1704021815302fd 0xb400580510087 0x1b2c02d400b89f2 0x8c00585d709f2) (w 0x175c01180170bae 0x2c00b80428017 0x2e2eb802309f2 0x174200bc4910ba1))) (q (q (w 0x82016c2830f8a 0xab40808379059a 0x116c2268463000e 0x1b84243860706de) (w 0xcc1c981e10dd6 0x1f1414f84a100da 0xccc15c8031073e 0x2c00b802d0ba2)) (q (w 0x175c01184f90006 0x78c02e80ce8017 0x1a441b083dc802f 0x8625486bd07c2) (w 0x89404982790f79 0x2332011c27d070a 0x23541f5402d8242 0x5040788431025a))))))) (q (q (q (q (q (q (w 0xafc03a40318746 0x10e30783ba8067 0x127a028c00b0b9d 0x1f34028405983e6) (w 0x1e4424286a480b7 0x176415585da80bb 0x175c02d82830016 0x17b401185e680cb)) (q (w 0x1a644a884e8047 0xe0c1c488b50df9 0xab415782850d16 0x91c12681c906ae) (w 0x1d243d6808500fe 0x17542e885db0f7a 0xc028805b00ca 0x6d4010405b8bae))) (q (q (w 0x16c2e040218716 0x834041866280b7 0x1bf2032c00b01ce 0x54c3858247074e) (w 0x21403f851500d2 0x176c13e80930d6a 0x1942ec85d500f6 0x14402d85d70006)) (q (w 0x175c14180590b82 0x16e3e685ca80b3 0x16c001807b0b91 0x175c028805909fe) (w 0x1ec01085c480cb 0x16427f850500b6 0x8603285d700a2 0x8435080230b99)))) (q (q (q (w 0x16428284f90006 0x1972010c0510bae 0x16428282830016 0x2e2eb802103e6) (w 0x214010c7ab0255 0xd4413e804f0d46 0x21b2011c0510016 0x145445088710352)) (q (w 0x1fc083810d010a 0x2c02780230dea 0xfda005c05106a2 0x2a4010402382f2) (w 0x199438988468043 0x1fc0d286470d6a 0x4c2e74051810a 0x170a02cc00b0ba2))) (q (q (w 0x2c02885c50026 0x1461d580368027 0x20c16185d90cc6 0x176a009c0130b9e) (w 0x196005805b801e 0xb4c14d40138026 0x9b401b40698156 0x2c1bb82c30a06)) (q (w 0x17641e3812105ae 0x173c00980590baa 0x4c1f385d88027 0xffc03f80608027) (w 0x40c13b86e2806f 0x3641358137064e 0x13c21685b510a6 0x1401b85c680b3))))) (q (q (q (q (w 0x1640c340058026 0x4c02c800503a2 0x1603285d90baa 0x165c22140138542) (w 0x56c2e240378b26 0x1e0a02cc0050026 0xaa439f847507b6 0x12340a9819d0fb2)) (q (w 0x29428b802d0346 0x191412384210576 0x49c128824b0a16 0xf1c0908507044a) (w 0x1640ad85e50bba 0x12a426e84c10926 0x4e2016c00b000a 0x186254871b112e))) (q (q (w 0x79c15d81a30069 0x142c0fe8645048e 0x29411281270496 0x13c03084a90926) (w 0x56c2ee80050016 0xb6002802d00b2 0x15a009c0130b81 0x32c033800d00a6)) (q (w 0x67424781b9051a 0x145c35480cf029a 0x48405280d5119a 0x17541b585a7078e) (w 0x173c0938083048e 0xb601680050026 0xaec12581170e7d 0x89428581270c8a)))) (q (q (q (w 0x4bc030801303a2 0x14254802d009e 0xda40ee887c8027 0x89432282bb024e) (w 0x4c0ad84a90a16 0x1cd2002c065000a 0x1574138401382e2 0x21f443980690aca)) (q (w 0x9a413280110496 0x26c009807f010a 0xa0401380c4805b 0x15242ae8515008a) (w 0xb410c88a1006b 0xb6009807f010a 0x1fd41fa82970e09 0xfc164853d0226))) (q (q (w 0xfc00f80aa807f 0x9a40aa81c308fe 0x26c01682210796 0x7e009807f010a) (w 0x157428a82810189 0x21f40088565005b 0x99413482510496 0x1532008c07f010a)) (q (w 0x8640098035806a 0x1fc04280118022 0xaf41a3806e8027 0xfd414a829709be) (w 0xb3c41687f5015a 0x15fc29e85310156 0xa6416483090b3e 0xfe03f8083010a)))))) (q (q (q (q (q (w 0x120401f82810091 0x5640e1847b08fe 0xf2c134815f02aa 0x8840a381490136) (w 0x1161d282ac807f 0x1400f803f0025 0xd2c39580348027 0x4c0ee807f010a)) (q (w 0x1b62009c065000a 0x70c2b784810042 0x8840af826902aa 0x9f404288270022) (w 0xc2c34e82028023 0x5bc2ff867f02ee 0x9f4049884f07be 0x8c101401f904e))) (q (q (w 0x19fc23e830b05b6 0x209c13e85ff0db2 0x8416488a48047 0x21400f80230122) (w 0x14009827d0022 0x15341ff802c8023 0x1fc042804f0b0a 0x7e10c85248027)) (q (w 0x7c00980db0f45 0x2c02d804f0116 0x159a002c011000a 0xd8c33387690eda) (w 0x4612985168017 0x4e28f84230e6d 0x1a0a00fc00500c5 0x7bc15840238126)))) (q (q (q (w 0x2ac00c8020805b 0x66027881904fa 0xb2010c0050399 0x1c4351402d800a) (w 0x236a01fc10b000a 0x1fdc00582270436 0x1400483108017 0x140c1d1805c8093)) (q (w 0x12a029c00501ea 0x150a025c0050012 0x1c40ed4057800a 0x166002824f0216) (w 0x262030c1930271 0x148429480870002 0x1cac055854900e6 0x1402787750fee))) (q (q (w 0x19141fe88688003 0x35c0b585a080c7 0x13403040658b4a 0x3c41585da809b) (w 0x1764352848d039a 0x3d400785db0222 0x1862e080050746 0x170400780230bb5)) (q (w 0x136c18384d880cf 0x169a034c005040e 0x1764034806b8a82 0x176c1eb81110c2e) (w 0xfc2ea4069801e 0x1842e783d7075e 0x854035403f80ce 0x4442ec8069007e))))) (q (q (q (q (w 0x1840fd800f0bb6 0x140e7403f8b82 0xfe01f85d680c3 0x176c148824f05cd) (w 0x173c13a825f000e 0x122c15382c50692 0x1741f5810b0186 0x71410380090d4a)) (q (w 0x210c2ec88210f3a 0xedc1eb83510c2e 0x1420c84930006 0x140fb816480bb) (w 0x3400e824280cf 0x19c190802f028a 0xbe00280f5015e 0x17601f805d0b81))) (q (q (w 0x1dba030c21700c1 0x1242548335005e 0xedc00483ef0bb6 0xb82017c0050832) (w 0xcc23a8331000e 0x99c0ed818d0112 0x121424584ed048e 0x5fc07d8431062a)) (q (w 0x173c2ed870309f2 0xbc061810b00b2 0x124c00183d706a2 0xfc02e80050832) (w 0x140e540038b82 0xbe0028104800f 0x6ca01fc0050361 0x1407d4049800a)))) (q (q (q (w 0x176002820680b3 0x6a033c0050421 0x1411c401b800a 0x1ae002823a80d3) (w 0x8f2036c0050469 0x140d7406f800a 0x1d6002820480e7 0x2f203bc0050461)) (q (w 0x1415a407b800a 0x20e00282de80ff 0xbea042c0051065 0x141804087800a) (w 0x10600280408117 0x7c2048c0050651 0x140044095800a 0x25e00280f48013))) (q (q (w 0x7ba04cc00501e5 0x14077409b800a 0x28600280fe813b 0x8b2051c0050465) (w 0x141ba40a9800a 0x29e00280a6815b 0x152057c005018d 0x140384055800a)) (q (w 0x12e282804a800b 0x112c271806d0ded 0x10b4050828f087a 0x3403c835480e3) (w 0x1a402480550182 0x1b8c45c828d02a2 0x126206809107a6 0x1742002c00503b5)))))))) (q (q (q (q (q (q (w 0xf5c00240038006 0xddc17c80ac800b 0xc2ec850300a6 0x10bc00f82ac80a7) (w 0xebc08e879b02a2 0x175a00fc3d30122 0xc24880530222 0xafc00e803080ab)) (q (w 0x2a444d819d0066 0xe7c1d1809702fe 0x15402d85ef09fa 0x76001849107da) (w 0x7e04b801f0bd1 0x7c00781110bb5 0xc2488053003a 0x42c1278004803b))) (q (q (w 0x68c06c8006800b 0x1240818647026e 0x1fc2ea804f01aa 0x130c2d688c109ba) (w 0x93c2ea83af00e2 0x1624881fb000a 0x1400fc05b0bad 0xc00e81110922)) (q (w 0x16c00184910bae 0x1600184910bae 0x14007837d0bb5 0x3c02585d6801f) (w 0x30c2e740038006 0x3c0cc8002803b 0x4340424003800a 0x1702002c5390a32)))) (q (q (q (w 0x3e01680038006 0xb6001803f0041 0x36402c80d10021 0xc6001800f007e) (w 0xb402e800b0b4d 0x2bc2ed85d10062 0xd4c2b0400b801e 0x36401a855f026e)) (q (w 0x843fb8227000a 0xf5c027808100fa 0x3c05785db007e 0x169c00180410baa) (w 0x5a002c00b00fe 0x442d1806f01ae 0x91c1b58213014a 0x85c033806d04ca))) (q (q (w 0x3c01f800b000a 0x176400180410632 0x18c1158000800b 0x74418c83d70eea) (w 0x1400f872b0fee 0x21a002c00f0006 0x140078095009e 0x1752002c5cf0006)) (q (w 0xc02083d70032 0x21f2001c00f000a 0xf041338251068a 0x1cac212835d0246) (w 0x1552002c4a90e8e 0x154428e8519002a 0x1ec187856d0686 0xf4408a400b8006))))) (q (q (q (q (w 0x15dc1ae800b111a 0x23c0ab80770962 0x99438387130b36 0x44413384c3004a) (w 0x174c2eb85c1049e 0x2e2e8800300f6 0x91c132809d00c1 0x26c03781e700be)) (q (w 0xc01f80a500f6 0x1e04c8006801f 0xba007c00f0015 0x94c0f5811900da) (w 0x5604d803f0146 0x229c00a80050bc1 0x177c03d809b000e 0xc005803f001e))) (q (q (w 0x3404f801a800b 0xfc04d80a7000e 0x2e3f8868c800f 0x18f2002c0050ba1) (w 0x29c035801b0132 0x9142e0400d8012 0x992007c005001a 0x1de41cd82a50072)) (q (w 0x17642e9824f07a2 0xe34001849306a2 0x1704002800f070e 0x362e78005001a) (w 0x1742007c0030ba5 0x140048407001a 0x162e8800300f6 0x26c191400d85d6)))) (q (q (q (w 0x5418f85d4802b 0x341c585c10136 0x37403a400d800a 0x15a416e831d07e2) (w 0xf441c5830b0b36 0x162c0238308802b 0x12bc2b48015006e 0x1fdc2bd883d0086)) (q (w 0x8c01e830d0d7a 0xe2c2e9852310fe 0x560018005001a 0x5400680b10009) (w 0x1c2c44581aa800b 0x36049824f0bea 0xf8c241830b0ae5 0x5628a807301c6))) (q (q (w 0x174200bc08d0d45 0xa0c2524005800a 0xdec02840198012 0x130c00dc5d90b4e) (w 0x960888023800a 0xb601f809b005d 0xb4008811900d9 0x17642e0803f0146)) (q (w 0x1b40104011804a 0x175409b88c901b2 0x1f42cf80270052 0x6c02780810156) (w 0x17642e0803f014a 0x9400780050022 0x9400385c08023 0x21a401a800a800f)))))) (q (q (q (q (w 0x8ac040807d0c8a 0x153c027800105aa 0x12a4212872b0fee 0x440128007001e) (w 0xdec04180448003 0x42e740078a06 0x174041820e8003 0x50a005c50306f6)) (q (w 0x2ac133803b031a 0x79412381e90112 0x4601f809b0242 0x42c06b804d0b45) (w 0xe842eb835102f6 0xccc04585c08037 0x142ec85030bae 0x862e780010046))) (q (q (w 0x12011c0010bad 0xccc28280190036 0x8e00080050046 0x5ec04580d500c9) (w 0x175c19985050032 0x400280230742 0x1702000c5cf0042 0x34000401986be)) (q (w 0xe54015400d801e 0x3c13282690496 0x15c401383d1101e 0x18d40034021801e) (w 0x3542ec850300ba 0x442ea80210b4e 0x1e00080050032 0xc2c18680730905)))) (q (q (q (w 0xd2c204883b0a92 0x1cac2ea83d10026 0x3421285c10022 0x3c00080070952) (w 0x86c00b8514800f 0x2c2d380810872 0x1401e87f70bb2 0xc3400a40058002)) (q (w 0xf4400981df1076 0x152400084a9001e 0x8ac21c400b8a9a 0x5c02b4011807a) (w 0x1cac005803d0a7e 0x34008803d0fee 0x1c00284a9084a 0x7c000c001001e))) (q (q (w 0x1e00085da800b 0x16002800907de 0xc00280c300f5 0x26000805b06a2) (w 0x170405f831900f5 0xc00f85d10012 0x72004c001000a 0x16c1a885c10036)) (q (w 0x1600080050012 0x1400f87a5017d 0x40018009000e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h28 h32 h33 h36 h42 h44 h52 h56 h58 h59 h64 h79 h100 h106 h120 h122 h123 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733157 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1452 21),Z2639,(R u1 Z3 1)⟩,⟨(R u12 (R u10 Z470 10) 12),(R u36 Z1775 36),(R u57 Z2928 57),(R u12 (R u10 Z470 10) 12)⟩,⟨(R Z933 u81 81),Z2052,Z3302,(R Z933 u81 81)⟩,⟨(R u85 Z1166 85),(R Z2380 u106 106),Z3752,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1511 32),Z2753,(R u65 Z68 65)⟩,⟨(R u79 Z555 79),(R u37 Z1875 37),(R (R Z3101 u122 122) u123 123),(R u79 Z555 79)⟩,⟨Z971,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3415,Z971⟩,⟨(R u120 Z1227 120),(R u79 Z2415 79),Z3902,(R u120 Z1227 120)⟩⟩,⟨⟨(R u12 Z152 12),(R Z1548 u96 96),Z2824,(R u12 Z152 12)⟩,⟨(R Z720 u74 74),(R u101 Z1933 101),Z3158,(R Z720 u74 74)⟩,⟨Z1038,(R u37 Z2284 37),Z3505,Z1038⟩,⟨(R u10 Z1305 10),Z2462,(R (R Z4054 u42 42) u106 106),(R u10 Z1305 10)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1608 32),(R u120 Z2889 120),(R u79 Z335 79)⟩,⟨Z898,(R u101 Z1985 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z898⟩,⟨(R u85 Z1103 85),Z2343,Z3642,(R u85 Z1103 85)⟩,⟨Z1373,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4131,Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1475 85),(R Z2645 u123 123),(R u65 Z21 65)⟩,⟨Z512,Z1808,(R u121 Z2941 121),Z512⟩,⟨Z944,Z2064,Z3317,Z944⟩,⟨(R u85 Z1171 85),Z2387,Z3810,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1515 32),(R (R Z2776 u53 53) u56 56),(R u1 Z102 1)⟩,⟨(R u12 (R u10 Z567 10) 12),(R u101 Z1891 101),(R u57 Z3106 57),(R u12 (R u10 Z567 10) 12)⟩,⟨(R Z983 u81 81),Z2205,Z3425,(R Z983 u81 81)⟩,⟨(R u57 Z1245 57),Z2420,Z3951,(R u57 Z1245 57)⟩⟩,⟨⟨(R u12 Z158 12),(R u32 Z1554 32),(R u120 Z2838 120),(R u12 Z158 12)⟩,⟨(R u79 Z771 79),(R u101 Z1938 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z771 79)⟩,⟨(R u21 Z1046 21),(R u101 Z2304 101),Z3521,(R u21 Z1046 21)⟩,⟨(R (R Z1337 u74 74) u122 122),Z2482,Z4058,(R (R Z1337 u74 74) u122 122)⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u120 Z2903 120),(R (R Z375 u16 16) u136 136)⟩,⟨(R Z904 u17 17),(R u101 Z1998 101),(R Z3258 u123 123),(R Z904 u17 17)⟩,⟨(R u85 Z1108 85),(R Z2351 u42 42),Z3663,(R u85 Z1108 85)⟩,⟨(R Z1391 u123 123),(R Z2591 u122 122),Z4151,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u85 Z1490 85),Z2677,(R u10 (R u1 Z37 1) 10)⟩,⟨(R u12 Z521 12),(R (R Z1814 u97 97) u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u12 Z521 12)⟩,⟨Z956,(R u121 Z2102 121),Z3322,Z956⟩,⟨(R u32 Z1193 32),Z2399,Z3820,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z118 65),Z1525,(R u120 Z2792 120),(R u65 Z118 65)⟩,⟨(R u79 Z647 79),(R u37 Z1906 37),(R u57 Z3118 57),(R u79 Z647 79)⟩,⟨Z990,(R Z2222 u123 123),Z3445,Z990⟩,⟨(R u121 Z1265 121),(R u79 Z2426 79),Z4017,(R u121 Z1265 121)⟩⟩,⟨⟨Z173,(R u32 Z1562 32),(R u120 Z2842 120),Z173⟩,⟨(R u79 Z776 79),(R u37 Z1960 37),Z3204,(R u79 Z776 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2316 101),Z3545,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1341,(R u57 Z2490 57),(R (R Z4115 u42 42) u106 106),Z1341⟩⟩,⟨⟨Z405,(R (R Z1737 u33 33) u42 42),(R u120 Z2909 120),Z405⟩,⟨Z922,Z2020,(R Z3263 u123 123),Z922⟩,⟨(R u21 Z1130 21),Z2358,Z3670,(R u21 Z1130 21)⟩,⟨Z1424,Z2613,Z4167,Z1424⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u32 Z1501 32),(R u120 Z2684 120),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z538 u15 15),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3097,(R Z538 u15 15)⟩,⟨Z967,Z2170,Z3327,Z967⟩,⟨(R u120 Z1218 120),Z2411,Z3825,(R u120 Z1218 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1543,Z2797,(R u65 Z130 65)⟩,⟨(R u10 Z690 10),(R u37 Z1911 37),(R u121 Z3143 121),(R u10 Z690 10)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3496,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1277 121),Z2437,(R (R Z4039 u42 42) u106 106),(R u121 Z1277 121)⟩⟩,⟨⟨Z290,(R u79 Z1596 79),(R Z2858 u117 117),Z290⟩,⟨Z883,(R u37 Z1971 37),(R Z3209 u122 122),Z883⟩,⟨(R u21 Z1079 21),Z2329,Z3613,(R u21 Z1079 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2551,(R (R Z4122 u42 42) u106 106),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z450 65),(R u36 Z1770 36),(R u57 Z2924 57),(R u65 Z450 65)⟩,⟨Z926,(R u120 Z2045 120),(R u120 Z3295 120),Z926⟩,⟨(R u21 Z1142 21),Z2370,Z3742,(R u21 Z1142 21)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1456 21),(R Z2641 u123 123),(R u1 Z5 1)⟩,⟨(R u12 (R u10 Z471 10) 12),Z1782,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u12 (R u10 Z471 10) 12)⟩,⟨Z936,(R u120 Z2053 120),(R u120 Z3304 120),Z936⟩,⟨(R u85 Z1167 85),Z2382,Z3754,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1512 32),Z2770,(R u65 Z71 65)⟩,⟨(R u79 Z556 79),(R u37 Z1879 37),(R (R Z3102 u122 122) u123 123),(R u79 Z556 79)⟩,⟨Z972,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3417,Z972⟩,⟨Z1235,Z2416,(R (R Z3907 u42 42) u106 106),Z1235⟩⟩,⟨⟨(R u12 Z155 12),(R Z1549 u96 96),(R (R Z2829 u53 53) u56 56),(R u12 Z155 12)⟩,⟨(R Z722 u74 74),(R u101 Z1934 101),Z3178,(R Z722 u74 74)⟩,⟨Z1040,(R u37 Z2287 37),Z3506,Z1040⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2472,Z4055,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u120 Z2892 120),(R u79 Z343 79)⟩,⟨Z899,(R u101 Z1995 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z899⟩,⟨(R u85 Z1104 85),Z2344,Z3645,(R u85 Z1104 85)⟩,⟨Z1375,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4132,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1481 85),(R Z2646 u123 123),(R u65 Z25 65)⟩,⟨(R u12 Z515 12),Z1810,(R u121 Z2942 121),(R u12 Z515 12)⟩,⟨Z945,(R u57 Z2076 57),Z3318,Z945⟩,⟨Z1180,Z2388,Z3816,Z1180⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1516 32),(R (R Z2777 u53 53) u56 56),(R u1 Z103 1)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u101 Z1895 101),(R u57 Z3111 57),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R Z985 u81 81),(R Z2217 u123 123),Z3427,(R Z985 u81 81)⟩,⟨(R u57 Z1248 57),(R u79 Z2421 79),Z3953,(R u57 Z1248 57)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u32 Z1557 32),(R u120 Z2839 120),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u79 Z773 79),(R u101 Z1939 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z773 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2307 101),Z3522,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1338 u74 74) u122 122),Z2484,Z4063,(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨Z400,Z1712,(R u120 Z2906 120),Z400⟩,⟨(R Z906 u17 17),(R u101 Z1999 101),(R Z3259 u123 123),(R Z906 u17 17)⟩,⟨(R u85 Z1111 85),(R Z2352 u42 42),Z3665,(R u85 Z1111 85)⟩,⟨(R Z1392 u123 123),(R Z2593 u122 122),Z4152,(R Z1392 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1493 85),(R u120 Z2678 120),(R u1 Z39 1)⟩,⟨(R u12 Z522 12),(R u36 Z1819 36),Z3052,(R u12 Z522 12)⟩,⟨(R Z957 u17 17),(R u121 Z2106 121),Z3323,(R Z957 u17 17)⟩,⟨(R u32 Z1199 32),(R Z2404 u15 15),Z3821,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z127 65),Z1532,(R u120 Z2793 120),(R u65 Z127 65)⟩,⟨(R u79 Z648 79),(R u37 Z1907 37),(R u121 Z3132 121),(R u79 Z648 79)⟩,⟨Z1001,Z2255,Z3488,Z1001⟩,⟨(R u121 Z1268 121),(R u79 Z2427 79),(R (R Z4023 u42 42) u106 106),(R u121 Z1268 121)⟩⟩,⟨⟨Z179,(R u79 Z1591 79),Z2849,Z179⟩,⟨(R u79 Z805 79),(R u37 Z1961 37),(R Z3205 u122 122),(R u79 Z805 79)⟩,⟨Z1076,(R u101 Z2320 101),Z3546,Z1076⟩,⟨Z1358,(R u121 Z2516 121),(R (R Z4116 u42 42) u106 106),Z1358⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z1757,(R u120 Z2910 120),(R u10 (R u1 Z408 1) 10)⟩,⟨Z923,(R u36 Z2022 36),Z3291,Z923⟩,⟨(R u21 Z1131 21),Z2359,Z3697,(R u21 Z1131 21)⟩,⟨Z1429,(R (R (R Z2615 u52 52) u59 59) u179 179),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1503 32),(R u120 Z2686 120),(R u65 Z64 65)⟩,⟨(R u79 Z550 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3098,(R u79 Z550 79)⟩,⟨Z968,Z2181,Z3328,Z968⟩,⟨Z1220,(R u79 Z2412 79),Z3854,Z1220⟩⟩,⟨⟨Z141,Z1544,Z2799,Z141⟩,⟨Z705,(R u37 Z1913 37),(R u121 Z3144 121),Z705⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2276,Z3498,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4040,(R u121 Z1280 121)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1597,(R u120 Z2886 120),(R (R Z326 u5 5) u15 15)⟩,⟨Z894,(R u37 Z1972 37),(R Z3210 u122 122),Z894⟩,⟨(R u21 Z1080 21),Z2332,Z3635,(R u21 Z1080 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2560,(R (R Z4123 u42 42) u106 106),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z455 u74 74),(R u36 Z1771 36),(R u57 Z2925 57),(R Z455 u74 74)⟩,⟨Z927,Z2046,Z3296,Z927⟩,⟨(R u21 Z1144 21),Z2371,Z3746,(R u21 Z1144 21)⟩,⟨(R (R Z1445 u76 76) u96 96),Z2626,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1458 21),(R Z2642 u123 123),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 (R u10 Z473 10) 12),Z1785,(R u121 Z2939 121),(R u12 (R u10 Z473 10) 12)⟩,⟨Z941,(R u120 Z2057 120),(R u120 Z3307 120),Z941⟩,⟨(R u85 Z1168 85),Z2383,Z3756,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1513 32),Z2771,(R u1 Z91 1)⟩,⟨(R u79 Z557 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3104 u122 122),(R u79 Z557 79)⟩,⟨Z980,Z2198,Z3418,Z980⟩,⟨(R u57 Z1239 57),(R u79 Z2417 79),Z3945,(R u57 Z1239 57)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1552 u96 96),(R (R Z2830 u53 53) u56 56),(R u36 (R u12 Z156 12) 36)⟩,⟨(R Z723 u74 74),(R u101 Z1936 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z723 u74 74)⟩,⟨Z1041,(R u37 Z2290 37),Z3517,Z1041⟩,⟨Z1325,Z2474,Z4056,Z1325⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R u120 Z2894 120),(R u79 Z346 79)⟩,⟨Z901,(R u101 Z1996 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z901⟩,⟨(R u85 Z1106 85),Z2345,Z3649,(R u85 Z1106 85)⟩,⟨(R Z1389 u123 123),(R Z2588 u122 122),Z4134,(R Z1389 u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1482 85),(R u120 Z2674 120),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 Z516 12),Z1811,(R u121 Z2943 121),(R u12 Z516 12)⟩,⟨Z946,(R u57 Z2080 57),Z3319,Z946⟩,⟨Z1182,Z2390,Z3817,Z1182⟩⟩,⟨⟨(R u1 Z104 1),Z1518,(R u120 Z2790 120),(R u1 Z104 1)⟩,⟨(R (R Z639 u5 5) u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3112 57),(R (R Z639 u5 5) u15 15)⟩,⟨(R Z988 u81 81),(R Z2219 u123 123),Z3428,(R Z988 u81 81)⟩,⟨(R u57 Z1251 57),(R u79 Z2424 79),Z3959,(R u57 Z1251 57)⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1558 32),(R u120 Z2840 120),(R u36 Z160 36)⟩,⟨(R u79 Z774 79),(R u101 Z1940 101),Z3188,(R u79 Z774 79)⟩,⟨(R u85 Z1060 85),(R u101 Z2310 101),Z3524,(R u85 Z1060 85)⟩,⟨(R (R Z1339 u74 74) u122 122),Z2485,Z4064,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨Z403,(R u36 Z1724 36),(R u120 Z2907 120),Z403⟩,⟨(R Z908 u17 17),Z2011,(R Z3260 u123 123),(R Z908 u17 17)⟩,⟨Z1128,(R Z2354 u42 42),Z3666,Z1128⟩,⟨(R Z1393 u123 123),Z2594,Z4153,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z1496,(R u120 Z2680 120),(R u10 (R u1 Z40 1) 10)⟩,⟨Z528,(R u36 Z1822 36),Z3095,Z528⟩,⟨(R Z959 u17 17),(R u121 Z2109 121),Z3325,(R Z959 u17 17)⟩,⟨(R Z1205 u56 56),(R Z2408 u15 15),Z3823,(R Z1205 u56 56)⟩⟩,⟨⟨(R u65 Z128 65),Z1533,(R u120 Z2794 120),(R u65 Z128 65)⟩,⟨(R u79 Z657 79),(R u37 Z1908 37),(R u121 Z3137 121),(R u79 Z657 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3489,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1271 121),(R u79 Z2428 79),Z4024,(R u121 Z1271 121)⟩⟩,⟨⟨Z287,Z1592,Z2850,Z287⟩,⟨(R u79 Z807 79),(R u37 Z1969 37),(R Z3206 u122 122),(R u79 Z807 79)⟩,⟨(R u21 Z1077 21),(R u101 Z2322 101),Z3557,(R u21 Z1077 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z4117 u42 42) u106 106),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R (R Z1760 u97 97) u100 100) u106 106),(R u120 Z2911 120),(R u10 (R u1 Z415 1) 10)⟩,⟨Z924,Z2026,(R u120 Z3292 120),Z924⟩,⟨(R u21 Z1133 21),Z2365,Z3703,(R u21 Z1133 21)⟩,⟨Z1435,(R (R (R Z2616 u52 52) u59 59) u179 179),Z1435,Z1435⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1504 32),Z2688,(R u65 Z65 65)⟩,⟨(R u79 Z551 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R Z3099 u122 122) u123 123),(R u79 Z551 79)⟩,⟨Z969,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3390,Z969⟩,⟨(R u120 Z1221 120),Z2413,Z3866,(R u120 Z1221 120)⟩⟩,⟨⟨(R u12 Z149 12),Z1545,Z2806,(R u12 Z149 12)⟩,⟨(R Z718 u74 74),(R Z1931 u166 166),(R u121 Z3150 121),(R Z718 u74 74)⟩,⟨Z1020,(R u37 Z2278 37),Z3500,Z1020⟩,⟨(R Z1282 u81 81),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4042,(R Z1282 u81 81)⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1598 79),(R u120 Z2887 120),(R u79 Z331 79)⟩,⟨Z896,(R u37 Z1974 37),Z3211,Z896⟩,⟨(R u21 Z1083 21),Z2333,Z3639,(R u21 Z1083 21)⟩,⟨Z1369,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4124,Z1369⟩⟩,⟨⟨(R u12 (R u10 Z460 10) 12),(R u36 Z1773 36),(R u57 Z2926 57),(R u12 (R u10 Z460 10) 12)⟩,⟨Z929,(R u120 Z2047 120),(R u120 Z3298 120),Z929⟩,⟨(R u85 Z1156 85),Z2375,Z3747,(R u85 Z1156 85)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2630,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1462 21),(R Z2644 u123 123),(R u65 Z19 65)⟩,⟨(R (R u10 Z484 10) u42 42),(R Z1791 u33 33),(R u121 Z2940 121),(R (R u10 Z484 10) u42 42)⟩,⟨Z943,(R Z2059 u100 100),(R Z3313 u96 96),Z943⟩,⟨(R u85 Z1170 85),Z2385,Z3757,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1514 32),Z2773,(R u1 Z92 1)⟩,⟨Z558,(R u101 Z1889 101),Z3105,Z558⟩,⟨Z982,Z2201,Z3422,Z982⟩,⟨(R u57 Z1242 57),(R u79 Z2418 79),(R (R Z3950 u42 42) u106 106),(R u57 Z1242 57)⟩⟩,⟨⟨(R u36 Z157 36),Z1553,(R u120 Z2837 120),(R u36 Z157 36)⟩,⟨(R u79 Z751 79),(R u101 Z1937 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z751 79)⟩,⟨(R u21 Z1044 21),(R Z2299 u173 173),Z3519,(R u21 Z1044 21)⟩,⟨(R Z1336 u122 122),Z2479,Z4057,(R Z1336 u122 122)⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u120 Z2899 120),(R Z349 u69 69)⟩,⟨Z903,(R u101 Z1997 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z903⟩,⟨(R u85 Z1107 85),Z2349,Z3661,(R u85 Z1107 85)⟩,⟨(R Z1390 u123 123),(R Z2589 u122 122),Z4140,(R Z1390 u123 123)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1488 85),Z2675,Z35⟩,⟨(R u12 Z520 12),(R (R Z1813 u97 97) u100 100),(R u121 Z2944 121),(R u12 Z520 12)⟩,⟨Z954,(R (R Z2086 u33 33) u42 42),Z3321,Z954⟩,⟨(R u32 Z1187 32),Z2394,Z3818,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z117 65),Z1519,(R u120 Z2791 120),(R u65 Z117 65)⟩,⟨(R u79 Z645 79),Z1905,(R u57 Z3117 57),(R u79 Z645 79)⟩,⟨Z989,(R Z2221 u123 123),Z3430,Z989⟩,⟨(R Z1256 u17 17),Z2425,Z3960,(R Z1256 u17 17)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u32 Z1560 32),(R u120 Z2841 120),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u79 Z775 79),(R u37 Z1959 37),Z3200,(R u79 Z775 79)⟩,⟨(R u85 Z1062 85),(R u101 Z2313 101),Z3525,(R u85 Z1062 85)⟩,⟨(R (R Z1340 u74 74) u122 122),Z2486,(R (R Z4114 u42 42) u106 106),(R (R Z1340 u74 74) u122 122)⟩⟩,⟨⟨Z404,(R u36 Z1728 36),(R u120 Z2908 120),Z404⟩,⟨Z920,(R u36 Z2016 36),(R Z3262 u123 123),Z920⟩,⟨Z1129,(R Z2355 u42 42),Z3668,Z1129⟩,⟨Z1422,Z2610,Z4166,Z1422⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1500,Z2682,(R u10 (R u1 Z43 1) 10)⟩,⟨Z532,(R u36 Z1825 36),Z3096,Z532⟩,⟨(R Z962 u17 17),(R (R Z2112 u97 97) u106 106),Z3326,(R Z962 u17 17)⟩,⟨(R u120 Z1215 120),Z2409,Z3824,(R u120 Z1215 120)⟩⟩,⟨⟨(R u65 Z129 65),Z1536,(R u120 Z2795 120),(R u65 Z129 65)⟩,⟨Z671,(R u37 Z1910 37),(R u121 Z3138 121),Z671⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3495,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1274 121),Z2435,Z4026,(R u121 Z1274 121)⟩⟩,⟨⟨Z288,(R u79 Z1595 79),Z2851,Z288⟩,⟨(R u79 Z812 79),(R u37 Z1970 37),(R Z3207 u122 122),(R u79 Z812 79)⟩,⟨(R u21 Z1078 21),Z2325,Z3602,(R u21 Z1078 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2541,(R (R Z4121 u42 42) u106 106),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z447 65),Z1765,(R u57 Z2923 57),(R u65 Z447 65)⟩,⟨Z925,(R u36 Z2029 36),Z3293,Z925⟩,⟨(R u21 Z1140 21),Z2369,Z3706,(R u21 Z1140 21)⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1507,(R u120 Z2691 120),(R u65 Z67 65)⟩,⟨Z554,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R Z3100 u122 122) u123 123),Z554⟩,⟨Z970,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3412,Z970⟩,⟨(R u120 Z1224 120),Z2414,Z3868,(R u120 Z1224 120)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1546,Z2823,(R u36 (R u12 Z150 12) 36)⟩,⟨(R Z719 u74 74),(R u101 Z1932 101),(R Z3155 u117 117),(R Z719 u74 74)⟩,⟨Z1037,(R u37 Z2281 37),Z3501,Z1037⟩,⟨Z1288,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4049,Z1288⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1599 79),(R u120 Z2888 120),(R u79 Z334 79)⟩,⟨Z897,(R Z1983 u167 167),Z3231,Z897⟩,⟨(R u21 Z1085 21),Z2339,Z3641,(R u21 Z1085 21)⟩,⟨Z1372,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4125,Z1372⟩⟩,⟨⟨(R u12 (R u10 Z462 10) 12),(R u36 Z1774 36),(R u57 Z2927 57),(R u12 (R u10 Z462 10) 12)⟩,⟨(R Z930 u81 81),(R u120 Z2051 120),(R u120 Z3301 120),(R Z930 u81 81)⟩,⟨(R u85 Z1157 85),(R Z2377 u106 106),Z3749,(R u85 Z1157 85)⟩,⟨(R u21 Z1449 21),Z2636,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
