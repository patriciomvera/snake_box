import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1970120 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126454038577176) (lf 286725) (lf 286725)) (lf 18144022437905) (lf 292768064666468384) (lf 59380608049220)) (node (node (lf 92919001325701) (lf 109963242962996) (lf 92919001325701) (lf 92919001325701)) (lf 56628540203047) (lf 1646665) (lf 139104127590573)) (node (node (lf 29139004465157) (lf 138553498501216) (lf 29139004465157) (lf 29139004465157)) (lf 7449485359) (lf 14027448519) (lf 1139548161054703836)) (node (lf 119309428007063) (lf 106115288604825) (lf 1008925627905638552) (lf 3211591))) (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (lf 123705863954585) (lf 1859779) (lf 57181517430822)) (node (node (lf 112709673787525) (lf 15435874358) (lf 112709673787525) (lf 112709673787525)) (lf 468396903785332744) (lf 119311039013001) (lf 16040960233)) (node (lf 117108525670533) (lf 35737416605713) (lf 14027448521) (lf 3187075)) (node (lf 87421711769747) (lf 1548349) (lf 53332555702301) (lf 3178861))) (node (node (node (lf 4764803079) (lf 10604077086) (lf 4764803079) (lf 4764803079)) (lf 319523) (lf 117111478853765) (lf 7047258185)) (node (node (lf 927837191354310790) (lf 14362894422) (lf 927837191354310790) (lf 927837191354310790)) (lf 8560118009301034107016) (lf 1695939) (lf 2056437)) (node (lf 47830433718279) (lf 12953460905) (lf 696339) (lf 3277077)) (node (lf 88521223397525) (lf 139100906021021) (lf 139103053717709) (lf 3178881))) (node (node (node (lf 22541666164743) (lf 98967321215016) (lf 22541666164743) (lf 22541666164743)) (lf 125906229469349) (lf 12027736550504854511622) (lf 893035)) (node (node (lf 12013707411) (lf 123159530176596) (lf 12013707411) (lf 12013707411)) (lf 7315234853) (lf 14027432077) (lf 2023655)) (node (lf 711652314142883974) (lf 103916265447589) (lf 51682885550102) (lf 3178801)) (node (lf 52231030431767) (lf 35738356211759) (lf 6510338081) (lf 9664552976)))) (node (node (node (node (lf 1204357) (lf 86871887822876) (lf 1204357) (lf 1204357)) (lf 18143888220177) (lf 106115691323553) (lf 125909316706469)) (node (node (lf 110511187435657) (lf 125356405981236) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 468418346611163204) (lf 1957999)) (node (node (lf 83418980840616371454885892) (lf 138553766936676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702695) (lf 16040714383) (lf 1139544861982818492)) (node (lf 119307817394313) (lf 1531963) (lf 1794139) (lf 3244363))) (node (node (node (lf 10000343173) (lf 10603487262) (lf 10000343173) (lf 10000343173)) (lf 106113677893785) (lf 55531042054213) (lf 9076870068535266394310)) (node (node (lf 112711552966797) (lf 13087801408) (lf 112711552966797) (lf 112711552966797)) (lf 92919941079177) (lf 8560262138234951729288) (lf 16040927409)) (node (lf 7822122132367603810436) (lf 97318524493969) (lf 123709085556937) (lf 3260675)) (node (lf 120409073885339) (lf 35738221977629) (lf 123709890978005) (lf 3309933))) (node (node (node (lf 9597689991) (lf 12080021539) (lf 9597689991) (lf 9597689991)) (lf 29139809902597) (lf 125908377182341) (lf 15638257893)) (node (node (lf 97317584773257) (lf 1597547) (lf 97317584773257) (lf 97317584773257)) (lf 10994736881380318609442) (lf 1925339) (lf 2023651)) (node (lf 30238650327047) (lf 12550840499) (lf 51132995510293) (lf 3277079)) (node (lf 103914654638229) (lf 106115557073053) (lf 9298167940976811344076) (lf 86871082516496))) (node (node (node (lf 40133852209157) (lf 109962437656616) (lf 40133852209157) (lf 40133852209157)) (lf 125905692565637) (lf 127008023060679) (lf 1925347)) (node (node (lf 1220629) (lf 15772319828) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 15906611405) (lf 16980599003)) (node (lf 963857191810515078) (lf 9002857885867424759956) (lf 1108004270018969750) (lf 3326257)) (node (lf 88521357615247) (lf 11732417495893935505438) (lf 123709890961569) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 10469425180) (lf 1597587) (lf 1597587)) (lf 53328528777233) (lf 7121298999747529801888) (lf 9003074085041039229092)) (node (node (lf 7379382255801213173892) (lf 138550545711156) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 126455515512999) (lf 114912455614661) (lf 16040911023)) (node (node (lf 117108525670547) (lf 16912449643) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 44535523123217) (lf 16779165886)) (node (lf 7969714099905612644488) (lf 12819341499) (lf 14832853147) (lf 3211601))) (node (node (node (lf 13221601413) (lf 105563719991326) (lf 13221601413) (lf 13221601413)) (lf 123708011454621) (lf 55530505150469) (lf 9076870067985174806694)) (node (node (lf 1171471) (lf 123158187999296) (lf 1171471) (lf 1171471)) (lf 128105521160357) (lf 745549) (lf 15906513073)) (node (lf 1237015) (lf 11879702673) (lf 14027432081) (lf 3350935)) (node (lf 981871590655615122) (lf 68723570810909) (lf 121510733455517) (lf 3244399))) (node (node (node (lf 11208351879) (lf 13422362659) (lf 11208351879) (lf 11208351879)) (lf 55528894275589) (lf 1630279) (lf 15638257833)) (node (node (lf 7674638256168252850316) (lf 117661166649416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1532079) (lf 7315529805) (lf 1859763)) (node (lf 84023517546408279781031942) (lf 1482805) (lf 121510330671253) (lf 3227941)) (node (lf 8117288054694580748428) (lf 139100905971885) (lf 9298154428528259072156) (lf 9664118800))) (node (node (node (lf 40134926082057) (lf 125355600674856) (lf 40134926082057) (lf 40134926082057)) (lf 1026919682362613892) (lf 118211393151111) (lf 13429720636300764741676)) (node (node (lf 29139004465171) (lf 126458199326806) (lf 29139004465171) (lf 29139004465171)) (lf 11611185293) (lf 1695823) (lf 2072701)) (node (lf 17593863946260) (lf 34638307581975) (lf 119311441764505) (lf 3244351)) (node (lf 720663361889681550) (lf 12953575599) (lf 123709823844512) (lf 10200989720)))) (node (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (lf 88521357631641) (lf 869299194036617376) (lf 9003074085041038983332)) (node (node (lf 42333143965709) (lf 14227767350) (lf 42333143965709) (lf 42333143965709)) (lf 22542605918217) (lf 119310502125705) (lf 16040911055)) (node (lf 99516071190661) (lf 8781505959783715618958) (lf 53331750363153) (lf 1024065)) (node (lf 7969822190145161560200) (lf 12819325107) (lf 53332555816989) (lf 3244383))) (node (node (node (lf 7231862348606289805445) (lf 117658348077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454609) (lf 11953940565911115702276) (lf 57731273498665)) (node (node (lf 113809185431687) (lf 15772155968) (lf 113809185431687) (lf 113809185431687)) (lf 8560118009301034123428) (lf 1695949) (lf 130857723101360)) (node (lf 17044108140551) (lf 106114751766673) (lf 15101206673) (lf 3244303)) (node (lf 1286173) (lf 106115557187741) (lf 123709890928797) (lf 3342703))) (node (node (node (lf 13356032135) (lf 15301640227) (lf 13356032135) (lf 13356032135)) (lf 99517413531813) (lf 56630687948871) (lf 128108474212521)) (node (node (lf 172051) (lf 13422649416) (lf 172051) (lf 172051)) (lf 3288703013) (lf 7315496973) (lf 16980549813)) (node (lf 118208171548823) (lf 3557064724) (lf 1098997070629994644) (lf 3244331)) (node (lf 8117414157133615890572) (lf 9298023808194401632412) (lf 53332689936415) (lf 116557896908816))) (node (node (node (lf 92919001325703) (lf 138549740404776) (lf 92919001325703) (lf 92919001325703)) (lf 56628003282983) (lf 7896134315035445444742) (lf 15906676909)) (node (node (lf 46731190542357) (lf 125359358771296) (lf 46731190542357) (lf 46731190542357)) (lf 15906218125) (lf 7449731143) (lf 139105067180253)) (node (lf 88520954929301) (lf 34088551759894) (lf 123709622493385) (lf 3227973)) (node (lf 855771350710796430) (lf 864796144299262110) (lf 15504023779) (lf 116558433779736))))) (node (node (node (node (node (lf 286739) (lf 10201423896) (lf 286739) (lf 286739)) (lf 35736342749209) (lf 106115691421881) (lf 59380608049188)) (node (node (lf 110511187370117) (lf 116560312827956) (lf 110511187370117) (lf 110511187370117)) (lf 56628540137479) (lf 44535120453701) (lf 130307497500845)) (node (node (lf 46732801187861) (lf 126459138850916) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 16040730831) (lf 1139548161054703804)) (node (lf 88520954912905) (lf 105565532881048) (lf 977398781112287384) (lf 3342663))) (node (node (node (lf 4630814725) (lf 10469859356) (lf 4630814725) (lf 4630814725)) (lf 106113677910161) (lf 1613893) (lf 495453140528185382)) (node (node (lf 95118293082253) (lf 876598) (lf 95118293082253) (lf 95118293082253)) (lf 468400752277372936) (lf 8560262142083443769540) (lf 16040960209)) (node (lf 117110136348821) (lf 35737416572945) (lf 15101206735) (lf 3195139)) (node (lf 102815008792731) (lf 33539064504349) (lf 68725987057693) (lf 3195245))) (node (node (node (lf 2617434119) (lf 15771877406) (lf 2617434119) (lf 2617434119)) (lf 1351717) (lf 125907571875973) (lf 7047258153)) (node (node (lf 44533509529617) (lf 15033983072) (lf 44533509529617) (lf 44533509529617)) (lf 385069) (lf 1794255) (lf 2007267)) (node (lf 47832447000599) (lf 11879653521) (lf 745559) (lf 3162391)) (node (lf 103914654638235) (lf 106115557138605) (lf 121510330736797) (lf 3211649))) (node (node (node (lf 40133852209159) (lf 11274731560) (lf 40133852209159) (lf 40133852209159)) (lf 125905424130181) (lf 118211393167559) (lf 909419)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 14832738501) (lf 2023639)) (node (lf 963857191877664914) (lf 103915996881045) (lf 135254427492550) (lf 3211569)) (node (lf 3468132018089646800910) (lf 35738356211743) (lf 6510321697) (lf 15771762704)))) (node (node (node (node (lf 1597573) (lf 10469269532) (lf 1597573) (lf 1597573)) (lf 35736342732825) (lf 106115557171361) (lf 130307766132933)) (node (node (lf 110512261177481) (lf 126455917625396) (lf 110512261177481) (lf 110512261177481)) (lf 127004935774343) (lf 468414498119122952) (lf 1648378493627121710)) (node (node (lf 99516071190675) (lf 15435915366) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 1071971074416623758) (lf 16779231470)) (node (lf 119309428072601) (lf 4228358203) (lf 6241869851) (lf 3293515))) (node (node (node (lf 11074084997) (lf 92369580261406) (lf 11074084997) (lf 11074084997)) (lf 123705863938201) (lf 46734143692805) (lf 9076870068535266394278)) (node (node (lf 918820095555379332) (lf 109964048269376) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104447402149) (lf 8560262142083443769480) (lf 16040730801)) (node (lf 7822230220957885309074) (lf 11879702697) (lf 14027432137) (lf 3285391)) (node (lf 120407194820755) (lf 68723839311925) (lf 139103322218715) (lf 3342701))) (node (node (node (lf 10134560903) (lf 442403) (lf 10134560903) (lf 10134560903)) (lf 55528894308389) (lf 7822338331541218279556) (lf 128108608659657)) (node (node (lf 6493974569610265067656) (lf 1925315) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1433773) (lf 1053962173398220994) (lf 2023603)) (node (lf 47832447049751) (lf 12148170899) (lf 50583239688212) (lf 3244315)) (node (lf 121506840682645) (lf 139101174472877) (lf 8265136760400524181660) (lf 9663963152))) (node (node (node (lf 22541666230281) (lf 116559507521576) (lf 22541666230281) (lf 22541666230281)) (lf 125906229436549) (lf 118210990497927) (lf 2056427)) (node (node (lf 15944596496403) (lf 138552693194836) (lf 15944596496403) (lf 15944596496403)) (lf 11879686285) (lf 14832738445) (lf 16980598971)) (node (lf 1253401) (lf 9002839869819446395028) (lf 135254360244374) (lf 3277117)) (node (lf 105014166282395) (lf 106115691405471) (lf 123709890896033) (lf 10200834072)))) (node (node (node (node (lf 106662426886276) (lf 105563585773596) (lf 106662426886276) (lf 106662426886276)) (lf 35736342700049) (lf 869299194305118384) (lf 8707908163813707907236)) (node (node (lf 7379454313395251101828) (lf 12885426230) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 126455515504774) (lf 128106595147973) (lf 1958095)) (node (node (lf 117110136283283) (lf 16913358972) (lf 117110136283283) (lf 117110136283283)) (lf 12819226767) (lf 53331750395977) (lf 16510730430)) (node (lf 7969822190145161576596) (lf 12685107379) (lf 137453719216282) (lf 3277149))) (node (node (node (lf 11074183301) (lf 13087522846) (lf 11074183301) (lf 11074183301)) (lf 106113677861009) (lf 55531042021381) (lf 1908841)) (node (node (lf 9961593105864873598982) (lf 125357211287616) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 128104447385737) (lf 745551) (lf 130857723298000)) (node (lf 17044108140563) (lf 106114751766697) (lf 15101206729) (lf 3178761)) (node (lf 981886983952629915) (lf 95509714830349899919622172) (lf 139103053766813) (lf 3260783))) (node (node (node (lf 13355835527) (lf 14227767331) (lf 13355835527) (lf 13355835527)) (lf 88253503491431971867082756) (lf 56630151028807) (lf 128108608430249)) (node (node (lf 7674638256168252850312) (lf 123158724870216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1925295) (lf 6241755205) (lf 1126035163149254834)) (node (lf 87421443301523) (lf 33538661720085) (lf 1098999269854716100) (lf 3309861)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 9298167940976408625308) (lf 105562780467216))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1026919682631049348) (lf 127007486173319) (lf 13429788191944845393964)) (node (node (lf 46732801122323) (lf 14362173526) (lf 46732801122323) (lf 46732801122323)) (lf 15906218149) (lf 5436465223) (lf 8389501021)) (node (lf 13745371906056) (lf 4161200166) (lf 123709622509769) (lf 3277119)) (node (lf 855771900802187414) (lf 12953575583) (lf 123709823778976) (lf 105563317338136)))) (node (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (lf 106113677910173) (lf 869298094524989600) (lf 1892455)) (node (node (lf 9887797121271134814221) (lf 14362001462) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 26940786663433) (lf 119311039013061) (lf 16040911023)) (node (lf 117108257235077) (lf 1450033) (lf 12396576851988690042896) (lf 794689)) (node (lf 32437673631771) (lf 12819325083) (lf 53332555767885) (lf 3277151))) (node (node (node (lf 1105927) (lf 123155906297886) (lf 1105927) (lf 1105927)) (lf 7084274890716363292816) (lf 117111747322053) (lf 7047274569)) (node (node (lf 96217938927759) (lf 138551351017536) (lf 96217938927759) (lf 96217938927759)) (lf 8560081976655523119240) (lf 1679555) (lf 130857454665904)) (node (lf 30238650343447) (lf 12953460909) (lf 8265082710607389065360) (lf 3260687)) (node (lf 33537050976269) (lf 139101174472891) (lf 139103322218701) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 15435874339) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 95119098552453) (lf 56630687883271) (lf 15638012073)) (node (node (lf 188435) (lf 15772221512) (lf 188435) (lf 188435)) (lf 4094042157) (lf 14027432133) (lf 16443547861)) (node (lf 118207768879239) (lf 32988905898004) (lf 1098999269653250196) (lf 3260715)) (node (lf 1302559) (lf 9298010295745849426076) (lf 12913148743045081579550) (lf 117657408552976))) (node (node (node (lf 110511187370119) (lf 12080037940) (lf 110511187370119) (lf 110511187370119)) (lf 30239321546759) (lf 8486430125394151096454) (lf 16980484301)) (node (node (lf 29138736029701) (lf 126458870415456) (lf 29138736029701) (lf 29138736029701)) (lf 8707709976289488437388) (lf 5302181903) (lf 139105067180221)) (node (lf 88520954929289) (lf 106115288703145) (lf 123709622493337) (lf 3260741)) (node (lf 1318945) (lf 1581121) (lf 1053968771944571074) (lf 117657945423896))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15771828248) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 53328528793625) (lf 106115691421857) (lf 57181383196708)) (node (node (lf 110512261111941) (lf 117659824472116) (lf 110512261111941) (lf 110512261111941)) (lf 88858040197222780681601030) (lf 40136939708425) (lf 139104127393965)) (node (node (lf 46732801122309) (lf 15301697636) (lf 46732801122309) (lf 46732801122309)) (lf 7449468967) (lf 16040714439) (lf 1139548161054572732)) (node (lf 101715631349909) (lf 101716906541208) (lf 1008925627905540248) (lf 3162443))) (node (node (node (lf 2508919334607006007301) (lf 15771861020) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 123705863954577) (lf 46734412161093) (lf 60480052314150)) (node (node (lf 112710479126669) (lf 1925174) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277356552) (lf 7969930299079227113608) (lf 16040960177)) (node (lf 117110136283269) (lf 11215908654132681342992) (lf 123709085573265) (lf 3227907)) (node (lf 120407194837147) (lf 68723570860085) (lf 68725718556701) (lf 3244397))) (node (node (node (lf 4764917767) (lf 138549069316126) (lf 4764917767) (lf 4764917767)) (lf 29140078370853) (lf 125908377247941) (lf 57731139051561)) (node (node (lf 2951623176328392572936) (lf 15302418532) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 483373) (lf 1925327) (lf 2007219)) (node (lf 30238650327059) (lf 12953460881) (lf 712723) (lf 3211543)) (node (lf 103914386186389) (lf 106115557138589) (lf 139103053717661) (lf 83572547584016))) (node (node (node (lf 40134925950983) (lf 105564391079976) (lf 40134925950983) (lf 40134925950983)) (lf 99517413499013) (lf 127007486189767) (lf 1941739)) (node (node (lf 12013723795) (lf 126458065109076) (lf 12013723795) (lf 12013723795)) (lf 7315234829) (lf 15906480325) (lf 16577781975)) (node (lf 963853893275631750) (lf 6936804533563976614036) (lf 118761685827734) (lf 3244337)) (node (lf 3468267126628559273998) (lf 34638576148511) (lf 436900847076114464) (lf 138548129792016)))) (node (node (node (node (lf 1204359) (lf 92369446043676) (lf 1204359) (lf 1204359)) (lf 53328528777241) (lf 106115557105825) (lf 128108474179749)) (node (node (lf 110512261243017) (lf 12080472116) (lf 110512261243017) (lf 110512261243017)) (lf 127005338427527) (lf 468418346611163144) (lf 1958119)) (node (node (lf 117108257235091) (lf 15772467302) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 1712209) (lf 137455464202430)) (node (lf 119309428007049) (lf 4228341787) (lf 6376087579) (lf 3342667))) (node (node (node (lf 13221568645) (lf 98966650126366) (lf 13221568645) (lf 13221568645)) (lf 106113677893777) (lf 55530236715013) (lf 9076843046387410583718)) (node (node (lf 918828891648401540) (lf 116561118134336) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318121808009) (lf 8560262142083443753096) (lf 15906709713)) (node (lf 7822230218758660702340) (lf 106114751783057) (lf 15101206733) (lf 3293443)) (node (lf 120409073901723) (lf 33538661785629) (lf 123709890977949) (lf 3162479))) (node (node (node (lf 11208302727) (lf 12885426211) (lf 11208302727) (lf 11208302727)) (lf 55528088969221) (lf 8412634141899923931268) (lf 128108608659625)) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1532077) (lf 1679437) (lf 2056419)) (node (lf 47832446984199) (lf 12550824083) (lf 121510599237829) (lf 3277083)) (node (lf 121508719730837) (lf 139101174472861) (lf 9298167940976811344028) (lf 92368640737296))) (node (node (node (lf 40133852274697) (lf 117659019165736) (lf 40133852274697) (lf 40133852274697)) (lf 810742502202318980) (lf 127007083520135) (lf 1941613)) (node (node (lf 29138736029715) (lf 123159664394326) (lf 29138736029715) (lf 29138736029715)) (lf 15906250925) (lf 15906480269) (lf 2056411)) (node (lf 18143619768341) (lf 9002857884217955877012) (lf 123709622509781) (lf 3326269)) (node (lf 105014166282391) (lf 12953575611) (lf 123709622460577) (lf 92369177608216)))) (node (node (node (node (lf 1089541) (lf 13087506460) (lf 1089541) (lf 1089541)) (lf 53328528744465) (lf 869299194305118368) (lf 9003056068993060733092)) (node (node (lf 7379454317793297612932) (lf 1597494) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1384489) (lf 110514274869385) (lf 1958063)) (node (lf 99516339658901) (lf 16040583343) (lf 44535388905489) (lf 137455464202430)) (node (lf 7969822186296669536392) (lf 12685107355) (lf 1810525) (lf 3162463))) (node (node (node (lf 13221666949) (lf 109961766567966) (lf 13221666949) (lf 13221666949)) (lf 123705863905425) (lf 11953868503918762827780) (lf 7047274597)) (node (node (lf 87420906365063) (lf 126456722931776) (lf 87420906365063) (lf 87420906365063)) (lf 128105521160329) (lf 876635) (lf 130857723297968)) (node (lf 30238247673875) (lf 97318390276241) (lf 123709085524113) (lf 3195149)) (node (lf 981886983818403986) (lf 95509714830349899516968988) (lf 123709890928845) (lf 3285391))) (node (node (node (lf 11208417415) (lf 14362001443) (lf 11208417415) (lf 11208417415)) (lf 88255274378863047984037892) (lf 56630687899719) (lf 15638241481)) (node (node (lf 7674638256168252833928) (lf 125357748158536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128655344124076) (lf 7315497029) (lf 16980549861)) (node (lf 118207768879251) (lf 4026966052) (lf 990910679573102740) (lf 3309863)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 53332690034719) (lf 13087408144))) (node (node (node (lf 92918464454791) (lf 11275165736) (lf 92918464454791) (lf 92918464454791)) (lf 1368103) (lf 127008023044231) (lf 16980484325)) (node (node (lf 15944596496389) (lf 15772336214) (lf 15944596496389) (lf 15944596496389)) (lf 12684992653) (lf 7449747535) (lf 8389369917)) (node (lf 17593863946248) (lf 4161200150) (lf 123709622509721) (lf 3350935)) (node (lf 855771900802187406) (lf 12819325087) (lf 123709555343520) (lf 13087473688)))) (node (node (node (node (lf 1409392645) (lf 123155772080156) (lf 1409392645) (lf 1409392645)) (lf 123705863954589) (lf 1614019) (lf 60480119693382)) (node (node (lf 9887797121271134789636) (lf 15033172022) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26940786647049) (lf 128107668906181) (lf 131407143362735)) (node (lf 117110136316053) (lf 26941189333009) (lf 12396644407632502292496) (lf 211114554818624)) (node (lf 10404369013426366930962) (lf 16845856923) (lf 68725987057749) (lf 3318163))) (node (node (node (lf 1543577607) (lf 125354929586206) (lf 1543577607) (lf 1543577607)) (lf 8264866511433774596240) (lf 125907840344261) (lf 7047274537)) (node (node (lf 113810124972175) (lf 13423370312) (lf 113810124972175) (lf 113810124972175)) (lf 8560118005452542083208) (lf 1794253) (lf 129757943038128)) (node (lf 47830836387863) (lf 11879686289) (lf 712789) (lf 3326223)) (node (lf 51129237020685) (lf 103916399665309) (lf 123709890863261) (lf 3187075))) (node (node (node (lf 1122313) (lf 1925155) (lf 1122313) (lf 1122313)) (lf 125905692598437) (lf 12027664488512367419398) (lf 1049465172316979368)) (node (node (lf 10134659219) (lf 138551887888456) (lf 10134659219) (lf 10134659219)) (lf 7315267629) (lf 14832771277) (lf 16443547829)) (node (lf 118208171532435) (lf 32988905898004) (lf 1761367) (lf 3309867)) (node (lf 34636831121431) (lf 1564735) (lf 1843297) (lf 123154966773776))) (node (node (node (lf 110512261111943) (lf 105565196386356) (lf 110512261111943) (lf 110512261111943)) (lf 56628540153895) (lf 8486466154191170060422) (lf 16980484269)) (node (node (lf 46730922074117) (lf 15033262176) (lf 46730922074117) (lf 46730922074117)) (lf 3288719399) (lf 7449862223) (lf 139104664527069)) (node (lf 101715631349911) (lf 106115288703129) (lf 119311307448473) (lf 3342661)) (node (lf 18144022470681) (lf 4362592305) (lf 1876069) (lf 123155503644696))))) (node (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (lf 53328528793617) (lf 106115691389089) (lf 486445941139210276)) (node (node (lf 92919001391241) (lf 123157382692916) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196615) (lf 44535120437257) (lf 9298226494919463764140)) (node (node (lf 83418980732527781374738436) (lf 15772450916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449600047) (lf 13893165199) (lf 1139548160517701820)) (node (lf 119307817394325) (lf 105565532782744) (lf 1008925627771322520) (lf 3195211))) (node (node (node (lf 9463472261) (lf 138548935098396) (lf 9463472261) (lf 9463472261)) (lf 123708011454623) (lf 55530505183301) (lf 131407277777095)) (node (node (lf 112711552868493) (lf 16912449590) (lf 112711552868493) (lf 112711552868493)) (lf 97318121824421) (lf 8560226109437932765320) (lf 16040927441)) (node (lf 6641530511650192507012) (lf 106114751783081) (lf 14027448465) (lf 3252619)) (node (lf 120407060603027) (lf 35738221977645) (lf 105181121517887267174711324) (lf 3260781))) (node (node (node (lf 4765048839) (lf 11274616867) (lf 4765048839) (lf 4765048839)) (lf 55528357437477) (lf 117111747289221) (lf 7047028777)) (node (node (lf 114910844559501) (lf 15436636262) (lf 114910844559501) (lf 114910844559501)) (lf 385059) (lf 1794243) (lf 2056439)) (node (lf 47832446984211) (lf 7084346957107568115856) (lf 1744981) (lf 3227927)) (node (lf 103914386186381) (lf 139101174472885) (lf 139103053652125) (lf 85771570872336))) (node (node (node (lf 22541666164741) (lf 13087604776) (lf 22541666164741) (lf 22541666164741)) (lf 125906229502117) (lf 113812943986823) (lf 1958123)) (node (node (lf 801725406134829203) (lf 14227955796) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879686309) (lf 13758931085) (lf 2072827)) (node (lf 963857191877664902) (lf 9002857885867424759972) (lf 135254427492502) (lf 3260721)) (node (lf 88521357615255) (lf 34638307647519) (lf 123709890961617) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 98966515908636) (lf 1597575) (lf 1597575)) (lf 35736342732817) (lf 106115288670369) (lf 9003074085041039229124)) (node (node (lf 6198790635083801870468) (lf 15772057652) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 95668787273862) (lf 468418346611146760) (lf 16040911055)) (node (node (lf 99516339626131) (lf 138553901154406) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 53331750412361) (lf 16779231422)) (node (lf 6789122479188201341064) (lf 34088887476250) (lf 16846135515) (lf 3178833))) (node (node (node (lf 11074117765) (lf 10603642910) (lf 11074117765) (lf 11074117765)) (lf 123705863938193) (lf 55531042086981) (lf 9076870068535266164902)) (node (node (lf 918828892453707908) (lf 117660629778496) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716168319113) (lf 647245) (lf 15906709681)) (node (lf 7822230220957885309060) (lf 12953460911) (lf 123709085556881) (lf 3326211)) (node (lf 837756402579759250) (lf 68723570810925) (lf 139103053766869) (lf 3211631))) (node (node (node (lf 13355786375) (lf 1597475) (lf 13355786375) (lf 13355786375)) (lf 55528894341157) (lf 8412670172895966150788) (lf 15638257865)) (node (node (lf 7674638247921714299016) (lf 116561655005256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1925293) (lf 5436448837) (lf 2056371)) (node (lf 84023517438318590189256710) (lf 102266662445202) (lf 121510599237781) (lf 3178789)) (node (lf 6936696433977169445004) (lf 103915996946589) (lf 9298167940976811278492) (lf 98965710602256))) (node (node (node (lf 40134926016521) (lf 123156577386536) (lf 40134926016521) (lf 40134926016521)) (lf 1026915284316102788) (lf 127008023109831) (lf 68726792429645)) (node (node (lf 46730922074131) (lf 125358687682646) (lf 46730922074131) (lf 46730922074131)) (lf 12684992677) (lf 8707854109071898083468) (lf 2056379)) (node (lf 18143619768329) (lf 9002857885867424645268) (lf 119311441764553) (lf 3211583)) (node (lf 105014031999119) (lf 106115691307167) (lf 123709823844560) (lf 98966247473176)))) (node (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (lf 53330676293657) (lf 869299194305052832) (lf 9003074083391570215076)) (node (node (lf 1155085) (lf 13422362678) (lf 1155085) (lf 1155085)) (lf 26940786663461) (lf 119311039013063) (lf 16040714415)) (node (lf 117108525703317) (lf 16040452239) (lf 53331750395921) (lf 1024097)) (node (lf 7969822190145161576584) (lf 16845873339) (lf 53332555817045) (lf 3211615))) (node (node (node (lf 13221798021) (lf 116558836432926) (lf 13221798021) (lf 13221798021)) (lf 123708011454617) (lf 11953940561512800755716) (lf 57731273498697)) (node (node (lf 96216999387271) (lf 12885778496) (lf 96216999387271) (lf 96216999387271)) (lf 6789194545579406164104) (lf 1486246157188972620) (lf 1071986469257216176)) (node (lf 47830433718291) (lf 11879686313) (lf 14027399313) (lf 3244301)) (node (lf 981886983952621714) (lf 106115557187765) (lf 139103322218709) (lf 3309935))) (node (node (node (lf 13355901063) (lf 15033172003) (lf 13355901063) (lf 13355901063)) (lf 88255274414894044026257412) (lf 56629748359175) (lf 15638241449)) (node (node (lf 1543675923) (lf 126457259802696) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 7315628109) (lf 16980549845)) (node (lf 87421443301511) (lf 4026966036) (lf 1098999269854716052) (lf 3162411)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 53332690001951) (lf 109960827043856))) (node (node (node (lf 110510650499207) (lf 15771959336) (lf 110510650499207) (lf 110510650499207)) (lf 30239724216359) (lf 8486466157489772093634) (lf 15906676941)) (node (node (lf 29139004497941) (lf 138552827412566) (lf 29139004497941) (lf 29139004497941)) (lf 15906349229) (lf 6375989319) (lf 68726792364093)) (node (lf 17593863929864) (lf 3691298838) (lf 119311441666201) (lf 3178821)) (node (lf 855771900802154638) (lf 12819226783) (lf 1013430876934635680) (lf 109961363914776)))) (node (node (node (node (lf 2483200005) (lf 125354795368476) (lf 2483200005) (lf 2483200005)) (lf 106113677910169) (lf 1630403) (lf 60480119693350)) (node (node (lf 86321394720901) (lf 15301640246) (lf 86321394720901) (lf 86321394720901)) (lf 468400752277372964) (lf 119310502109321) (lf 16040714415)) (node (lf 99516339626117) (lf 26941055115281) (lf 123709085573321) (lf 3162371)) (node (lf 10404369013426501148690) (lf 9224227824150620029082) (lf 53332555767837) (lf 3342687))) (node (node (node (lf 2617319431) (lf 126454441230366) (lf 2617319431) (lf 2617319431)) (lf 303139) (lf 125908377215173) (lf 57731273269289)) (node (node (lf 927837191354318991) (lf 14228676692) (lf 927837191354318991) (lf 927837191354318991)) (lf 8560118009301034123400) (lf 1925325) (lf 2023669)) (node (lf 30238247673863) (lf 106114751733905) (lf 745557) (lf 3178773)) (node (lf 3394471143134332141580) (lf 139100906021045) (lf 139103322218653) (lf 3219847))) (node (node (node (lf 22541129293831) (lf 16912449571) (lf 22541129293831) (lf 22541129293831)) (lf 99517145063557) (lf 12027736546106405347334) (lf 1925227)) (node (node (lf 10403094675) (lf 117661971955796) (lf 10403094675) (lf 10403094675)) (lf 4094009381) (lf 15906513101) (lf 16443416757)) (node (lf 118208171532423) (lf 103915996995749) (lf 6376054807) (lf 3326251)) (node (lf 52228882882575) (lf 35738356244535) (lf 6510338129) (lf 126453501706256))) (node (node (node (lf 110510650499205) (lf 13087703092) (lf 110510650499205) (lf 110510650499205)) (lf 56627600613383) (lf 8486466157489704943750) (lf 15906480301)) (node (node (lf 46732801155093) (lf 15772418144) (lf 46732801155093) (lf 46732801155093)) (lf 4228259887) (lf 6375989263) (lf 139104127525053)) (node (lf 119307817394327) (lf 101716973658265) (lf 123709622395033) (lf 3162439)) (node (lf 53328528793629) (lf 4362575905) (lf 59930162274341) (lf 125354526933016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd961b286c506dd 0xb5248ac11f04be 0x2b248bc3ed07e2 0x1b04383491989ce) (w 0x175c2b047078e12 0x246e07f83568e13 0xf1448ec37d06d1 0x24863718562923f)) (q (w 0x5c2491c4550ac1 0x1b0c30c492581fe 0x50c0b846138c26 0x2bc05c80ce8c33) (w 0xd422640b98996 0x1c042a985570cea 0x6ba493c6d70dd2 0x155a06fc1c101be))) (q (q (w 0x52c1ba41c18dae 0x1b5c37387009253 0x24b637185669257 0x118c2b2492f82b2) (w 0x49422085589263 0x24d607b83569267 0x4f438449378752 0x224433a88888e13)) (q (w 0x23ac33a88e29273 0x24f636387009277 0x240445d82271089 0x25061108196927f) (w 0x250e1bf837d10c9 0x25161f583ef05a9 0x155a4a3c6e70e09 0x1a5418c4949823a)))) (q (q (q (w 0x25363df87869297 0x1e4e3c987b50f4d 0x21ba3d3c5330bdd 0x251a4a7c86b0af6) (w 0x1b644a34951878e 0x1c124aac3c712a7 0x23824abc6e707a2 0x233a4acc8d30afa)) (q (w 0x25664ac857f0af6 0x23b24adc92d1109 0x23424aec8d30aee 0x25764ae85750afe) (w 0x1c3a4afc46b00b5 0x19d4307496187e6 0x22ac2be88ac92c7 0x259e32c860e92cb))) (q (q (w 0x1fca4b4c4690c59 0x25ae4a187ed06f6 0x1c0a4b6c43b0aa5 0x1b7c4a4496f8dce) (w 0x25c623585649293 0x23e2395c72b0e75 0x96416a473b8c6a 0x25d6365836892e7)) (q (w 0x245a4bbc33305a9 0x10ec2aa497991d2 0x25f61a0841a92f7 0x1c0a4bfc6750e0d) (w 0x22424c0c6c50d9e 0x21824c1c8eb023a 0x250e4a1887d0702 0x261636c86d71105))))) (q (q (q (q (w 0x12dc3ae879d0f15 0x1a5416a49878592 0xeec1e586671313 0xda24c5c7030d6a) (w 0x104a4c6c1130696 0x11ac009498f8682 0x264e12c83649323 0x1c124cac6d70e09)) (q (w 0x10624cbc6d9078e 0x1d7a4ccc21f07e6 0x104a3afc2c90e62 0x1b64382499b922e) (w 0x1bac16a499d87a6 0x21b41bf8884933f 0x1d1e3dd87469343 0x12aa4d1c5c50381))) (q (q (w 0xb524d2c4a909b6 0x19ec38349a785ce 0x1b9c4ce49a98b8e 0x21f24d6c5c51357) (w 0x26424d7c887046e 0x8dc4574991883e 0x8a445849b191da 0x19b438349b38456)) (q (w 0x26de2db85f0936b 0x19d435949b98442 0x26f637485929377 0xb224dfc5bb0bdd) (w 0x16dc4a3475d8eba 0x8842fa49c18dae 0x27162c885f09387 0x271e329828b057d)))) (q (q (q (w 0x164a4e4c5bf1339 0xcdc35e49cb834e 0x4540cc49cd8cfa 0x20cc00949cf8452) (w 0x196c1a082be9067 0x25ee2e1897a93a3 0x1eba4e9c43f0c29 0x1c2a4eac4b7129a)) (q (w 0x1bc3e249d78dce 0x27663dd87248f8b 0xb524edc0050eb2 0x1e224eec3bf07a2) (w 0x276625b800513b2 0x164a4b9c97306d5 0xb524efc1a50b66 0x1cba1e0c3c107aa))) (q (q (w 0xd2c07343d58e62 0x1cc6125829e8e5f 0x22aa4f0c6e90da5 0x105a4f1c8b30852) (w 0x19fc26549e58742 0x107c35d86b50a02 0x1aec17686b293cf 0x27ae359868713d3)) (q (w 0x5d24f6c6ef05a9 0xf244a249ef827a 0x27c610d841b0832 0x124f9c0f9101d) (w 0x104a392c7270e4a 0x1a1a393c30f0612 0x27d635a86bb09be 0x5d24fbc6450915)))))) (q (q (q (q (q (w 0x1c44fb49f980d6 0x2204214888893ef 0x27f6098817093f7 0x27fe44f8429112d) (w 0xd62500c28905a9 0x276c1644a0381fe 0x1bbc1a686d293b7 0x1d663ac82c8869b)) (q (w 0x5da502c0710915 0x1e2425b4a0783f6 0x28261db82d48f13 0x204c1e783bd05a9) (w 0xe5c4b943bd9172 0x164a1e7c66b0d9e 0x282e3768973834a 0xda2506c0f9102d))) (q (q (w 0x3fc4f94a0f85de 0x1c403687cc93e7 0x284e34086109423 0x204a50ac13b06f1) (w 0x1250bc217041a 0x27b238fc7210e3e 0x8fc50147218cd6 0x286603587da93db)) (q (w 0x104250dc13f02e9 0x8144f74a1d8446 0x287e1f1837893df 0x20ba510c6e70e19) (w 0x112430a4a23827a 0xbdc1cb83d8944b 0x28a607d8176944f 0x28ae12586450541)))) (q (q (q (w 0x1c52516c07111a1 0x17142ab4a2f87ea 0x28ce0d281d29463 0x176c25b894d0f2d) (w 0x28be3778a2e929b 0x1ad2504c3c31411 0x282251ac6bb09be 0x28de20c8415065a)) (q (w 0xbea51cc0f91021 0xb5251dc33b0d42 0xb9c1b24a3d8d36 0x1ac3eb4a3f8836) (w 0x244c5044a4180e2 0xf2416a4a43878e 0x9bc1b343b98772 0x106a522c2cd0692))) (q (q (w 0xcbc20c4a478462 0x16ec29485f69493 0x106c19d89449497 0x148c2fa4a4d882a) (w 0x25141848418949f 0x2512528c3c31412 0x294e20a841b0672 0x251419680bb0631)) (q (w 0x294c1e18a0914a2 0x2956367836894a3 0x34a52bc1a3073d 0x159a52cc2390672) (w 0xac1b24a5b8ada 0x18f446b4a5d8052 0x1541474a5f8c8e 0x1c0a531c30f14c3))))) (q (q (q (q (w 0x1c0c4894a658cea 0x29a6074836494cf 0x106c4d3c30b134d 0xdbe1b4836f0692) (w 0x1562535c2370831 0x1b343864a6d823a 0x29c6370863114df 0x29ce36186d106cd)) (q (w 0x29d636186d106d5 0x1c32536c6df14d9 0x14cc35d4a77861a 0xf540024a798caa) (w 0x106418a86b887ab 0x1bc2474a7b865e 0x29fe05a80d294fb 0xdaa540c2d107b1))) (q (q (w 0xdaa541c6dd04d6 0x1c0b44a0f941e 0x11543104a858012 0x2a26390870c950f) (w 0x1564545c43f04dd 0x193c2554a8d86d6 0x340b14a8f8a66 0x251420c416382ce)) (q (w 0x4a2548c22702cf 0x155a549c00d000e 0xc343904a958b6e 0xf2c1dd82d4952f) (w 0xb2c16883da9533 0x2a6e2fc862887b7 0x2a3a54ec02d0ab1 0x1a543904a9f88da)))) (q (q (q (w 0x1c3a550c7130e1e 0x52c4534aa387ba 0xcec20d4aa5908a 0x1b3430b4aa78786) (w 0xb541fa870e9553 0x19943814aab8e42 0x10541b4836f0d9e 0x1b1c389436f878e)) (q (w 0x52c45047118e22 0x10a44844713907e 0xd2c0b44aad91ba 0xbc178826e82d3) (w 0x24660188918955f 0x11da23fc41f08fd 0x107c23d4477883e 0x17ee21085fa88f7))) (q (q (w 0x113a23cc41f08f1 0x1074225444f883a 0x113620e844c8897 0x11f2498c5731261) (w 0x1994343447d883e 0x289e37d8a268d0f 0x247a558c57114d9 0x19843394115822a)) (q (w 0x19c633086708ce7 0x94a142c2410509 0x198c3454253847e 0x95611f82548d17) (w 0x255a12bc23f04ad 0xdf44e7491f8db2 0x271e03e89c692af 0x284a4e7c6db13a5))))))) (q (q (q (q (q (q (w 0x1b6c51249d38daa 0x289631b8a869427 0x279a559c14b143d 0x1b041e742cf859e) (w 0x279e0a18892879f 0x249a529c22314a5 0x88c5284927898e 0x2e600780b894a3)) (q (w 0x12396c72d0009 0x1ca400247238e46 0x1ca63ab82c8800b 0x12da164c75b0591) (w 0x1e1c25b47578f0a 0x1e163c584b68eb7 0x1d0a25bc78d096d 0x1ef43bf47438f7a))) (q (q (w 0x1e1e3de87948eff 0x1ca23c5c7bd0f59 0x1ef43ab47298f7a 0x1cd63df87348eaf) (w 0x1c8a3c6c7bf0f45 0x1efc3ad47238f7e 0x1d463dd87508eb7 0x1eca3bcc7bb0ef1)) (q (w 0x1ed43bd47958f6a 0x1d9e3da87668ef7 0xb22002c7b50009 0x1e7439642c98f6a) (w 0x1e163ce87848e5b 0x1db239ec7750e79 0x1dd43b4476d8eea 0x1dd646580128ed3)))) (q (q (q (w 0x4a260c4c10025 0x213c009441d883a 0x1e8e46480128f3b 0x4a20fc41f0025) (w 0x12ec00944218842 0x131e26380128977 0x4a3d6c8670025 0x22f400947b3918a)) (q (w 0x1eee45f80128f6b 0x4a3dec8a90025 0x230400947bf919a 0x219e44a8012909f) (w 0x4a44ac8c70025 0x230c00947f58fea 0x21fe43f80129153 0x4a3eac7d50025))) (q (q (w 0x442654013902a 0x2e00584ca8023 0x249a007c00f0995 0x1c05c44cb897a) (w 0x205612583588173 0x181a45ec3e31251 0x92c1aa48bf8496 0x230e36b8a949183)) (q (w 0x209a462c07b153d 0x2352463c3a90756 0x12b2464c6470c86 0x232e2998655087e) (w 0xdac507802b04dd 0x14cc22184ac919b 0x14b435949278caa 0xbdc3824a958cee))))) (q (q (q (q (w 0x283c1ec8368953f 0xdaa55ac6cf0dde 0x12aa55bc2610696 0x261a55cc5330cb6) (w 0x181433082dd09aa 0x11544454abb8c06 0x1a3435a4abd9102 0xc541fc4abf8ca2)) (q (w 0x2b0637389d70e1e 0x20d2561c25f06d5 0x233a562c83d0c82 0x2ad2563c8e30c82) (w 0x148c2f74ab58d82 0x220432088889593 0x242432088dc9597 0x2b3e2118600959b))) (q (q (w 0x18ac33c82890e41 0x1b843468abf0e1a 0x2a5a568c6570bf2 0x1054387871105d2) (w 0x2a5e37183f30832 0x156a569c3f10831 0xc4c0654ad58846 0xcc1b34ad78616)) (q (w 0x2916522834915b3 0x276256dcaaf03b1 0x152a56ec5410a7e 0x3e40bb4adf81f2) (w 0x1c14176899e95c3 0x9fc4ed42ed8e0e 0x1b9c387427984f2 0x267e09d837484ff)))) (q (q (q (w 0x29161a48a4506d1 0x2b8e19c832d05a9 0x2abc152805d01a9 0x1c92572c2950486) (w 0x9f430f4ae7826a 0x2bae344870a95d3 0x2bb6120823f053d 0x39a4efc6e913bd)) (q (w 0x43c0d0834b02ba 0x54400287488343 0x1f44116881095df 0x2bce234863095e3) (w 0x3f4077813f07a9 0x5c257ac17702ea 0xf5257bc13501de 0x2bdc57a806700c2))) (q (q (w 0x2be609a837495eb 0x20ba57dc6e304fd 0x4ec0b84afd87e6 0x2c06375870495ff) (w 0x2bea581c0b50839 0x143a04b0587e6 0x2c2627380ae960f 0x1804301824d0869)) (q (w 0x2c3601b844c9617 0x1b3c2b784e506da 0x1c1438385570ab6 0x2c3e36c85c50246) (w 0x2c4609a80eb02e1 0x1882586c4e51619 0x118c4904b1384fa 0x2c5e2e0896c962b)))))) (q (q (q (q (q (w 0x1ef258cc0eb0e59 0x2c6e005800f0022 0x8fc1bb816f0541 0x10a4247416f8482) (w 0xdda58fc071163b 0x1fc06a4b2184f6 0x1dc53f409f813e 0x2c961f984169647)) (q (w 0x92593c20d1021 0x93403380fd0866 0x18409c8174804b 0x8fc30188589653) (w 0x2b9e09f8ae69657 0x25c2596c07102e9 0x3bc3924b2f82be 0x2d43df4b3181fa))) (q (q (w 0xfa416487729667 0x187448747738716 0x113259ac45108d2 0x7642ad84e70062) (w 0x155a59bc6df0246 0x2cee0918b398ade 0x2cf636f88131156 0x1efa499c6df1265)) (q (w 0x68429b809f1646 0x2cfe33e896e9647 0x2bea5a0c13913b1 0x2d0e4b7867d122e) (w 0xa825a2c38706c9 0x2d1e03081750086 0x1f925a4c67d122d 0x85441388451646)))) (q (q (q (w 0x2c8e0fd820d040a 0x1d8a5a5c21b1649 0x134419286730f1a 0x1e843394b4d85ba) (w 0x19c1504b4f8eae 0x2d3e3308b4e96a3 0x2d4e1e38b0f106d 0x2d5633e8945082d)) (q (w 0x2d5e33283c716a6 0x1d825acc2dd169d 0x181a5adc3250e52 0x1d5c3c74b5d8042) (w 0x1b9423485628eaf 0x2d7e16e86728f1f 0x8421a83d50ef9 0x2d8e2b7856696c3))) (q (q (w 0x2d96372868d13ad 0xa6c1bb4b679142 0x5da5b5c17516d3 0x19c3038b6d8042) (w 0x4d409f8723049a 0x1c7c3b0832496df 0x2dce4528b4296e3 0x1a243468ae91169)) (q (w 0x2a825bac6e313ae 0x4c45b54b778786 0xf0c5924b7996c6 0x21141f982231542) (w 0x14640ba87e50276 0x229c5bc88dd00e2 0x25325bcc6e30636 0x2c94417494d9682))))) (q (q (q (q (w 0xde25bdc3c51683 0xdca5bec2ff05fa 0x8fc1504b7f85fe 0x10bc3004b818482) (w 0x88c5924b838cde 0x2c1e5838108970b 0x18825b3cb67114d 0x3bc5778045808a)) (q (w 0xa7414b817702ea 0x26c5b380250c06 0x15040308150804b 0x9407c817102ee) (w 0x2d7c3b087430e6a 0x176a012c7630f1a 0x1e1c01284af0962 0xbf430f40258ec2))) (q (q (w 0x94192809b8602 0x4fc5b5402596ce 0x1cd619287630e46 0x1d0e388868d121d) (w 0x2dd445d4b8795f6 0x19c07e817696eb 0xbfc17e83729713 0x2bdc5c487351717)) (q (w 0xb643014025804a 0x2c144144b8d85ba 0x2e34012885f109a 0x1d8c2a08722804b) (w 0x10bc56e4b8f864a 0x187c5b34b918a96 0x2e3c5c9c30105fa 0xd925c7cb291712)))) (q (q (q (w 0x4ec5b54b959486 0xb0c16c8aba972f 0xb0e5cb8b8f058a 0x2aee36c83c71685) (w 0x2d0e42e885f109a 0x187c5af82970c05 0x26c2ed868b0962 0x2e6627e861c971f)) (q (w 0x2e765c78b9b89ee 0x1d843c687870f16 0x1e1e04d83250ec6 0x1e6c3b38b8b0649) (w 0x2d7c5b747678bb6 0xc943b1878d16d6 0x1d9e3b38b8b0962 0x181c0bb848d16c1))) (q (q (w 0x4d4391824d00ce 0x1e345b58b5f027e 0x13dc5c583250ec6 0x1e1c5b38767095e) (w 0x1c421a47679686 0x2db60338b6c8f0f 0x960128b8d0ecd 0x5dc0ba80d707a9)) (q (w 0x1e1a3b3c29d049a 0x1d9c30382a116da 0x1de43b4832505fa 0x1e1e5a78789096e) (w 0x1c943b28b930649 0x9340bb817501ae 0xf144134b6d853a 0x188c5b34b6f878e)))))))) (q (q (q (q (q (q (q (w 0x1dfc3c5845d0d16 0xa6c5c983250ec2 0x1d86594817500e2 0x1d8c39184310c09) (w 0x1d840998b93064a 0x2d0c594878716da 0xb0c5cb8b8d1146 0x178401285d50bb2)) (q (w 0x1c6c38b8b430bbe 0xb0e0218044804b 0x1e343ca87991739 0x5443a287490e8e) (w 0x5d40bb80d70586 0x274062415196ce 0x176c05984b10863 0x12bc27f84308e8b))) (q (q (w 0x1e7c39b87390e8a 0x2e2407c8af50e4a 0x5d409a813f02ee 0x2cc062443180d6) (w 0x1e6c391872b003a 0xf745c3472b8f2e 0x2e3c06281bb071e 0x1e943d887590166)) (q (w 0xc7c3928b070e72 0x1cac2ed858d096a 0x1cf43d541bb863a 0x181c06286730166) (w 0x6ec1268021003a 0xc7c39585db0962 0x2d7c30040b3863a 0x2d8400e87250f4a)))) (q (q (q (w 0x13dc27f848d018a 0x4d421880b3095e 0x5440ba8177027e 0xc7c0358b4306a2) (w 0x136430040b3863a 0x4cc4a6842f018a 0x1ac0ba8b8903be 0x2c1c04c894c82a3)) (q (w 0x77c09980c5003a 0x544594817502ee 0x1ac5a183511146 0x4ec0ba401d8166) (w 0x17542ec801d0133 0x177c012806b0166 0x7638b871b0bc2 0x960fd8b7b164d))) (q (q (w 0xa5c5b6804502e9 0x2d3430182d9053a 0x2d0c5b3809b0bca 0x11618d8893004a) (w 0x2bbc12680210c09 0x5d40bb82c301ae 0x1140358b4316ce 0x8618d8893004a)) (q (w 0x2e3407e80ef16e1 0x21145a98808804b 0x1165b7841707e6 0xdd2059cb6902e5) (w 0x1d9419282c507d2 0x2ca0a8cb7d0ee2 0x26b445640b39662 0x7ec02288bb142e))))) (q (q (q (q (w 0x2c840594045841a 0x2dfc19240b382a2 0x180c16c829702a3 0x1c943b287a516be) (w 0x4d42a58433085e 0x114059816d027e 0x11618d821502de 0x133c059cb5f0c05)) (q (w 0x5b60bb854b053a 0x1eac0b68b8b0049 0x965b5813f15ea 0x2d7a0b6c4cf0869) (w 0x1df40b6860709a2 0xa7439283d50f4a 0x23aa0b7c07100ce 0x5420ddc71716f2))) (q (q (w 0xa5c12687250eca 0x2d34301415185b2 0x4fc0a882a105fa 0x1c6c38b8b6b026a) (w 0x4d409f802502de 0x1c6c38b804516d6 0xb1c5a68b2a804b 0x9638b871b004a)) (q (w 0x5464228b4b104d 0x25bc0b7c6651691 0xa5e36c8afb03bf 0xc6c5ba8b6f02a2) (w 0xb1e34686ba82a3 0x5460bb80f902a1 0x6ec14bc3c7052d 0x54438b871b16ea)))) (q (q (q (w 0x1142f2802500d6 0x8638b871b0042 0x2d72012c0710541 0x1d9c5a84045849a) (w 0x5463d087ab0e3e 0x6ee36c83c712dd 0x224c36c83c716e5 0x8145cb831d914e)) (q (w 0x1c6c38b801d0042 0x134c26b8606803b 0x845ac86028043 0x2760de809c863f) (w 0x1c120decb550e0d 0xf1c217c36d0d9e 0x1d7c3d544318db2 0x42225ac66116be))) (q (q (w 0x22da084c5970b32 0x272269c91112aa 0x1cd439280c50e6e 0x5d40bb80d7027e) (w 0x3162a48b60813b 0x22b226cc5e30039 0x135c30044f7967a 0x166c2d08b0689ff)) (q (w 0x143a08109096e 0x5dc09a813f07aa 0x1b64217410982ea 0x17563468710885f) (w 0x1d0c388868915d1 0x10c42efc84507e6 0x5dc09d80e916ea 0x90c14e831d02ea)))))) (q (q (q (q (q (w 0x1b7c47544318b2a 0x1cae36f8b388bc3 0xed239ac8dd11d6 0x12d43d5838f0eda) (w 0x3d42c582dd16be 0x84084831f008a 0xa841b882fd02ee 0x245c3a1410996d6)) (q (w 0x27416b89551226 0x314287848d09f6 0x1c943d28b5f0c0e 0x4d40108b470b2a) (w 0x9f417e817716d6 0x1e4c2d3409d8542 0x2e2402280f516be 0x5dc08484b3013a))) (q (q (w 0x842ca84d306a2 0x544059409d96ea 0x2dac09a809d0536 0x10c418e8b470042) (w 0x213204ec01d09b2 0x274059c85f12aa 0x18a200ec01d0b2a 0x276346864f08d2)) (q (w 0x123200ec71b0039 0x1b7c59d40c580e2 0x54606b8b068213 0x202216ec0370839) (w 0x42641a88370212 0xbf644c872b112d 0x7218fc519091d 0x19f4137401d8e2e)))) (q (q (q (w 0xed60308a1a86e3 0x1eca218c01f0541 0x12d60058011001e 0x241c38b8abb1211) (w 0x7438d88b309b3 0x93403382a4803b 0x14dc32784a689f7 0x23743f2890f166a)) (q (w 0x5dc02181508b17 0x54657682a302ea 0x204444c812305f9 0x169e36c85e085fb) (w 0x23ac2f0c1250f7d 0x1cde07481708e57 0x22b440983d3161d 0x1c5c18e47399176))) (q (q (w 0x8b459b473d8e36 0xf142ab856f0fae 0x1b8c346862e8e8b 0x129c273844e8e8f) (w 0x193c23481d9013e 0x23941168537068a 0x9f43a288cf0fb2 0xf140b880e906ee)) (q (w 0x68405a87ba8ec3 0x1d1609187448ec7 0x23ac1a28b570e0d 0x42410d87450fb2) (w 0x2dbc2d387610276 0x44c05c841c8ec3 0x155c2a9867d0dd2 0x1c1c3828933162e))))) (q (q (q (q (w 0x209c2b78537068a 0x209440b87c71032 0x1ac27b8b6f0ec2 0xd440a8805d00e2) (w 0x15920a8c5a709f6 0x10740b8846b0262 0x155c2a980e90226 0x2b523b0c56f1266)) (q (w 0x143c0bb848f01d2 0x1e243b088ab00e2 0xed445b88ad0e4a 0x254439a47618b4e) (w 0x23723b2c5a70e6b 0x88c53f4767928e 0x1cac4228537068a 0x1d9c4a3872b8fca))) (q (q (w 0x1db63b281130b4e 0x1cae1e3872b11b9 0x44c0b8813b0eda 0x23aa3b6c76501d2) (w 0x1dfe2d3877192a2 0x174038806b0ed9 0x11823b6c7610efe 0x123c24584618a1e)) (q (w 0x9f42ad87650846 0x1db40bb82a301d2 0x1d8439187810efe 0x5442cc85a11622) (w 0x2bb427d87170b4e 0x165400e873d076a 0x26ac45d41518e36 0x16742ccc5951026)))) (q (q (q (w 0xc4c16a473d8b3e 0x1bac33e80d3082e 0x26743838537068a 0x204444b87d115e2) (w 0x1ac5b788a5114e 0x229a3b0c05d00e2 0xa923b2cb6f085e 0x5dc07487650486)) (q (w 0x7439e85950ec2 0x5442cf859d0e36 0xb5405b87be8e7b 0x1db648983490696) (w 0x1efc09d80b51089 0xdb4074810f02e2 0x34c06a80a30eda 0x14dc1a2809f15ca))) (q (q (w 0x2dbc41387e5045a 0x6da087c06b00ba 0xcbc16a476d8436 0x1d9c4a3810e8eff) (w 0x1e36038878796de 0x6723c9c1a11665 0x17640f181e5071a 0x2c43c988450276)) (q (w 0x14dc1a2809f01a6 0x23743f28789045a 0x1e3436c8911104e 0x1c9402e807100d6) (w 0x2bb457b80050e9a 0x1802058c3b51712 0xa942a482470ce6 0x1c943d280b102ee))))))) (q (q (q (q (q (q (w 0x2e2457b8aed0b32 0x167c2cb873d076a 0x1c6c0a8859d0b36 0x34a058c595003a) (w 0x14dc1a2809f0ec6 0x1d143ec809f919e 0x34c0898b0282a3 0xd1449985570aa6)) (q (w 0x1f1c40c856f0a6e 0x20620a8c151102e 0x54436f87d9013e 0x1740388109013f) (w 0x1dc03f87ba82a3 0x1d140d087d9119e 0x155c0898012833b 0x20642b7807f00ee))) (q (q (w 0x6760ce88170f8e 0x233c472864f12d1 0x67435f86c30dbe 0x42404f82fd04fa) (w 0x2b6c5a2409f84ea 0x34c18482ec8213 0x57c03b853712be 0x42408f87bd016a)) (q (w 0x22ac0d086d907a6 0x22e441887d31176 0x85c0fd816b142e 0x6f2084c215040a) (w 0x236c3eb8835068a 0xd14591411f91ba 0x2c20cec2150fca 0x1c5c39c40b18bc6)))) (q (q (q (w 0x6f638d88ac8343 0x78e38b89471175 0x275a0f2c8b91635 0x22ec4ee86e30d2a) (w 0x1c6c45c81e30e2e 0xbb638b85a683c7 0x25c43df42fd83c6 0xfec18e4549928e)) (q (w 0x15222ccc7170b2f 0x4ec39587670ade 0x1ac2cc81710262 0x44c09280e900ba) (w 0x3a40bb87170e6a 0x1dc22a4c7170e6a 0x25822a4c5490e2e 0xdb442286cb0d9e))) (q (q (w 0xa9409d8243085e 0x5d40748599863a 0x1c422cdc3fb02ee 0x244c48b872b8d2a) (w 0x166c1e383c31486 0xbf42a480710e2e 0x1802176c2ed003a 0x152626782fd89a2)) (q (w 0x166e38d87171175 0x1d820f1c1e30db2 0xa5c2c547358f0e 0x176427e8aef15d2) (w 0x5c45c8842301b6 0x2cc39a80f90a96 0x1745c483fb09a6 0x162a06dc06b00c2))))) (q (q (q (q (w 0x13cc211861d12a2 0x3e45c8854b09ea 0x134c05987350bca 0x18402e8b8907f6) (w 0x1d0a059c0db00d6 0x166206dc84507e6 0x5dc07480f916de 0x2ce1fd80b302ea)) (q (w 0x35420b80a3122d 0x244c5b78827045a 0x162e4b0884489a7 0x16661fd813b0639) (w 0x1f9429b834509a5 0x5c402e806b01f2 0x162c2cc84d382ea 0x1afc36086d911ba))) (q (q (w 0x2c400e87170166 0x1182059c1e305da 0x2c7c245878304fa 0x1d941da8af50546) (w 0x3a4121823f0e2e 0x10a40bb8ae1054a 0xbb40f180b300e2 0x27c15140b3803a)) (q (w 0x68204fc4f702a2 0x209a0a8c20d042e 0x2dbc4a388eb166e 0x12040a887170b4e) (w 0x8340fd801d013e 0x2cc10a8205042e 0xa5438b8108813f 0x143c02389d88213)))) (q (q (q (w 0x122c29f85410a92 0x10a403882a3163e 0x1c4152824d02a3 0x85c42688b70212) (w 0x47c4a9819c8213 0x8340fd871716de 0x4260848215040a 0x10a4300866102a1)) (q (w 0xa9411f824d023f 0x2cc04f810900e2 0x1984300409f803a 0x42609d83768167) (w 0x1b8c4eb869303c9 0x166c45685c10b5e 0x43c46e41518e36 0x43e18e85a7052e))) (q (q (w 0xa7c12386731615 0x6fa0cec7a10eee 0xb1417182e5033e 0x67414c86070ce6) (w 0x1c7c39287a10e96 0x68603080671622 0x1ddc25784b3086a 0x19c0308b110e3e)) (q (w 0xb8c17281be83c7 0x67414c86070ce6 0x176c258858d086a 0x1e5c3bb87a103c6) (w 0x43c58887230e3e 0x1840338b43063a 0x12bc25981a0833b 0x2c4438f877702da)))))) (q (q (q (q (q (w 0x6860338aed00c2 0x5b40d082fd0a35 0x1c8c38f87910eee 0x2bb42f2810f1622) (w 0x184035819d063a 0x2d8c46e410f80ce 0x4c4371829711d6 0x1c6c0a8810f02ea)) (q (w 0x1a244f5410f8e2e 0x156459a849309c6 0x15bc37185370ac6 0x23ac46e89130fca) (w 0x6761ee837482db 0x5b40d0c6e304fe 0x5b6035813b0b4e 0x78e2ac84e30b9d))) (q (q (w 0x5d40b880e902d9 0x1c6c087831d0276 0x1a4c4eb410f8e2e 0x9f414b80da82db) (w 0x36e038831d0546 0x54406d859902e9 0x1c6c38b810f00e2 0x27e04f80b1003a)) (q (w 0x2cfa058cb751125 0x25ba06dc6d907a2 0x1c5c058410f89d2 0x177a0a8c71b0163) (w 0x134c46e4247852e 0x47c123813b0342 0x1c5c2cb8b8915da 0x7600e809f02a2)))) (q (q (q (w 0x27e00e82170161 0x85c38b82470639 0x7604f801d040a 0x22ca04fc011083d) (w 0x47e00e80b18e36 0x86c550833b082d 0x1ea4338415187e6 0x136408f42478f0a)) (q (w 0x190c058401d803a 0x7432184d9003a 0x2c6567855a803b 0x226c08fcae911e1) (w 0x190c4eb86890d1a 0x7438d88ae852f 0x1b84344811e85c7 0x47e32182970e22))) (q (q (w 0x44005800f109d 0x47c44d429791ea 0x23dc47a80db122e 0x7417188ef0e2e) (w 0x47e234856a803b 0x47c3148a6314dd 0x11a4372868d0e8e 0x44c5078a8c823f)) (q (w 0xb8e49986df0696 0x2a22172c9171541 0xbb619d832f122e 0x47a17ec27d0541) (w 0x88c20b411f8c9e 0x13e4310431d868a 0xf4613e863915d2 0xbb4327868d1469))))) (q (q (q (q (w 0x15bc3c744618d1a 0x1564271844c8927 0x2408984b18aae 0x134e37587028967) (w 0x2bec4eb83151555 0x1a4431744d981b6 0x277433e870289ef 0x3c16e451b85aa)) (q (w 0x165e005844c8b1b 0x2bfa2ccc3f71541 0xc5450445db81f2 0x88c5298a51146e) (w 0x198619d877e8bbf 0x19c6333866b0e15 0xdaa39ac0db122d 0x198420947398d9e))) (q (q (w 0x245c34d87108e7b 0x15aa3a1c3c31412 0x1d1e098874588a2 0x27a3a6c3450835) (w 0x180204fc46308d6 0x44c20f4761899e 0x1d961a4836c8ec7 0x1d9e4d2844f0951)) (q (w 0x18b43148311051d 0x17ee33485fa8ee3 0x1dfe255802d0945 0x15623c3c44f0945) (w 0x2b641b4478d8226 0x1e4e34989ea8f23 0x24aa3cac6950e19 0x1c323cbc67b0b82)))) (q (q (q (w 0xdb23ccc69507ee 0x4ec41c45518aa2 0x1cf6522873c8f37 0x1c0c3c8837106cd) (w 0xc7a3cfc6c70d96 0x114c5cc431f80da 0x109c33786008f43 0x25361f18374884f)) (q (w 0x11442b149518276 0x2696272844c92d3 0xdda4d5c2930575 0x1cb457389d98506) (w 0x187250dc75d0eb2 0x1a2a27ac4f509e6 0x9c0684a518f5e 0xb841294a5381a6))) (q (q (w 0x276371809c94c7 0x152a50fc13b143d 0x187a219c43301fa 0x141423d4a6f8d12) (w 0x12f42e646278c4e 0x9c05745cd8ba6 0x17d2013c0d101a6 0xf0c51f45d38a3e)) (q (w 0x1b641b74a3f922e 0x29fe33a870086df 0x2a26370868d05d9 0x1af2546c4290915) (w 0x1c5c43c4abb8cee 0x2b66336860095ab 0x2a6420986a512dd 0x105256dca210d2a))))))))) (q (q (q (q (q (q (q (q (w 0x21ca570caa7122e 0x662572c8690c76 0x2a2a577c1930096 0x1ddc21b4a8b8882) (w 0x283c13744378e3e 0xda257ac36b15e3 0x99c3084af78dbe 0x17e43084b038cf2)) (q (w 0x2b6e39a8ada960f 0x2b7a585c50d0d71 0x17144a34adf8852 0x2d3a588c3cd161f) (w 0x1d443c44b1b85c2 0x2c9e21185529647 0x1054388830d0771 0x27c64f8821b07e6))) (q (q (w 0x15e4594c43f0aa5 0x2cc62b685569657 0x1af2599c5b70e0d 0x10a42a54b358a66) (w 0x147e28f85ee966f 0x15cc59cc5330be9 0x2cf612083729677 0x1b4a5a1c37b12f9)) (q (w 0xd42ab4b458bf2 0xd2c16e4b478aa6 0x5c25a4c36506d2 0x2d242ad4b4d81ee) (w 0x2d4e09183c516a3 0x7da5aac3f10e55 0x25225abc711062e 0x7f457f4b598af6)))) (q (q (q (w 0x2d9e071816096bb 0x2da629985730bdd 0x2dae09084410aa9 0x18a25b6c5390be5) (w 0x1b845b8c69908ca 0x1b84346870a96e7 0x2de6349871096eb 0xd5a532c6d514c9)) (q (w 0x1b7455b4b7b8206 0xe541e281b4956f 0x2e261258604970f 0x15a25c5c67512dd) (w 0xf343834b8d8dca 0x2e4e10f8192971f 0x17c25cbc08d0329 0xd925ccc2370af6))) (q (q (w 0x15625cec26106f6 0x11bc3b84b9f887e 0x2e8e07c81709743 0x2c425d2c39b0e1d) (w 0xec41ab4b118dae 0x1dfe3bf8786974f 0x1b9c3c3c3cb0e05 0x1e625d4c6810daa)) (q (w 0x14942fa4bab8dce 0x2ebe11b8192975b 0x15625d8c20d0c31 0x155a5d9c55709c6) (w 0x11bc49041e383c6 0xe761ce8ba4976b 0x17ca5d2c3dd0831 0x15c2b34bb78462))))) (q (q (q (q (w 0x11c42b24bb98ac6 0x2ef61d5891a9777 0x11325dfc0550ad1 0x5d25e0c6750cf6) (w 0xe0415f4bc380da 0x1b6c5cf4bc580f2 0x15bc36b8b16973f 0x1b5c08b8a30962f)) (q (w 0x2b6e36c8ada9463 0xdb25e3c5711259 0x12a25e4c3690562 0x1b5453f4bcb88da) (w 0x136637184d8979b 0x17c25e7c6c71771 0x16e42f84bd1846e 0x2f562da85f097a7))) (q (q (w 0x1af25ebc6ab082d 0x1ac0bb4bd98682 0x29fe3738a7e97b7 0x2f760aa810b0e5d) (w 0x1062269c67509a5 0xc2c35c4bdf922e 0x2eee0ad8bba97c3 0x25c2493c083124d)) (q (w 0x1bb42c9497182b6 0x2f9629685ee97c7 0x128a5f3c5030e21 0x136c2fb4be988ca) (w 0x1b94234862e97d7 0x2fbe11b85f497db 0x29925f8c3ab06a9 0x29406a4bf38dce)))) (q (q (q (w 0x2fd629086ba814b 0x148432a843f0945 0x1a5c35a4bf788c6 0x2fee14a865c97f3) (w 0x130c5fec47b0ac5 0x1ae25ffcbb30b9e 0x15c42ab4c0197ce 0x12b2602c11d1807)) (q (w 0x4345cf4c078a66 0x29fe36a8a7e821b 0x154a604c3050d15 0x24aa605c5b70dae) (w 0x1b7c1b54c0d8b6e 0xd40ca4c0f823a 0x42c1b54c11805a 0x2cd2609c6dd04c2))) (q (q (w 0x9b260ac679066e 0x148c3c94c1785e2 0xcbc54c47938972 0x306633a8a650d6a) (w 0x3c00580110f75 0x1b942b34c1b91d2 0x307e1a48366983b 0xc9c4bb4c2184c2)) (q (w 0xa2419582be92ef 0x1414027847e9847 0x18a2612c4a3095a 0x1b843174c278dc2) (w 0x9b2615c68d1853 0xc2415e4c2d806e 0xd8e4ee83630582 0x187431083050509)))))) (q (q (q (q (q (w 0x2c961138b24985f 0x2c00780110fe9 0x44c3974c31900a 0x30d62d589bc9867) (w 0xdd261bc39b0369 0xe4416a4c398286 0x30ee382870105ee 0x30f61b281cb0835)) (q (w 0x2ca261fc1fd1699 0x15f40cc4b298db6 0x1a0c30b4c41811a 0x25b62da896c8d07) (w 0x1d440a68b2104a9 0x310e3ae87590e5a 0x2fc2622c34b0f39 0x9045434bf1847e))) (q (q (w 0x8fc1208024988f 0x1b7c0928ac2804b 0x31262b789329587 0x1812625c71710ad) (w 0x313e11f8c4d8852 0x1e72628c71b1099 0x217a629c10b0232 0x15f44994c558e32)) (q (w 0x31662fc809c98af 0x1dc262dc67b12dd 0x19d45834c5d8dca 0x18ec42c885b04c2) (w 0x317e31986d90c82 0x318659e83dd15f5 0x25044144c639096 0xdda4a0c1310296)))) (q (q (q (w 0x311c42d4c658482 0x18cc32d865110a2 0x319e02e8b80988f 0x31a64238c651282) (w 0x318c42a8633188e 0x31a442a4c479096 0x64a634c84b18c6 0x20a403c822118a6)) (q (w 0x212c098814b1282 0x2504632884a9283 0x2506631885518d2 0x12b44ee8c531691) (w 0x14cc0468c23118a 0x190431a885110b6 0x250462386d910ba 0x29cc046836298c7))) (q (q (w 0x317c308885114ea 0x98436c885d0cea 0x25046238c6310b2 0x1a444ee8b4886c7) (w 0x19d43598c530c1e 0x216429985f9118a 0x18f4321885110b6 0x25041b188470c8e)) (q (w 0xd8e36c885d188e 0x2c00780110f39 0x231629c85f48f3b 0xc8c3e58941846a) (w 0x134c16a4c4795da 0x1acc1b082670d22 0x14cc2fc86750c22 0x190c428885b10b2))))) (q (q (q (q (w 0x311c31986470c7a 0xdfc1be8847109a 0xd8636c885d06c6 0x214c2ba853d10a9) (w 0x214a1b0c3610af6 0x50c42a43638a7a 0x1fac1208c6106ee 0xdda1b0c84b06c2)) (q (w 0x87c20a4c478286 0xe1c1e38b8a98a7 0x215c36c8295003a 0x31425c5c7eb06c2) (w 0x215c5c5884706f6 0x15bc5cf4b8b86c2 0x1fac6238b8a98bf 0x28825c5c2411096))) (q (q (w 0x3142630c68d0dc2 0xd8442b8b8b06fa 0x29941a0873c9717 0x1b6442e83c70826) (w 0x1b9c42e87351716 0xd861b0885718a2 0x214a39ec14318c9 0x1c2264b8b989e)) (q (w 0x318e344871098a3 0x1892634c4e50895 0x1c42312c6890e8a 0x18943884a6f94de) (w 0x3152312c6e30482 0x8cc3e54c5586c2 0x4c402e806f031e 0xdf412083771702)))) (q (q (q (w 0x1f2e4258c55109a 0x215c3a1823715c1 0xd8442f885d0e2e 0x1d0e62a884d06fa) (w 0x31ae5048c2105a9 0xae430882890cf2 0x1b742fc837b04c2 0x191c42c88470682)) (q (w 0x213442e86330c82 0xa246354c6d98aa 0x21741a086790572 0x184462a884d06f6) (w 0x19342fc86dd04c2 0x1fac012884718d7 0x3112637cc6d0e86 0xa24504836714ba))) (q (q (w 0x217415c82c10516 0x311662a884d06f6 0x31c662a84131099 0xc6402780bb0121) (w 0xa243488c230c5e 0x311412f8c711412 0x214c36f83410ca2 0xdec6378859189e)) (q (w 0x2cf401283dd108e 0x31b4632813b1052 0x3154426885d0902 0x212c3a187eb0dca) (w 0x13de14484f6804b 0x27d2317c1310ad5 0x1a343148a7304b2 0xd0463584f71412))))))) (q (q (q (q (q (q (w 0x11a4372836110ba 0x194c62a884d06f6 0x214227bc02510a2 0x2a3a627c025013a) (w 0x190c42b857318ce 0x313c2fc8859003a 0x214423484f7108e 0x15743a187eb004a)) (q (w 0x13de39e884a804b 0x1740cb857d06c5 0x52c4148b81043e 0xdf44258c650262) (w 0x315442684f70fd6 0x1cf60128855108e 0x21443e5811d1715 0x190c27b87eb0e7a))) (q (q (w 0x21640128855108e 0x474620473d8bf2 0x1a344fa4743846e 0x19446228259151f) (w 0x1b0c2fc873d0682 0x3154426836110ba 0x2cf410f8ba48e7b 0x31943f5814b1052)) (q (w 0x212c1bd834109ee 0x9442a8c55109a 0xd8e08e83629703 0x31b427b87eb0f96) (w 0x1dc23e5c02510aa 0x63c24c807b0dc2 0x87c1be83630326 0x52c0a188290fd6)))) (q (q (q (w 0x212c12083770262 0x9442a8c55109a 0x1f2c428864f0e7a 0x3082012cb81108e) (w 0xd8e1bd86dd076e 0x25c239ec20902ed 0x4c431247718aee 0x90459e837707ba)) (q (w 0x9442d84f710aa 0x245c52440259096 0x18965708aa71412 0x217438b8857046e) (w 0x1fac1be836110be 0x9662a884d004a 0x202a1b0c9d50d15 0x3a408b835b0762))) (q (q (w 0xd6e0128849047e 0x1814301866f0869 0x3102337c23f0002 0x19bc32188470702) (w 0xd6408387410ef6 0xec4426880b0452 0x8fc00180010756 0xd6c0b580251092)) (q (w 0x21641aa885110a6 0x8fc428857d173e 0x214c1ad80251092 0x64c2bd8c4a8003) (w 0x21341148c650262 0xf7418d84168007 0x211c3238b3d15da 0x213411480030702))))) (q (q (q (q (w 0xe841d8880b1096 0xd6c0008bf106aa 0x944248853047e 0x1b6c21f855a8003) (w 0x427b87ea8007 0xd6e3498bf48003 0x13de2bf85331385 0x212a000c53d0001)) (q (w 0x1714405466f967a 0xe841aa47418e0a 0x8fc10f84170ef7 0x1f2e1ee80251092) (w 0xc6c3e583fd1099 0x1f2e1c08c5287fb 0x21341d48b0f1015 0x211c1aa83a10f96))) (q (q (w 0x1b5c11f83fd15da 0x442f853d10a6 0x2cf41ee80251092 0x9041bb814b1052) (w 0x215c2bd89b887fb 0x214c000885f0e36 0xddc0a588290a7a 0x15ec4db48518482)) (q (w 0x25c634a8a9890b7 0x21743738c1914ca 0x214442683fd0c66 0x2bb21fec00110be) (w 0x105c423831b0c86 0x8fc1aa83a10f96 0x216410f80251092 0xf74428884d07fa)))) (q (q (q (w 0xddc0a58829167a 0x90642587eb0482 0xff629985790bed 0xd5407b83a10e81) (w 0x8fc12086e706b2 0x217c29e88530dae 0x601288490002 0xd62120c85d0f39)) (q (w 0x2bec42a474181d2 0x19be33783dd0002 0x1e7633d852d0d79 0x217a3e5c3cd1351) (w 0x20a638c866f8cde 0x2ee4385868d08f5 0x14b412086ed1242 0x2cec120c5f5149e))) (q (q (w 0x1c5c42b82370aea 0x1b8c414884d0cde 0x902423c00110aa 0x442a8b3b0dc6) (w 0x15b44f688528483 0x1fac00088550482 0x312c0128849108e 0xec41aa40018cde)) (q (w 0x212411f82311016 0x21343378001004a 0x63378c4b1052 0x2ca2012c573165d) (w 0x15f4086423f8ade 0x90636f8c04821b 0x1882337c5791195 0x18d430f47eb8c6a)))))) (q (q (q (q (q (w 0x20a631a82c29017 0x2caa423c3451709 0x1b5426948498db6 0x212e2bf892689a7) (w 0x2fda426c6511845 0x1b7461048518ade 0x21561bf8c1290a7 0x2ad2265c5af0995)) (q (w 0x18d430148578dce 0x12ce36f84b290b3 0x1e4a42ec5730a3d 0x191458f4793898a) (w 0x1186370846090bf 0x2d423cfc6bf0f3d 0x1b7c5a948cb8dbe 0x26de1e28c3c924f))) (q (q (w 0x4ba28dc6d90a35 0x2152095c12b0012 0x18e4574412f8696 0x118625f846090ab) (w 0x26e631e86431205 0x144c287806515b9 0x408284890916 0x407a8b188a1f)) (q (w 0x1636008858c8a27 0x1fda4eaca5f15c9 0x2e223e2ca410f8a 0x1a6438549ed8c6a) (w 0x276a520c6c10d7e 0xbfc1c580d70586 0xddc14f835906aa 0xbfe000827d06e6)))) (q (q (q (w 0xbfc14f82db06a9 0x5c1ac42db84fa 0x18e416dc2a105b6 0x198c17fc24b04fa) (w 0x9441ac49db90aa 0x10de00084369493 0x764004821d036d 0x2ad6557826f03ae)) (q (w 0x2b8637485b31339 0x160a572c50d0919 0x2bb62f885f30a66 0x1132180c3010c3d) (w 0x2c3e5d980370c1a 0x2c6608e86df14da 0x5ca58fc4550c39 0x241c25a4b2b8286))) (q (q (w 0x2cf62d585bb096b 0x1a5417b8c3b1541 0x2cf44a3870113ae 0x2cf6373890702da) (w 0x2d4629985790bdd 0x5dc0ba80d716c1 0x4943b14b538002 0x2e06371856a8ec7)) (q (w 0x95a5c2c14706ed 0x42c0c9425785b2 0x2bc46074b8b82aa 0x662578c11d0dbe) (w 0x2ffa5d2c57b046e 0x2a1415b8a090512 0x78c10f840d0992 0x1b7c0cc8b47032a))))) (q (q (q (q (w 0xf1c3658081000e 0x47412f8365078a 0x2fc61be8ac318ae 0x1c325fac3110e19) (w 0xadc5fa8a090cce 0x1b2c0408405081a 0x47412f83650d9e 0xada5fbc37d1586)) (q (w 0x28244bb8bff8622 0x1b2c3864c058cce 0xfcc1a48c050d9e 0x97c1b28ac3150a) (w 0x2fc42b88bf7031e 0x2fc61be811d0102 0x10745fbc5cf0ab5 0x156a602c4bb098e))) (q (q (w 0x244c3124c0f889a 0xf1c1be87171827 0x1c5c5214c1982fe 0x63c20682b7050e) (w 0x4bc1308c0500f2 0x2fc41be811d0dbe 0x308660c83c5078e 0x12fc264844d17ed)) (q (w 0xf1c2be811d0dbe 0x11dc02d4bf7878a 0x11de38883170d2e 0x1b7c602884d050e) (w 0xf141e385710afa 0x30845f88bf71412 0x30641be818f080a 0x16446074c23823a)))) (q (q (q (w 0x30f661981b3097a 0x1b7c0c7821f1846 0x15f45f8837d023a 0x308460c83c5076e) (w 0x308e36f8c3c831f 0x30f608e86df1809 0x1e461e81671845 0x2fdc4bb818f0312)) (q (w 0xedc1e28c191842 0xdf408e83c3078e 0x299a0c7c57d17e2 0x1b3c533c6650e2e) (w 0x4740c7837d06d2 0x9641a0899b0dbe 0xdf408e818f06ca 0x104c47f8916831f))) (q (q (w 0xd941a4825912ee 0xdf408e86df06d2 0x11da4cdc18f11fe 0x22a41438b770dc2) (w 0x15f45f8811d1846 0xedc50483c50ae2 0x266c202818f11fe 0xada23bc18902fe)) (q (w 0x9844548b77850e 0xdf40c48477025e 0xedc4bb8a0917e2 0x2f7c0c788ff1336) (w 0xedc4bb83c306fa 0x4be0c788ff1336 0xedc4bb83c302cd 0x23fc4cd812f043e)))))))) (q (q (q (q (q (q (q (w 0x30f2097c37d031e 0xf141e38bf1178a 0x1034156819882cf 0x59c04684b2831f) (w 0x4bc0c78261057e 0xb520b3c11d06fa 0x132403c897716ee 0xf141a581e3180a)) (q (w 0xdac1e183c7076e 0xdf408e86df06ca 0x27d20c7c12f17e2 0x78c26482d50622) (w 0x98436f83c7076e 0x255c15582a704b2 0x4bc08e818f0552 0x2d245588168854f))) (q (q (w 0x87c02a82a706d2 0x1b7c1548199032a 0x63c097837d023a 0x113403c89d0854f) (w 0xd2c5d98559083a 0xdf408e86df06d2 0x63c130812f17e2 0x274458c42a9854e)) (q (w 0xa9c15481670566 0x4be097837d031e 0x59e3e482111011 0x59c0ff82070f8d) (w 0x18c43338a3c82cf 0x443ea418f8dc2 0xa9e3f1800f0016 0xaa629685bd0be5)))) (q (q (q (w 0x53a155c56d1815 0xace1ba83730086 0x11de0898ab70965 0x12ce02a80590ac9) (w 0x266e025804f0ac9 0x7c251ec14b06f1 0x1e0c22f4b19844a 0x2f16101817496ef)) (q (w 0x413c4bdf827a 0x1c7e000871e84f3 0x1c8a002c0010009 0x456e47238002) (w 0xf5600083d495bb 0x1cb2392c0010e49 0x43ae472d8002 0x1d7e000875e8ebb))) (q (q (w 0x1ca23acc0010eb1 0x416447298002 0x2e460008b908593 0x2d6a4c3c001130d) (w 0x45b04b5b8002 0x1dce000877296c3 0x286a573c00115cd 0x46214a1b8002)) (q (w 0x227c31a88a08003 0x2fde396875c97e3 0xb0c39687550509 0x92c43640d781ae) (w 0x9d415b428591de 0x237428c87e4980b 0x308626a86729833 0xcc01781b703ad))))) (q (q (q (q (w 0x1c7c3994c238012 0x1cb43a9407380e6 0x3c454473384aa 0x30f647f80110016) (w 0x291a620c3d5096d 0x25ac4c74a478772 0x2152621c3fb0fda 0x20043f88c4598c6)) (q (w 0x201439a8c611886 0x1b9c53287ff078e 0x8b420b4c43878e 0x313e13e83769897) (w 0x1fa2629c6e313ad 0xf741f987f11252 0x319633a86bc98ab 0x20624b8c9711441))) (q (q (w 0x31ae07f8c6781ee 0x56c259899b12bd 0x307423d85648967 0x9a6134861298db) (w 0xf5a637c13d02e1 0x18b2638c2cb05a2 0x31ce372828b08ea 0x310263ac3a916f5)) (q (w 0x15f42aa4c77884a 0x21da63cc4410236 0x16542f84c7b8682 0x19ac36a870298fb) (w 0x1b843384c7f8cca 0x19ac36b87028ce3 0x1c5c61e4c818cca 0x132426284bf1907)))) (q (q (q (w 0x321e324862a990b 0x322631580590c51 0x199433586d90e05 0x32362ba8c829917) (w 0xa8a647c53d11d1 0x9f41b94c9184fa 0x32561ee88a51927 0x31ea64bcc811225)) (q (w 0x19c6338890d192a 0x31ee0cb80dd0331 0x12fc63f88150969 0x285263fc4c9098a) (w 0x8040ba4a1584fa 0x65c0ad8774992b 0x199c3884c9998f6 0x311a338c6711937))) (q (q (w 0x46c64c4c9d84fa 0x3fc63f4c998332 0x2ccc64588e9111e 0x315c5784c9f8cca) (w 0xd5c07b882495e3 0x244c5218c8a9943 0x115424442d385a6 0x1d0e3a1812e9917)) (q (w 0x1c32651c2390bed 0xf545bb4ca58dc2 0x1844616860e96ef 0x329e38c8912985b) (w 0x22e2654c71b11fd 0x32b63388cab8e36 0x1c02657c5b90be5 0x32c6332866b0dae)))))) (q (q (q (q (q (w 0x32ce2db86d7168d 0x152a65ac0af0199 0x1b8c3854cb786a6 0x32ee333866b1973) (w 0x32f6040825f0579 0x2ff265fc0890955 0x15dc65f4bfd9772 0x33062148b88997f)) (q (w 0x1c42661c45b0c41 0x331e3338cc587ba 0x22e43328c0d194d 0x32ec47a8c8f0ce2) (w 0xd9a338ccad11fe 0xa92656c6bf0d96 0x1645df4cc980e2 0x333602c847a9997))) (q (q (w 0x1d52667c24306a9 0x64a3aacc2f0e5a 0x14c23d4c2f822e 0x22944cf884299a3) (w 0x19ac65283dd07e6 0xf346504cd38cce 0x3fc59b4ca18742 0x1c1c640859511d2)) (q (w 0x244c169888f1942 0x1232640c8db0cca 0x1f8c22a8ca180da 0x321465d853911ea) (w 0x241c64088db0a1a 0x334c486865b0cae 0x199c35c86b50c66 0x210a640c6710cca)))) (q (q (q (w 0x326c1ee83f3142a 0x24344528c8110ee 0xf7461c4c8199a6 0x334e0768a1a990b) (w 0x32064028c811171 0x180266ac13502e1 0x94a531c60514c6 0x1d5c28e4cd78ea6)) (q (w 0x23fc29c87e28a3b 0x320210bc2170426 0xe8420047578e32 0xc8c6638c9f19b3) (w 0x1d5c48985390fc6 0x1ae4640821710ee 0x201433886650cce 0x23d210bcc811952))) (q (q (w 0x10a422a88e90556 0x1b4247848d0846 0x32a428685390fc6 0x195c46d890d120e) (w 0x1ae4319865b0ca2 0x1d5c48982170d6a 0x19c433286671902 0x1c42474217900a)) (q (w 0x1d6413d87248eaf 0x4dc0a083d48fc7 0x20162db8cb0826f 0x19ac640c6e30e19) (w 0xfc1bb4c9f8cce 0x16fc5c74ca98286 0x329c4028c8e971f 0x210a402c8b911fe))))) (q (q (q (q (w 0x326c1ee83f31252 0x14e435c4843914a 0x201642188049173 0x20164028cbb11e9) (w 0x19c433286670d69 0x196c35a48ff8c66 0x326e04480d2991f 0xb0415b86510525)) (q (w 0x32ae6558804994f 0x1c92169c71705a5 0x1afc3814cb1829a 0x210e4218caa9977) (w 0x187a661c2831985 0x1d2266dc303060e 0x241a159c2b3000a 0xb4c4024cdd8c92))) (q (q (w 0x92c66e42d39956 0x1ad46498355121a 0x19c43328667114a 0x21dc169888f198e) (w 0x9d412182b699bb 0x14ec043837306aa 0x229435c86b50cb6 0xb4c4478cdd0702)) (q (w 0x12fc3338cab198e 0x85c3388665098a 0x2bca262c8050bba 0x9d413e890d0dca) (w 0x143a579c6690cce 0x236c318842908a2 0x241c13a8af3121a 0x1b5463f83731926)))) (q (q (q (w 0x299c48983dd0d7e 0x19ac4528717193e 0x2014334865f0cce 0x13141d0884311ea) (w 0xb6a287c2d3111e 0x1c5c64b42db8496 0xe84402850f11d2 0x1c1a287c877098a)) (q (w 0x106c48982290b96 0x132425f85470e2e 0x20142ee86710cca 0x143c1c084c50742) (w 0x30ba25fccab042e 0xec464b44c98452 0x15c4264865f904a 0x210c47a84bf11d2))) (q (q (w 0xb4c44784c50742 0x32ac10b850f0702 0x3264114865e8993 0x20425f88e90ae2) (w 0x13240ad81550eea 0xb4c447850f0702 0x85c26283a11956 0xaea10bc84311ea)) (q (w 0x41439242d384e6 0x85e47f8216897f 0x117c02080470545 0x13161018c6e88bf) (w 0x11fa264c22516d9 0x129c0698507016a 0x1a3437089d68a1f 0x19962df89468cbf))))))) (q (q (q (q (q (q (w 0x199e2d685bd03c9 0x20ea334c65518c9 0x2aca335c21b0462 0x95c151467184fa) (w 0x1a9438842578542 0x20161a284168eeb 0x1daa412c71910f9 0x21fa164c3b30592)) (q (w 0x1eac33943b38022 0x5441e48aa08ed7 0x2c00783b282a3 0x210e38b88908767) (w 0x201a43bc5330945 0x1efa447c7ef1886 0x29fc44448a580f6 0xf1c20d48db9122))) (q (q (w 0x23d638d887c91d3 0x2db2218c0170861 0x2db43eb48ff845e 0xdf411b88e8920f) (w 0x1a342fc8c2691d3 0xf34449490d8c92 0x195430949139022 0x16fc53f4a678cea)) (q (w 0x30be1d2835495e7 0x3196082824906b1 0xd92637c6bf12c1 0xdf45ca4c7f86fa) (w 0x23f42df8822972b 0x275c1c88988992f 0x183c17786c91542 0x19d436a865514ce)))) (q (q (q (w 0x262610b86e714ca 0x2112533c57f1671 0xbc60b4c998bae 0x327e1ee8c62982f) (w 0x1b842fc868d190d 0x32ae13e8622990f 0x16ac2dd816d0765 0xece10b888711b6)) (q (w 0x183a663c5050d65 0x1b243074cdd8d9a 0x1b8434d89d699bf 0x183a671c9dd19c3) (w 0x338c45a4ce58c92 0x85c36c8955128e 0x8dc51f841499c7 0x243a673c21706fa))) (q (q (w 0x33a613a827d190e 0x3392675c68104d9 0x24e436a8ce58bf2 0x245a49cc8891116) (w 0x85c16a4917842e 0x2e610b80b885ab 0x27d24a2c2171289 0x85c1e049f5842e)) (q (w 0x282610b8a088783 0x27aa1dcc2170771 0x85c52649eb842e 0x269e10b89a6949b) (w 0x2a62548c2171521 0x85c4ee4a99842e 0x2aae10b8aaa93bb 0x2a51bc217146d))))) (q (q (q (q (w 0x85c571400b842e 0x3e10b800e95c7 0x1362008c2170021 0x85c17644d9842e) (w 0x146e10b851a85db 0x165a172c21705c9 0x85c51f4597842e 0x2b6e10b8ada947f)) (q (w 0x19822efc2170bbd 0x85c3124661842e 0x1cd610b87348c4b 0x27a544c2171511) (w 0x85c4f8409f842e 0x30ee10b8c3a93e3 0x16324bbc21712ed 0x85c547458d842e))) (q (q (w 0x291e10b8a46951f 0x25c2500c2171401 0xdf43f84217842e 0x33b611388c492e3) (w 0x1efa677c3f30ba9 0x8dc40e415382a6 0x2c43f4cf18452 0x2c008886699e7)) (q (w 0x33de5b687d099eb 0x275a67cc0110f7d 0x225267dc6e10d32 0x33f60058011001e) (w 0x229a67fc717100d 0x1b343854d018e2e 0x341634a8a089a07 0x104a462c2391189)))) (q (q (q (w 0xf0c48b4d059a0a 0x342620c841b1a0f 0xccc50489170829 0x301a199cd09064e) (w 0x245a684c08d0cb6 0x3c6794d0b8cf2 0x19e43084cf38022 0x40c6784d0d84ba)) (q (w 0x97433c86129a1f 0x25dc2084d118cae 0xeec4bb4d13928a 0x345610f899912fa) (w 0x345e1e38735131d 0x1eb600580110f59 0xeec48b89770831 0x8dc68cc97d0796))) (q (q (w 0x34761e38b429a37 0x1caa3ccc7991555 0x34864ee8d1f87ee 0x36c3cc86cb06d2) (w 0x2b023ccc6d90dce 0x275a691c6cb0692 0x1c1438386bf0d46 0x25d2692c5f30dce)) (q (w 0x3fc3f849758d7e 0x2c0078cf89a4f 0xfdc1fa82d499f3 0x34ae34987111a53) (w 0x34b62bf808d1571 0x34223ccc7991075 0xfdc5ab4d098afe 0x1f9c08187ee96af)))))) (q (q (q (q (q (w 0xf043834d2f93e6 0x34ce1e08d249a63 0x22c269acd2112a5 0x1c643de4d378e32) (w 0x34ee48b84189a73 0x26ca69ec0bb0195 0xcdc16a4d3f8e32 0x196c15d8d418656)) (q (w 0x351609e8c3e9a87 0x20c26a3c3811a31 0x20ba6a4c21d0462 0x7f40b84d4b844e) (w 0x204a6a7c13d1a9b 0x1fca6a8c2370456 0x14143854d53911e 0x355e2d981e49aab))) (q (q (w 0x34c26acc65b0951 0x1ae2698c6a30d2a 0xefc4ee8d410d2a 0x19ec380870309ba) (w 0x4a6adc6d90dce 0x35760058011001e 0x288251cca390fe1 0x1c126afc6e10d36)) (q (w 0x1b9c6b0c6d913ba 0x14cc32d86ba9ac7 0xe9c12783549acb 0x16fc5ab8d329acf) (w 0x33866708d329ad3 0x21e44158d691019 0x33862df8ce09ad3 0x33d23d6c00f0f59)))) (q (q (q (w 0xe9c3994cf5801e 0x10ac24543a78046 0x344e0d18d129ad7 0xcfc0564d6d83a6) (w 0x35b40e7841109d6 0x2272208cd13128a 0x29544cb4d139a96 0xada52ac6d9078e)) (q (w 0x9ca6a5c28700f2 0x35b615b82bf0cae 0x31da6b7c6570d69 0x3f41ea4c778856) (w 0x148c2f94d7181de 0x19d436a8cdc9ae7 0x2caa66ecbcd0cae 0x9744e94d7580ba))) (q (q (w 0x24544c984109aef 0x1a443154411878a 0x264e4f48720922b 0x34161a08d050e21) (w 0x1ae26bcc5390bed 0x195c3084d7b8d2e 0x1a0416a4d7d8cea 0x274e4e982d49aff)) (q (w 0x36066848d5b089d 0x27744298a7313a5 0x196415e82c10612 0x2eaa429c261011a) (w 0xd941b589dd0d96 0x20403c87be93a7 0xf1c4e98ac09757 0xdac3658365077e))))) (q (q (q (q (w 0x360e6b884b693a7 0x1854308803518d1 0xd2412c82d4806b 0x42634c36906ca) (w 0x2aaa6c2c5ad0b7a 0x2a1460845998b32 0x1a541958a789557 0x19dc21e861294f3)) (q (w 0x361e1fa8d409823 0xd65ce8a730069 0xf244fac69513e9 0x32843e74a738772) (w 0x2e762f98b6d0a1a 0x33ca6c4c06d0f9d 0x5ca6c5c5ab0b76 0x55c0a94d8d80c6))) (q (q (w 0x98c221861282a7 0x1b2430a4d8f8cb2 0xc241494d918d7e 0x365629685f69b27) (w 0x129a6cbc52b0d79 0x7426ccc05d08a2 0x80c49241d1834a 0x366e33c86bc8407)) (q (w 0x106a6cec3b912f9 0x36726cfc2290772 0xc9c20c4d9d8452 0x36761148d9d07e2) (w 0x310622d84591881 0xb525fbc28317ed 0x280a194c3350652 0xcd607f8357074e)))) (q (q (q (w 0x143a164c2df0591 0xf0438242df8116 0x143e2e38d56874f 0x29f22e3c05308f1) (w 0x92c30145198a32 0x36865d489169aaf 0x27e26d1c3cd128d 0x251420b4da5842a)) (q (w 0x36a62d587ac9b4f 0x25126d5c44f094d 0x36b638184130cfa 0x31826d7c2271055) (w 0x1a3c35d4db183be 0x105c52b86609b67 0x183c675861494af 0x5bc35a4ceb8daa))) (q (q (w 0x36d6544868d18c2 0x36de221826b0c29 0x9fa6dcc6890d69 0x36f65d48dbb922e) (w 0x10f42c685210d79 0x184430786e90cc2 0x21bc32188f88b1b 0x37063488a989b7f)) (q (w 0x299426986cd0b19 0x36d22c6c6750daa 0x90c1ac4dc38c66 0x371e3278db49b8b) (w 0x2a641e589171abd 0x163632a858c9abf 0x23e2334c5330cd1 0x105a6e4c8d30b1a)))))))))) (q (q (q (q (q (q (w 0x3c3da4dcb83f6 0x344a6e6c0110016 0x345a689c143027a 0x134c3304d1786f6) (w 0xdec13080349b9f 0x37465ba88b4806b 0x1b8416a8a011229 0x36ce2908db2922b)) (q (w 0x1ad26e9c67d05a9 0x164a6eac67d05d2 0x375e36081a98352 0x18426ecc6390c05) (w 0x2c1a173cc2d05ce 0x84c0bb46118c92 0x1bac6bf4b0780d6 0x376e03081749aff))) (q (q (w 0xf043828d7f0e0d 0x37761c883d69aff 0xd526bfc5bf1afd 0x1941514ddf848a) (w 0x2c260188b0880cb 0x32ca6f0c5730f1d 0x19546084cb38ada 0x1d0e1be87429823)) (q (w 0x32f2259c5770965 0x1b546be4cbd86fe 0x36de36e8db69afb 0x32425b8c64f16e1) (w 0x19146604c918c7a 0x24e637889389983 0x214a199c37b0665 0xe046ce485386fe)))) (q (q (q (w 0x34561c08d149b3b 0x22426bfc6d51afd 0xdec68243b38766 0x10461bd84109a0b) (w 0xd2101c13b0405 0xa0418040358dba 0x5461f981508603 0x3492699c5bf1a65)) (q (w 0x18e46ab4d258b7e 0x355e31b8b1e8c73 0x29ca208c21b0821 0x1c45954a73879a) (w 0x1c1c3758dd29bc7 0x379e1e08de58e0a 0x14846f4c6970d75 0x37b603681769bd7))) (q (q (w 0x361c3884def8426 0x258a6c3c69306b6 0x82c0b849638caa 0x36045558d089be3) (w 0x6960d281f29a13 0x7ce1bf88531a11 0x214e36c83bf1489 0x3426630830f190d)) (q (w 0x195435a830b0e21 0x29944ee86950cea 0xbcc55a4d818dce 0x2b84383842f0dd6) (w 0x283650687f6956b 0x37ce3f680f91019 0x37d661d830b0d75 0x22026fbc1031021))))) (q (q (q (q (w 0x20826fcc8170206 0x40c40f4dfb8206 0x16fc55a899c9bfb 0x3e44104ab587a6) (w 0x23244344dff9002 0x21c431a88729c03 0x18f447d49b99372 0x19044384e0390de)) (q (w 0x30b2464c8c91c02 0xbbe2fc861105de 0x18466a082cf1229 0x380644486351115) (w 0x221a39dc73b11f5 0x18d44004e058e36 0x2c0416a4e078ffe 0x235a580c6d913ba))) (q (q (w 0x240a704c6410c6a 0x235670488d50c76 0x7ca704c0111065 0x10820f9c57f09ee) (w 0x382e00780110016 0x38362d785c10f59 0x24aa707cd5f128d 0x2a7e36b86e7153e)) (q (w 0x306a708c0bd03ed 0x273a709c5ab0b76 0x1f2270ac5f90c96 0xc2c16a4e1780d6) (w 0x16bc2e08d5c9c33 0x17e41318a129c37 0x16dc2df881884c7 0xe8c1d6875c9c3b)))) (q (q (q (w 0x388626d844c9c3f 0xe9a3e4c06d0f91 0x18c21d3c6d70b8a 0x3524409469d8d3a) (w 0xa9619182a49a93 0x1072711c24b1991 0x1124222800f0022 0x389e2cb855a9c4b)) (q (w 0x376a714c4cf0915 0x1ba44b941418282 0x91400049738b8a 0x91619886ba8003) (w 0x16126edc2131785 0x50c5114e2b8882 0x16bc2e08cf29447 0x18c4284805a9c5b))) (q (q (w 0x2dc065447388e6 0xd5c1d4881c816f 0x2c82065c0e9022e 0x404396414d829a) (w 0x11346054b2181e2 0x2c865908e1e9c5f 0x2a6437f840d1af5 0x2bc63658af09c3f)) (q (w 0x1b2c62b826f06d9 0x38c60808a4898af 0x2164336877b12dd 0x16bc2a9477b8496) (w 0x38c43914e338dae 0x2e1613e814d170a 0x5c26d8cd5f1b61 0x38de07b8e35841a)))))) (q (q (w 0xd4c0b84e399446 0x25bc40f866d10b2 0xd4e37383a114ca 0x195c70d86930d69) (w 0x286a71dca7f0cea 0xd5466d83e5049e 0x38ec40f86351872 0xd4c0b880fb01da)) (w 0x38e44118809040a 0xd045118b110dae 0x1047 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,144296340689138473143820143895712081526788),(1,1031445275242733716),(2,220453289377796),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(14,8412530502476195242009),(16,468429892825489444),(18,1013428127148531847),(19,515044718053547161499015979150),(26,574473397053909698367259582633),(34,3984965149810598518789),(50,3837251556495415623687),(57,21762140573662811898560516),(76,247715573772001288),(77,57181517258799),(78,127008761372873),(79,8043748802220925706372),(82,62871706577752443885592712),(88,73752592523232903598768229),(89,58830852235332),(91,53199193144125146398785671),(92,4422080338314117699579800034803847),(98,3837283095438648746009),(101,67707704900527297099472949),(107,2109625630750062357844845605855236),(109,16980025517),(111,837758051981418645),(132,30239120154649),(134,1031441426146336915),(135,1139544860976062652),(138,9002880402216092672153),(143,127008023060648),(149,954862087519273109),(151,8265100717857529208985),(155,1842020078028251140),(160,391835709717291015),(166,47832447131655),(168,135252883529885),(169,9297875169613139968124),(177,117658348617879),(179,711654512695975969),(180,7896021713497137275014),(182,16980558031),(183,139104127295679),(199,8523413684433733386406),(206,12818243606),(208,139102649770006),(210,8080529676185585819798),(212,1126020867820052637),(221,139104060186805),(222,116561118240852),(224,1139531666501050516),(232,66499000473372251483439244),(239,1139544859096899772),(241,623995532539951399431012843668),(242,981897982156210240),(249,626465669851917079171791397017),(257,3136239256746529644569),(267,1139545958608519357),(287,1031445275377049801),(288,990910129817165977),(290,1071984268623077521),(291,32947139744651717431099436),(297,10773132750418941878276),(298,10773348923201055662084),(299,722988418703555085364703068164),(305,8560329707623531487365),(308,8707908163811694452869),(316,262474420308376188456381071364),(319,16980558014),(322,8412679160296561352741),(331,981902380337037398),(338,3837215523849770246152),(339,981897982155816976),(340,123708816752797),(341,1139534415213011140),(345,212944427136566403327076646916),(353,57181517045767),(355,127558852673712),(356,307041168638452088749129244700),(359,8781695134059420057773),(361,4706083583113257583045430704406660),(362,12483674284),(365,262474724200294771623815618598),(366,108312969494662),(367,315820256148460409418912161107197832716433),(369,65289853477490068022427795),(370,16510361772),(371,604186074354943536044875063464),(374,135255903707313),(375,604186074354952544894001250472),(382,3837386668332527419400),(383,3911173669917072728105),(384,468430989786751023),(398,869299194304913553),(399,3837359656632179695633),(404,102266461036689),(409,106115020169376),(410,2028451431028214260836165646172166),(422,1108019663919866003),(425,42041784660909679835801549247336357910),(429,127557242003632),(432,4095654615407280095278),(433,1031430430090764457),(434,846777897163456660),(439,9334921797192333394068),(440,9335119979764321132676),(462,16510312603),(467,1139548158973821085),(473,9076608800374458679348),(474,247720521641435143),(476,106115557081245),(478,7084401004151520624668),(480,139100905914525),(487,75867068878839691840135316),(488,463926292258414633),(490,224851335888900),(493,1135011022027219100),(510,1013430876733251744),(520,7121258456903845126292),(526,108311694327940),(527,109411205955716),(528,124804368744580),(531,563007134804582473),(535,9335043396581295685780),(536,468396903785209861),(537,454914145603756037),(539,30225949719762040749342724),(549,954875284611965060),(550,1026932878649892996),(551,1026937276964839556),(559,807168341448865030987638505513),(560,127007351972033),(569,609136323133350497794323972231),(571,65289853472986468395065491),(572,963883583378350214),(573,1035941177416278150),(574,1035945575462789254),(575,1035945575865442438),(585,127008023158985),(600,73752887684684622135984260),(601,968384431072067719),(602,1026940575633997924),(603,1837526928123871308),(605,112709740839044),(607,14647097629632178044934),(608,113809252466820),(610,391848903789715476),(611,120406322233476),(612,123709823377553),(613,1139531116745236680),(617,139103590383803),(620,139102650802335),(634,57181517520975),(635,123708548309145),(637,3837377657284981891077),(639,468429892825489476),(647,9335047910077265846336),(649,1823973793681547270),(652,3837359656632179826705),(653,1139548157161939118),(654,32040076400018327283007504),(655,1013430876934627529),(676,57181383303245),(680,604181540181999570305777287332),(709,9298285048309339881502),(710,1139536613296578748),(715,8412697195593711812805),(716,16510189727),(717,16913006689),(723,134702322122836),(739,963883583378350223),(742,1135030266232471708),(745,1013428677307343008),(746,1892542),(749,3136194208104395808793),(751,869295895300268177),(752,76170185763930494244798588),(765,15436906723),(776,589329584920792354773838282921),(777,1062977070777794724),(780,391843406298685460),(786,106115221594272),(787,1076488417469587590),(791,135254360244247),(796,486445391383273513),(815,2072807),(816,12953534641),(818,1139544861244358813),(819,8302030241949530955840),(820,1139536614907257008),(821,869283249305419806),(823,1031448024021803144),(824,3800421128089568092191),(825,1639378441399271468),(833,73752924623204367514050724),(835,1135037413527748780),(837,201218077605934),(846,74357461319989076585472166),(899,139104060407996),(900,436896997308620825),(904,1949886),(905,1035914782559625239),(911,213856219611140),(912,16845750444),(913,216055242866692),(914,218254266122244),(915,869298094524981415),(916,1751958533056086060),(917,1556655),(918,222652312633348),(919,815236205016940691),(920,3837377660034230853670),(921,30224768984008543076139012),(922,139101174489269),(923,81915763957782),(924,9261364504478491115668),(925,1035953273654026336),(926,130618134431408136),(928,9999654948),(929,7859218305040390627481),(930,135254359851079),(931,135254359203863),(934,869298094524858513),(936,3252517),(938,257522660594001560570922319876),(939,3837283095438514528281),(940,1783483730447679532),(941,1769972933713313868),(942,1819512527466643500),(943,1842030525603495980),(944,486445941139316813),(945,959376134184804486),(946,9002857887516692086932),(947,574473094970082794893887996036),(948,3350833),(949,1837536825003573292),(950,65893578449967793822720146),(952,118210990121095),(953,32038895686789422668677150),(954,15906357425),(956,3252549),(957,9335151436237738778665),(959,574473094970082798742581878982),(962,1824016129241759820),(963,9335178535360133603501),(964,1783483732595425356),(965,3187055),(966,9002984002600916394131),(967,127008090284233),(968,9002857885867424759941),(969,1135034664748851407),(970,137455463809199),(971,16980287693),(972,76472823060732164350672926),(973,7895918079571503816727),(974,1139538264174731440),(975,76473671809121789301661864),(976,468430992471351369),(977,80273342496875),(979,123709823844553),(982,981897982156013608),(985,1026900988382969956),(986,900800198816596040),(989,954843394345042004),(990,864771401797632064),(991,1134987379439861884),(994,900803498021822473),(996,5829819685772747546633),(997,139101979811997),(1002,657604719426961424),(1009,2150079035656061487387155575750660),(1013,56631627399206),(1018,684627416702812184),(1026,869299194304921745),(1029,60480052568102),(1034,55528894308372),(1041,344401149934301023404472357892697667051545),(1042,105565196886068),(1044,56631627014151),(1049,711649014467035166),(1057,138550545489972),(1059,106115489849489),(1060,1031448024491663561),(1061,1031448023216103557),(1062,1040432680737775752),(1063,963850593599782998),(1064,1031442526463713481),(1065,9335079424828760301736),(1066,495452590638030889),(1067,9261130317297867784340),(1068,59380540940324),(1069,1139534415078359193),(1070,1013430876867518665),(1071,3726625152843020312601),(1075,80273342496822),(1083,8560302678878136615108),(1087,810728206269186100),(1095,869278299288141848),(1098,1035908187637710950),(1106,76169742915970285777748092),(1108,1008886589873487968),(1116,1071986468787191953),(1118,47833118335007),(1119,3984965149812410720297),(1120,55529364168745),(1121,1139534415280119956),(1122,123709555220625),(1123,1134992872366907445),(1124,125357748715625),(1125,66498779238557902041153670),(1126,604183654732200676539210301577),(1130,126459139653737),(1133,990890882390327348),(1140,9335065917328211706009),(1146,105565196656692),(1151,123709823361169),(1155,8302025735049220522000),(1158,15504023750),(1161,1139514613868970012),(1162,8560329705972452130985),(1163,12953575596),(1164,108313439240333),(1165,46733271146521),(1166,73751596286481079238598804),(1167,139102986346669),(1168,14497276102),(1169,463922444504735766),(1170,382835107532316694),(1171,66498779261075900178079878),(1172,47832917008415),(1173,139104060408021),(1174,14497276054),(1175,118761685508249),(1176,1013428127551529110),(1177,972894630990749829),(1178,32988905840665),(1179,35737684910105),(1180,9334935305786890158132),(1181,1067469668241670228),(1182,1139546511787262172),(1183,9297884160865784561694),(1184,123709554892945),(1185,833250047998459944),(1186,106115691282591),(1187,139104597278908),(1188,990910679572979865),(1189,855780697969049742),(1190,35737819144214),(1191,8006643616846426308648),(1192,35737819144217),(1193,139102986404021),(1194,139102986444981),(1195,7969862734086948462728),(1196,977365238222061640),(1197,972876485625561140),(1198,977365238222078024),(1199,64987179143083960426365063),(1200,137455463833759),(1201,9335151505515361149124),(1202,8006751703236677795904),(1203,73753182891143743537709225),(1204,135254427492423),(1205,833265441161150488),(1206,9003024536647971217609),(1207,139104597409980),(1208,869296445055221784),(1209,1139531116543467677),(1210,1112492474403037332),(1211,106115355779241),(1212,954869236693827668),(1213,7969952819276588228756),(1214,869298094524932256),(1215,139103590645948),(1216,139104060145843),(1217,9297848145814540156980),(1218,139104663273524),(1219,32039854985043497118449708),(1220,139103590490308),(1221,76473782561670217097289904),(1222,9002970478057333629075),(1223,869299194305118377),(1224,968384434159108228),(1225,1130534363924660398),(1226,1139548159443902652),(1227,1139548159443738805),(1228,869295894964723865),(1229,118761685328007),(1230,1139548159443640477),(1231,34088551702553),(1232,7896039713597162946600),(1233,1139529467276009620),(1234,1067478469435760772),(1235,105015844151461),(1236,139101979771037),(1237,574473697957081921931403395206),(1238,139102516584605),(1239,6641553030194527731764),(1240,7895931627206777421888),(1241,725165861937872960),(1242,139102986403949),(1243,66800272805682562840428701),(1244,126459139391593),(1245,1139541563179573456),(1246,139102986657946),(1247,1139534415280079053),(1248,139103322153148),(1249,1013428677374107801),(1250,1013430327178428571),(1251,8523301086745796616327),(1252,1139548159779184797),(1253,1126020867819806867),(1254,1139538263033618601),(1255,8560320698775009566884),(1256,7416460413525734768776),(1257,9335151480773329322132),(1258,126457260343401),(1259,16980558062),(1260,56628539998215),(1261,463926290647785513),(1262,139100905971886),(1263,139102919057565),(1264,9335160520960953245874),(1265,8412616123095850721344),(1266,869299193499615293),(1267,864738961506115607),(1268,130857454665901),(1269,9298230997419579539660),(1270,463926291520200745),(1271,436896994691325960),(1272,106115221414045),(1273,810733700538114069),(1274,9298203973619302129836),(1275,3726571104149598183449),(1276,184665178586136593),(1277,8412616116498780954676),(1278,83015275585556),(1279,1026930671908069430),(1280,1040433780048076967),(1281,46732801245209),(1282,3837251568591855493145),(1283,88512363921416),(1284,106115557138606),(1285,120960977199261),(1286,7379400274594278998037),(1287,9002839869819446468756),(1288,756683907134595081),(1289,8560320698775009263749),(1290,3800308532600386084889),(1291,864776896871931929),(1292,7895855029175781105673),(1293,2150190451166623586725042732548100),(1294,58337681405931764137058449),(1295,292764214899236889),(1296,139104731644094),(1297,86867257270295),(1298,463926292795432998),(1299,1130533811484336284),(1300,238708374114467845),(1301,3726571094801937383432),(1302,7896107230754913853449),(1303,135255903658143),(1304,1139529467276009625),(1305,66499000599473590939918484),(1306,130857454641328),(1307,7121298997548305088657),(1308,702645110458204181),(1309,72241914774010535626440844),(1310,391847256132993055),(1311,7121303501147932459156),(1312,16443564239),(1313,869298644079460476),(1314,73752887558569537844977832),(1315,8301904129064263073949),(1316,55528894136325),(1317,9335065929974206242976),(1318,869298094524858527),(1319,123709555335328),(1320,215511728767022),(1321,7674638256168252850309),(1322,9335043399330276221076),(1323,619028357324096065914090545309),(1324,68009752068147399820951688),(1325,1108009217821417622),(1326,846777897163235461),(1327,126457259827241),(1328,95668787273879),(1329,88255422209536210590040068),(1330,139105000005820),(1331,123708548317337),(1332,846777897163456533),(1333,8301904132363334844569),(1334,972894630655205529),(1335,104460584804390),(1336,1071983718196297894),(1337,8560316177031829520541),(1338,1022418282630906004),(1339,1126035159524974767),(1340,1031448023216283817),(1341,8707800057628622971040),(1342,3837283095438514528273),(1343,16980418780),(1344,9298023808193663434908),(1345,8449437547608159715461),(1346,117658348609669),(1347,468430991934431270),(1348,15503728817),(1349,7859218307238809895077),(1350,3837377677628094857224),(1351,9298203975272059240620),(1352,8301904129064263057567),(1353,954848893111279751),(1354,1071984270032773325),(1355,968380035106078879),(1356,139101174472878),(1357,9076870068535266418886),(1358,9002984002597694808197),(1359,139102986608813),(1360,16510337196),(1361,16779231295),(1362,1134993975838171159),(1363,869295895300382880),(1364,9261364533069014925476),(1365,65289890352963815388422277),(1366,9298185943824139460677),(1367,125355601207437),(1368,968391031027835033),(1369,391848905400434719),(1370,76472970819332340091953300),(1371,8449437547607555735699),(1372,8302007721203017785480),(1373,1044961021591658672),(1374,8486403092793753395252),(1375,129757875667113),(1376,1139545958541377694),(1377,7859141737249454235781),(1378,1026930676807311390),(1379,1026937276695650388),(1380,123709823844559),(1381,1026930678283706420),(1382,1135032463845720169),(1383,108309143945317),(1384,1040457420756091049),(1385,869295894964854944),(1386,138549740183592),(1387,7047444454062500708488),(1388,130299108040772),(1389,1139545958608470197),(1390,3911092592480805240836),(1391,3726656680789190877209),(1392,139102919237789),(1393,106115355779217),(1394,941309501624598536),(1395,1787959290313760772),(1396,495453140528062505),(1397,16779231343),(1398,8302025742749292298392),(1399,7969822190145161560199),(1400,611611296037914189755713912985),(1401,139103590686877),(1402,604183654732200676539210301572),(1403,7859159753297432559764),(1404,34088551653395),(1405,16980304062),(1406,106115690315806),(1407,247715573772001300),(1408,1139531664151920812),(1409,9003056068993060610221),(1410,139102650900639),(1411,292756517445337105),(1412,108313439338637),(1413,130857722839121),(1414,1067478469435760805),(1415,604185167070210942827740045460),(1416,139102516682909),(1417,468430990793433129),(1418,118761685901513),(1419,1139528917520589001),(1420,8301750990182512992398),(1421,4575283472122610548773),(1422,3837377677628564643848),(1423,495453140528324681),(1424,32038784961280736659415046),(1425,1319612970976264268),(1426,1013416031648350367),(1427,1098999269854715973),(1428,1031445275444158665),(1429,391843405828882440),(1430,328785314934104086),(1431,972895730502197383),(1432,9003024538847128756372),(1433,1139540463198052540),(1434,1062977070509400240),(1435,454914145604149268),(1436,123709555286176),(1437,123709488177312),(1438,9335160520961087512676),(1439,139104597016749),(1440,7121289985949593681950),(1441,869298094323605664),(1442,9224480056519031562418),(1443,1098999269854716037),(1444,73751743860435318383739014),(1445,869298093987979421),(1446,238708374383042582),(1447,4575283472122610548780),(1448,123709823819977),(1449,207996898847158476719700115462),(1450,1581231),(1451,96218006151318),(1452,1013430876733087897),(1453,32038895664264827462058000),(1454,247715023881969684),(1455,1639378441399271473),(1456,25390246441303524251942918),(1457,1108003720128962710),(1458,16980435159),(1459,711653963477475462),(1460,123709823836361),(1461,8117540287063193264261),(1462,123709823385745),(1463,869298644079050780),(1464,1108012517094449353),(1465,1044962122311262409),(1466,2048231),(1467,30830486416546749686530052),(1468,1695934),(1469,46733271146525),(1470,30239858483222),(1471,30239858483238),(1472,14430027926),(1473,563007134804648013),(1474,973052004444798119068997853213),(1475,8043649714781443809426),(1476,468429891147571241),(1477,65289927187903518518485139),(1478,1040450275608412310),(1479,1139540463197888669),(1480,262473817100029646078455365636),(1481,65289115531152180200521876),(1482,58337349301477045922070652),(1483,65289410679062857111486612),(1484,1013430876733186201),(1485,57181517635663),(1486,4564086908846476721885485191299097),(1487,1031443076219478164),(1488,609136625549358437523493552262),(1489,382823562458898454),(1490,68009936535594184767340680),(1491,68723033743380),(1492,139103590424749),(1493,9297920205609078169724),(1494,1013428677307007121),(1495,68010047216058627024666772),(1496,3579060193705750372372),(1497,1098997070630068372),(1498,127008090284239),(1499,1013430876397641885),(1500,135254427492487),(1501,972895730904801415),(1502,562996687028002841),(1503,9076770979995400331399),(1504,1139541011276013700),(1505,328780366661992465),(1506,292751019887214600),(1507,118211795427478),(1508,73753072026006976002859156),(1509,70126220906298579530875015),(1510,139105000005852),(1511,138003206561927),(1512,1013430876934512793),(1513,1013428677709660317),(1514,1013428677710028960),(1515,8818485025670910410912),(1516,1062977069368484009),(1517,184665178586120209),(1518,968373436022988947),(1519,391848903789715464),(1520,1071986467646464175),(1521,14765744282),(1522,123709823844557),(1523,14027448510),(1524,70126220906302428560302276),(1525,8302025743848334467232),(1526,8781695141207319584934),(1527,1013428677374386329),(1528,126459138875446),(1529,16980418748),(1530,1126035159524958375),(1531,2150190451166623586725043672072196),(1532,1062977069301235887),(1533,1049465172316979241),(1534,9076834030941080502472),(1535,72240106916522971331068040),(1536,1071986467579347120),(1537,9003002018100078125204),(1538,6789194545579271716903),(1539,8560302678878136598664),(1540,201218077605927),(1541,1139534415280120004),(1542,139104060448981),(1543,604183656060510379330172518532),(1544,125907840344228),(1545,9298028309044914290812),(1546,8560320698224448217257),(1547,98967322140813),(1548,9298059812248247607377),(1549,981901280825409620),(1550,127008090284182),(1551,9002857887516893552804),(1552,1639378441399214124),(1553,544759510679549850211432243333),(1554,591805464962424588981524570308),(1555,1071984270166999238),(1556,1071984270166769830),(1557,127558852591782),(1558,604186074354943536044875022504),(1559,68723436593188),(1560,981897982155882520),(1561,959366236768223379),(1562,139103322202266),(1563,981889732597473426),(1564,47832917008409),(1565,9335178535359059845294),(1566,1008926177124515936),(1567,238707824627228694),(1568,262474421489161483201370275844),(1569,1139516820744765464),(1570,855740560827670569),(1571,47832447107097),(1572,968391031363379333),(1573,7121298999746992775313),(1574,468429892288585764),(1575,56628540153878),(1576,1026932878649892999),(1577,16980492503),(1578,869299741644218392),(1579,336239524596675454680713333567938513543316),(1580,127008962699465),(1581,139104597156028),(1582,70126220951342272520454278),(1583,1031442526463664276),(1584,16980435134),(1585,1556591),(1586,46732801286149),(1587,7822122094977765023765),(1588,73751411801025943365296276),(1589,954848886466486293),(1590,7969961827025531617414),(1591,137455396724895),(1592,864795044384989340),(1593,8560329705974398263431),(1594,46733606690845),(1595,262470492295739760873408970758),(1596,990909029500002437),(1597,7969822190145161552008),(1598,123709554950237),(1599,7121289988698641997972),(1600,137454927143102),(1601,1008926177124515965),(1602,105009199374361),(1603,15504023718),(1604,9076870068535266394247),(1605,3837386685927331012676),(1606,65894464024312463240667261),(1607,1071986467176579241),(1608,463901001410486280),(1609,56629010030633),(1610,139625333820366856),(1611,1139532208941039644),(1612,9297870650066969813079),(1613,62871559003799853940744334),(1614,463918594066292761),(1615,909375),(1616,3837283095438648614929),(1617,8302025743848535761041),(1618,137454927274174),(1619,55617081739906142700634246),(1620,391843405828792327),(1621,4058752127206894788649),(1622,1112492474403037348),(1623,1013427028106674333),(1624,14647106637931078631428),(1625,1139534415213011077),(1626,4219246329085289787507094672441476),(1627,3394583752918373408805),(1628,16779165911),(1629,1139548161256030396),(1630,8560104494653659881605),(1631,70125630574459423940616337),(1632,454910296507981865),(1633,468430991934283783),(1634,1949759),(1635,1062977069368598727),(1636,3837251556495415607321),(1637,1108004270018715783),(1638,1035941177416278183),(1639,11073454133),(1640,1035941177416278159),(1641,17614360175956980680714984742052864004),(1642,247715573369307155),(1643,14905203422929881440260),(1644,851216067862069280),(1645,57181517373487),(1646,1139536614571671721),(1647,9113790580479540109508),(1648,1139537714418548893),(1649,1139531664151330880),(1650,1099008066954502340),(1651,8301904131263621701780),(1652,9298190405637694103591),(1653,626467786025566774630070681732),(1654,1013428676367474833),(1655,15503728799),(1656,869283249036984348),(1657,981897982156111924),(1658,119860593524790),(1659,1013430873175277584),(1660,1135026966690889852),(1661,16980435151),(1662,1035947774888738918),(1663,138548666441752),(1664,16912228406),(1665,16510730467),(1666,106115624247465),(1667,106115691421877),(1668,139103724937391),(1669,130307497402559),(1670,9003056068993060544681),(1671,58336611337101117405700117),(1672,125907236135081),(1673,7121168344774290382871),(1674,1139516819939516569),(1675,139101174407337),(1676,1139516820946231456),(1677,9335065917328412975257),(1678,1139516820744904864),(1679,1433759),(1680,139100905971871),(1681,1139516270989172894),(1682,1139534413400637597),(1683,684593876228808725),(1684,12819202207),(1685,13892944031),(1686,1013420430365892761),(1687,810733705034899477),(1688,1139542112129917085),(1689,1139534412461113501),(1690,139102986346655),(1691,123158188236896),(1692,864771401797632125),(1693,869295894964830368),(1694,53199193144132843315757192),(1695,725165861938110560),(1696,12483698857),(1697,7416428880081804624008),(1698,391842306719981593),(1699,1139516819939524761),(1700,8301899612812734611484),(1701,55617081744409742328144007),(1702,139627533044989972),(1703,391830211957825556),(1704,1013398437112578076),(1705,684615317376630808),(1706,137455463948487),(1707,495452590638293065),(1708,7969898772232433639560),(1709,139101979713705),(1710,981897982155915292),(1711,139103724642493),(1712,1139548159443640494),(1713,139102986346670),(1714,1071980419862626473),(1715,55529699713069),(1716,557123798466478649833511174172),(1717,3837305613436785328133),(1718,455616342612931225477283119236),(1719,1071986469055627433),(1720,1842018978516606982),(1721,123709823770784),(1722,617040981396758548),(1723,9335097462319832473769),(1724,1013430876934242449),(1725,1062963875161702575),(1726,1139536614974103716),(1727,1139536614907035805),(1728,139103590490293),(1729,262470492295739762519723646982),(1730,1013431426018943123),(1731,1044948926493696159),(1732,6641476425017444212745),(1733,9335065932723052249140),(1734,328776518169952263),(1735,1062975419631083653),(1736,1112516666678870180),(1737,126455716831366),(1738,1013430876934611104),(1739,1062977069167222960),(1740,8560226109437797523465),(1741,1044961021591421101),(1742,106114214764697),(1743,7121271971552024567961),(1744,139103590424767),(1745,1139544860908855453),(1746,436871705521209361),(1747,7121289985950399856799),(1748,76472860120867245636517928),(1749,4706083592785844875715963922743428),(1750,626473226745008739487162171551),(1751,8301904120267162320926),(1752,139104597369025),(1753,1044962121036144816),(1754,139103792062657),(1755,8560320698774204096645),(1756,129757942775919),(1757,139104731275436),(1758,139104731570369),(1759,1026943871617933408),(1760,1139542112867983549),(1761,139103724642409),(1762,11073396756),(1763,139103724708033),(1764,76472823101268406066479176),(1765,869299194305052705),(1766,981897982156275784),(1767,1139536612759666865),(1768,137451839209536),(1769,139104127238318),(1770,1139541563179245741),(1771,1103502869683200157),(1772,486445391383175204),(1773,328798508603850769),(1774,7084410015749225414812),(1775,32988905971753),(1776,127008694264009),(1777,3210062261837581459476),(1778,1139544860908814510),(1779,1139544860908699805),(1780,1044949476652220591),(1781,1044948926493753519),(1782,328780366661976081),(1783,328798508603834385),(1784,292749920375586836),(1785,6198808653876867432469),(1786,626473226745211425662065836223),(1787,702608274738290709),(1788,7379508363184359145493),(1789,8486204891529061244949),(1790,8412417914134711410709),(1791,8486204919017993052181),(1792,1035953270701236276),(1793,1035951070872674400),(1794,123157382438964),(1795,1035953268822188056),(1796,65894058146376852752597022),(1797,124809201172684),(1798,9335047913926496157736),(1799,1139544861647274177),(1800,7637807818416556523665),(1801,9335065932723455115348),(1802,1040457422299799716),(1803,5829819668180561502217),(1804,105015844151468),(1805,9335047913926496059420),(1806,1139534415614607388),(1807,76472712488368409822077089),(1808,1026935627428962436),(1809,31435797881075160949530649),(1810,1031444175731146949),(1811,4949472510447885535449209307201684),(1812,3837287601237500936200),(1813,67707852749234655196283013),(1814,9335047913926496256052),(1815,626466576952128180762405568644),(1816,55528894210053),(1817,1139531116745236676),(1818,436865108451442708),(1819,436878302859436054),(1820,5829608024288386064409),(1821,76473007658774543270641692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970120,get4 s1970120 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970120 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38f641f8d451041 0x38f471c88231019 0x42440448239622 0x208c71e8e3904fa) (w 0x120c3fb48239622 0x196c30085610bca 0x245c3498be70d76 0x1ffc336867d1862)) (q (w 0x25bc2ca85af1c0e 0x1b9c36b894714ca 0x30c2241c3410f2e 0x155c2d786ff1802) (w 0x245c34a835701d2 0x120c1d083cb1532 0x120e3cb86d70682 0x52c2418c4f0fd9))) (q (q (w 0x1f9c3f485d703fe 0x120e58888231002 0x1a2a600c1431c6d 0x205c6ae8d5709e2) (w 0xaec3db865b0996 0x3b402e82430e5a 0x5c40ba835501f6 0x330c3cb86d706a6)) (q (w 0xddc13a8c3919b6 0xd0471d881f0c6a 0x252a1a9c1431622 0x105c3e38a990176) (w 0x9d41a981fb042a 0xfcc588834106ee 0x2084627880d0286 0xd4e58881431802)))) (q (q (q (w 0x2a6461885af128d 0x1c4436b86950d26 0x1e5c24183f306a6 0x120e3958a9886a7) (w 0xd0449483dd0826 0x5bc20947c78702 0x1d844c3416f92de 0x11642a1887510e2)) (q (w 0x158413e82810bca 0x16544dc866d06ee 0xe8c4a38a6512de 0x1d8637383a1075a) (w 0x21a41278b9f10e1 0x1cb422a88750eba 0x158413e828107ca 0x52c1bb89291986))) (q (q (w 0x27545cf89b890eb 0x3a4078810110ea 0x1f1c3b0835706aa 0x1b5c2eb81ff0296) (w 0x1bfc647844c8ec3 0x15642ab8d7d1556 0xd5c1aa80e90486 0x1a5436483a10dae)) (q (w 0x5bc54c8405042e 0x1b5c1c083411a32 0x276c41e444d8f2e 0x299243ac3a114ca) (w 0x230441e894b8906 0x20ac64983dd10ea 0x1b9c2ae8761089a 0x2a64202872a889b))))) (q (q (q (q (w 0xe041a08d1902de 0x240a43ac6d70ec3 0xe845908a65102a 0x40400049879216) (w 0x261c460835706aa 0x5342a2827707ca 0x21d443983771252 0x11344858713107e)) (q (w 0x313c40640018dce 0x2084404814b10ea 0x251a000cb110002 0x1b5c706844d8906) (w 0x12d2241c3f316f2 0x1b5c4a38a650b5e 0x2a62404c7970dce 0x1b5c3bd880916ae))) (q (q (w 0xddc09883f316f2 0x16bc226477b84fa 0x3454241877b19fa 0x2de410f87970dae) (w 0x61a9800107e6 0x5c440980e91345 0xd4e0a582051a8a 0x180430285a11635)) (q (w 0x10fc28688b30bca 0x12a425581ff0846 0x28c4046865b1026 0x116422a85431156) (w 0x175c378856108a2 0x3a41ab444d8296 0x29945cf83a108b3 0x18d431d88b31156)))) (q (q (q (w 0x113462788648b43 0x52c1a987f30b42 0x1c140d683d686a7 0x7942d78593153e) (w 0x347c1d386d716f2 0x22aa226c6e70f2e 0x108c28685211916 0x3a42ac82e90d72)) (q (w 0x37541d0863306ae 0x79433e869312de 0x30ec1fa85af05aa 0xd4c4188d1f089a) (w 0xd4436b8001116a 0x2042000c7970dce 0x2c443f883539a8a 0x2c2c2f245a1905e))) (q (q (w 0x2b3a3bdc5950dfe 0x24ac2a9889f0cda 0x1a5436b877b14fe 0x1dee1dd8a990cc2) (w 0x227c4c3c66d0c71 0x18f43bd8a6512de 0x175c0ff887510c6 0x1b5c2d0882f1022)) (q (w 0x44508b110dce 0x268e68f8a988ef7 0x268c4a385af19e9 0xfcc5bc87970dae) (w 0x444980010ef6 0x6373871b16ea 0x1dee1c0808d13a1 0x27461a083810825)))))) (q (q (q (q (q (w 0xbbe33a864905dd 0x313a518c13d1699 0x245c3954aab8296 0x2c2e1e58acf9532) (w 0x196c1ad8e391861 0x17742ae85850682 0x2c2c4a385c10b5e 0xd040b74b578dae)) (q (w 0x1b5c5858b570702 0x1f9c41185a096af 0x1b5c5ab87611622 0x10541a2823c8b43) (w 0x19f448b838502de 0xd4436b8b0b12de 0x16862d085dd1622 0x245c0b7818b082d))) (q (q (w 0x21a20c5c96f0cfa 0x52c2b08aab08aa 0x245c3ba818a8ec3 0x1b5c585896f0cfa) (w 0x62e36b8db10b42 0x19b41258dd919f9 0x251c4b788090b5e 0x2de43cb86d71346)) (q (w 0x30c22d0c48307e6 0x16bc70d8cf51802 0x1b5c68a89a3128e 0xfcc5bc87971622) (w 0x62c1f98c610b42 0x52c2b0418b8002 0xd5c00f80d68b43 0x2a1c2b0814b06aa)))) (q (q (q (w 0x1d8444940d788aa 0x224a3b0c8310bae 0x31843bac3dd1252 0x15f43b088b51047) (w 0xc45947619062 0x204c07488c10b8a 0x4f41028a3102e2 0x21943b087f30b0a)) (q (w 0xe8441885dd0aba 0x11542d088928ec3 0x20c44118831116a 0x1aec24d855a9047) (w 0x17146f3832b0d2a 0x28c40b8881301d2 0x1fcc32d813d040a 0x1d8441189651156))) (q (q (w 0x20c42eb86d70a7a 0x115463088b48ec3 0x208e49485a107ba 0x208c4b28d450fe5) (w 0x1c142e288131126 0x14f441885d70ec2 0x17923b0c6e70dae 0x1f4c10883750abe)) (q (w 0xba435c850d0a4e 0x19f40f2896f0d26 0xb5440985950b5e 0xf741fa83a71876) (w 0x1d8422688931a3e 0xd4436b871b0f2e 0x60c586e70002 0x21620c5c49b0d75))))) (q (q (q (q (w 0x227c1b682118486 0x1136365887b1142 0x245c3cb8b7919e5 0x251c2d7896f0cfa) (w 0x1cda2afc6d71616 0x90c415836d040a 0x1cde5118859193a 0x1cdc41e8aab10e1)) (q (w 0x345c3cf837d1aa6 0x245c13f86cb0abe 0x19b43738a650de2 0x1b5c585896f0cfa) (w 0x1140388b768abf 0x5c40ba85610a8a 0x1e7c1be8801076a 0x13c443989b904fe))) (q (q (w 0x33f468b873503fe 0x20fc41087131206 0x1e5c588855f1116 0x16bc3738a651b62) (w 0x2c2c4b7866d128e 0x311441540458dae 0x20fc41e8d170e6a 0x36c402285d7105a)) (q (w 0x1b9c5858a650dae 0x25c45118170808b 0x345c3cf80e903fe 0x21ec226882f1022) (w 0x19b43738a651b62 0x19f40228dbb12de 0x2c4436b8b0b12de 0x104a022c71b0002)))) (q (q (q (w 0x27721dac34106f6 0x10b4391444d8e56 0x52c0ce844c8abf 0x25aa226c87d1062) (w 0xdb465680e902e2 0x1c4e36588590486 0x2aac389819d1441 0x1b5c4b7866d0296)) (q (w 0x1a4c3738a651166 0x21f44a985af03ca 0x1b9c2268dd10f2e 0x21f44d6881303fe) (w 0x402288931062 0x311443340458e36 0x440058d170906 0x16bc0078cfd19e6))) (q (q (w 0x2de44d189471012 0xfcc36b87971b62 0x120e0a18da4889b 0x1c4e1bd825906cd) (w 0x1c4a2a8c5510c2d 0xed46d689450d9e 0x1cde1e3834106f6 0x113602280010899)) (q (w 0x7943b0c3f516f1 0x34d468f85af0a36 0x113443e86e70f2e 0x6000871b008a) (w 0x155c2c2865b0315 0x1d405c40458ab6 0x2e602780b880eb 0x62e1e58917042d))))))) (q (q (q (q (q (q (w 0x1ae2226c9a50ab5 0x1fa2404c67d05d2 0xfe2411c14b0286 0x30ea4b2c2cb059a) (w 0x38921fbc6e707ee 0x25ae5e68cdd0dd2 0x22724b8c6e91799 0x23e447d881d170a)) (q (w 0x2b3a4d1c88710de 0x30342db89470cfa 0x268e4d187c29463 0x268c518c6d71461) (w 0x268e36b8db11622 0x100c543cb791879 0x29fc4b78c0d0b5e 0x100e33a86d70f2e))) (q (q (w 0x36845f38e1f14f5 0x16bc1dd8c3d05aa 0x2ea453f896f181a 0x29ee33a86d70f2e) (w 0x29ea567c23710b5 0x1bc438e89a30806 0x22fa201c3fb0002 0x2ccc336855b0846)) (q (w 0x205407488c10742 0x190c4d1c5b70dae 0x2a643308d7a94f7 0x23044434b0b8776) (w 0x23ea5abc0010742 0x19b431c8b8596ea 0x1b5c47c8b5712de 0x4373888710de)))) (q (q (q (w 0x30061ee837296af 0x23ec44e827d16f2 0x29942d782ef187a 0x1b9c3cb8b5714fe) (w 0xbbe00086d710de 0x58c6b488bd10c5 0x15ec0dc89730386 0x2d441ca84cb07ae)) (q (w 0x1574378886517c6 0x32743ff41638b6e 0x227c48184cb0af6 0x268c59e86e116a2) (w 0x58e2db86d702c6 0x1bec0b18b751371 0x29ec3d641638cfa 0x19746fa4973896a))) (q (q (w 0x1a4c2bc86e10e22 0x16dc36b8ac902da 0x58c4b989a38a46 0x100c60686fb0cf6) (w 0xf8c61c416385de 0x282c3f7887b105a 0xe5426583d70af6 0x268c6798be316a2)) (q (w 0x21f43738797153e 0xbbc2db840302c6 0xbbc2db86d7128e 0x100e2db8a7e82c7) (w 0x2a1a0b1c2ef02c6 0x1e5c4aa87350b5e 0x1b5c08e80b085df 0x127412287dc8df7))))) (q (q (q (q (w 0x5d42c2849b00d6 0x5c407485570ab6 0x1bec3fe820b0286 0x26b440e86d70aba) (w 0x24ac3368695113a 0x9f4512424593ba 0x29ee3738b8512e7 0x148435c830b16f1)) (q (w 0x1bfc61e8a7b11a6 0x1a5444e82450b5e 0x275a122c79713ba 0x234c36b811d18ae) (w 0x36c349889d14f6 0x16bc61e886f11f2 0x275a53dc79712a6 0x1a4c53d83870f3e))) (q (q (w 0x9144a985af187a 0x21bc3cb82ef1162 0x5d2122c8f91b7e 0x9140b142ef8412) (w 0x47448e42458002 0x23ec22a848c923b 0x1ad435c86490a1a 0x154413382d50d2e)) (q (w 0x30f448e87fd00e2 0x1b3436786e90b82 0x373c269897f0c8e 0x1b5c1e38dc914ca) (w 0x20ea2a8c6750bfa 0x227413e8d1f1566 0x25bc4ee8d0911f6 0x91433a85511162)))) (q (q (q (w 0x58c00086d710de 0x58c2db8954848b 0x15ec4614551848a 0x44c226491d823a) (w 0x2f8c5a881af0012 0x303469a89a31862 0xe1c42986e70f2e 0x16dc4d686d7123a)) (q (w 0x11362a8824502c6 0x15e42ad8b0d13a5 0x30342db86d71186 0x7946f88d5c93a7) (w 0x34d44d181af17c6 0x1e5c37385b7135a 0x214c4e980e90226 0x288a429c16b070e))) (q (q (w 0x11342db88531a6a 0x58e2a88163048a 0x1914126842d0c09 0x9142018162849b) (w 0x91654c8de482c7 0x9141a086950089 0x110416944038dae 0x161424f849d0622)) (q (w 0xb2c2ab855b008a 0x21d42ae840285a7 0x10b61d083568807 0x221c20180e9128e) (w 0x1d445444038dae 0x44c0928c3d0a4e 0x2954374823d0cf6 0x1cdc4cb8b430e0e)))))) (q (q (q (q (q (w 0x26b41e3837b025e 0x1b5c12282cb0806 0xfcc5bc40758682 0x1ff46a2883b0807) (w 0x171440e888710ea 0x42e085af187a 0x40b180751a2e 0x1b5c06580b080eb)) (q (w 0x350a058c92b0cda 0x30ec1c88273061e 0x234c630808d18f2 0x2a7c47c86410e76) (w 0x2c436b86e70e0a 0x2c645888f9110e 0x32e495866d0df5 0x1cec469808d1099))) (q (q (w 0x2c0406588f90c82 0x23e454f80b106fe 0x1a2c6ab88d28163 0x1c8c35a87af0cb6) (w 0x23ec14182810cfa 0x2dd41b98d4105aa 0x347c5bc83dd07ea 0x22f408080f11076)) (q (w 0x1a4c27886e706ae 0x22c4443889d0752 0x1e6445e889c8197 0x30f4065811d06fe) (w 0x2c42e285af103a 0x2c63cb88b111f2 0x20746f3832b05a5 0x1ff41ab80e901ee)))) (q (q (q (w 0x1b5c37387050742 0x3a402240cb910e 0x22740a1855d02e2 0x207419586950416) (w 0x2a7c06589ad1602 0x22c43fe86d70aba 0x32e30c889c808b 0x22c4105888701ee)) (q (w 0x347c4a8883a8203 0x90c42c8b8484e7 0x25bc1a4866d06da 0x3a413989dd0a36) (w 0x50c10586e702e2 0x171440e8101113a 0x22c405887fd008a 0x58c36b88f900ea))) (q (q (w 0x170461e40458002 0x2c64b580758b5e 0x35dc6a08bf905a9 0x195c33a86cd0dd6) (w 0x2f9c1c88d408203 0x299434986b30d6a 0x19d432b80b10202 0x60b18001008a)) (q (w 0x2f0a022c3f10e21 0x28c400040b18412 0xe8422c81c084e7 0x7062db857b1382) (w 0xb5445e8d1f0fd1 0x2a7c6188be3072a 0x7043f98797128e 0x2f8a0e0c5b70dae))))) (q (q (q (q (w 0x2a7c67983d7072a 0x216c1158797128e 0x7042db86d70fde 0x132c3cb8cf48383) (w 0x7043f88b510af6 0x321438841c18b6e 0xe5416a869505a7 0x1164713444d97c6)) (q (w 0x2e72226c3a1089a 0xe5455e83d70386 0x22046798be316ea 0x251c54f844d1596) (w 0x16dc36b86e70f2e 0x3ec654872c889b 0x2d44226449d81da 0x1b45ef444d8b6e))) (q (q (w 0x20bc489889719ee 0xf5c68f81b90386 0x251c5f1839505aa 0x33d42db8a9f0dae) (w 0x11345a881c10f2e 0x303a0e0c5b70382 0x2f8c0d780090226 0x20cc26287f487af)) (q (w 0x3c008811d01d2 0xf5c0f2800b1c4e 0x26b436b87971a6a 0x16dc48f8b0105a2) (w 0xf5c34a8d6487af 0x16dc48f8b010656 0x31442ad41c18382 0x377428581c908fa)))) (q (q (q (w 0x1c446b98c3b0626 0x5b43498a9f0dc2 0x16dc36b86e7128e 0x1d720e4c5230972) (w 0x5d41f083df093a 0x50c61c8d6702e2 0x7262ae81c887af 0xc4c28580b908f9)) (q (w 0x34d43888d730476 0x1a5c29184c30972 0x1aec328891f1602 0x1574580832b0d2e) (w 0x26b448e891f0a46 0x16dc5a885b70392 0x1b5c5a38e2e8173 0x2e40e041c98b6e))) (q (q (w 0x2e6000816304e6 0x2e45e6810112d5 0x60b180010b6e 0x11205cc9291075) (w 0x40654c80458d3e 0x265c13086cf06cd 0x18720b1c3c706f6 0x9ce61c81c1993e)) (q (w 0x15e428f444d88aa 0x127e06e8126893b 0x13162bc85290bdd 0x302a0ebc76d03ad) (w 0x25cc44c451f9c4a 0x14a649488368a4f 0x31841ee83f31132 0x14f4435852711ca)))))))) (q (q (q (q (q (q (q (w 0x175c06b45278002 0x34540b788370742 0x220c1a082950702 0x14f46d888e51a2e) (w 0x9cc3fc40d78002 0x289418280d702df 0x115429386411aae 0x1c6c4568db111ca)) (q (w 0x14f444c80010a7a 0x1a244eb40d78002 0x19446da45519aae 0x1afc2a886fb91ca) (w 0x1c6c456852701ae 0x233c470853d0002 0x35e29e800111c6 0x25cc293cb7511c9))) (q (q (w 0x1b9c000853d10d6 0x447188cf1132 0x157c24445518a7a 0xc1434584f50a8a) (w 0x11546ab8a251986 0x1f0c3e0878b0df6 0x437883fb0e3a 0x1ae22afc6410a7a)) (q (w 0x350416a85230cfa 0x1afc1fb83f51c26 0xfd668f89d70e22 0xfd41fbc8bd106d) (w 0x429e8d570d12 0x1b9c2af88ad0a4e 0x22642ee80010a7a 0x233c2a880010a7a)))) (q (q (q (w 0x35c29e800111c6 0xfd60a1817481af 0x22b43738da11295 0x14f400080d70e36) (w 0x149e29e800111c2 0xd0437386571315 0x1bc438d88ad1276 0x384a2a8c6d50bfa)) (q (w 0x1b5453f896f0202 0x14f406b85270cea 0x146c6ee41018002 0x1ae440483910616) (w 0x384c29186930e22 0x1b9c53f896f0b7e 0x437881011276 0x35c36a85fd0a7a))) (q (q (w 0xe0468d40d78a4e 0xb6e13e82da8203 0xb6c44187350e21 0x190c47388550d12) (w 0x371c472886b11c6 0x2264000853d01ae 0x85a16dc53d0002 0x36042c68c2d0d92)) (q (w 0x24ec5d48da10caa 0xb6c36a85fd0de2 0xb6e000853d01ae 0x429e88e1037a) (w 0x34543e388368a4f 0x429e85271132 0x1bee63383568abf 0x1d9a39bc3a1079a))))) (q (q (q (q (w 0x17415d8d59006e 0x1cdc20b81fb02ea 0xddc22883dd04ea 0x16040a182731872) (w 0x239431a855f0ff2 0xd046e388831132 0x35c2ae8d170cb6 0x14f400088e30a4e)) (q (w 0x429e88e10aa2 0x447081bd0a4e 0xcbc54c41bd8a7a 0xfda293c58d0cd2) (w 0x177424089591386 0x14f416d88ad0a66 0x15460de80d70002 0x1fe41eb83ff1181))) (q (q (w 0xb6c45688e70aa2 0x1546000853d10d6 0x347c70987610a35 0x239433888371a6a) (w 0x1b9c2a888830cbe 0xb6c45681bd10d6 0xb6e29e800111c6 0x177424089590bdd)) (q (w 0xb6c44c45518a66 0x384a16dc0010a7a 0x14cc32a86b30d26 0x17f4378893b14fe) (w 0x429e82db0abf 0x1c3a16dc1bd01ae 0x1a5470982450d7e 0xd044bc8d6506b6)))) (q (q (q (w 0x196c29989cd0dce 0xf5c0fd8aec8ce3 0x239c2ae85510ff2 0xb6c33888ad11c6) (w 0x429e80d7037a 0x384c6c383f68aa3 0x19c4456865b0aa2 0x14f406b81bd05b6)) (q (w 0x429e88990002 0x129c2118a6287ef 0x1c7c0ba874f00ba 0x3d4075845108b6) (w 0x50c105817104e6 0x206444c81f30ff2 0x18d41fb88831392 0x19c4456865f11ca))) (q (q (w 0x35c2ae85330cb6 0x238c16d8295037a 0x3d637380010a7a 0x3d20f9c6bf04fd) (w 0x14f406b81bd0abe 0x83440040018002 0x1bc15240d79042 0x6f63278db281eb)) (q (w 0x9e06882f5004d 0x105a152c33105a9 0x12b216dc3f3043e 0x154a044c57d0112) (w 0x2e7a198c43f0afa 0x4742ad43f78afa 0x4de033813688b7 0x2222a8c0671451)))))) (q (q (q (q (q (w 0x45c2aa4089887e 0x19c62be8b968abf 0x242a0a3c1471961 0x2942331c6631aae) (w 0x355c512875b060a 0x6c21c46638cc6 0x104239bc48d0912 0x18d445944118246)) (q (w 0x18ec4404761916a 0x115450247679116 0x157e2be855e8edb 0x128a3cccdaf10c9) (w 0x9ca3e3c4ad009e 0x14ac00547e9957a 0x15143aa48098a42 0x7f40ba475588aa))) (q (q (w 0xcfc50e4853827a 0x18ac02c8478867f 0xb446b148758c52 0x9ac224861685a3) (w 0x205459088c0917b 0x24762b985629227 0x1e8a49dc1251505 0x25ae007800b0022)) (q (w 0x2ca4b9c56d0ac5 0x1a3c54d49798852 0x16ac2dd896a9317 0x1f8e13b87e292d7) (w 0x23ac484866f11b9 0x2b9c1bb49a39202 0x26b607680fb0fc6 0x18ac3148059051d)))) (q (q (q (w 0x28161d88b7a93a7 0x293454883b70cc1 0x70c0d74a1d954e 0x28c60f380e3072a) (w 0x1232526c5330995 0x30d40f3856508a2 0x1f6446f806d158e 0x132c4678bcd0ff2)) (q (w 0x894000850d0dd2 0x16ac2f785f10442 0x132e2d585ef0a66 0x37b23d3c5ab0f4d) (w 0x206c3fd88d101f2 0x333418c82d494a3 0x130c2b385650dca 0x29ec52887da94f7))) (q (q (w 0x7a43d386b10d46 0x40d681e703d6 0x132c0fd821d0442 0xbdc2f785f1044a) (w 0x1ba42d587010e0a 0x1f6c2998a50835b 0x6b60d68c3483d3 0x164c0f3856703d1)) (q (w 0x426581ad0d7e 0x1ba410e8221044a 0x16ac2f881fb0bde 0x1594006847a835b) (w 0x79e1ca8a31035e 0x2ff20f4cbb908f5 0x79c38281eb8d7e 0x30d4265cb7503cf))))) (q (q (q (q (w 0x130c2f8822b035a 0x28c63d385ab0dd2 0x19b45e6860111dd 0x31d444286d90e02) (w 0x206c47786410852 0x2f3451888af11a2 0x17c43748bd10456 0x28c63d3853d0b56)) (q (w 0x1b4528c0ff02ed 0x1f6c3fd88d1110a 0x159c5dc816094f7 0x30d40e187050d7e) (w 0x1ba44e581ad0be2 0x14f453d4a878b56 0x7ec11d899d150e 0x28c43d381ad0be2))) (q (q (w 0x16ac2f785390dd2 0x158c228848894f7 0x190421481e70dca 0x1fdc3fd87ff186a) (w 0x6b42f7850d0986 0x1ba45e687a70a7a 0x16ac2f88a7b0462 0x2ee45b34a919462)) (q (w 0x30d40f386e50ace 0x8c40d686e90986 0x2c720f3c5ab0be2 0x23bc468806d0c82) (w 0x29ec54881e70fb6 0x14343748bcd0a72 0x28c429e85ab0bde 0x79c11d47a78f4e)))) (q (q (q (w 0x16ac2f785f10a72 0x132a0f3ca87035a 0x130c61a81e70456 0x6b42d585f10dd2) (w 0x79e00088de835b 0x1e9c2d585ef149a 0x16ac2f78533035a 0x5d43a3848c835b)) (q (w 0x2bb4467806d0997 0x6b428685ed0a66 0x1fe43ec82010b56 0x4cc09c83d48e8f) (w 0x14540ba8a29096e 0x233c03684cb0a22 0x1fe410088e70b06 0x237c1eb88988267))) (q (q (w 0x80447381330ae6 0x17cc11888ad0ff2 0x6b42c488e30e8e 0x1ba42d5899d1106) (w 0x1ba42d58bcd0fb2 0x4cc37181e68267 0x277c2d5883711fe 0x15cc5e68ac68267)) (q (w 0x6b4099800111be 0x131a099c6e90b56 0x11243ed8329016e 0x23bc02e806d10da) (w 0x18ec300848f0eae 0x14342118ce111e2 0x71c33685f30ab6 0xe9c1ca81c3038a))))))) (q (q (q (q (q (q (w 0x1fec38287010b26 0x1b5c2bc856d11a2 0x1ba44e581330002 0x269205bc1ad0b56) (w 0x1c12099c55b179a 0x221436b80f7085a 0x1ba446f881b0ff6 0x4e600080b70b56)) (q (w 0x1ba42d58d210e09 0x2408981328387 0x15e42c981c3035e 0x1c041df800111be) (w 0x1bc409c85a70e0a 0x2dc0d685ab0dd2 0x30ec49a89848267 0x1b8c57d89d7062a))) (q (q (w 0xea44c287048273 0x2d3209cc1390742 0x226441b81c38276 0x220c38286bf12c2) (w 0xe8449a41c5932e 0x22b44cb8883038a 0x1b8c4b041398272 0x82c41b88ad038b)) (q (w 0x1fe440c813903fa 0x1ba405b81330ada 0x79a05bc1ad0b56 0x6b405b857b0aea) (w 0x4ce1d4891a816f 0x5da09cc06b0e79 0x2f6c43441c79422 0x1c1a0e3c1c70fae)))) (q (q (q (w 0x233a194c67d0796 0x158a1d3c7d900da 0x10a430043bf88c6 0xf5e28286b88797) (w 0xefa288cadf11dd 0x15cc2e943bf8ae6 0x1d1e0358c948a2b 0x1e9e436864311dd)) (q (w 0x1f6614b853d1835 0x11ea281c50318a5 0x2484471c501001e 0x16ec2ba82370bea) (w 0x107c2b149618b56 0x3c008800b133b 0x16ac2dd85751453 0x258467d89610dca))) (q (q (w 0x25862ba82370be2 0x2fba518c41f1241 0x1afc49e4a4d8aea 0x29ee35f8562927b) (w 0x27c48ec6e31239 0x258452585150016 0x145611b8575035a 0x15a24b0cd2f02e1)) (q (w 0x1c0b04a4b8d8e 0x1bb437385c8950f 0x2a6e2d88a0a9523 0x1a6634c846f184d) (w 0x5c249ac3b11269 0x311a559c175002e 0xcf406a4ac78506 0xf45c84aed8a6e))))) (q (q (q (q (w 0xf6219817102ee 0x321a586c23901a5 0x154a58ec90d00b2 0x373459ece250b6a) (w 0xebc6ef4b438db6 0x27142dc8c3696af 0x29d450949c58be2 0x1043104a1384d6)) (q (w 0x1064148175007e 0x29d636f81231661 0x1ef2598c6cb0ac5 0x2bac30e4b678e36) (w 0xdec5048c6895d7 0xdec1a082b6970b 0x2e760008884972f 0x2f0e56e82c306ed))) (q (q (w 0x2fe613e8cdb06e5 0x1222605c5750be9 0x12c2607c4f508a6 0x4141594c2d81d2) (w 0x3cc25f42b381e6 0xa0c22b8622897f 0x311623d856a986f 0x314637187110d26)) (q (w 0x10d262bc50108f5 0x16e42aa4c698efa 0x321611385f498f3 0x159c2b1816118ae) (w 0x323e2d485f09917 0x322a53ac5b914e9 0x26d43004c8b8dc6 0xe842a58595136b)))) (q (q (q (w 0x15d40ac8564993f 0x3bc07e872c9953 0x15b436d85589963 0x333636f85529987) (w 0xcfa66dcb0502c1 0x15ec63c433f87e6 0x116e36f845a98f3 0x1bb43778611184d)) (q (w 0x2dd434686510d9a 0x309e36f855a8c23 0x3692651c5391945 0x46c2ac4cdd8276) (w 0x2bde08e8af699c3 0x15ec4ae842911bd 0x3b43914cf78bba 0x1a403187549a13))) (q (q (w 0x262e237898a8eab 0xd62587cb0f0ab1 0x16d44714d1581ee 0x34662f885f50b52) (w 0xbf268dc5050ac9 0x1c45154d2180e2 0x170c2d8800a9457 0x354e03881769a87)) (q (w 0xd723c6c6df0f19 0x309a6b4c0f70762 0x1dc2534d778b52 0x33226bdc53708da) (w 0xbc45844cc98c8e 0x10e626784389613 0x26d26bec50d0bed 0xae24dac91b0742)))))) (q (q (q (q (q (w 0x33826c0c37b0682 0x16c42ab4ce18882 0x31e608b8c789b0f 0x36b636f81130aad) (w 0x38601980e1083d 0x15a26cbc67f1b2d 0x130c2e74daf82aa 0x118c0054db38972)) (q (w 0x16a4679409f813e 0x371e18b80c09b77 0x37260ad815510fd 0xb52681cd030c61) (w 0x1c0934dd1862a 0x377624f84b09bab 0x33ca6efc22d0e99 0x6b45278d8b1b2a))) (q (q (w 0x148c2968cf29b2b 0x37c6228861c9bcb 0xf741f98a151059 0x1aec17b8dd09beb) (w 0x36ea6e8c3910d7a 0x15b42f88a4f17aa 0x387e0378c909c37 0x1fbc3e78d2f17b5)) (q (w 0x7ec11b82390462 0x1a4c02480c09c5f 0xbd435c80d101aa 0x106448b83f105ee) (w 0xd1411989990836 0x38e61dc841685eb 0x367a71dcbe70be9 0x256a569c22915a6)))) (q (q (q (w 0xa64302495b8262 0x38f61dc880e9b3f 0x105a6dcc66d1b71 0x1c5c4434e3f833a) (w 0xb92721c8911c83 0x302a722c6e31b2e 0x302e1fd8887135e 0x1faa5e1c3d11785)) (q (w 0x391e13e86e312d2 0x391c4448ba91085 0xa5408f888b10f6 0x14f444286e305ca) (w 0x221c2998c0a9c8f 0x14f444285771c8e 0x222c70f87ce9c8f 0x387e18d8a89068a))) (q (q (w 0x14c406a80a705c9 0x17403787cf0466 0x29e29e88850dc6 0xdcc1f2892f1059) (w 0x10a42158256925f 0x1d645ad87510a32 0xa8418082d9125e 0xfec446827d1922)) (q (w 0x2b6435c42578c8e 0x22244fd848f0a1a 0x222c3468a350c92 0x29c29e888504ae) (w 0x29e44086471c3e 0x95e443852d1815 0x1464214871711b5 0x191c26e85310f9e))))) (q (q (q (q (w 0x1a34574888a8ea3 0x222433b86b90d12 0x1a3432e48db8c8e 0x35427686b90d7a) (w 0x1f3c11982f5031a 0x236c2fe84290a32 0xa5412b80a70ea2 0x191c70f853d110a)) (q (w 0x29e43d8e471102 0x197442a8db90795 0x17f444082951116 0x1a344eb8842831b) (w 0x95e4408647031a 0xbd634686490d69 0x1bb4471862f06f1 0x1c4438586b907ba))) (q (q (w 0x11445c0462f8dc6 0xddc31187518262 0x222c13e862f0d12 0x2204323867905ea) (w 0x302c3768de485eb 0x63412b8b75110e 0x29c17282f51112 0x391c44086471c3e)) (q (w 0x14f444286e310f6 0x63627a85e4814f 0x106410b8e2f1c85 0x21ec1c28df50826) (w 0x1fbc29e88850dc6 0x85e4458295014e 0x1b8c10b833b05c9 0x106a10bc53d110a)))) (q (q (q (w 0x5d40fd81fd1c7a 0x21ec1c2882d0276 0xb9438882cb07e6 0x1a3408f888100e2) (w 0x29c3f782171512 0x14f444282950dc6 0x47e2958aba814f 0x85e1978a991b9d)) (q (w 0x95e44389af1c35 0x8fc428896d1b75 0x15b46f08e010db6 0x1b6c59e8cf285eb) (w 0x159c06e85568c47 0x98c43f86230b52 0x2ed436d886118e6 0x2b2c32386e50bf2))) (q (q (w 0x15b417a88810ece 0x3742b342f58c66 0x307407286d28c47 0x1b6c31185570b1e) (w 0x262a072c5f90dca 0x19dc67245578dca 0x33cc317ce250c47 0x98c43f80e50aae)) (q (w 0x191c2fc886118e6 0x1b6c31988810ece 0x2144716884281cb 0x3802072c0e5047e) (w 0x3960728acb0926 0x21fc686834d1229 0x1b6c4308c7304c6 0x2b2c32386e50bf2))))))))) (q (q (q (q (q (q (q (q (w 0x3942b788810ece 0xbd444340e58c66 0x14246e340e581ca 0x1a40318724847f) (w 0x221429e888284c7 0x224217ac5750af6 0x158a1a6c71718a6 0x140c5ce44938ae2)) (q (w 0x12cc149877a8a07 0x106c119853b017e 0x2c1405388611286 0x1a54371868d0316) (w 0x1c6c1a6887d0d56 0x38b444184dd173a 0x12ce2818d8b110e 0x2c14284caff1059))) (q (q (w 0x2e7438d887b10fa 0x236e697820d0a77 0x221c40784b30fde 0x38b46c585b31106) (w 0x12ce26e850319e6 0x140e4868b1d08f1 0x2182497c7191121 0x16a46f2496d8c22)) (q (w 0x2aee25988429317 0x39046f2858f16e9 0x221a565c4b31122 0x39024c5cabb1316) (w 0x2aee25988910a66 0x2ba64908bb918ad 0x1c5c44385e70dc6 0x2aec56584b31122)))) (q (q (q (w 0x14f44c588828967 0x2482259c4b3110a 0x19e4672498b8a02 0x276616189d89577) (w 0x38022c6ca990b19 0x25c46794acb8cbe 0x47c35e8deb0966 0x19d431982170b1a)) (q (w 0x19a47024b3d9596 0x19a659e887d1596 0x110c430863d1271 0x2b2c33a85fd1b1e) (w 0x18f42fc888a8887 0xb9e319886105ce 0x2e7444385730359 0x266c0ae887e9273))) (q (q (w 0x12ac69689310476 0x15cc299809f19e6 0x35fc5e68d950b76 0x18cc44389390ae6) (w 0xcac1a18443167a 0x19d41738d410dd6 0x19a45ce8acb0daa 0xb9e59e887d0e36)) (q (w 0x9a221c6e31b79 0x9e19682230176 0x14cc2b98d8b0bdd 0x23d205dcb9d110e) (w 0x1a2430e432d960a 0x114417380bb069a 0x2e74234888b08c6 0x1b8c0b680ba85cf))))) (q (q (q (q (w 0xb9c2b140bb973a 0x14ea1a6cb9d0dc6 0xd342bb87ef1a5e 0x2e7405d8e2d1106) (w 0x4c44b087ee869b 0x261453d856b0aee 0x203c0ff834d1876 0xc5437180bb05ce)) (q (w 0x1b9c5ce8c5315f6 0x1c1c6eb8dd285cf 0x26a467985b31bce 0xcb4416434d8782) (w 0x314c18a834d05ce 0x2ee5ce80bb15f6 0x314a173c3451895 0x2ec5ce832d8d26))) (q (q (w 0x14ee32485568177 0x362c0d68de50bdd 0x62c47a42f585ea 0x19a633d85578e0e) (w 0xe7416a867d0aad 0x314c34a86e3137a 0x19a46794557973a 0x155e5ce86e30aae)) (q (w 0x158a334c2f5110e 0x37c443fc56b02fe 0x62c430894312fa 0x1b8c320887d014e) (w 0x314c34480bb1102 0x1b9c5ba888b173a 0x19a471688830e36 0x19a644482f5110e)))) (q (q (q (w 0x1a541a688db101d 0x220c3f78b9d18a6 0x19a46c58e2d110e 0x2e7442145578aae) (w 0x17d425985f09087 0x210e2ae884291b7 0xb92498c0fd15b9 0x62c59f49398dc6)) (q (w 0x2e324a1c6e31272 0xd1445c496188ea 0x46e08d8a9c9173 0x95e38c871704ad) (w 0x1b5c5a3832d1c59 0x37242b882571122 0x1ada12bc571125a 0x16d467946b78cae))) (q (q (w 0x26f60068dd492fb 0x74a0e8c5b103a1 0x1b8c0a84a9d8772 0x1fbc65088809597) (w 0x14cc3e7850d08a2 0x25cc46d85ef0472 0x39437182570ada 0x30ec18a89d681cb)) (q (w 0x1b5c12bc6e70e1e 0x25f62d4897c967b 0x1bec3fc4b8d81ca 0x1c1c2ba83a10782) (w 0x2614296867b0bde 0xc5405b82571836 0xcb462986e31c26 0x238400088df15f6)))))) (q (q (q (q (q (w 0x1bee38c871b11d6 0x139e01884e70895 0x35024c2c0fb1a11 0x302e35d870b0dde) (w 0x30761c882e91c31 0x206a625cae31619 0x31ce44287fb01ee 0x3dc44080b10f9d)) (q (w 0xa8c18d86ba9943 0x1a3423c82750a02 0x19244868b1d190e 0x198e30d86629a13) (w 0x22a200dc01b0869 0x1b745814d0d8e36 0x107c34686289607 0x121c50385f29a5b))) (q (q (w 0x1bbc0c74a078a1a 0x1b7413386829aff 0x1fe429e87fa8d07 0x365629e886c9b1f) (w 0x14940674db990d6 0x38943074dbb817a 0x305c2774dbd8db6 0x16a42da87ac982f)) (q (w 0x1b6c21f8aba9b8f 0x2eb611c8bac9577 0x24526e4c0f70e79 0x219248ac6cd0dde) (w 0x302430e4dcf8c22 0x1b6c5a24c098fd6 0x374e3718a5a968b 0x1a43a785410e3d)))) (q (q (q (w 0x24c42a54dd580c6 0x37862db8e129263 0x263203ac5b700e9 0xf0c389498d8dbe) (w 0x8961128e108e27 0x23fa262c5b50989 0x1b6c1984de78b7e 0x22f636e88bc8663)) (q (w 0x47a509c1251425 0x193c6bd411f8caa 0x33de2ba8cf69af7 0x2a320b1c6d902c5) (w 0x18fc3b64a8d8c82 0x374660e8dd08edb 0x34826bfc6cd1afd 0x1c43aa463f8c7e))) (q (q (w 0x11f6645847c8eab 0x243a020c6350081 0x20f2645c8dd0c76 0x2422690c83f0c6a) (w 0xb1a6f5c90f0c6a 0x18ec4504df58a66 0x3fc4484e05912e 0x28046c04e11900e)) (q (w 0x17e4581826106c6 0x19dc60b8c109403 0x305e19d8d9a9823 0x2432311c43d0c45) (w 0x3c0058d81883e 0x1bb45ba4e138022 0x386e2d68bb69c33 0x387e484864310f1))))) (q (q (q (q (w 0x18aa716ca89058d 0x1b8436687210612 0x384c32084b48613 0x27a4291852d1b9a) (w 0x384e319868d1c32 0x112c003802d1355 0x344412e86bd0a5a 0x275446a83370cf2)) (q (w 0x112e31982cb1c26 0x2082285c5230a15 0xd624d5c8170c76 0x191c43c4e138206) (w 0xd044644e2f91ba 0x2a061658a809c7b 0x5dc0ba813f1ae1 0xf546b88cd49c83))) (q (q (w 0x3356720806900c6 0x3906004800d0129 0x35dc0da8b870ec9 0x14f445747658dbe) (w 0x2dfc14f4b87915a 0x5540ad88a8853f 0x390e1c5837496ff 0x19d4554caa914c9)) (q (w 0x1b8c5dc4e478daa 0x392e00088f09c93 0x17ba5f2c5bf17c9 0x6b45f28cfd1316) (w 0x33f25f2ce4b0b7e 0x277c2df852d1ae6 0x80404c88a09c9b 0x16fc2f98e4d107e)))) (q (q (q (w 0x15d440088d700da 0x1f7c5f28e4b0ae6 0x2f246f44e4d9bce 0x308c1378cfd0656) (w 0x247c21789a90d9e 0xf4c4e48ae105a2 0x3fc4458d630db2 0x16fc5798ded01d2)) (q (w 0x20042f6821d03f6 0x1f7c2b688e50aea 0x2f942b988d71bce 0x367a168ce4d1c96) (w 0x50c06c837716c2 0x209a1e9c07100c2 0x443c442f8002 0x123421c848a8bdb))) (q (q (w 0x1bb43118cf88873 0x8640d2491f8d82 0x23ac29e88f6834b 0x27262bd85750433) (w 0x29ea570c98b0be9 0x14b467c41e983d2 0x128c271877e95e7 0x2f262248cc28eff)) (q (w 0x1c7a5f2c63d1625 0x7c531874f01b2 0x3a45cf40d98c0a 0x23dc29e88eb0af2) (w 0x21262d488488e9f 0x35d429e866f11d5 0x9ca3a7c8f70e9e 0x186c228874f1bd6))))))) (q (q (q (q (q (q (w 0x327443c474f91ee 0x7ec0ba805d1572 0x23ac2bc81430bea 0xde255cc5330a7a) (w 0x2ae2611c689198a 0xae23a7c8f70e9e 0xdec130836312ee 0x331610a87e49573)) (q (w 0x22e02e808b02ea 0x1044448898506b1 0x1c8c559820d104e 0xfec42283e90ede) (w 0xa040a1854507d3 0xc484476f8bae 0x145c2f285950042 0x2acc07480731882))) (q (q (w 0x81446e817102ea 0x15841f4854308aa 0x23ac488876f0a8a 0x21e456381430a7a) (w 0x308430240218502 0xadc13089090c06 0x5d4289805d0f52 0x1044413820d1762)) (q (w 0x21141aa889106f6 0xb141f2838b12ee 0x23ac13a80210712 0x21e456381430a7a) (w 0x50c1ba814306ee 0x14f40ad88f68043 0x31ec0cc89830f7e 0x253445340739392)))) (q (q (q (w 0x1cc11088450262 0x11dc5c5821880e7 0x2724046817b1756 0x1aa435f870c858b) (w 0xf641a4839706d6 0x32f415b82e9183a 0xfec08c825f06ca 0xba413a837885d3)) (q (w 0xba645d88a707c6 0xe261f18cd906c9 0x1c2c487868910a9 0x242442b86e316ea) (w 0x21e4191838904d6 0x14f447b88a705d2 0x8d43f281fb0262 0x8dc45d8221108a))) (q (q (w 0x272408c81990456 0x2724110819885d3 0xe2e0518aec8713 0xf660b88143114d) (w 0xfa61a083810831 0x2b4228bc59b1201 0x1aa61a08abf1a16 0x2292241c4830fc9)) (q (w 0x1bb4387476f8106 0x240416280728f53 0xdfc1a888bb0e36 0x2e92039c55d150a) (w 0x215e1bf812f058a 0xd245408d41194d 0x20412f8ac306ca 0x215c039815302ae))))) (q (q (q (q (w 0x1ce1bf853d11d6 0x283c1ca8a8105a9 0x55e1a5872f131a 0x2eac0ca89c90a2d) (w 0xdfc03985a702ae 0x2eba0abc53d11d6 0x55c09785179392 0x14f4475837f00e6)) (q (w 0x248c348890e80e7 0x12446e8319154a 0x21142eb804d00f6 0x1efc0868092825f) (w 0x290c2068405025e 0x23ac46683691276 0x145c480853d0b4e 0x64c10f8233032a))) (q (q (w 0x1ec60c85e4825f 0x46c4a487bf0b2a 0x21142eb812f0696 0x6540fd8233043e) (w 0x14f42d388eb0326 0x1462097c5171202 0x17942ca845b0846 0x21142eb853d11d6)) (q (w 0x1f9460c81fb1c5e 0x15f446e88790466 0x87c29e88eb025e 0x304c03985171202) (w 0x229c5518374825f 0x4c457b89750d9e 0x55e29e88eb025e 0x2e7c2c78af10e1d)))) (q (q (q (w 0x1cc2d3894903c6 0x55c202853d11d6 0x55e11b812f02fe 0x30644a485950bc9) (w 0x240442285d702ae 0x8dc0bf8233043e 0x4bc29e88eb03f6 0x46c0a941579826)) (q (w 0xd54590835888b7 0x2e7c24c890c8a2f 0x1fc3df826d0226 0x10fc6bd8abb1c2a) (w 0x18f44878e2f1c3e 0x1b845a2472f90f2 0x1efc2c7834b10af 0x17e46db8763184e))) (q (q (w 0x3dc1ec48a5887e 0xc2d88827041a 0x2294448826d0066 0x15bc23288f719f2) (w 0x1cbc25689a3094e 0x10fc55d86231af6 0x18cc2a386db1c2a 0x243c32186471c3e)) (q (w 0x21e471785370c7a 0x27604e88f687b3 0x201c1ec88eb0a7a 0x18f448785f91c5e) (w 0x32fa1ecce1f10f2 0x224475472f88d2 0xf6439788f70a7a 0x38bc70f86330a6e)))))) (q (q (q (q (q (w 0x22643c863d121e 0x11b43df8033173d 0x15f4086876f0952 0x229a1ecc43f1c2a) (w 0x240410a872f87ea 0x2243f2806b0a66 0x14f447583d9100e 0x38bc43c863d121e)) (q (w 0xd3a466c6331c3e 0x2d144228009145e 0x33e445289ef04da 0x2c74486868d123e) (w 0x38542fc8b730dc2 0x1ac36d86231576 0xf6440380890fca 0x18f4487853d11d6))) (q (q (w 0x18cc70f8e2f10f2 0x15e45f48cf88113 0x233404489011092 0x23ac36d843f0c46) (w 0x38bc70f86330a7a 0x27443c863d121e 0x38bc31e890f0bf2 0xa044c8791c3e)) (q (w 0x38dc01988270b62 0x2404452889104da 0x229c67c81431092 0x2aec1ec8623100e) (w 0x14f447586db1c2a 0x11a4232846d11ee 0x5543df409d921a 0x148c67c434f82b6)))) (q (q (q (w 0x27245ea8c8f1386 0x16a45ac43d98442 0x155426d85ee914b 0x136e2da857b023a) (w 0x136c67c857b1591 0xd1a466c901114a 0x182c34343478616 0x15641a386b90d76)) (q (w 0x1a4c4a0871112ca 0xf64305c5230af6 0x1b7c08e837d06fe 0x240445284db19f2) (w 0x1b7c08e860a87b3 0x76c45284db19f2 0x116c0c9460b9202 0x1b7c08e82210712))) (q (q (w 0xe261ec89010af6 0x182c11b8a3f1c75 0x136c67c857b023a 0x21141ec8901114a) (w 0x355449043898712 0x8dc54083cf0dc6 0x6621e7c07311ee 0x2d241e78193058a)) (q (w 0x1cc47b8ab11776 0x23342dc83d90712 0x15ec45284db19f2 0x1ce36f811d1202) (w 0x1c6c45d811502ad 0xd3c0a988f702d2 0x64c57781990236 0x45603986df023a))))) (q (q (q (q (w 0x54e1be871b1175 0x1dba08ac073022a 0x4740ca867105c6 0x64e1be859a82d3) (w 0x1ca0b4c07302d2 0x266c049415382a6 0x4bc47b8ab1005a 0x65408a82330452)) (q (w 0x166c0394093823a 0x5a40a98093025f 0x11dc5d581948127 0x5a4049811d06fe) (w 0x1014365870e8127 0x78c5a4836b0b1e 0x2ac40ad834f006e 0x255c0ab88f70482))) (q (q (w 0x177436f811d025e 0x24c0bd817d00e6 0x1c6c0394093822a 0x55c1148c1280e7) (w 0x23dc08e80731176 0x1ce0a980930ae2 0x23da049c6c10e71 0x1cc475853d1902)) (q (w 0x14f465c88f6822b 0x2ffa097c07311d6 0x24042cd8a43081a 0x1efc0ca819905d2) (w 0xd94049812f1756 0x4be03988eb06fe 0x4bc0a9c1551259 0x1cc475853d11ee)))) (q (q (q (w 0x55e609859a825f 0x1a5408a416986fe 0x5a42cd8a43080a 0x24c09785751202) (w 0xdfc29e88f706ca 0x166a08ac07311d6 0x23dc08a82591272 0x4be03988eb0a7a)) (q (w 0x4bc48085751259 0x23dc08a825f069e 0x45603988eb0a7a 0x14f447b82591271) (w 0x4bc6a58b94825f 0x15d4480859b0682 0x4540ad8079032a 0x1cc475853d11ee))) (q (q (w 0x392447b411586fe 0x46408587bf0a7a 0x1cc4758115030e 0x14fc2a08c76825f) (w 0x15d40ab890082d3 0xd3c5d5812f032e 0xdfc08a81190216 0x1cc475853d11ee)) (q (w 0x4be0b4854a822b 0x55e480819302ad 0x2bca0b4c57502a5 0x243c2fa8a4f1c32) (w 0x22ec1f1837904fa 0x14f447b857510f2 0x78e1be86248327 0x56442288a70326)))))))) (q (q (q (q (q (q (w 0x23dc0ab81150262 0x24b403988eb0a7a 0x14f447b81570aea 0xba20abc07311d6) (w 0x14f447b834f02f6 0x64e0ab807311d6 0x23ac29e892d11ed 0x5f40c942c580e6)) (q (w 0x23dc2ba82c502ae 0x23ac2cd89010a7a 0x2cc4541419380e6 0x14642468aad08a2) (w 0x23dc46e8c1900de 0x45404488790a7a 0x240411987e506fa 0x23ac0ab8193046e))) (q (q (w 0x101438742e980e6 0x11a45f2890e86ff 0x229c174892108a2 0x23dc162834f02f2) (w 0x23ac08a88790a7a 0x1232162c15700e6 0x237460c806f0e8a 0x1b8c162857702fe)) (q (w 0x22443c853d11ee 0x23ac11987e5022a 0x64c11b890100e6 0x1114341407382ae) (w 0x24e42b38cf90b0e 0x162c20187a90d9a 0x2b720abc6e3108a 0x5fe214854b09ae)))) (q (q (q (w 0x1c40c9c20b02ed 0x12040b58582858b 0x30c19242e98a8e 0xa8c15082d916fa) (w 0x2b9c3b48cd504f6 0x13cc3c484b70e4a 0x2e0c29f885f13ee 0x23b455a88f71136)) (q (w 0x17f414a88f3003a 0x3a403884290c8a 0x3fc44280ef01fa 0x35e2077c0f91036) (w 0x82c3ed881b0b7e 0xba40bb8b0703f6 0x221400e88ed00e2 0x1c6447b85fd1982))) (q (q (w 0x3e455a881a864b 0x1c6447b832501d2 0x221400e88ed052a 0x23b2192c5fd1982) (w 0x221440d801d156a 0xa5407480ff01f2 0x31f42a543898bfa 0x1c4214817703f6)) (q (w 0x3304442801d11da 0x17f447b838905d2 0x8c46be885e8713 0x152c2ca85a51036) (w 0x7447683890852 0xba466088850bfa 0x360a174c325115e 0x3ba1c4c457084e))))) (q (q (q (q (w 0x5da077c2e9064a 0x1a1a09bc171026e 0x91a174c2f909da 0x91e3c287b71812) (w 0x1d6c1318e290919 0x98e34587af0f62 0x20b2192cb9d125d 0x1df400d43cf8402)) (q (w 0x5045b08b53026e 0x4de22385548037 0x1c2a0a0c33d0549 0x130c2e442a58d82) (w 0x191c062433d8972 0x1a46ea8a6287b3 0x197c448444582ee 0x11a643e845b8e32))) (q (q (w 0x221223bc6790d6d 0x12de2288abd12e6 0x221a26bcb8d1105 0xcb42ab44db9086) (w 0x221c38b88910886 0x221c47a84db110a 0xd0432882c689b7 0x136c2bd88da89db)) (q (w 0x22142ba88da8aaf 0x136c2ab88830a7a 0x2e7419682f48aaf 0x21f426d87191122) (w 0x17266298b9c85eb 0x1b8c34488550765 0x1c644488b9d0b92 0x21ec43084691116)))) (q (q (q (w 0x11a643e84db0bba 0x27ec222c20b0889 0x2204441880f13e6 0x2cf41a685fd0c6a) (w 0x22441d980bb1b16 0xbd43f7887d0bba 0x1a4c34a8469052a 0xa4a05dc6e309b6)) (q (w 0x97415c82c1009a 0x2ea17ac3370cae 0x21f4192888b104a 0x2ec2e4892e8177) (w 0x362424740bb90fa 0x19b435c850d0a72 0x136c44489fb0796 0x116c05d43259102))) (q (q (w 0x1d9c3f440bb90fa 0x123a1a6c88b10f6 0xe24286817f00d2 0x19b41238c370d7a) (w 0xf2c29f8c0f0d12 0x21ec44689fb064a 0x222c4448881084e 0xb5c3c984d70ece)) (q (w 0x2ec26d89390676 0x7141e740698de2 0x1f3c376806d0996 0x2ec28685391bca) (w 0x1a20e2c6e309b6 0x2ec49c833b1b36 0x16945db880e80d3 0x220c4fd89310b2a)))))) (q (q (q (q (w 0x109c30e84b708a6 0x30dc26d888d1112 0x222c440876710f6 0x203c1df8ca0848f) (w 0x8c411c897d02e2 0x236c072895b03f6 0x136c2ae86e30ada 0x25f434982d281cb)) (q (w 0x5d2169c87b09b6 0x22040fd82391b12 0x2ec291849d0be6 0x1c44b6438989b6) (w 0x136c5a88881069a 0x22140a182d302ea 0xece43d80bb01ca 0x13b433f83851a75))) (q (q (w 0x1a346f28cf30d72 0xff41a68a891c32 0x5ac26d83b303f6 0x22140a182d30712) (w 0x39643d80bb01ca 0x30543448df10efd 0x22142b98d650cb6 0xd0426d88830a7a)) (q (w 0x91a169c4b30176 0x362c44880690cae 0x12cc37186890d26 0x24e4308888b05a6) (w 0x29c430853d110a 0x39426d80bb1106 0x1a423b832480d3 0x222c1a0893905a6)))) (q (q (w 0x218429e88850c22 0x2ec0728883014e 0x305470040698966 0x2ec49c86330896) (w 0x220c29e88850c22 0x89c284424789b6 0x2edc2f989f303f6 0x1a45b48881038a)) (q (w 0x29c4428861048e 0x2ec07288830a7a 0x3632034c87b09b6 0x39609780a7827e) (w 0x1a43f789af0aad 0x136c2ee80bb07f6 0xd3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(1,1031445275242733716),(2,220453289377796),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(13,1764777632416542485365078834225170),(14,8412530502476195242009),(16,343036695996980595780912815573597535109145),(18,1013428127148531847),(19,515044718680813029445344657553),(26,574473397053909698367259582633),(30,262473817100029646079260827668),(32,463926289104052231),(34,13893116079),(50,3837251556495415623687),(52,1474612),(57,138550613057660),(58,1139532216055480416),(68,138549740404841),(69,623982534557883851904196485142),(73,1130504673687797908),(76,247715573772001288),(77,57181517258799),(78,76170886965429260732661884),(79,981902929958609095),(82,62871706577752443885592712),(83,328793011045695495),(88,328778717394550801),(89,58830852235332),(91,139103322202196),(92,8264852966545400774711),(98,3837283095438648746009),(101,8264573738417010188308),(107,8486204919017993150497),(108,31435797858556612519829510),(109,16980025517),(111,837758051981418645),(112,896314743211597958),(114,262471096758649568187056857108),(119,64681257979041852273532953),(122,3837251565841264443409),(128,1139534413736255641),(132,30239120154649),(134,1031441426146336915),(135,1139544860976062652),(138,1135006623242330236),(141,9002984002598030352517),(143,125907840344240),(149,954862087519273109),(151,32039928803546089866297350),(153,382841706011402265),(155,8117540287063461625989),(156,184663529318678545),(160,12483698833),(163,1787976884513071108),(166,47832447131655),(168,135252883529885),(169,118761685459091),(171,2810205630885703190742815899468346328775360542),(177,9335083946570933510313),(179,711654512695975969),(180,123709487784083),(182,16980558031),(183,524932519675533278393466929207),(191,2211045120614873819911350741155844),(197,139104731275453),(198,31435871776160389786099744),(199,8523413684433733386406),(201,292749920375570440),(206,12818243606),(208,139102649770006),(210,8080529675635695755414),(212,1126020867820052637),(214,139103322202328),(221,139104060186805),(222,127007486189744),(224,57181517430847),(225,2029380556482567970841),(227,7379454313388203778068),(228,76472970819351584565723336),(232,66196547657539709675143308),(235,36558191927280464109599749622318907532),(239,1139544859096899772),(241,106115020095641),(242,981897982156210240),(243,139102583947348),(244,74357977846842487905829064),(245,9039940542793661399240),(249,16980549822),(257,3136239256746529644569),(264,90716957892709),(267,139103590424753),(268,138552828133500),(274,8301967182756440096913),(287,131402243891334),(288,990910129817165977),(290,1139544860908855470),(294,55530236485637),(297,10773132750418941878276),(298,10773348923201055662084),(299,139104731693276),(305,18445188634452426693926564462957109266),(308,8707908163811694452869),(313,3837386685926659776537),(316,262474420308376188456381071364),(319,16980558014),(322,8412679160296561352741),(331,981902380337037398),(335,3837170491152367140900),(338,16510787822),(339,981897982155816976),(340,123708816752797),(341,1139534415213011140),(345,1744497694461101755688331256176646),(353,57181517045767),(354,2693517391279308349460),(355,127558852673712),(356,307041168638452088749129244700),(359,8781695134059420057773),(360,1139537164662710374),(362,12483674284),(365,869298093987979417),(366,108312969494662),(367,315820256148460409418912161107197832716433),(369,65289853477490068022427795),(370,16510361772),(371,869299194304897169),(372,138554371768461),(374,135255903707313),(375,130618134565625864),(378,8486533699387809702057),(382,3837386668332527419400),(383,3911173669917072728105),(384,468430989786751023),(388,9261337509272361509036),(398,869299194304913553),(399,3837359656632179695633),(404,139102986444973),(406,16980304079),(408,1031445275242733721),(409,106115020169376),(410,2028451431028214260836165646172166),(414,1135030266232471759),(415,7121289990348245033105),(419,7084410009151618744464),(423,9298127371192272715900),(425,5755775993855332311065),(429,127557242003632),(432,4095654615407280095278),(433,1031430430090764457),(434,846777897163456660),(439,9334921797192333394068),(440,9335119979764321132676),(447,1126035159726399649),(453,7416370328338242347144),(462,16510312603),(467,7822320286348798533641),(474,869299194305093801),(476,106115557081245),(478,7084401004151520624668),(480,139100905914525),(485,486445941139349577),(488,463926292258414633),(489,17282012684000832248483205226164297737),(490,224851335888900),(491,1062963875161890992),(492,360328107062009881),(493,1135011022027219100),(500,869299193029853337),(506,391843406298685448),(507,1031441426146336916),(510,1013430876733251744),(513,13893116063),(520,7859182269645496508573),(526,108311694327940),(527,109411205955716),(528,124804368744580),(531,563007134804582473),(534,12684009492),(535,85770229178396),(536,468396903785209861),(537,454914145603756037),(539,30225949719762040749342724),(540,802216581217963555740656402436),(545,139103590604993),(546,141574247866742761473924143198854260662292),(549,1013426477814095977),(550,3837386685926861103129),(551,1026937276964839556),(556,9999712309),(559,807168341448865030987638505513),(560,127007351972033),(569,609136323133350497794323972231),(572,963883583378350214),(573,1035941177416278150),(574,4665511347146936471773470577016966),(575,1035945575865442438),(577,623965305704567212475718901785),(585,1108003720128938137),(591,6641530511650326749316),(600,73752887684684622135984260),(602,1026940575633997924),(605,112709740839044),(607,1787975784867209222),(608,113809252466820),(610,123709353992393),(611,120406322233476),(612,123709823377553),(613,609131482928494477004608053256),(617,139103590383803),(620,139102650802335),(627,116561655931021),(630,127007553233065),(634,57181517520975),(635,123708548309145),(637,3837377657284981891077),(639,468429892825489476),(641,1040457422366949576),(645,1071980420265459854),(647,9335047910077265846336),(648,564565338840071053879502151705),(649,1823973793681547270),(650,1139534415212847257),(651,3910948459697859174406),(652,3837359656632179826705),(653,1139548157161939118),(654,32040076400018327283007504),(655,76473007712840831697854670),(659,1139536614907257025),(660,7822131103828367884343),(669,127008962699471),(676,57181383303245),(680,238713322386694149),(687,8117526769666905841817),(709,9298285048309339881502),(710,1139536613296578734),(715,8412697195593711812805),(716,16510189727),(717,16913006689),(720,423386198426705951),(723,134702322122836),(739,963883583378350223),(742,1135030266232471708),(745,1013428677307343008),(746,1892542),(749,3136194208104395808793),(751,869295895300268177),(752,76170185763930494244798588),(758,92367298945064),(765,15436906723),(777,1062977070777794724),(780,391843406298685460),(785,1099005318041018569),(786,106115221594272),(787,1076488417469587590),(791,73752998423698609201070285),(796,486445391383273513),(799,3800358072196287201305),(815,2072807),(816,12953534641),(817,31133566502751391032377417),(818,1139544861244358813),(819,8302030241949530955840),(820,9335079435273852100660),(821,869283249305419806),(823,1031448024021803144),(825,1639378441399271468),(835,1135037413527748780),(837,201218077605934),(844,1044962122311327951),(846,74357461319989076585472166),(852,127008962519209),(893,14227767361),(899,139104060407996),(900,436896997308620825),(904,1949886),(905,9002880402216092803241),(911,213856219611140),(912,16845750444),(913,216055242866692),(914,218254266122244),(915,869298094524981415),(916,1751958533056086060),(917,1556655),(918,222652312633348),(919,9297717507334311452680),(920,3837377660034230853670),(921,30224768984008543076139012),(922,139101174489269),(923,802216581217963559589350285382),(925,1035953273654026336),(926,130618134431408136),(928,9999654948),(929,7859218305040390627481),(930,135254359851079),(931,184664628830322705),(934,869298094524858513),(935,623989789773296736689658978329),(936,14428987415),(938,31435871731112846089723913),(939,3837283095438514528281),(940,1783483730447679532),(942,1819512527466643500),(943,1842030525603495980),(944,1035953271506542656),(945,959376134184804486),(946,37388858020027169480345378747101380754),(949,1837536825003573292),(950,3800421132488487018521),(952,118210990121095),(953,32038895686789422668677150),(954,864796137654583327),(956,3252549),(957,905329639316308121),(959,574473095154568256077478568134),(963,9335178535360133603501),(964,1783483732595425356),(965,3187055),(966,972894630655205523),(967,127008090284233),(968,9002857885867424759941),(969,1135034664748851407),(970,137455463809199),(971,16980287693),(972,8301791526421677801502),(973,7895918079571503816727),(974,1139538264174731440),(975,76473671809121789301661864),(976,468430992471351369),(977,80273342496875),(979,1026938374059794518),(980,16510574782),(982,981897982156013608),(985,1026900988382969956),(986,900800198816596040),(989,954843394345042004),(990,864771401797632064),(991,1134987379439861884),(994,900803498021822473),(995,8560262142083443753095),(996,5829819685772747546633),(997,139101979811997),(1002,657604719426961424),(1004,981902380739707084),(1009,262460819782225059435908317188),(1013,56631627399206),(1018,684627416702812184),(1026,869299194304921745),(1028,119860794826885),(1029,60480052568102),(1034,55528894308372),(1041,711652309847171095),(1044,56631627014151),(1049,711649014467035166),(1059,106115489849489),(1060,1031448024424554697),(1061,1031448023216103557),(1062,1040432680737775752),(1063,963850593599782998),(1064,1031442526463713481),(1065,391830211957825544),(1066,495452590638030889),(1067,1126026915805307058),(1068,59380540940324),(1069,1139534415078359193),(1070,1013430876867518665),(1071,3726625152843020312601),(1075,80273342496822),(1082,609138438975003871660595593416),(1083,8560302678878136615108),(1087,1108003719122002073),(1095,869278299288141848),(1098,1035908187637710950),(1108,1008886589873487968),(1116,1071986468787331217),(1118,8707894651364685815941),(1119,3984965149812410720297),(1120,55529364168745),(1121,1139534415280119956),(1122,123709555220625),(1123,1134992872366907445),(1124,125357748715625),(1125,66498779238557902041153670),(1130,126459139653737),(1137,8486484173537817460935),(1140,9335065917328211706009),(1151,123709823361169),(1155,8302025735049220522000),(1158,15504023750),(1161,32040260700806634228916230),(1162,1130531065322373289),(1163,12953575596),(1164,108313439240333),(1165,46733271146521),(1166,123709488177350),(1168,14497276102),(1170,382835107532316694),(1171,66498779261075900178079878),(1172,47832917008415),(1173,139104060408021),(1174,14497276054),(1176,262471096758649569837196713990),(1177,972894630990749829),(1178,68723033743385),(1179,35737684910105),(1180,14429986988),(1181,8449568153646822473861),(1182,139104798736604),(1183,9297884160865784561694),(1184,123709554892945),(1185,139104597237953),(1186,106115691282591),(1187,139104597278908),(1189,1139548160047718590),(1191,8006643616846426308648),(1192,35737819144217),(1193,139102986404021),(1194,139102986444981),(1196,977365238222061640),(1198,977365238222078024),(1199,64987179143083960426365063),(1200,1040450275608019079),(1201,9335151505515361149124),(1202,105565935476894),(1203,73753182891143743537709225),(1204,135254427492423),(1205,1139534415615606891),(1207,139104597409980),(1208,139103590645979),(1209,1108009217821417670),(1210,1112492474403037332),(1211,106115355779241),(1212,481942341511979081),(1213,7969952819276588228756),(1215,139103590645948),(1216,139104060145843),(1218,1769943792292634630),(1219,1067409743314067497),(1220,139103590490308),(1221,118761685917903),(1222,959370087072440467),(1223,869299194305118377),(1224,968384434159108228),(1225,1130534363924660398),(1226,1139548159443902652),(1227,1139548159443738805),(1228,869295894964723865),(1229,118761685328007),(1230,9076770979991910400132),(1231,34088551702553),(1232,7896039713597162946600),(1233,76167344708611022822998088),(1234,1067478469435760772),(1235,105015844151461),(1236,139101979771037),(1237,1035937875927834652),(1238,8052379073469495423900540716916757),(1240,7895931627206777421888),(1241,725165861937872960),(1242,626464154635858901331324870681),(1243,66800272805682562840428701),(1244,126459139391593),(1245,1139541563179573456),(1246,810733705035423879),(1247,1139534415280079053),(1248,139103322153148),(1249,1013428677374107801),(1250,68010047306134468332576914),(1251,8523301086745796616327),(1253,1126020867819806867),(1254,1139538263033618601),(1255,8560320698775009566884),(1256,869299194304995481),(1257,74357719601440902301991080),(1258,126457260343401),(1259,16980558062),(1260,57181517307911),(1261,463926290647785513),(1262,139100905971886),(1263,139102919057565),(1264,9335160520960953245874),(1265,8412616123095850721344),(1266,869299193499615293),(1267,864738961506115607),(1268,130857454665901),(1269,9298230997419579539660),(1270,463926291520200745),(1272,106115221414045),(1273,810733700538114069),(1274,9298203973619302129836),(1275,3726571104149598183449),(1276,184665178586136593),(1278,83015275585556),(1279,1026930671908069430),(1280,8560329707622189408425),(1281,46732801245209),(1282,68725181423645),(1283,68010194285547029902073876),(1284,106115557138606),(1285,120960977199261),(1286,7379400274594278998037),(1287,9002839869819446468756),(1288,756683907134595081),(1289,8560320691626237665413),(1290,3800308532600386084889),(1291,864776896871931929),(1292,7895855029175781105673),(1293,2150190451166623586725042732548100),(1294,8301904129064598503583),(1295,292764214899236889),(1296,139104731644094),(1297,86867257270295),(1298,463926292795432998),(1299,1130533811484336284),(1300,9076779987745552056524),(1301,3726571094801937383449),(1302,7896107230754913853449),(1304,972895726811005060),(1305,66499000599473590939918484),(1306,130857454641328),(1307,7121298997548305088657),(1308,702645110458204181),(1309,72241914774010535626440844),(1310,391847256132993055),(1311,7121303501147932459156),(1312,16443564239),(1313,869298644079460476),(1314,73752887558569537844977832),(1315,8301904129064263073949),(1316,55528894136325),(1317,1130522268155822230),(1318,1013428127618572441),(1319,123709555335328),(1320,382835107532316680),(1321,7674638256168252850309),(1322,9335043399330276221076),(1323,619028357324096065914090545309),(1324,68009752068147399820951688),(1325,1108009217821417622),(1326,846777897163235461),(1327,126457259827241),(1328,95668787273879),(1329,88255422209536210590040068),(1330,139105000005820),(1331,123708548317337),(1332,846777897163456533),(1333,8301904132363334844569),(1334,972894630655205529),(1335,104460584804390),(1336,1071983718196297894),(1337,8560316177031829520541),(1338,1013428127954018461),(1339,1126035159524974767),(1340,1031448023216283817),(1341,134704671678662),(1342,3837283095438514528273),(1343,16980418780),(1344,1135012671898640540),(1345,8449437547608159715461),(1347,711652314142883973),(1348,15503728817),(1349,7859218307238809895077),(1350,454910296508121096),(1351,9298203975272059240620),(1352,1130526666605101260),(1353,954848893111279751),(1354,1071984270032773325),(1355,968380035106078879),(1356,139101174472878),(1357,120410818732189),(1358,66498041305731363125805204),(1359,139102986608813),(1360,16510337196),(1362,1134993975838171159),(1363,869295895300382880),(1364,76473561164708684857049252),(1365,463918594066292767),(1366,9298185943824139460677),(1367,125355601207437),(1368,968391031027835033),(1371,8449437547607555735699),(1372,8560320680630919962790),(1375,129757875667113),(1376,1139545958541377694),(1378,1026930676807311390),(1380,123709823844559),(1381,118210453299357),(1382,1135032463845720169),(1383,1139534415078629529),(1385,869295894964707481),(1386,138549740183592),(1387,7047444454062500708488),(1388,130299108040772),(1389,1139545958608470197),(1390,3911092592480805240836),(1391,3726656680789190877209),(1392,1013428677844263072),(1393,106115355779217),(1394,941309501624598536),(1396,9076834030941080527048),(1397,1126035153753006150),(1399,7969822190145161560199),(1400,611611296037914189755713912985),(1401,9298172442926567243900),(1402,604183654732200676539210301572),(1403,7859159753297432559769),(1404,34088551653395),(1405,16980304062),(1406,106115690315806),(1407,247715573772001300),(1408,1139531664151920812),(1409,1044961022799421613),(1410,139102650900639),(1411,292756517445337105),(1412,108312969576589),(1413,9335115465172194959549),(1414,68009752068149049088393352),(1415,73753072152125359231639700),(1416,139102516682909),(1417,468430990793433129),(1418,118761685901513),(1419,1139528917520589001),(1420,8301750990182512992398),(1421,4575283472122610548773),(1422,15504023687),(1423,495453140528324681),(1425,1319612970976264268),(1426,1013416031648350367),(1427,1098999269854715973),(1428,1031445275444158665),(1429,391843405828882440),(1430,328785314934104086),(1431,972895730502197383),(1432,118761685827763),(1433,1139540463198052540),(1434,1062977070509400240),(1435,454914145604149268),(1436,123709555286176),(1437,123709488177312),(1438,139104731496661),(1439,139104597016749),(1440,7121289985949593681950),(1441,567044548113810799563567071304),(1443,1098999269854716037),(1444,73751743860435318383739014),(1445,869298093987979421),(1446,238708374383042582),(1447,4575283472122610548780),(1448,123709823819977),(1450,1581231),(1451,68723033874473),(1453,32038895664264827462058000),(1454,247715023881969684),(1455,1639378441399271473),(1456,25390246441303524251942918),(1457,1108003720128962710),(1458,16980435159),(1459,864771401797632097),(1460,123709823836361),(1461,8117540287063193264261),(1462,123709823385745),(1463,869298644079050780),(1464,1108012517094449353),(1466,2048231),(1467,30830486416546749686530052),(1468,1695934),(1469,46733271146525),(1471,8265109703064537825376),(1472,14430027926),(1473,563007134804648013),(1474,9002880402215824334996),(1475,117661972824128),(1476,468429891147571241),(1479,1139540463197888669),(1480,262473817100029646078455365636),(1481,65289115531152180200521876),(1483,7121258456904314945672),(1484,1013430876733186201),(1485,57181517635663),(1487,1031443076219478164),(1488,609136625549358437523493552262),(1489,382823562458898454),(1491,68723033743380),(1492,139103590424749),(1494,1013428677307277457),(1496,3579060193705750372372),(1497,1098997070630068372),(1498,127008090284239),(1499,1013430876397641885),(1500,135254427492487),(1502,562996687028002841),(1503,9076770979995400331399),(1504,1139541011276013700),(1505,17614380569795091695721936420354703364),(1506,292751019887214600),(1507,118211795427478),(1508,8449622213886928388229),(1509,70126220906298579530875015),(1510,139105000005852),(1511,138003206561927),(1512,1013430876934512793),(1513,1013428677709660317),(1514,1013428677710028960),(1515,8818485025670910410912),(1516,1062977069368484009),(1517,184665178586120209),(1518,968373436022988947),(1519,391848903789715464),(1520,1071986467646464175),(1521,14765744282),(1522,56629546901545),(1523,14027448510),(1525,8302025743848334467232),(1526,8781695141207319584934),(1527,1013428677374386329),(1528,126459138875446),(1529,16980418748),(1530,1126035159524958375),(1531,2150190451166623586725043672072196),(1532,468430989786734633),(1533,1049465172316979241),(1534,9076834030941080502472),(1536,12818243622),(1537,9003002018100078125204),(1538,6789194545579271716903),(1539,8560302678878136598664),(1540,13503485092948265779270),(1541,1108016365787807913),(1542,139104060448981),(1543,468430991397560388),(1544,567043036587551853609265561768),(1545,9298028309044914290812),(1546,8560320698224448217257),(1547,1044961021591560365),(1548,9298059812248247607377),(1549,981901280825409620),(1550,12819341489),(1551,9002857887516893552804),(1553,61026586640406),(1554,591805464962424588981524570308),(1556,1071984270166769830),(1557,127558852591782),(1558,73752887684684622135853077),(1559,68723436593188),(1560,981897982155882520),(1561,959366236768223379),(1562,139103322202266),(1563,4058752127207096115207),(1564,47832917008409),(1565,9335178535359059845294),(1566,1008926177124515936),(1567,238707824627228694),(1569,1139516820744765464),(1570,74357424376960783643492486),(1571,47832447107097),(1572,968391031363379333),(1573,68009752068154546646532232),(1574,468429892288585764),(1575,56628540153878),(1576,8486470657790193090694),(1577,16980492503),(1578,869299741644218392),(1579,1035942826683719814),(1580,127008962699465),(1581,139104597156028),(1582,70126220951342272520454278),(1583,1031442526463664276),(1584,16980435134),(1585,1556591),(1586,46732801286149),(1587,7822122094977765023765),(1588,15052921508301967499268),(1589,954848886466486293),(1590,7969961827025531617414),(1591,137455396724895),(1592,864795044384989340),(1593,7896017197252722999317),(1594,46733606690845),(1596,1013427027301343385),(1599,7121289988698641997972),(1601,1008926177124515965),(1602,1013428677374386335),(1603,15504023718),(1604,9076870068535266394247),(1605,1135033563357347945),(1606,65894464024312463240667261),(1607,1013430327178862752),(1608,463901001410486280),(1609,56629010030633),(1610,139625333820366856),(1611,1139532208941039644),(1612,9297870650066969813079),(1613,62871559003799853940744334),(1614,463918594066292761),(1615,76468395468302923059404820),(1617,1013430876934512785),(1618,137454927274174),(1620,1013428126947205273),(1621,4058752127206894788649),(1622,1112492474403037348),(1623,1013427028106674333),(1624,1824004580007124998),(1625,1139534415213011077),(1626,4219246329085289787507094672441476),(1627,3394583752918373408805),(1629,1139548161256030396),(1632,454910296507981865),(1633,8449622213886928781460),(1634,9297807599672186118169),(1635,1062977069368598727),(1636,328789163828871193),(1637,1108004270018715783),(1638,990910679573102773),(1639,11073454133),(1640,1035941177416278159),(1641,17614360175956980680714984742052864004),(1643,14905203422929881440260),(1644,851216067862069280),(1645,76472491059855291508211846),(1646,3578916070821227339793),(1647,9113790580479540109508),(1648,9002984002601251709061),(1649,1139531664151330880),(1650,1099008066954502340),(1651,8301904131263621701780),(1652,9298190405637694103591),(1653,626467786025566774630070681732),(1654,1013428676367474833),(1655,15503728799),(1656,869283249036984348),(1658,119860593524790),(1659,8302012198407855849541),(1660,1135026966690889852),(1661,16980435151),(1662,1035947774888738918),(1663,138548666441752),(1664,16912228406),(1665,1108016365720617126),(1666,106115624247465),(1667,106115691421877),(1668,69823915655410872213643272),(1670,1008886589873487937),(1671,58336611337101117405700117),(1672,125907236135081),(1673,7121168344774290382871),(1674,29139474292761),(1675,139101174407337),(1676,69521536635568977767620768),(1677,1076479072627450006),(1678,1139516820744904864),(1679,1433759),(1680,1035953269224841246),(1681,1139516270989172894),(1682,1139534413400637597),(1683,684593876228808725),(1684,12819202207),(1685,13892944031),(1686,74357498236005664011894916),(1687,810733705034899477),(1688,1139542112129917085),(1689,1139534412461113501),(1690,139102986346655),(1691,123158188236896),(1692,864771401797632125),(1693,869295894964830368),(1694,53199193144132843315757192),(1695,725165861938110560),(1697,995412629462950021),(1698,391842306719981593),(1699,1139516819939524761),(1700,8301899612812734611484),(1702,139627533044989972),(1703,391830211957825556),(1704,1013398437112578076),(1705,328785314934104084),(1706,137455463948487),(1707,495452590638293065),(1708,7969898772232433639560),(1709,139101979713705),(1710,981897982155915292),(1711,139103724642493),(1712,1139548159443640494),(1713,139102986346670),(1714,1071980419862626473),(1715,55529699713069),(1716,562979092895604761),(1717,3837305613436785328133),(1718,455616342612931225477283119236),(1719,1071986469055627433),(1720,1842018978516606982),(1721,123709823770784),(1723,8302021238598835544212),(1727,1130530513351966886),(1728,1040457417802956932),(1730,1013431426018943123),(1731,9002997515050206601364),(1735,117661972496408),(1736,1112516666678870180),(1737,126455716831366),(1738,117659019157544),(1739,1044947826982125741),(1740,8560226109437797523465),(1742,106114214764697),(1744,139103590424767),(1745,1139544860908855453),(1746,436871705521209361),(1747,7121289985950399856799),(1748,76472860120867245636517928),(1749,4706083592785844875715963922743428),(1750,990910679572979859),(1751,9076770979995400216723),(1752,139104597369025),(1753,1135030266232430748),(1754,139103792062657),(1755,8560320698774204096645),(1756,117661972627496),(1757,68009715098090362155139208),(1758,71335183677961896652873934),(1759,1026943871617933408),(1760,1139542112867983549),(1761,139103724642409),(1762,11073396756),(1763,8302030245798761267240),(1764,238706724847099912),(1765,869299194305052705),(1766,981897982156275784),(1767,127006478434344),(1768,127557309030589),(1769,123709488275606),(1770,1319601424962887689),(1771,1103502869683200157),(1772,486445391383175204),(1773,328798508603850769),(1774,40546078795684046355109896260674576516),(1775,869298094524833937),(1776,1139534415615606868),(1777,3210062261837581459476),(1781,1135033565236396137),(1782,328780366661976081),(1783,328798508603834385),(1784,109408789790823),(1785,6198808653876867432469),(1786,1044962122244104368),(1787,702608274738290709),(1788,7379508363184359145493),(1789,8486204891529061244949),(1790,8412417914134711410709),(1791,8486204919017993052181),(1793,1035951070872674400),(1794,126457259827254),(1795,1035953268822188056),(1796,65894058146376852752597022),(1797,124809201172684),(1798,9335047913926496157736),(1799,1139544861647274177),(1800,9297969744653746610197),(1801,46732801245213),(1802,1040457422299799716),(1803,5829819668180561502217),(1804,1892571),(1805,1013430326641827997),(1806,1139534415614607388),(1808,1026935627428962436),(1809,31435797881075160949530649),(1810,1031444175731146949),(1811,4949472510447885535449209307201684),(1813,67707852749234655196283013),(1814,127558852673729),(1816,55528894210053),(1817,1139531116745236676),(1818,436865108451442708),(1819,436878302859436054),(1820,7121298993149788815517),(1822,1026930679156711529),(1823,7121289985949593690134),(1824,900812294652584073),(1825,33539064520726),(1826,8560257636834548916400),(1827,1139536612960993444),(1828,14497276039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970120 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x334205dc06d1929 0x138405741c58a0e 0x30741898ad701a6 0x1982057ca090786) (w 0x3474123c217148a 0xdf436c83c711d2 0x1b6412342d3846e 0x104a123c341078e)) (q (w 0xdf41e382470e6a 0xa7e13b829e8627 0xc962da8403052d 0x2e642da8a4f052d) (w 0x24ac4c388ee869b 0x2c2c381438994fe 0x6b42e987d88767 0xf3e2db83fc877f))) (q (q (w 0xf741f9899f1071 0x1f642dd85f087fb 0x116e2a38583035a 0x251c639842d00d1) (w 0x378436b8b1112aa 0x1442216c45b11be 0x16fc5f3881b1b42 0x160c2f885f50b2a)) (q (w 0x11454c89c111be 0x10b646887fb085a 0x30dc0348103025d 0x1c4420a868906fa) (w 0x13c40228a991802 0x16fc2dd881b052e 0x9f447985950b56 0x105644d810110da)))) (q (q (q (w 0x116e40d83a116f5 0x22fa234cda3128e 0x11de33688ef0852 0x338c3838da100d2) (w 0x237c37085ab04fe 0x12764788d5f1382 0x1c1c03486d508ed 0x1f642dd89551c1e)) (q (w 0x237c67d886d093a 0x23444788d5f1382 0x36d4319864f0ca2 0x23ba23bc3fb11e2) (w 0x237c660841514fe 0xb4c42d886d00d2 0x11dc468842d0202 0x21545fc868a8203))) (q (q (w 0x2792169c86d07a2 0x273407f8357122e 0x196c1a080690ff6 0x23bc1698d1d1a8e) (w 0xf3c299852711be 0x40623b889b0202 0x21b44688a790b19 0x18d431e863b11de)) (q (w 0x1f043c584770202 0x1bc42ee83fb0e3a 0xb4e34982968203 0x14cc2d585bb0d66) (w 0x23bc4688bcd0cea 0x1b9c31986350c76 0x16ac2dd82d2882b 0x1b9c5e686551376))))) (q (q (q (q (w 0x82c01e442d8a66 0x15fc27887fb01f2 0x16ec40d83bf052e 0x23cc2ca85ab0b7e) (w 0x23bc2f983cf11be 0x2d3a1dfc533085a 0x19a4607824f0a7e 0x1b6421483cb189a)) (q (w 0x17dc38088df0b06 0x1334296867b0f2e 0x234437386f1052e 0x31d440d43cf91de) (w 0x1b644eb80691a62 0xf2c3368701127a 0x35cc1e780b70be6 0x23bc1df88d10dce))) (q (q (w 0x307438143cf882a 0x19b438886b90d7e 0xf2c349852302da 0x16ac2dd88df052e) (w 0x1b9c47783cf0b6e 0xefe1df88d1082a 0x1c441e7cc1d0d71 0x16ec14b86930a46)) (q (w 0x2f3433a8a650b56 0xf3c383442d8dce 0xa5c29685bb0cf6 0x318470c868d19f6) (w 0x22bc21683bf11e2 0x78c03441018202 0xf3e1f28cd2877f 0x29ca23bc52d0be5)))) (q (q (q (w 0x206c38884170d4e 0x2b7224ec93507fa 0x181460788df04a2 0x12743fd8cf70af6) (w 0xd04034842713b2 0x226c2f888f30666 0x40447b8719115e 0x23bc70c88f10c6a)) (q (w 0xa5c2f9853311a2 0xd8224ec4771ae6 0x109c42a83d10136 0x21b413e806f0546) (w 0x14cc31a88d1093a 0x17cc478889b0fb6 0xa5c2c48e1916da 0x23dc47984771ae6))) (q (q (w 0x21b204dc8ef0202 0x2814034436194fa 0x206c21483610666 0x19042d485ad11be) (w 0x14e446882970fb6 0x1434299852309ba 0x17d42bd87fa86c3 0xf462dc881b126a)) (q (w 0x36742fa8d650b05 0xd0414b85d10d26 0x281440d85bd0b5a 0xccc03483d111be) (w 0x25721e8c8f706c2 0x291c1c28477989a 0x17d438883ed0cc2 0x16b414b8693008a)))))) (q (q (q (q (q (w 0x206a24ec5dd0b7a 0xd441b0849d1c26 0x15ec68a87fa893b 0x237c2dc881b0bea) (w 0x1e9c1b08285093a 0x22bc477809b07a2 0x127608088f70e32 0x17d40ba85791459)) (q (w 0x206c41c81fd0276 0xd842d485b9064a 0x1a444d81e30ff6 0x26c1e8886d093a) (w 0x40447b8719115e 0x9f45e1432591de 0x11842e8436191e6 0x10cc1b088f11c32))) (q (q (w 0x234447b8b830b2a 0x23c21b0c8df01de 0x193c1ee84b3942a 0x100c3c987111072) (w 0x16f42d682970d26 0x237c07788d106c2 0x78c44d87fb064a 0x21b43d3849d00d2)) (q (w 0x22bc477809b07a2 0x26e08088f70e32 0x18f413e83fd14dd 0x14cc32a8e2d11e2) (w 0x28141dc881a81df 0x30540348917082e 0x21b4199834114f2 0x105a077c65501de)))) (q (q (q (w 0x3fc1ab83a107fa 0xc96199834100d2 0xf741f98a151071 0xe143958a0886c3) (w 0xc6c1b08419082e 0x1c468488f11922 0x2344192886d0c8e 0xa5a077c16b01de)) (q (w 0x69620181a50552 0x5243ac8c650e49 0x20e41f283e7028a 0x2d5c098881b034a) (w 0x9f46498377140a 0x6960f1806911e6 0x1fec0d285d511e1 0x19244e941a581de))) (q (q (w 0x78e370868d0bf2 0xfc40f18c9311e1 0x69614a81a507ba 0xe041f882f5122d) (w 0x69443686a907d2 0x3be44d80ef0ff6 0x42440d89f11071 0x226c1a88935070a)) (q (w 0x286464841a58ff6 0x2f4217ac31b068a 0x15ec1a683258b52 0x22bc04d80ef11be) (w 0x3be08088f70e32 0x105c1a6ca0900d1 0x226c13e82f5034a 0x175447887fb10da))))) (q (q (q (q (w 0xbd66398356834b 0x1a420b83a10772 0x1a540d283330682 0x78c25941a58e22) (w 0x1f6a199c89b10da 0x1af446885390176 0x4ec1998657182a 0x226c41c86610cf2)) (q (w 0xfc41f983ed122e 0x3bc3fd81a507ba 0x23dc38c88af0136 0x267c3fd409b8202) (w 0xfcc41c83dd1a8e 0x193c46840ef9136 0x324c4788c4d1b6a 0x3bc43687a7050a))) (q (q (w 0x19f438186d711be 0x2a6444d806911de 0xfc439a8da1122e 0x72077c6e707ba) (w 0xc4c1e387fb14ca 0x276c4a588ee8203 0x23c4373810100d2 0x21b444d81a598c2)) (q (w 0xf3417a428581de 0xd0403484170742 0x3bc1428d471a2e 0x1c6c38b88af11ee) (w 0x25c204dc09b11da 0x7ec5d140ef8b56 0x20e409d82311036 0x26c11b87fb044e)))) (q (q (q (w 0x359443642859136 0x2ec0ba88d100d6 0x1ba433d82970d2e 0x1a41e389970e0e) (w 0x8c440d81fb0386 0x20e409d82390fb6 0x26c11b87fb044e 0x1b5c122832f1136)) (q (w 0x91614288df0b6e 0x180421184590ab5 0x19b447883a10c6a 0x1b5c4958db1128e) (w 0x255453f88ef00d2 0x25542348068850b 0x196c2c08c2485eb 0x1804468842313a2))) (q (q (w 0x186c17f886d0796 0x23c2189c8df11e6 0x1c34351831318c2 0x1c1c336867d122e) (w 0x1b9c17a86bf0316 0x255453f88ef00d2 0x36d447842f591be 0x226c17a86330c6a)) (q (w 0x91453f88ef050a 0xbd60818b36850b 0x36743bd881b11a2 0xff41b987fb04ea) (w 0x367422d431387ba 0x7cc4b7433393a2 0xccc3fd891b0742 0x1a44ed886d0626))))))) (q (q (q (q (q (q (w 0x23c446f85950376 0x17920ddc2850cbe 0x3fc01e84f51736 0x345c4e880690ff6) (w 0x1bfc48b81a510da 0x23cc31a81bb0cfa 0x23c42ca809b03f6 0x237c47682850cbe)) (q (w 0x1a546b7403d848a 0x29940d28a9910da 0x23bc33a82171b42 0x91447686e7007a) (w 0x1a40e187fa807b 0x26c0fd8d1713a2 0x100c41c8b111036 0x1b9c5f383b30dfe))) (q (q (w 0x1b5c2e085af052e 0x1a20d2c285007a 0x69443686390202 0xecc336867511de) (w 0x197c47886e717ce 0xa5c36b824511da 0xa1401e85c10b5e 0x40420281de8203)) (q (w 0x226c04d803d0dae 0x14cc3278e2c807b 0x20e457f889a8203 0x26c43fd88ed044e) (w 0xf447b83fb0e2e 0x21b20d2c09b03f6 0x31cc36f8b8513f2 0x176c46f81a501d2)))) (q (q (q (w 0x7ec1f8889b0276 0x206c1fd89b10ff6 0x1f6c11388390462 0x23dc38b88ed0472) (w 0xb4a0d2c09b007a 0x2d4426287110b52 0x77e05d88d08377 0x206c07c88df0376)) (q (w 0x69411c87db0462 0x23b411388390276 0x23dc38b89b10ff6 0x69604d83fb007a) (w 0x1a20ddc13b03bd 0x7ec0b841df86c6 0x89c41c81a50276 0x1c5c4d887fb11da))) (q (q (w 0xf447b809b07f6 0x307438741a59136 0x16ec33d8707127a 0x23b438c88f70dce) (w 0x7ce0d288af0e36 0x1c4413f86a51279 0x85e5bc82970b56 0x1c1c35f86a513ad)) (q (w 0xc2c37385ab1876 0x8441b34245983a 0x10b447780691342 0x19b4365865f11e2) (w 0xd0c11d829512de 0x1afc3328b3f1a52 0x3074122829702da 0x1c6447b81f3042e))))) (q (q (q (q (w 0x694457871b11da 0x25041c342118136 0x1a4108879f068e 0x2cfc2f4881b18ea) (w 0x5b435f89470cca 0x270446f8245052e 0x26c0f98217183a 0x23dc38d88ed085a)) (q (w 0x7ce0d288af0e32 0x1e7c1b68185070d 0xa5c6ec816d0486 0x16ac2dd866d1a46) (w 0x10b4477895312de 0x21b436c865f11e2 0x16ac2dd829682db 0x36c6948d3516f2))) (q (q (w 0x7ec66c816c8423 0x84441c83e30136 0x1c6447b871b11da 0x27020b6c1a5115e) (w 0x23b404d81fb19b2 0x22bc38c88f70e36 0x33643824217834a 0xf2a122c6d90dce)) (q (w 0x1ae446882858cda 0x17ac14b86931aca 0x237c12282d38b56 0x7ec0b68d5b042e) (w 0x23c420a842d11de 0xf8c0f9809b0cbe 0x1c6c47682111072 0x694457871911ee)))) (q (q (q (w 0x10b416988ee82db 0x26c32f88f1082a 0x1c6c476871911ee 0x85e0f981a5115e) (w 0x19b46b283cb11a1 0x85c6b187010d2a 0x105421688ef0dce 0x1c6c476865f11e2)) (q (w 0x23dc6ad86d903e6 0x85e0d288af0e32 0xdd44ec81450e59 0xb6401182530ea6) (w 0x303433686030c02 0x23bc14a821711be 0x197c4788415085a 0x23b4108883907c6))) (q (q (w 0x22bc38c88f70e36 0x85e034816d034a 0x1f6c11a8a1f0ff5 0x85c436832304fa) (w 0x26c32f88f102da 0x23b403482111072 0x22bc38c88f70e36 0x22ba0b6c89b034a)) (q (w 0x8460b681a518ea 0x8743fd82031071 0x23b4108881b0456 0x26c0d288af0e36) (w 0x30d414b420382da 0x30ec16a8b79072a 0x16dc4e08797153e 0x226c10188df0dae)))))) (q (q (q (q (q (w 0x23dc373871b11da 0x8460d288af0e32 0x1fec41c81bb0fb5 0x8ac10e822f1aca) (w 0x27041c48c7110da 0x226c10188df0b6e 0x5b41a882110d2a 0x23b432f88f103e6)) (q (w 0x22bc38c871b11ee 0x1a204dc09b034a 0x1c5c475416d878e 0x9d41bb41bb8002) (w 0x113448741f38286 0x2ae432c864d11ba 0x408a880703e6 0x1efc0898ab683e7))) (q (q (w 0x284c55c82c1009a 0xd8c4bb81f30c66 0x7ce1bd800104c2 0x28245c2898d0bc1) (w 0x1562101c37b0dbe 0x30a43b18499092a 0x80c42682890d22 0x37ac5668341138e)) (q (w 0x8461bd86df0c66 0xc9c4bb8a09183d 0x840458243056e 0x7cc3a782111202) (w 0x1b7c14a855d0286 0xdec0008115100e 0x86000890f114e 0x151427e854304c5)))) (q (q (q (w 0x311c140861d0ac2 0x322c22a88a70286 0x2444487802111ba 0x860008115100e) (w 0x8e41118c991201 0x1f9410486188117 0x28245c2833f01d2 0x1cc403837b0dbe)) (q (w 0x4560008411104e 0x7ce14582890405 0x4566a781151089 0x209c0748073100e) (w 0x436f8b850246 0x48c08a88268407 0x1b7c4538b8501d2 0x4560008073100e))) (q (q (w 0x35fc28386530b8d 0x1a6c38a8319122a 0xb2c19386e107e2 0x42ae81f3022a) (w 0x841878d04822b 0x44538203022a 0x45608985e08043 0x23740f9c20d1aa5)) (q (w 0x201c2b6856f1202 0x48c41380e900e6 0x15e46f188dc8407 0x80c47b8bb11202) (w 0x209c0748073100e 0x29644a242038246 0x1f9442280b50a6a 0x8240fe805d11ba))))) (q (q (q (q (w 0x240430c8b2b1bc6 0x9442242119762 0x8340fe88dd1202 0x85e0b9817100e2) (w 0x2404012863f11b9 0xd9c1218267003a 0x201c1f789451412 0x2112012c8f700e6)) (q (w 0x201c108802516ba 0x23dc4b0890f00e6 0x45441382030422 0x201c36f80e90246) (w 0xbc057402580e6 0x5d43f2805d15ae 0x101452183c50e8e 0x201c5b781fd0276))) (q (q (w 0x283c4a2884500e6 0x21e436f836906d6 0x85c47b40af914e 0x9441382110262) (w 0x2bc0748123022a 0x1cc4038879114e 0x2be1018bb8804b 0x80e00e8a5b1201)) (q (w 0x2514504836504ce 0x1574039880707de 0x267c422815f0423 0xf740398807015e) (w 0x85e61c88f6815f 0xf740398807015e 0x211410888f6815f 0xdd44cf81310286)))) (q (q (q (w 0x4541ee8073100e 0x21e401286cb015e 0x19245094025914e 0x9f447b890f0406) (w 0xdd41b981310286 0x122a057c073100e 0x15b42ac842312d2 0x7446e890100e2)) (q (w 0x201c36f855d1892 0x1a72101c6cb00e6 0x23744fb8a4308a2 0x156449984231692) (w 0x45403988070dbe 0x28dc05887e48423 0x8442bc85e911ba 0x16a42dc800b104e))) (q (q (w 0x2112108c073100e 0x143442987e5004e 0x23743ab80710162 0x15e42118b6f1486) (w 0x2d1c2ad88cb124e 0x1cc40386df0422 0x111c2ad4027822a 0x45436f80270b6a)) (q (w 0xe41af8412804f 0x111c050858500fe 0x2b8c03986df1766 0x2b8c20940a18692) (w 0x117c384819e8163 0xe404b81bf071a 0x15642c2848100fe 0x110446e4039841a)))))))) (q (q (q (q (q (q (q (w 0x1e0c2578039165a 0xf5414d83d30e96 0x3ac0ba85890e4a 0xd7c5d8820d0b9e) (w 0x2c41d08b6f078a 0xd2436f85470b2a 0x9f40a680af002a 0x24046d287e506ee)) (q (w 0x201c47b81430d96 0x38ac2ad401580e6 0x1f940508015168e 0x243c01389011b4a) (w 0x50c1bb827504fa 0x1b7c484820311ee 0x1b2c368834b0f7e 0x560398807022a))) (q (q (w 0x284c45e86a10e19 0x1b441a587bf002a 0x7200ac6cb0d9e 0x201c48085850aba) (w 0x17a420c402780e6 0x2374664831b004e 0x6a013c073100e 0x6e302860309aa)) (q (w 0x24045d8820d01d6 0x12042b7857911ee 0xdc4848559004e 0x1cc40385471276) (w 0xdac121836916de 0x9e36f8115002a 0x243a01cc64b0139 0x23dc01c807f993a)))) (q (q (q (w 0x1cc403887918be 0x90c67482a0812f 0x237403886df06d6 0x1f92050c073100e) (w 0x2be0fd8209146e 0x9c57a80970141 0x229c0448025002a 0x9e36f811510f2)) (q (w 0x1f944228ae31a79 0x2860fd820903fa 0x6ac3728ba11c49 0x4ec61988f7108a) (w 0x2840ba81310286 0x1824584863f121e 0x156c46e8e410c1a 0x201c49d87bf012e))) (q (q (w 0xf141db8b6f00e6 0xda4521836b0486 0x229c0448025002a 0x9c36f811510f2) (w 0x2bd401b855a812f 0x9400a836b012e 0x45443c88a70112 0x156a04bc0270dbe)) (q (w 0x25c03888dd1516 0x283c1b58073100e 0x229c0448025002a 0x9c36f811510f2) (w 0x1f9411c8a36802b 0x15b4724402780d6 0x2d8c0ab4097802a 0x4ec050c0730dc6))))) (q (q (q (q (w 0x48c4138e350262 0x1574480801d01d2 0x72058c073100e 0x4c42ae89010142) (w 0x67e03988070276 0x243c13a8475031d 0x90c133863f0542 0xda41b286d10692)) (q (w 0x1c42ae8901003a 0x5d20c7c073100e 0x67c0c78b6f041a 0x2c462f88dd00e2) (w 0x157404b8901003a 0x1cc40388790dbe 0x5401288a70112 0x2c60a18b2c812f))) (q (q (w 0x3ac1bb82990035 0xe4484817502e2 0x237464e890f0037 0x21e4480820d0162) (w 0x1cc40381430112 0x1cc013880681d7 0x1dc1a48c4a804f 0x1f9457a80b50a6a)) (q (w 0x214c10480e9108a 0xe401381751656 0x9443c874f121e 0x3ac03988070286) (w 0x54003809711ee 0x562a386df114e 0x1c40a180af02e9 0x5446e8073100e)))) (q (q (q (w 0x25c47b802510f2 0x27e43f24015914e 0x209c60981fb045a 0x25c47b8143002a) (w 0x229c039880710f2 0x1f9409d89f8802b 0x86c1168845004b 0x28447b402783f6)) (q (w 0x201c09881430276 0x854035817500e6 0x1de4808073100e 0x85403583f50039) (w 0x201c48087e500ee 0x12bc21a407780e6 0xf545bb86050efa 0x32742a285610532))) (q (q (w 0x1840388143188e 0x201403b406180ce 0x229c413802716de 0x19e43c8073100e) (w 0x1de2fc86491605 0x17446e838b0fc9 0x8140ba8b2d19ba 0x245c1f988450276)) (q (w 0x1cc4038827004e 0x21e4453890100ce 0x1cc10b8806804f 0x156a033ca7507ba) (w 0x16e40d18ae31232 0x31c657409785d6 0x25c42287470fca 0x16e40ec81d3082e)))))) (q (q (q (q (q (w 0x50c09186df0462 0x1cc4038a7511ee 0x2dbc413802700ce 0x323a013c879114e) (w 0x2fac66640678ada 0x317c00e40978b6a 0x2ed467c40a18aba 0x2be2b68067012e)) (q (w 0xe405acb2d11b9 0xe40308908818f 0x175c058817511ba 0xe609d808910f2) (w 0x282075cc9d11ed 0x2cb40b888dd01d2 0x34620c7c073100e 0x2bc04b8921013e))) (q (q (w 0x63c480856d00ce 0x1cc40388450276 0x2be2bc85f4812f 0x1c43f288dd0a6a) (w 0xe442987471202 0x25c47b80eb121e 0x151c422813b03fa 0x229c039880710f2)) (q (w 0x14d42fa4039804e 0x15e40ba806b0fca 0x50c05a814310f2 0x1cc40388a711ee) (w 0x14bc2f9409790f2 0x33205accf90b6a 0x1d940b28aaf0096 0x67411281f501c6)))) (q (q (q (w 0x23dc45381430372 0x1f9401c80bd0a4a 0x201c01380970412 0x12c65a40cd80e6) (w 0x1d940b2826704d6 0x12e411281f501c6 0x2512071c0bd0a4a 0x153406680e300ee)) (q (w 0x14942f985f50a9e 0x3ac48780390372 0x8243f28879114e 0x1cc4038027012e) (w 0xf0c19c841680ef 0xfcc37087a8819b 0x243c01c8077016a 0x1f9443c88a701d6))) (q (q (w 0x201c01380970412 0x6c46e407780e6 0x1dc480820d0162 0x23dc0758143121e) (w 0x1cc40388790a8e 0x6e01388a70112 0x2842b78b2f0229 0x1de03988071202)) (q (w 0x7dc2b585d50389 0xfcc3718b2d0262 0x2404106807711ba 0x317a04bc073100e) (w 0x28602981c5022a 0x271468c8113173d 0x1b9405081f703e2 0x2862b68a5b0aca))))) (q (q (q (q (w 0x57c3df81151791 0x36ea050c0a102ba 0x82464887e50636 0x1c45da8175121e) (w 0x16a401680310b2e 0x2d1c2ac8bb311ba 0x57c3df81151892 0x201c36f813102ba)) (q (w 0x1faa018c56d00e6 0x1b94228890f04fa 0x24240188a5b0aca 0x6c04b856d0142) (w 0x9c45388790072 0x24fc11c80248037 0xfec2ae801d1202 0x960fd8073100e))) (q (q (w 0x1ac3f2808b00c1 0x24240fd814302ea 0x9c01288f6804f 0x9603988070a8e) (w 0x7ec03989f9100d 0x2402013c8790036 0x9c3f28239031e 0x9e43c801b03f6)) (q (w 0x2114113807702ad 0x201c01381310276 0x54012840700e6 0x21e445380890036) (w 0x50c063890e804f 0x9401388f701d6 0x229c044801b03f6 0x6e039880710f2)))) (q (q (q (w 0xb52012c59f11d5 0x16c45194027872e 0x1b143608a568063 0x18618782928073) (w 0x1de37689cb1321 0xb22045c23117a5 0xddc1ba8e430606 0xddc1818bf6812f)) (q (w 0x119c25140a186ea 0x245c390839e8163 0x13a434340b585aa 0x21744b985d0818f) (w 0x38e25c84c308c6 0x3ae03489f318cd 0x20620abc33b1b2d 0x26720b2c81b0a7a))) (q (q (w 0x14f4472418f8ae6 0xd14586419f91e2 0x6fe11385f28347 0x1a20e2c47d12e5) (w 0x8400a41d38a36 0x201a00ac8f70432 0x168c40c402180e6 0x27c2b541f18b3a)) (q (w 0xf6000803c83eb 0x2d820fbc00111d9 0x3e40c9420389aa 0x8461028b2c8327) (w 0x2a10ac8dd108a 0xd7210bc5bd0b5a 0x89612583b10206 0x8be347846f1851))))))) (q (q (q (q (q (q (w 0xdb211ac2f70d0d 0x20c2089c34b0226 0x350c09b42459416 0x10c15941378016) (w 0x244a131c37506e6 0xa26125829f029a 0xa5e3a68d07146d 0x21aa0ebc1d703b1)) (q (w 0x1e6a0ecc8690852 0x2c3c1b6429b8286 0xb12159c70b0d9e 0x4ec5e242c581f2) (w 0xbae1d3817485a7 0x9dc3ac89ad1bc5 0x20da13bc14306ee 0xd4407588191a9a))) (q (q (w 0xc4e5ab827681d7 0x1b0453d8d5503d1 0x17d411585d083d3 0xc6626184b90bde) (w 0x1a2199ce0d1329 0x293c3d64339878a 0x1e6419fcc8f17aa 0x14144eb434787f6)) (q (w 0x95a1afc6e31242 0x21b4371835f1c1a 0x2b541afc0010dae 0xd8e0ac8b9286c3) (w 0x29ec43989b91be1 0x275c4a18b750d12 0x1b8c0c586e714ca 0x14f4436871710f2)))) (q (q (q (w 0x2b521b0c36110d6 0x1a21c4cd95160a 0x2ea406d887105ea 0x24e42cf871710f2) (w 0x37cc57f42f59b2a 0x21a42bb87ed0717 0x7fc6ca81b905ea 0xcca0dcc3891056)) (q (w 0x21e4373818b065a 0x17b217ac6e30e2e 0x21ac17a886d0e2e 0x24e20dcc3610372) (w 0x1eb42d987070cfa 0xf346dc832d1352 0xd1405242f59622 0xbd456a40a5845a))) (q (q (w 0x1a20dcc1b9101a 0x1b042ac42f58f22 0x6e60dc88628667 0x2b921b0c13d0175) (w 0x371c43985f308aa 0x1e641f984030baa 0x21b41fd83611056 0x28443e6886f0ada)) (q (w 0x151c0dc894f0fda 0x78c18785d48713 0x78e4ea88c9190e 0x20ac0e788531019) (w 0xfb41f982f7036e 0x1b042ad41cf922e 0x2de46528dc7071b 0x254014802d039e))))) (q (q (q (q (w 0x34402e8e410092 0x22e432482e901aa 0x1fb470c868d1c5a 0x8e429c8001129e) (w 0x78c4348389068a 0x6e4437856d10da 0x9cc431402d8a8e 0x78c016887308aa)) (q (w 0x15b44a7886d0fda 0x151c43481b910de 0x6e4462886e805b 0x73e09d80ba8093) (w 0x1f341a3836110d9 0xcfc11b87ed0092 0x21a40dc886f005a 0x374c09880ba83c7))) (q (q (w 0xcfc11b87ed03c6 0xb41a380490f9a 0xb643481b910de 0x12643481cf10c5) (w 0x33606683850831 0x3340f1c3dd133d 0x1243e6823910c6 0x14f443689390676)) (q (w 0x6e4437802d10d6 0xf0c1c2404982d6 0x20ac3cc8a97164a 0xcec1fd816b0092) (w 0x21ac29e886d1272 0x1260dc886f005a 0x14b43d68e1915d1 0x15d411b8a4d149e)))) (q (q (q (w 0x21b437180490fda 0x21bc016886b0a7a 0xcfc6dc402d8372 0x14cc11b857f149a) (w 0x1260dc886f005a 0x21ac29e8b3b10d9 0x218a066c533015e 0x7ec02487ed0716)) (q (w 0x33411883fb0f32 0x1260dc886f005a 0x1b8c5b480e31b8d 0xcfe534806881c7) (w 0xd1e5bc83dd1251 0x21b41a38dc716a1 0x21ac2bc835f01c6 0x3343cc82310092))) (q (q (w 0x6e4437802d10c6 0x193c5f6402d87f6 0x7441e480ac8093 0xc625e821b0062) (w 0x2b60698a530129 0x1a2066c64f1be9 0x48c03440e394ea 0x1eb429689be8247)) (q (w 0x1c6443c81ad065a 0xb601688648373 0x7644da41b98372 0x29fc6b0887100d2) (w 0x36a20e8c6e710d6 0x1a344ea81d10b76 0x314c57d8315065a 0x15b42ba87ed0ae6)))))) (q (q (q (q (q (w 0x1c6401641b98372 0x40dc886c83a3 0xb20dcc1d110f2 0xb60dc886f0e36) (w 0x6e634a8be10e19 0x1a20e8c4c317f9 0x361409641d98696 0x18ba10bc5b9042e)) (q (w 0xdf403443478db6 0xd632680348697 0x1a21afc98b1499 0x964034426584ca) (w 0xd861b3806884b3 0x1a21b3c36b00d1 0xedc034436986d2 0xdf61e1806886d7))) (q (q (w 0x1a208ec11d00d1 0xd94034436d86da 0x49e1a8812686cb 0x1a2096c3510259) (w 0x464034410b8216 0x49609280688233 0x1a21c4c6d900d1 0x1b74034438b8dbe)) (q (w 0xdee1bd8068872f 0x1a212fc25f00d1 0x98403443498692 0x99e133806884c3) (w 0xe12135c26b00d1 0xd441c1438586a2 0x9b61a8826c8707 0x1a2138c35104e1)))) (q (q (q (w 0x2a9c034439f877a 0xece52e8068874f 0x1a21dbca6d00d1 0x283c03443bd9562) (w 0xf164ee80688787 0xf6a1e3ca8300d1 0xdbc03443d186a2 0xf4e2d3806886df)) (q (w 0x1a206dc0db00d1 0x254c03443db89b2 0xb8e171806887d3 0x1a21f7c93300d1) (w 0x7403443f592aa 0xff651f8068803b 0x1a2208cadb00d1 0x1e7c03444158bbe))) (q (q (w 0x10d63128068885b 0x1a2220c73500d1 0x265c03444479692 0x117e5ee806888b7) (w 0x1a2120c24100d1 0x1d8c0344463936e 0x4ae1a8812a88cf 0x1a2234c74300d1)) (q (w 0x32b4034447d9886 0x126667380688917 0x34ba24ecd2300d1 0xd446b644b386a2) (w 0x135e68e8068896f 0x1a226cca5500d1 0xd4467544db92ea 0x141e1a88df889fb))))) (q (q (q (q (w 0x1a2284cdb700d1 0x2c04034416382c6 0xed61da80688a23 0x1a228dc71300d1) (w 0x358c034452795e2 0x14d65cb80688a5f 0x127a2a6ca1d00d1 0x31fc034449f86a2)) (q (w 0x15fe57b80688aaf 0x1a22c0cdad00d1 0x35dc0344583999a 0x165e3c680688b1b) (w 0x38422cec3511bb9 0xd4460845a386a2 0x171e50080688b4f 0x1a22e4c3511379))) (q (q (w 0x24c034407380e6 0x8601080688127 0x1a200ac01500d1 0x45403441138226) (w 0x91e1238068822b 0x1a200dc01b00d1 0xacc0344297852e 0x85e1a882168567)) (q (w 0x280a01ac03500d1 0x15d40e840698032 0xf941f3875c86a3 0x143968749029e) (w 0x53e0368dc8800b 0x174e3158a351c15 0x177e007800b1c11 0x178637783490da5)))) (q (q (q (w 0x1cb20d9c5910365 0x23fa032c7e300ca 0x15bc58a45eb8b5a 0x16d42d480110bdb) (w 0x107c48e460996a2 0x18242f6800f0016 0x18265a885a90b6a 0x182e2b985331909)) (q (w 0x24b210ec21d0551 0x1bb4385460d8ae6 0x2f0415546118dc6 0x18663048b331966) (w 0x18962da85a903c9 0x2cc42b2817d06cd 0x1b2c1b3462b94f6 0x276400243678d7e))) (q (q (w 0x18be2a0837706e6 0x18f448e84511625 0x9ec0a483768c8b 0x293426e8bd08c9b) (w 0x19dc32a860e8ca7 0xcbc209443d887a 0xb5453b84128cb3 0x20242564665922e)) (q (w 0x307435a46698caa 0xc1c1b946719442 0x245c3884307860a 0x181407682028d07) (w 0x18d4501860306b2 0x1536113854c8407 0x26a1fbc11707ed 0x16e4480468f8002))))))))) (q (q (q (q (q (q (q (q (w 0x229a34bc3ab118e 0x173a34ec8110762 0x192c5e546a589ba 0x128c03d841e8c97) (w 0x34dc4d146a9895a 0x12042fe877b0b36 0x3c2d785330a8e 0x3384354852109ba)) (q (w 0x164198810d0db6 0x15f403d86550952 0x2c4c45346b7887e 0x1c5c48780890d8b) (w 0x2072044c451005a 0x1adc04489a3174e 0x3c32584a90b5e 0x151c24085fd00f6))) (q (q (w 0x13745cf80e907ee 0x1aa429085330662 0x43436d8ce10caa 0x22621f857d076e) (w 0x12a42e7808d09f9 0x22420f84c70842 0x195435484dd0a66 0xedc1fb833119c2)) (q (w 0x10fc36d810d0afa 0x382c33a8dbc8113 0x1a0c2cd410d8b9e 0x1f7439e87fc8663) (w 0x259c3518331103a 0x14cc02e80890db6 0xcc621f8d110a6e 0x240440e89350ff9)))) (q (q (q (w 0x3444172859a876f 0xcc436483b7087e 0x2e7c0748029011e 0x14dc290810d0b5e) (w 0x12a425184dd0a66 0xcc632a8089087e 0x163c5cf80e110ad 0x11fc70a86230b9e)) (q (w 0x157400080e19b66 0xede2ee83310db6 0x10fc58b8e330219 0x9a21fbc8510caa) (w 0x24b449c849f0cf2 0x10fc62f83f70b36 0x26c2ee86550112 0x16dc0fb4269876e))) (q (q (w 0xcc436d80e0876f 0x1aea070c269076e 0x9b400882ad0a0a 0x2e7c01582f3024e) (w 0x1b6c3648d910c1e 0x14cc32a8089087e 0x9a633785b51092 0x2dc40158011083d)) (q (w 0x302a156c5f91c2a 0x32435d43b78a66 0x2241db808f0bea 0x10fc32a8533184a) (w 0x21242da8269055a 0x32619880e10cde 0x324014c029173d 0x24b2064c0e10cde))))) (q (q (q (q (w 0x22462f8029093e 0x37449640e18192 0x1a8c308426998be 0x9a426380330c26) (w 0xfdc07084ad0d4a 0x10fc0648c5f0c12 0x17245cf40338caa 0x1b6c2a980890066)) (q (w 0x14840584033887e 0x106c2cd40b1801e 0x14dc358808f055e 0x12a425189cf0c1e) (w 0x72c20f84211152 0x1b6c5cf8111039a 0x2c42e285b90112 0xcc59485c30b62))) (q (q (w 0x19a2047c43f0caa 0x2ca42d8808f0052 0x2e7a014c43f0066 0x432019c0290246) (w 0x130425185830a66 0x165c32a841f0976 0x23e019843f0052 0x23c058852b0f8d)) (q (w 0x195401483ef087e 0x2c667f87fc811f 0x326511829b1135 0xb942cd8d371201) (w 0x1c2c351861304ce 0x163c71988490d92 0x23c26387c70b06 0x1954014859707de)))) (q (q (q (w 0x2c1c43c40e1887e 0x6c01088bb0fca 0x4e4437401b8e2e 0x285a086c81d0fba) (w 0x432088c1fb0836 0x273c13080b10036 0x3a43e3853701c2 0x212471984c7173e)) (q (w 0x165c01983ef011e 0x1954044843f0052 0x243c64e88a68037 0xb438b88070053) (w 0x6c2b780890136 0x243400d856f0d1e 0x337a019c01b092e 0x23e38882e50d46))) (q (q (w 0x2c60f282451025 0x201a070c917131d 0x245c0474139998a 0x1c6c00088bb011f) (w 0x344432a86db0136 0x15bc38b843f0066 0x16c440e40338036 0x1ff407480f70006)) (q (w 0x23c45841cb8112 0x10fc36d8d110e32 0x15bc0fb89010caa 0x23e00d85790066) (w 0x5dc54d82011075 0x1f74437806b021a 0x20740a182ee821b 0x3a400185b1113a)))))) (q (q (q (q (q (w 0x15bc4768c3d021a 0x14dc3ee886f00d6 0x14ac29080330ffa 0x23c044801b0af2) (w 0x1f7416f883a8067 0x32c0fd820903fa 0x15bc47680890ffa 0x10fc32a834109da)) (q (w 0x23e00d85791162 0x23c40e85b10351 0x1a5416a81df0396 0x1bb445883410d76) (w 0x240401986550e32 0x6c2bc856f03ee 0xd6a047c43f1a22 0x195438c88b10682))) (q (q (w 0x15e42b781f71202 0xbb445840cb8036 0x1954349871906b6 0x15e42b781f71202) (w 0x2f64458410d8036 0x32c61e86770e32 0x24040198655011e 0x6c2bc856f03ee)) (q (w 0x23ec64e889c811f 0xac25384650197 0x195421f867904da 0x1ff4047886f0066) (w 0x15e42b788ed0112 0x331c25341a98036 0x72e32a843f0056 0x72c136833b0d79)))) (q (q (q (w 0x22c401986550352 0x7dc480808f0e32 0x6a600d85790ade 0x169c2e18d691039) (w 0x7dc4808033087e 0x15e43fe808f0ade 0x9b20e5c0890036 0x16c40018121182e)) (q (w 0xcc32a8d69103a 0x1ff404787191162 0x15bc0fb89010112 0x15e412181cb187a) (w 0x32a0d4c1a90036 0x15bc47681a91c2a 0x15e43fe808f10de 0x30f2065c0890036))) (q (q (w 0x6a636686ed087a 0x50c4378c4f11f5 0x107c0ec86d28397 0x17e458e890d0a12) (w 0x227408681a90396 0x2243fe86550db6 0x6c2bc856f11da 0x184a065c0cb011e)) (q (w 0xa82086c67904ce 0x380c13e8be51b32 0x1b84121889d11f6 0x21bc01980cb1b22) (w 0x195400d8579011e 0x1fc4034033887e 0x40168717013a 0x1fe01986550112))))) (q (q (q (q (w 0x26a047c43f1311 0x1fe00d856f00fe 0x6e00d856f0135 0x1c3c00089170b35) (w 0x1b34019807f1a22 0x27600d843f0d92 0x16c4065ce37104d 0x6a43a080028353)) (q (w 0x166c1a0835b19f2 0x401981430e2e 0x273c13082430036 0x27421e807f0caa) (w 0x6c0008cff0db6 0x3402001c0330112 0xe0018033011e 0x6e1a68bd70be5))) (q (q (w 0x2c8a019c0ff04c5 0x8c12a853f084a 0x8e07f8a030a96 0x10e1b9804306e9) (w 0x335a03fccb71899 0x37bc41480fd1962 0x13cc546408f9bb6 0x1bdc2a5409d891e)) (q (w 0x2b042fd85e081fb 0x314c1ed83890d1a 0x3e422241a98dc6 0x2bfc03888968397) (w 0x2aa20e6c1fd02ee 0x25141c4868104ce 0x13c407241df82da 0x77c4ff8905096a)))) (q (q (q (w 0xc742ca85bb0b56 0x10a424084230992 0x8243eb41df82da 0x7f404b41c7838e) (w 0x4ec1ac8aff06ae 0xcb44df8a28812f 0x15cc0d685330dc6 0x95629e81a4848b)) (q (w 0x2a1a122c2450079 0x16dc56442638012 0x9a42b6803c84d3 0xa6e1c0802c84d3) (w 0x15aa156c5150079 0x363a157c6e508de 0xb7e13482ad065a 0x1f9c2598c9f16f5))) (q (q (w 0x2c1401e42ef8852 0x349218ec269106e 0x25c6358231079a 0xb7c1fd86f1063a) (w 0x95218ec26911ce 0x5fa198c31d0886 0xd641288601014e 0x210441e8ac50852)) (q (w 0x13fc56e40a781fe 0x10a4128807f0166 0xcc458280a680ff 0x95412284f105be) (w 0x325c2f940a7863a 0x1f840fd81fd0a4a 0x29c04b81cf15fe 0x1bc42ee831d01fe))))))) (q (q (q (q (q (q (w 0x20d2053c2df07f6 0xfec3788097160a 0x233c07f825511b2 0xb7c1348245014e) (w 0x2bec2258916814f 0x91429e88d10a8e 0x373471e879c8167 0x23442b681ad1686)) (q (w 0x233a0bfc6330002 0x29c122817f0166 0x23540778cfc8167 0x9141a0879d1b86) (w 0xb431d8633014e 0x2bea059c0b30c8e 0x370432e40ef922e 0x17dc206879d0d72))) (q (q (w 0x16ec33d87070a5a 0x31ac25987f882ff 0x1f2c38383a106ae 0x306a134c5bb0cf6) (w 0xf2c41e40b7816e 0x25e448242df906a 0xb7c04b831d91b2 0x1bc4383897f0cda)) (q (w 0xe8407f824507f6 0x177a16fc0b31236 0xb7c2d5896b012e 0x3fc05383fb0de2) (w 0x10a472387b2812f 0x2c008800f0846 0x16542d5854b1b9a 0x17cc3588da685bf)))) (q (q (q (w 0x89c16f83290e0e 0x280c1d08243012e 0x29c122891b01fe 0xbbc1428b8e812f) (w 0x16ac3748bcd0ffe 0x91404b87f71862 0x9a405b80b3014e 0x49a04bc2ad014e)) (q (w 0x230c5ea83cd0022 0x32cc2b6861900ce 0xc4425b4067959e 0x269416a80910d72) (w 0x17240e4817f1c42 0xeec1e6840b081a 0x230c0d6851f1946 0x32cc2b6861900ce))) (q (q (w 0xca456781a50556 0x91404b85b70002 0x4740f34067814e 0x8dc12a834b06de) (w 0x387204bc0670a2a 0x2c144a3883703fa 0xe24016807102ea 0x29e0b687f9119e)) (q (w 0x135c0fd823905d5 0xf404b87f9014e 0x20da053c24500ce 0xf4053813b160a) (w 0x1072053c0970ff2 0x32cc2b685811772 0x116c363803d0556 0xf603380a70b6e))))) (q (q (q (q (w 0x31b2053c06707e9 0x2ce007801102c2 0x1b1c35d8a650cb9 0x1c0a05bc5671a36) (w 0x158a0bfca6506e2 0x5fc36386f907ae 0xda41b6837b081e 0x6960ec838902da)) (q (w 0x299405b840f0859 0x2de0b685670d8e 0x2bfc0bb87c91069 0x1fdc1e587fe83cf) (w 0xd0435d863303ce 0x2994381866d016e 0x3742b38d1b0d8e 0x5b45da81a501d2))) (q (q (w 0x148c01e80670712 0x2cc52781fb175a 0x25c0d680a70b76 0xdec0bf40b7848a) (w 0x11c4598836906da 0x2dc09484c1179e 0x151c033838902da 0x16ec05985bf007a)) (q (w 0x91404b81ad014e 0x3762078246816f 0x4a61bd825f06c9 0x97c1d980610a69) (w 0x19d432e837b076a 0x11bc06e86bb0d72 0x1c13185651a36 0x2cc2918a4f016e)))) (q (q (q (w 0x19c04b816d048a 0x2ce05385bb035a 0x1f1405bc0f90e79 0xb46ae8c31054e) (w 0x321426b8a4f0a72 0xf403380b3044e 0x16fc0d68245012e 0x181a053c0a70b76)) (q (w 0x79c3fb87ff0852 0x90c39382bf0c66 0xd844bb85110122 0x1bac336851b05ea) (w 0x58c0748a930d9e 0x17a426c845b0e0e 0x7ec1188239044e 0xe240b684d706f6))) (q (q (w 0x25c01e80670a8e 0x2c62059c0a7048a 0x2b4720804b036a 0xfac05e8ae301a6) (w 0x123c2688b4e815b 0x2f621486010a7e 0x1ffc40f80f901c9 0x71c40b40bd817a)) (q (w 0xb5c05e87f7141a 0x1bc405687c5128a 0x17a42d58595005a 0x16fc27880a70bce) (w 0x2cc4648097063a 0x37fa053c245007a 0x9f413d812f055e 0x13c41ba83730262)))))) (q (q (q (q (q (w 0x20d40e68816815b 0x29c05687f7141a 0x16fc2ca802d07ba 0x2cc4648097063a) (w 0x1d72053c245007a 0x29c57d406580ca 0x77c2a540a78886 0x73410485df054e)) (q (w 0x357403880f902ee 0x16ac0538c311b9a 0x19c2ca85bf0b76 0x2cc0168245012e) (w 0x95403383f5007a 0x303c03f403d807a 0x2764214891b1406 0xfc0238a8c80cf))) (q (q (w 0xf841ef8064807f 0x19622a8caa808f 0x24a203fc3d518d1 0x8cc64d409787ca) (w 0x158c0c0856a814f 0x14743bc8736815b 0xc3fb40b38f12 0x2f630d8e070c76)) (q (w 0x209a069c6370795 0x226a012c1f1004a 0x15a206ec8990a7a 0x182420e8b7f08d6) (w 0x22429382e307de 0x15c41de834b08d2 0x24c1b3837e81cb 0x46c01b84470332)))) (q (q (q (w 0xe2c1a584b1000e 0x3941de8571023a 0x6cc22f40378136 0x111c20e833906d6) (w 0xd8c1de82410716 0x39608e834b0ae2 0xd2c0ad899b0329 0xda08dc571023a)) (q (w 0xef408d80e50892 0x99449c40378136 0x1014371879481cb 0x3941b28093069a) (w 0x39608c834b0332 0x15a208dc2c10059 0xc3423d841902f6 0x245c386869f0d36))) (q (q (w 0x24c1b3837d069a 0x39401583b30106 0x23e2041c1190696 0x24c1e38243189a) (w 0x191c34a870d0d9e 0x1b8c08c834b005a 0x3961be8917069a 0xc9c15b809317e9)) (q (w 0x245c072825f0102 0x4641a5837d069a 0x36fc62640e58dc6 0x4a4121826b11f2) (w 0x257408c80e50aae 0xdc04d88e10106 0xd9c1fe870e8107 0x15d40cc802b0126))))) (q (q (q (q (w 0xd2c08c8083046e 0x171c3d9402b8136 0x191c3208895005a 0xefa041c6330c76) (w 0x5b41b440e5846e 0xdf449c41198712 0xd2c070826e8253 0x11dc49641638aae)) (q (w 0x23e40b182591b7e 0x155c1b48243072e 0x7644708b7f0252 0xdc07288a90216) (w 0xae1a5802b0136 0xe240b6810f07e9 0x43e0ad892c8217 0x245a0b1c09b0056))) (q (q (w 0xd2c202836504b2 0xb403782fc82ff 0x8cc3ee817f0303 0xd2c20283650486) (w 0x65623a887e82ff 0xa2c016806f0541 0x65447d41a584ea 0xd2c20284db02fe)) (q (w 0xb401a88f882ff 0x18ec323864111f6 0xd40bf889c806b 0x15dc0158037080a) (w 0x58c0c3895d0136 0x90c31d8c4c82ff 0x6020cac34b06ca 0x90c0ca88f904c2)))) (q (q (q (w 0x60631d834b06ca 0x6040cac72b0699 0x227411987dd11f6 0x16c18b8a708303) (w 0xda20d9c34d051a 0x2fa0e3c6c30da2 0x16c2398631062e 0xd9412181c7034a)) (q (w 0x1f7410f834b0366 0x21341a6405b8466 0x16c3238035005a 0x5fc0c086e508ea) (w 0x15dc4ae81870312 0x23840ad834b02c6 0xd604d802b006e 0xefa01bc2610059))) (q (q (w 0x266c0cb4035806a 0x56c01a82370aea 0x1c5c04d834b0056 0x18ac16e84a48057) (w 0xd60ad81550aee 0xac03986e30821 0x1ca015c09b0696 0x1b3c1b4405b8e2e)) (q (w 0x14f447041638d82 0x1264015805b02ff 0x4661a581190afe 0x60644e885511f5) (w 0x16a0c3c71711f1 0x6041a584db0822 0xb40c386890d1a 0xd24332826704b2)))))))) (q (q (q (q (q (w 0x136c208807302c6 0x155c24c81190696 0xd2c0b184db0e16 0xdf448b819480b7) (w 0x14f4015405b80b6 0x4640dd88e08233 0x39402d811d0056 0x1e603c802c80b7)) (q (w 0x1ae2072c7171151 0xaf401641198cf2 0x17042d7800e8303 0x107420f8d58830f) (w 0x115448688fa8313 0x65612588f908a2 0x9f46278431028d 0x2a2428086ba832f))) (q (q (w 0x1924486868d0a06 0x2e61ee80b8834b 0x23ec54484171696 0x20743fe89b3032e) (w 0x145c1d082770eb2 0xa7c1aa8c2f1162 0x191c47e871906b2 0x22c20cbcb57029a)) (q (w 0xa741b98047034a 0x2c4c21c88fb0532 0x151438f81950eee 0x65c124824b11f2) (w 0x157429e814d16ae 0x11e323848111fa 0x14ec3248a351879 0x33c40a28e3e829b)))) (q (q (q (w 0x2d2c3fe81071076 0x1d6440e873f135a 0x30bc62683b10e52 0xe8440a824b11fa) (w 0x137435c41079182 0x30f43428329032b 0x1b8c510832d122e 0x65e34686111512)) (q (w 0x93414f8b57020d 0x2dd2083c24b0c8e 0x30f434c81b38d9a 0x2afc276865109be) (w 0x6ee34686111512 0x1b342b58a610c61 0x11bc2ea8b7507e2 0x1ff20e3c6e10d1a))) (q (q (w 0x14c401587dd039e 0x227441d86b9020e 0x175417283f30cfe 0x2404016855d0dc2) (w 0x2a240a688f9032e 0x71c61e846111a6 0xae34686110376 0xac47683f30171)) (q (w 0x52c1bb40b9913a 0x2e605c85d4820f 0xd620a6c4dd0d65 0x330401641978592) (w 0x71e19d82fa8377 0xd7a0e6c917082d 0x19f43c341d98aea 0x1f442dc88fe83bf))))) (q (q (q (q (w 0x4f46a280bb1022 0x1fc42bc889b112e 0x2e620f3c0dd0af6 0x15dc0c441f18b52) (w 0x193c62e4189811a 0x15dc0dd87b4843f 0x8ce3d98001109e 0x15a452583a11975)) (q (w 0xddc336813106aa 0x87c67e827d0c72 0x8cc43381bb1b9a 0x107c000884f0842) (w 0x92c25d84c70982 0x15620ddc02d0f66 0x1eec36b85710e82 0x4427824b0376))) (q (q (w 0x6ee01687b3083a 0x87e0dd805b0351 0x2d82119c6d512c5 0x4d409f84d501fe) (w 0x18e462789ed06b2 0x219a09ac01d0496 0x70c433413f807a 0x20cc3ca82d50bc2)) (q (w 0x44278b050dc6 0x77c0098917041a 0x1b5c21086e71622 0x70e3df813f1152) (w 0xf740c18c0506e5 0xd5c1d089d10836 0xd041c083590486 0x3a402d87bf0376)))) (q (q (q (w 0x19d46e2861683bf 0x219c2ac80e903be 0x16c000884f0ae2 0x107421081c31862) (w 0x1b5c25d84c70982 0xaac68641c38f7e 0x70c3de87bf083a 0x70c000884e8387)) (q (w 0x62410f41c38f7e 0x12ec26381c30fb2 0x10743df82330982 0x196c01641898842) (w 0x87e1028afe83bf 0x1ef4582883310ce 0x247445480ff0e36 0x37340c487f5083e))) (q (q (w 0x130425d84c70fb2 0x6260e187bb0f7e 0x1b8c58281610ad1 0x1f6420f871b0f7a) (w 0x130425d87bf098e 0x12040e1816b0b0e 0x15aa0c4c5dd0312 0xca20acc6e302b2)) (q (w 0xe046ce80e10b96 0x1b8c0c58bf30376 0x624618871b0f7a 0x131c0e187d90bba) (w 0x38626084bb0f7e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,15369674953),(2,17614015387373118663031096323856187396),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,9298122889585092427828),(13,591803348973201785918426710068),(14,8412152194057900466201),(16,138546787024920),(17,17614299412917160263215487136743882777),(18,1135023664799686749),(19,138001394286764),(20,9298194909239468957721),(21,1040454673654882400),(22,1376296),(24,542282119628050410523604418692),(25,25995041347460474903707669),(26,35727221625628917193072515927422074932),(27,125905154768936),(28,74053827750395782869803165),(30,139103321989175),(31,454910296507867143),(32,463926289104052231),(33,4161200135),(34,13893116079),(35,554634920073880035772198199337),(36,1071983719337238694),(45,12953264180),(48,126456656355462),(50,33249297426088229165522985),(51,257522661737839322873788276761),(52,382835107062423557),(57,138548733771828),(58,1139532216055480416),(59,66499000721093323551645828),(60,84121834545192),(63,25390246441303524050518020),(65,58336057849230305750753332),(68,125908377215129),(69,1013428677709930653),(71,140213118399059006712896628683442376351761),(73,1130504672546816052),(75,47832715681823),(76,247715573772001288),(77,1753174),(78,31435797935132651807080456),(79,981902929958609095),(80,262474420308425729700408737796),(82,7674768878700193783944),(83,62871559080369843699064974),(86,1108003719122198681),(87,1013427028107010208),(88,66498521056202854339166236),(89,144297005566901784471458764106456038424592),(90,7121289987050045800602),(91,382821912922955784),(92,127008626974816),(93,328779816906178577),(94,959350290560901144),(98,3837283095438648746009),(99,1135037413527888044),(100,117658347577367),(101,76168082578372319051456534),(102,127008694149296),(105,486445391383535689),(107,8486204919017993150497),(108,31435797858556612519829510),(109,16979959860),(110,14363033654),(111,837758051981418645),(112,5387052824449346445365),(113,1013428127953821748),(114,1008886589873487997),(117,64078898313310363392876566),(119,139102650900652),(122,3837251565841264443409),(126,4612176957520579371028),(128,127008694149313),(131,47832447107103),(132,30239120154649),(133,139101979811892),(134,1044961020786090036),(135,118761685459079),(136,56826302716425999160188953),(137,9002970478055991173172),(138,9298118361792853803060),(140,1071982619355644077),(141,8560118009300698333224),(142,117108257234996),(143,125907840344240),(145,117108525670452),(146,117107988668468),(147,5756068780064155664437),(148,118210453545012),(149,954848893111279669),(150,7822104116319625445429),(151,32039928803546089866297350),(153,382841706011402265),(154,4624644435809629645965442890932249),(155,65894427121817113412665477),(156,9297843639466133823521),(159,9335065917325862551684),(160,12483698833),(163,1787976884513071108),(166,1071986469257322701),(167,328791911802544145),(168,135252883529885),(169,118761685459091),(171,1044947826982265005),(172,118210788843673),(177,1130506872912248884),(178,117661972529180),(179,711654512695975969),(180,123709487784083),(182,139101174472756),(183,524932519675533278393466929207),(191,123159530176599),(192,8560118003803140194344),(195,1139532216055480455),(197,139104731275453),(198,31435871776160389786099744),(199,74357239909517294144897156),(201,382841704400756744),(202,1071986468518994096),(203,2515281253486199511036715667259412),(206,12818243606),(207,126458200227942),(208,139102649770006),(209,8301971688004395319432),(210,1040457422366900417),(212,1139536064480280628),(214,139103322202328),(217,1892579),(220,1126035162612236463),(222,127007486189744),(223,1013430876397641887),(224,57181517430847),(225,959346993972412540),(226,334876068919159280285525745920487898366086),(227,8707732500884695056524),(228,76472970819351584565723336),(229,17282012679045747250234880761578889241),(230,869298093988085920),(231,328793011448389649),(232,9076834032590415126728),(233,1139548157161881652),(235,4462669912998103529001676059066508),(236,1013428127551463577),(239,15638011944),(241,105007051694105),(242,981897982156210240),(243,8302012231939806109727),(244,9076901592632139636936),(245,9039940542793661399240),(248,1013430326977372313),(249,3578997135614385790996),(250,9076779987195058004118),(251,139103255052384),(257,31133566421667903223046150),(264,3578997135614520008726),(266,623982231920542016982971785238),(267,68010231742031315801907253),(268,138552828133500),(270,123708816744605),(271,436879402505281556),(274,4612140928722553610269),(279,1044962121573064870),(281,1139536614974365892),(282,1135037413527748797),(287,131402243891334),(297,10773132750418941878276),(299,139104731693276),(300,95119098552372),(305,86871620378757),(307,125905692565556),(310,774711505958502453),(312,1026913085091250229),(313,3837386685926659776537),(316,262474420308376188456381071364),(319,16980558014),(324,262474724126444744934194225181),(331,869295893890867252),(333,106115288473640),(335,468404600970747940),(338,16510787822),(340,123708816752797),(341,1139534415213011140),(345,40878710367659340698161889761280819252),(353,57181517045767),(354,3136275291040301424665),(355,127558852673712),(359,8781695134059420057773),(360,1139537164662710374),(361,292764214429425672),(362,12483674284),(365,869298093987979417),(366,108312969494662),(371,869299194304897169),(372,138554371768461),(374,135255903707313),(383,3911173669917072728105),(384,468430989786751023),(387,7449534511),(388,9261337509272361509036),(393,2535563670041617366103649683841049),(396,76170628643448889009627289),(399,3837359656632179695633),(402,8302021240249243934873),(404,139102986444973),(406,16980304079),(409,1130522268021588116),(410,2028451431028214260836165646172166),(412,106115556941876),(414,1135030266232471759),(415,846777896021688341),(419,8523427206229543993549),(422,106115557081140),(423,9298127371192272715900),(424,74357424422003927749820569),(425,5755775993855332311065),(429,127557242003632),(432,9002857885867223318580),(434,846777896022474804),(438,9002857882567748780084),(445,106115288604724),(446,106115557072948),(449,105565532651573),(450,101716101103669),(452,16980549684),(453,16443416628),(454,1130524467044843668),(459,16443547700),(462,16510312603),(463,7084401000295847854108),(467,869295894763405364),(473,846777894210412596),(476,106115557081245),(480,139100905914525),(481,9002839868169843277876),(482,139100905914420),(485,486445941139349577),(487,144296838662851633754675507129932121808900),(488,1135011021691519029),(489,134698496589876),(490,224851335888900),(491,1062963875161890992),(492,360328107062009881),(493,139102650622004),(500,139102986403892),(503,972894630990356532),(513,13893116063),(522,869295893823758388),(526,108311694327940),(527,109411205955716),(528,124804368744580),(531,563007134804582473),(535,85770229178396),(536,468396903785209861),(537,454914145603756037),(538,106115221422132),(539,30225949719762040749342724),(544,139101174489140),(549,1013426477814095977),(550,3837386685926861103129),(551,1026937276964839556),(556,9999712309),(560,127007351972033),(561,66800272805679813255995444),(563,959376132037197876),(572,963883583378350214),(573,1035941177416278150),(574,1139516818797789208),(575,1035945575865442438),(577,623965305704567212475718901785),(581,1112492474402897972),(585,1108003720128938137),(590,1139516270854783028),(591,5756068781163868618805),(601,702645110458195989),(605,112709740839044),(607,1787975784867209222),(608,113809252466820),(610,123709353992393),(611,120406322233476),(612,123709823377553),(613,609131482928494477004608053256),(617,139103590383803),(627,116561655931021),(634,57181517520975),(635,123708548309145),(637,3837377657284981891077),(643,7379400237759766896661),(645,1071980420265459854),(647,9335047910077265846336),(649,1823973793681547270),(651,3910948459697859174406),(652,3837359656632179826705),(654,32040076400018327283007504),(660,7822131103828367884343),(663,139102986289204),(669,127008962699471),(676,57181383303245),(678,1013416031379775540),(680,238713322386694149),(687,8117526769666905841817),(709,9298285048309339881502),(710,8302021238598835273780),(716,16510189727),(717,16913006689),(718,40546078795684046355001807670527164469),(720,423386198426705951),(721,9297843628468399939605),(742,1135030266232471708),(745,609138438975003867262011965606),(746,1892542),(749,3136194208104395808793),(752,1108019663919865908),(757,123709756252305),(758,118211795869897),(765,15436906723),(772,123709488275657),(773,1013428127148810399),(774,123709488177302),(776,15973703895),(777,1062977070777794724),(786,8302030245798761463872),(787,1076488417469587590),(791,17614380569790558223803799921259380740),(799,3800358072196287201305),(802,8302003217597014138921),(806,30239321481223),(809,8302007728900069138585),(812,869299194305118383),(815,2072807),(816,12953534641),(817,31133566502751391032377417),(819,8302030241949530955840),(821,869283249305419806),(824,9335160517663089557693),(825,1639378441399271468),(835,1135037413527748780),(837,201218077605934),(843,76170481055921719178928181),(846,1134992872098414645),(866,9297717516684925386793),(893,14227767361),(899,139104060407996),(904,1949886),(912,16845750444),(913,216055242866692),(914,218254266122244),(917,1556655),(919,9297717507334311452680),(920,3837377660034230853670),(921,30224768984008543076139012),(925,1035953273654026336),(930,135254359851079),(931,184664628830322705),(936,14428987415),(938,31435871731112846089723913),(939,3837283095438514528281),(940,1783483730447679532),(943,1842030525603495980),(944,1035953271506542656),(949,1837536825003573292),(950,3800421132488487018521),(952,118210990121095),(953,32038895686789422668677150),(954,864796137654583327),(959,574473095154568256077478568134),(967,127008090284233),(969,1135034664748851407),(970,137455463809199),(971,16980287693),(976,468430992471351369),(977,80273342496875),(980,16510574782),(985,1026900988382969956),(986,900800198816596040),(989,954843394345042004),(990,864771401797632064),(991,1134987379439861884),(994,900803498021822473),(997,139101979811997),(1002,657604719426961424),(1004,981902380739707084),(1009,262460819782225059435908317188),(1013,56631627399206),(1018,684627416702812184),(1029,60480052568102),(1034,55528894308372),(1041,711652309847171095),(1049,711649014467035166),(1059,106115489849489),(1061,1031448023216103557),(1063,963850593599782998),(1065,391830211957825544),(1066,495452590638030889),(1068,59380540940324),(1071,3726625152843020312601),(1075,80273342496822),(1082,609138438975003871660595593416),(1083,8560302678878136615108),(1087,1108003719122002073),(1095,869278299288141848),(1098,1035908187637710950),(1108,1008886589873487968),(1120,55529364168745),(1130,126459139653737),(1137,8486484173537817460935),(1151,123709823361169),(1155,8302025735049220522000),(1158,15504023750),(1163,12953575596),(1165,46733271146521),(1166,123709488177350),(1168,14497276102),(1170,382835107532316694),(1172,47832917008415),(1174,14497276054),(1176,262471096758649569837196713990),(1178,68723033743385),(1179,35737684910105),(1180,14429986988),(1183,9297884160865784561694),(1184,123709554892945),(1186,106115691282591),(1187,139104597278908),(1192,35737819144217),(1196,977365238222061640),(1199,64987179143083960426365063),(1202,105565935476894),(1207,139104597409980),(1209,1108009217821417670),(1213,7969952819276588228756),(1216,139104060145843),(1218,1769943792292634630),(1219,1067409743314067497),(1220,139103590490308),(1221,118761685917903),(1224,968384434159108228),(1225,1130534363924660398),(1228,869295894964723865),(1230,9076770979991910400132),(1231,34088551702553),(1235,105015844151461),(1236,139101979771037),(1237,1035937875927834652),(1241,725165861937872960),(1242,626464154635858901331324870681),(1249,1013428677374107801),(1253,1126020867819806867),(1260,57181517307911),(1261,463926290647785513),(1263,139102919057565),(1264,9335160520960953245874),(1265,8412616123095850721344),(1267,864738961506115607),(1268,130857454665901),(1269,9298230997419579539660),(1270,463926291520200745),(1272,106115221414045),(1274,9298203973619302129836),(1276,184665178586136593),(1278,83015275585556),(1279,1026930671908069430),(1281,46732801245209),(1282,68725181423645),(1283,68010194285547029902073876),(1291,864776896871931929),(1293,2150190451166623586725042732548100),(1295,292764214899236889),(1297,86867257270295),(1298,463926292795432998),(1299,1130533811484336284),(1301,3726571094801937383449),(1304,972895726811005060),(1306,130857454641328),(1308,702645110458204181),(1309,72241914774010535626440844),(1310,391847256132993055),(1312,16443564239),(1315,8301904129064263073949),(1316,55528894136325),(1318,1013428127618572441),(1319,123709555335328),(1320,382835107532316680),(1327,126457259827241),(1329,88255422209536210590040068),(1330,139105000005820),(1331,123708548317337),(1333,8301904132363334844569),(1335,104460584804390),(1337,8560316177031829520541),(1343,16980418780),(1344,1135012671898640540),(1348,15503728817),(1351,9298203975272059240620),(1352,1130526666605101260),(1353,954848893111279751),(1354,1071984270032773325),(1357,120410818732189),(1358,66498041305731363125805204),(1360,16510337196),(1362,1134993975838171159),(1365,463918594066292767),(1366,9298185943824139460677),(1376,1139545958541377694),(1380,123709823844559),(1381,118210453299357),(1382,1135032463845720169),(1385,869295894964707481),(1388,130299108040772),(1390,3911092592480805240836),(1391,3726656680789190877209),(1392,1013428677844263072),(1397,1126035153753006150),(1399,7969822190145161560199),(1401,9298172442926567243900),(1404,34088551653395),(1405,16980304062),(1406,106115690315806),(1407,247715573772001300),(1410,139102650900639),(1415,73753072152125359231639700),(1417,468430990793433129),(1421,4575283472122610548773),(1422,15504023687),(1423,495453140528324681),(1426,1013416031648350367),(1427,1098999269854715973),(1434,1062977070509400240),(1435,454914145604149268),(1436,123709555286176),(1437,123709488177312),(1438,139104731496661),(1439,139104597016749),(1440,7121289985949593681950),(1445,869298093987979421),(1446,238708374383042582),(1448,123709823819977),(1450,1581231),(1451,68723033874473),(1453,32038895664264827462058000),(1455,1639378441399271473),(1457,1108003720128962710),(1458,16980435159),(1459,864771401797632097),(1460,123709823836361),(1461,8117540287063193264261),(1466,2048231),(1468,1695934),(1469,46733271146525),(1471,8265109703064537825376),(1472,14430027926),(1473,563007134804648013),(1475,117661972824128),(1476,468429891147571241),(1480,262473817100029646078455365636),(1498,127008090284239),(1499,1013430876397641885),(1500,135254427492487),(1502,562996687028002841),(1503,9076770979995400331399),(1507,118211795427478),(1514,1013428677710028960),(1517,184665178586120209),(1519,391848903789715464),(1521,14765744282),(1527,1013428677374386329),(1528,126459138875446),(1529,16980418748),(1533,1049465172316979241),(1534,9076834030941080502472),(1536,12818243622),(1537,9003002018100078125204),(1539,8560302678878136598664),(1540,13503485092948265779270),(1543,468430991397560388),(1548,9298059812248247607377),(1550,12819341489),(1553,61026586640406),(1554,591805464962424588981524570308),(1556,1071984270166769830),(1557,127558852591782),(1558,73752887684684622135853077),(1560,981897982155882520),(1564,47832917008409),(1566,1008926177124515936),(1567,238707824627228694),(1570,74357424376960783643492486),(1574,468429892288585764),(1575,56628540153878),(1576,8486470657790193090694),(1577,16980492503),(1578,869299741644218392),(1579,1035942826683719814),(1580,127008962699465),(1581,139104597156028),(1585,1556591),(1589,954848886466486293),(1591,137455396724895),(1594,46733606690845),(1596,1013427027301343385),(1601,1008926177124515965),(1603,15504023718),(1604,9076870068535266394247),(1605,1135033563357347945),(1606,65894464024312463240667261),(1608,463901001410486280),(1609,56629010030633),(1614,463918594066292761),(1618,137454927274174),(1620,1013428126947205273),(1632,454910296507981865),(1633,8449622213886928781460),(1636,328789163828871193),(1637,1108004270018715783),(1639,11073454133),(1645,76472491059855291508211846),(1650,1099008066954502340),(1652,9298190405637694103591),(1654,1013428676367474833),(1655,15503728799),(1658,119860593524790),(1660,1135026966690889852),(1662,1035947774888738918),(1665,1108016365720617126),(1671,58336611337101117405700117),(1673,7121168344774290382871),(1674,29139474292761),(1676,69521536635568977767620768),(1679,1433759),(1680,1035953269224841246),(1683,684593876228808725),(1685,13892944031),(1686,74357498236005664011894916),(1689,1139534412461113501),(1691,123158188236896),(1692,864771401797632125),(1693,869295894964830368),(1695,725165861938110560),(1697,995412629462950021),(1698,391842306719981593),(1700,8301899612812734611484),(1704,1013398437112578076),(1705,328785314934104084),(1707,495452590638293065),(1715,55529699713069),(1717,3837305613436785328133),(1720,1842018978516606982),(1721,123709823770784),(1727,1130530513351966886),(1728,1040457417802956932),(1731,9002997515050206601364),(1735,117661972496408),(1737,126455716831366),(1749,4706083592785844875715963922743428),(1751,9076770979995400216723),(1765,869299194305052705),(1767,127006478434344),(1768,127557309030589),(1769,123709488275606),(1770,1319601424962887689),(1771,1103502869683200157),(1775,869298094524833937),(1777,3210062261837581459476),(1781,1135033565236396137),(1782,328780366661976081),(1783,328798508603834385),(1784,109408789790823),(1787,702608274738290709),(1789,8486204891529061244949),(1790,8412417914134711410709),(1791,8486204919017993052181),(1794,126457259827254),(1801,46732801245213),(1803,5829819668180561502217),(1804,1892571),(1805,1013430326641827997),(1808,1026935627428962436),(1809,31435797881075160949530649),(1810,1031444175731146949),(1811,4949472510447885535449209307201684),(1816,55528894210053),(1819,436878302859436054),(1820,7121298993149788815517),(1826,8560257636834548916400),(1828,14497276039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970120 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec1058d330025 0x15d43fa80ff02e2 0x314c4ce81310d2a 0x1f6420f86e31702) (w 0x1eec26084bb098e 0x22a409f87bd0386 0x11f2070c7bf01c2 0x16c447418980b6)) (q (w 0x44e1c581128377 0x4da120cd0f00b5 0x14e40d141218242 0x68e25c8346826f) (w 0x2920e8c6e303a1 0x15d432940a58a62 0x91e1f88658848b 0xd42126c3f10f29))) (q (q (w 0x1b8c2cc42558dc6 0x7a635f81e884bf 0x3022082c1051491 0x86c01c42618c6a) (w 0x276320809c8073 0x1b041e1802702c5 0xcdc01640278d9e 0x96e12d802c8437)) (q (w 0xb212cc2590059 0x195c01642658682 0x9ae328802c84d3 0xb2137c37b0059) (w 0xcac01642778686 0x21e043802c850b 0xb2046c08d0059 0x1f401640818102)))) (q (q (q (w 0xa6615a802c80fb 0xb214ec2b10059 0xa2c0164287850e 0x97612e802c8517) (w 0xb2042c0850059 0xadc01642a78572 0xabe15f802c855b 0xa42016c2bb0059)) (q (w 0xa541474291852a 0x9b614a826c851f 0xe1a138c29504e1 0xa5404a42b1852a) (w 0xa5614a8384812b 0x2d9a159c38b0565 0x1b9c2f081d3049a 0x3841c484210dc6))) (q (q (w 0x70c26084c70fb2 0x6a20e9c7bf0976 0x3840e988a9007a 0x12ec26084c70fb2) (w 0x6a643381c30f7e 0x29942c386c71339 0x1f640b6805b027e 0x12ec0e184c1098e)) (q (w 0x1efc210841d0466 0xf8c1b9413f81c2 0x5b41ed883282db 0x130426387d904fa) (w 0x9a409f87bd0976 0x183c0e18ce5112a 0xe24210841d0cea 0x219c0d480e10f7e))))) (q (q (q (q (w 0x30f409fc71701c3 0x107c0b08b8082db 0x130426384bb191a 0x3820b0ca3101c2) (w 0x19e412f41a98e32 0x1fd431f82430c2e 0x74e20f81588387 0x4c0e9829513e1)) (q (w 0x74e3dd80e1140a 0x74c1cb805b0385 0x108443381a90f7a 0x22540b08269083a) (w 0x70e32a87b50c92 0x15b409382170aa5 0x28c2093c6db1986 0x70c09f88a90ada))) (q (q (w 0x246c3b983728387 0x1b6c1cb87bb177a 0x90c16c83010c2a 0x1e8c13e863f1922) (w 0x384038841d0842 0x5640e187f510ce 0x21da0acc833083e 0x1ed464181d38ae6)) (q (w 0x10746c0889502b2 0x130426384bb083e 0x18520acc0e10386 0xe210bc397006e) (w 0x18543098679128a 0xeac12180130f7a 0xd5c1ac83a10762 0x1fd409387bb01fe)))) (q (q (q (w 0x85c09f88a91952 0x38420e842102b2 0x20cc0e184c1083e 0x18ec48688948073) (w 0x107445481d30f6a 0xe438b81c3083e 0xbcc136403981c2 0xe40ed8160824f)) (q (w 0x1854093860e8073 0x56602d8d38824f 0x130426381d302d9 0x107c3da81df0976) (w 0x211c0604161883a 0x8d434a823901a2 0x1af435d87bd05d2 0x12ec07086f10e32))) (q (q (w 0x1fe2068c5390982 0x61408d40bd817a 0x6a43de416d8306 0x61614d8ad28307) (w 0x4fc45441c384ca 0x3841328d3883a7 0xf7449488668467 0xad41f98832856b)) (q (w 0x213c3718972856b 0xa6c11b8419056a 0x22a411981a90f7a 0x2672119c41f027e) (w 0xad642786e30ae2 0x191c3d980030f69 0xec422c42b78c86 0x31e42bd80130ab2)))))) (q (q (q (q (q (w 0x107436d813f1152 0xa2443342b981c2 0xad411982b70f46 0x31e400982b90f66) (w 0x56407080e5083a 0x9a410b415981c2 0x1f642ba8a30842f 0x131c260813f1152)) (q (w 0x280a0acc1590976 0x5643fa82338496 0xae601c87b2856b 0x19040b042b5856a) (w 0x108469642bb8f66 0x3f607e891a857b 0xafe07f842901a6 0x3fc50185ff01f9))) (q (q (w 0x1804214816081fb 0x1fd407082bb01fa 0xe43d982b502b2 0x3f613582bc8073) (w 0x2dd4045849f0665 0x15b40ac841d125a 0x6a43de80390f76 0x7120b0c13f1152)) (q (w 0x5842b686090dc6 0x4fc45481a90f7a 0xe60ac80390f76 0x22c09fc9350025) (w 0x60c0ac87f501c2 0xf7461c886682c3 0xe442781590fea 0xc6c71182648307)))) (q (q (q (w 0x19041ab83a1082e 0x7160c181590fea 0x49c13686af0c2d 0x6fa093c2650676) (w 0x90c30a86170d5a 0x49c20b83a106ba 0x60c0e287b30db6 0x1ef41138421083a)) (q (w 0x5842bc87b50352 0x1ae41348686824f 0x35411f80a30d76 0x2941328539026e) (w 0x80402e80710faa 0x5c40b9801303f6 0x49c419813d1a8a 0x38437881a90f7a))) (q (q (w 0x15e43da8039109e 0x28e0ac87f502c2 0x4f405d88ff0fa9 0xe442781590fea) (w 0x14b46378e26814b 0x132401881bf0a46 0xe343da80a51066 0x3dc009841d01d2)) (q (w 0x15e40ac87f50146 0x1b6c2ad403182c2 0x28c074841d0062 0x4fa018c0e11a72) (w 0x5643fa80310b72 0x3f2018c1d301c2 0x14f442740a38dc2 0xc43dd8039014b))))) (q (q (q (q (w 0xfcc2ea8c508063 0x6a43de860b0073 0x5d4098813b1066 0x3f643381590fea) (w 0x49e371818f0f69 0x1f5411c83a71a75 0x1c4036826f04ca 0x3f438c87bd024e)) (q (w 0xc40ac87f501c2 0x1f5419c8dde81fb 0x1fd40fe82010026 0x20ca093c03102b2) (w 0xc407e81270a9a 0x169456f82b8824f 0x5643fa80e10026 0xa8c13d8930826f))) (q (q (w 0x14745db80c30b2a 0x14fc42f809d0a1a 0x1c42ee84291706 0x5643fa87a30572) (w 0x219c13780fd01c2 0x4dc09380310106 0x20c59d87b48107 0x38469c80fd03f6)) (q (w 0x20cc67687d48107 0x82c0fe82090f7a 0x1eec2b680e30026 0x5643fa80fd0106) (w 0x38407280138062 0x225204ec0a50107 0x1eec15b86350146 0x1e8433140a5813a)))) (q (q (q (w 0x11540a185610a86 0x13d42a186628187 0x30c3aa80e3891a 0x28c44a8455084e) (w 0x3840ac87f5014a 0x21da061c083109e 0x107422880e50af2 0x1ed40ef809d0f76)) (q (w 0x225413980e10186 0x5643fa80a50146 0x28e4338083109e 0x35434682e90d71) (w 0x564378809517f6 0x1c643de82390a72 0x2bc07087171152 0x22a429c823901a2))) (q (q (w 0xe2c2f086610e2e 0xc4210809d0f76 0x1ecc05187190f7a 0xdf4550409581c2) (w 0x1d1c41983f3164a 0x178433080950faa 0x2743dd838b0842 0x50c3d980a30062)) (q (w 0x1fd4041884f10ce 0x22a438c87bd02b2 0x215204ac0e10e2e 0x225404ec27d1846) (w 0x1ecc05180950dc2 0x20c42788670286 0x27204ac1590fea 0x360444a409d8286))))))) (q (q (q (q (q (q (w 0x25410b8867193a 0x1fd40188083109e 0x20e20e842102b2 0x242200ac26f0029) (w 0x641ac40959016 0x35aa00cc0fb02e6 0xe2c1b6406980d2 0x18c4147826a8147)) (q (w 0x2dd434686cd0c52 0x2be1378412814b 0x30e10d828505a9 0x34604681df0955) (w 0x19dc13282690d79 0xbc13640d58a5a 0x19dc30b84ef05e2 0x4403402f8a5a))) (q (q (w 0x16a42da8c3081c3 0x332427d807e81cb 0x3b41ac407f8c86 0x3f66a18b6a81f7) (w 0x48c4bd8d871879 0x16c403b41238716 0x1de2f680fd1242 0x1de03b85ed1879)) (q (w 0x15e02b8d3f0321 0x49e38c80b91161 0x240424a805708fe 0x16c42af807703ee) (w 0x15e08b897b187a 0x22c44d9824d1539 0x4de37681a70e32 0x26cc5778b890535)))) (q (q (q (w 0x4f621187191162 0x23e209fc28b0c59 0x157c09b88a9027a 0x30f42d88d870d7e) (w 0x1dc0fb89010246 0x3f4044811712f6 0x190c09f873a8247 0x4dc45481230c66)) (q (w 0x240404488f900ae 0x1afc07e807703ee 0x30f42d88d870d86 0x66202bc11712f6) (w 0x1c6445889b30536 0x7dc4808117011a 0x20ec555889c81fb 0x22c409388fb0806))) (q (q (w 0x240447680fd0e32 0x45c4bd807703ee 0x1aac308405780ae 0x7dc093890080ef) (w 0x11b41458c2881fb 0x46c6c98180822f 0x3f62ae80fc8247 0x234a09bc3a506ad)) (q (w 0x276c47c8089008e 0x16c29e88e1113a 0x7dc48080fd11f6 0x318c30e40478aba) (w 0x11540e083748113 0x266209ec0fd11f6 0x333a09fc29b04ca 0x77c40e811b0762))))) (q (q (q (q (w 0x23844ac805704ca 0x2404469808d0a7a 0xa6c02d855d03ee 0x52c09e4057808e) (w 0x11c09f883b113a 0x3f447d80570c76 0x15740fb89011a6e 0x22c401588fa808f)) (q (w 0x18ec00188d28057 0x95a02bc8fb0e76 0x197c48040fd80ea 0x126c2b1413d824e) (w 0x26246e8813f8922 0x52e5f986e315f6 0x19e4309813f0d79 0x22c4132893904ba))) (q (q (w 0x1b8c0a589010e32 0x234c31e873b0c66 0x4f609e88fb0c76 0x49c02b817f11d9) (w 0x15e2ae80011202 0x15e02b813d0135 0x9fc1ee899f1139 0x2c1441d86e30312)) (q (w 0x1d4601412783ee 0x65c1ab413d8dae 0x27641f283e7130a 0x49c09d8375187e) (w 0xac38e883b0f86 0xfec02b88fd160a 0xf5a093c1f70de2 0x1d44a3413f8a02)))) (q (q (q (w 0x227203ac6d7065a 0x17c5ad4127824e 0x3c43f187310542 0xa7c1d683a30a2e) (w 0x38c4460824b102a 0x27642a0872280bf 0x23e4470889d020a 0x1c745f980750f86)) (q (w 0x1bc41fd80570056 0x49c3fe805b03ee 0x1d6371818a8057 0xab2015c1f70056) (w 0x20413a82650536 0x4c45bf8377189e 0x49e2b8856681e3 0x313c649864d0009))) (q (q (w 0x106441d829b16ae 0xf2419783f104be 0x904079881d0772 0x3c45e388e10206) (w 0xd5c1aa801f0486 0x157405c88fb11fa 0x227402d816b0742 0x3c65aa83b8803f)) (q (w 0x1ff40948935103a 0xb200fc901003e 0x286c0ef83af199e 0xf9446980ed00ba) (w 0x19ac05d8aff02ea 0xb9c20b87dd03f6 0xf7413282750606 0xdd462783770032)))))) (q (q (q (q (q (w 0x6649a881d11fa 0x6409d81511075 0x2e447d8935103a 0x10c41ac40f38dc6) (w 0x324c5ab80050492 0x70c0a2814904fa 0x23ec47e8acb1076 0x163fe855d0172)) (q (w 0x2074502812711c1 0x1ff43718131000a 0x99414d8412800b 0x141ba8c4f07ba) (w 0x2e447d80f30ffa 0x96419f8afe800b 0xfcc48b81fb1076 0x99413780af086a))) (q (q (w 0x2c4a079c05b0ffa 0x51662781310e8a 0x2e447d800501e6 0x1645c040058dc6) (w 0x7c002889c8293 0x313c07940059202 0x23ec44e81430032 0x6602387fd0172)) (q (w 0x24d41be89f50699 0x9940ef8a73103a 0x234c00188f9013a 0x2e447d827308aa) (w 0x11c3fe853d11c2 0x23b444e89010032 0x1602b802b000a 0x1c041e284dd0371)))) (q (q (q (w 0xe24373867b18b6 0xe4426985fa8033 0x23ec649889c803f 0x7dc57d8b7507ba) (w 0x95a015c9010dce 0x16cc4ef8ac11bae 0x34c46940478dc6 0x12fc3d2852b0ce6)) (q (w 0xe841e083570372 0x1e5c33d89a911c2 0x359c0238c3d099a 0x1b9c40e889d13b2) (w 0x23ec45886e3065a 0x2e648081f70cbe 0x23843fe80e90279 0x7dc63a893706ae))) (q (q (w 0x1b5c07e40f38752 0x2e207ec6e3065a 0x7dc19688f901e6 0xf0205cc8b11202) (w 0x9a4338881d0d2a 0x2e433a8bf318ea 0x238401586e31162 0xae48081f701fa)) (q (w 0x1274560801f0da5 0xac1ed838915f6 0x7dc37386e30cbe 0x1445887191202) (w 0x1a54308400580ae 0x1b8c00c83c503ca 0x152a00fc075065a 0x2dec456402b8846))))) (q (q (q (q (w 0x204c1d085af00af 0x1d41968a7f0a1e 0x15a05ccbf3003e 0xe8405c81e50f2e) (w 0xcb453f850f1026 0x15e5f9801f00ea 0x138c0f285af089d 0x1fcc2ed88308173)) (q (w 0x24b40aa815d1126 0x161c0aa8b8081e7 0x2e0207ec1d108f6 0x285c07c89fd1be2) (w 0x1fcc2bb8152827b 0x1a2445680fd027a 0x143c40986110b5e 0x234256413d8c36))) (q (q (w 0x31120a5cdaf08f6 0x5540a581518aee 0x1fcc57f88928297 0x97c41881670296) (w 0x1b8c35e821b04ee 0x22b440981030c36 0x77c59b88aa8297 0x137445681030296)) (q (w 0x7943cb867b0032 0x22cc3718635027a 0x143c409859500ae 0x19ec0a64153865a) (w 0x1a34135861103ca 0xcb405c8153116a 0x1c1a05cc08300ae 0x18440f2867b0ce2)))) (q (q (q (w 0xcb4371868d04d6 0x20c015814a829b 0x22b4409859f0206 0x1fcc0aa856a8297) (w 0x14ac0a9c47b1236 0x19c434a83c10296 0x19ec45a8083065a 0x1e5c45686e30032)) (q (w 0x77c0a9414b8742 0x22b438383a10296 0x1b8c3cb867b0032 0x52e0a68083065a) (w 0x1a541ce81ab07f1 0x7943088afb0b26 0x1b8c37380b90296 0x384a05cc083065a))) (q (q (w 0x204c456814b8496 0x4f44e58b3d0a5e 0x18445ba8695116a 0x190c19686e30dce) (w 0x230209ec0571166 0x204c4d4814d8742 0x1e5c00c88ad0296 0x22cc05c813d03ca)) (q (w 0x20c02b832d0dc6 0x7a443f85868173 0x73209ec6e30836 0xa640e380cf047a) (w 0x189c09e829b053a 0x1ae435e868d03be 0x71c49c40cf84ca 0x137427580cf04e2)))))))) (q (q (q (q (q (q (q (w 0x1f2c0858c5b0e0e 0x1d402b87970cf6 0x1b8c373824d0182 0x42e19680b9160a) (w 0x54e4728c4f1131 0x56662789251001 0x564408814b113d 0x106c09881fb02a6)) (q (w 0x29c095829501ce 0x9c40e380ab0a6e 0x125c5c040a78676 0x12cc1ac412b925a) (w 0x206468a87f882a7 0x90c095815502a6 0x1af429b80ab038e 0x260407e80a703be))) (q (q (w 0x19f42d985af0b22 0x24e422083290676 0x42c0088afb16ea 0x2c1412680750182) (w 0x1b8c37380830172 0x46a053c057065a 0x24e4132829b04b6 0x26c09881a08173)) (q (w 0x13ac06740fd8002 0x1f2c4b7870709ba 0x33e33d879700ea 0x24e4132825b0059) (w 0x48a085c08503be 0x1fcc1c182030486 0x10c08588b3116a 0x54e24081df010a)))) (q (q (q (w 0x240a0aac47b1701 0x9f447288010466 0x5545b1815306e6 0x1b8c57d83dd00c2) (w 0x24b20a9c057065a 0x54619686e302a2 0x1b9c12680c1019d 0x2c6a060c32d0dc6)) (q (w 0x33e0698605181e 0x29c07e815102a5 0x1438d80010136 0x22640a5881081fb) (w 0x2c143cb87cb0182 0x2b4249813c8183 0x1b8c23d8b8119b6 0x42c0a58898815b))) (q (q (w 0x16cc05685af1022 0x24e4194833b167e 0x1d414980c10016 0x3f4449889f049a) (w 0x15c19686e30dce 0x404d80a70012 0x1272056c0050e36 0x6400589e11272)) (q (w 0x2b41ed838901b6 0x15c19686e30bf6 0x1c6c000809b014e 0x404d8b65000a) (w 0xd646268506814f 0x2b46fe8358815b 0x2b430e88e4815b 0x77c14e813d08a2))))) (q (q (q (q (w 0x1ae435e86890c66 0x71c19d824304e2 0x6c426e84eb016a 0x1f2c62d87071302) (w 0x12f43cb867b0032 0x1b9c1268b0500ae 0xab200cc0750dc6 0xa6c28b80758486)) (q (w 0x9d414087f900f2 0x20dc40c8373133e 0xec44c88e511ce 0x235c6fd8b36816b) (w 0x2e0422889910c3a 0x2bfa060c3750262 0x15dc6fd880101ae 0x30446a8d210c6a))) (q (q (w 0x2e442ec818c8183 0x20440ff835904a2 0x2fc44508afd1bee 0x1c00680c11146) (w 0x1a245828b650076 0x2bec22083dd0c22 0x16cc2ca86e31772 0x1d206bc9390652)) (q (w 0x2e0446a80ad00b2 0x56c03c829b0aee 0x207c0ff8aff0ffe 0x35c41e889f1bfa) (w 0xf745828b65016a 0x11043718bb90676 0xca42d785b315f6 0x324c44f40599272)))) (q (q (q (w 0x30440840759206 0x215447240ad8296 0x16403a80ad1132 0xca42ca85b30b5e) (w 0x2ee434483dd0882 0x3c3088afb1272 0xcb43718b050032 0x29c5b28007001a)) (q (w 0x1c6c000809b00ae 0x278c3004019800a 0x6e4266852b0ce6 0x1e9402383c1001e) (w 0x2dec12784bf1026 0x1c1c1d0835506ae 0x1d8401d86e30dce 0x11e19688b316ca))) (q (q (w 0x2bec560839b0b25 0x19f433d825f001e 0xcb437186e7008e 0x2bec1cc8ac0808f) (w 0x1bf412f800f13c2 0xcb4371867d0cf6 0xc1c140861e80b3 0x15041d187250eb2)) (q (w 0xd64082824f06ae 0x204c44980758206 0x22dc01d80470a1e 0x22cc5b288b50ec2) (w 0x95a023c32d00ae 0xcb437186d7030e 0xfa402c896e815b 0x22b40238389003e)))))) (q (q (q (q (q (w 0x2d942fd8019015a 0x404d8057014e 0x6600287170e36 0x118c00fc259122d) (w 0xce4132826f015e 0x15e627890e808f 0x4ec023801d163a 0x211429e8021114e)) (q (w 0x11e2a382191596 0x3fc02ccaff114d 0x2b2c42280a7840a 0x257a056c5470432) (w 0x306403dc29100f6 0xb9c2f2832f017e 0xf740ee81e1082e 0x8a44538c4f1926))) (q (q (w 0x2114056880702b6 0x243c2a382191596 0x201c2d1821e815b 0x2b413288a7030a) (w 0x151c10c8acb108a 0x2d62748194815b 0xcbc34a824d1522 0x184405a800e8183)) (q (w 0xee4056868d1512 0x173419e80470182 0x151c10c86e30b2a 0x201c2d18058808f) (w 0x151c10c8acb108a 0x105c13e8c00816b 0x2d41148185114e 0x243c2cd80ad0bc6)))) (q (q (q (w 0x2ab406c40ad8e2e 0x313c13481df1212 0x814453813b15fe 0x1a3448780ad0042) (w 0xec35e86b90c66 0x151c10c8acb108a 0x229a060c7170b36 0x21140568021039e)) (q (w 0x166c2a382191596 0x9aa06bc71711ba 0x1ad45668aad0a32 0x1f9406b868d163a) (w 0x304295853111ba 0x161a06cc7170972 0x262c290856b02b6 0x184435c800f0a02))) (q (q (w 0x2b402d40db8dc6 0x2ee4346859b0b0e 0x36406d86930dc6 0x1c5c00c85470432) (w 0x9bc15740fd800a 0x24940868909026a 0x201c09c813100aa 0x14dc09584a10936)) (q (w 0x229c07e84810aee 0x30435389391772 0x36c3468693121e 0x1b8c29e859b01b2) (w 0x1c5c00c85470432 0x19e46d540c1800a 0x26445c089390096 0x1a8c350800d000e))))) (q (q (q (q (w 0x242409a807c81b3 0x3642728677094e 0x120429e86a10d46 0x151c10c80071322) (w 0x4d40ef40db801a 0x3c33b8a351212 0x86429e80db0c22 0x229c06dc4810a8e)) (q (w 0x3f638b859b121e 0x1a342308611001d 0x3f405681ba8217 0x151c10c859b0216) (w 0x4ec62740fd8e2e 0x846ef88a704de 0x243c06b80ad0fca 0x151c10c8acb108a))) (q (q (w 0x3292056c7170b36 0x3c33f89170e42 0x3f4056868d0c22 0x1c5c2a382190b36) (w 0x4b4203836081af 0x6dc0eb815b03aa 0x1bbc2b582f305f2 0x1c4449c86c10d9e)) (q (w 0x130c34984710e16 0x2b2c3718007001a 0xa3423a8d7e8257 0x35c05682cb049a) (w 0x1b8c060812b01fa 0x166c02385470432 0x11e00287170032 0x1bc151827d114d)))) (q (q (q (w 0x1ea056c90f0c7a 0x33a4453407b82b6 0x2d4035801d0546 0x2b446e807b100e) (w 0x1f9405f863d040e 0xbb41a2890f0d26 0xc6c132832f1512 0x2114371853d008e)) (q (w 0x166c2a382191596 0x11e00c80050e2e 0x243c48489870d71 0x42c08f852b03be) (w 0x1ee308800f146a 0x642cd80f1008d 0x2bfc2c54047800a 0x44407c8a9302c6))) (q (q (w 0x84039834d04de 0x1cca056c8270a8e 0x152c2a083ad0856 0x40c03a835906ae) (w 0x243c6458b55015a 0x94371803b1222 0x229c13288dd104e 0x174a03ac5470432)) (q (w 0x9ac1458611045e 0x1b8c13280750d1a 0x8203ac5470432 0x14f4484814b003a) (w 0x2d607c81f2815b 0x150445387e30c5d 0xd641d683a30492 0x2d40dd810306ae))))))) (q (q (q (q (q (q (w 0x191c0568b1d121e 0x14f448888dd00ea 0x12bc22e4075904e 0x9e421b87810c42) (w 0x9242a585410e46 0xd5c1d683a306b2 0x2e0205ac63d0206 0x3e410681710262)) (q (w 0x2c7448780b50042 0xec48880ad0bfa 0x1c4c884810a7a 0x2b600685470432) (w 0xdc13a86890129 0x36c08d82af0d6a 0x229c03e802104de 0x9941ad810b121e))) (q (q (w 0x2d62a3821903be 0xb405fc0551701 0x1c4c883590486 0x1f400685470432) (w 0x99405a810303be 0x944138075015a 0x166c38b8547008e 0x201a023c0050032)) (q (w 0xabc121829b0406 0x51c3d84075805a 0x13e403d868b0136 0xddc3f58689060e) (w 0x38c403a8275012a 0xd6c03e84810076 0x1ee484826503be 0x1d442282750211)))) (q (q (q (w 0x61453988071696 0x99401d807b104e 0x242403e81df0902 0x1a3408b4075914e) (w 0x15bc5df407b83be 0x5415786e31322 0x1ec487807504de 0x3400181df00fa)) (q (w 0x46a03ac265000e 0xa1c02682d504b2 0x13c0258b8080f7 0x1ec03ec2af0097) (w 0x2b637185fb0bc2 0xdc08d804d054d 0xf4c1378015015a 0x1540a4404d84ca))) (q (q (w 0x41a03ec07d00ab 0x2664157884504ea 0x229c13980e100f2 0x18ec03e809b08aa) (w 0x1f941ee82e680f3 0x2d2c42281cf133e 0xd5407b83a1104e 0x12c016407d86b2)) (q (w 0x26c02a807d0486 0xa6c40388a7089a 0x186c132804d00f2 0x23ac03a88dd0c76) (w 0x7e2025c7170b36 0x1bbc5c081b500a6 0xfcc56587a902be 0x1b8c00688450b16))))) (q (q (q (q (w 0x267c1f383ce801b 0x93c006820515fe 0x113403e809b04a2 0x9bc14d8807114e) (w 0x237431d82651222 0x13638b859b00ea 0x3b41f2824f0141 0x4ec488899f00fa)) (q (w 0x16543d085e480a7 0x121c242855b04c2 0x1d4c3db8a630846 0x10d411688270a26) (w 0x5c3f2805307a6 0x2bfc0e7817501d2 0x99447582050276 0x15c408740178c76))) (q (q (w 0x229c00b8055900e 0x229a00bc8eb0076 0x26c22a85d70b42 0x1d446e801700f3) (w 0x1f9200bc90911d6 0x7ec11180f71bda 0x5420c8807104e 0x341f9899913e2)) (q (w 0x24240268017108a 0x2374132804b04d2 0x1c5c2cd88eb00ea 0xbcc027802c802f) (w 0xa2c54786b51856 0x243c3468b1d04d6 0x166c38b8265002e 0x1a340d98c88802f)))) (q (q (q (w 0x2a941ba404b8dc2 0x13e1ee804d914e 0x1d60ed809b0baa 0x15c44038a2b0039) (w 0x157448482751996 0x1a3403a84751a06 0x193c46e8b1d0dc2 0x53416d40758096)) (q (w 0x30b2050c0e10376 0x2840b58de30b0a 0x26c65286c1114e 0x1d4422800d07e6) (w 0x2424025864f11ba 0x1c3468b1d1512 0x274010400791d6 0x12e453891105fe))) (q (q (w 0xc46e84550d89 0x26c03ac04b1212 0x1c5c475859b001a 0x229a006c0170c7a) (w 0x237410280710132 0x15c40ad85668133 0x1e43718099100e 0x23ac484800311ba)) (q (w 0x2d7a03cc007121e 0x3ec1ea807f0f56 0x92c42c84d50aa2 0x15400e820513da) (w 0x17f4475803b0aba 0x156025809a8077 0x243c00680790076 0x1c5c0238017000e)))))) (q (q (q (q (q (w 0x1e00280190b36 0x1d2006c4551625 0x386467c40178c7a 0xee54481bd08c2) (w 0xe84114804f082d 0xa2405088c1104e 0x229c0dd80e11222 0x23740d286471212)) (q (w 0x5c4878a890076 0x2a9410a401791d6 0xa424085d507e6 0x642cd809b002e) (w 0x2422014c0050e2e 0x23ac46e80030096 0x14dc24188a68077 0x1a34230864f13d6))) (q (q (w 0x2374001803b121e 0x166c04d80170052 0x1438b801911d6 0x11843088cf8802f) (w 0x4d445340298d1a 0x229a01dc9090aba 0x243c01d81bb05fe 0xc2f689090052)) (q (w 0xee475891111ba 0x229c2b38131189d 0x11e48788070ae2 0x4c401cc0391089) (w 0x9f42408c4f0212 0x229c3718047121e 0x12e6778844808f 0x68c413805f1211)))) (q (q (q (w 0xd3c5da800b0242 0x8440dd88070ae2 0x12c32389110262 0x1e6093880680eb) (w 0x1e403fc13b0421 0x1844453804b00ea 0x23ac01d80470d1a 0x1c5c38d80170dc6)) (q (w 0x1c00280190b36 0x242466088dc802f 0xfc41478c870092 0x8640dd868d0baa) (w 0xf74537403b8a8e 0x243c31e827d06e6 0x55a01dc8a70076 0x97c3d481f50caa))) (q (q (w 0x4c409d88450072 0x243c13e8377012a 0x1c4437186890d1a 0x15a023c5470432) (w 0x2374492801d18b2 0x211403f82050276 0x86429e804707e6 0x5c01d88a70a8e)) (q (w 0x1400c859b0e2e 0x161c4c54017800e 0x184451a8cf906b6 0x994346826b058e) (w 0x262c35d401d8432 0xf2c484403b8d26 0x11e46e866d0cee 0xa4c48b8259054d))))) (q (q (q (q (w 0x994137834d015e 0x4e40368a510093 0x11c35e85310fca 0xec67c8a350d2a) (w 0x2374645858703a2 0x151c00e821904ca 0x994722403b82d6 0x1bb4053858a808f)) (q (w 0x12e2a382190dc6 0x864025804719f1 0x11e132835b0a8e 0x1a543088a3519f1) (w 0xec1ad80470092 0x151c00e821904ca 0x3e402c403b82d6 0x10541168845104e))) (q (q (w 0x10d40fd831f0fca 0x229a023c8dd04de 0x2ab446e804700ce 0x18cc13481df1212) (w 0x151c00e890f0076 0x14c57f401d82d6 0xee03e8251040a 0xe456581310195)) (q (w 0x113404d803b108a 0x229c38b88dd0b36 0x9ac0ef8909121e 0x99438b863304d2) (w 0xc645403b8b36 0x2d8c01c40479bd6 0x50c09d809b0dc6 0xe62cd87170262)))) (q (q (q (w 0x2422025c19d114d 0x1b446e80030406 0xb9c01687e50486 0x209c02e82830772) (w 0xa4c71b817506ee 0x99434a868d121e 0x12e0258711114e 0x33e41dc86951469)) (q (w 0x21142018a9b108e 0x83409c8205104e 0xec45380390096 0x74475816b04ca) (w 0x642cd8007002e 0xd9201cc0050e2e 0x7e13780af003e 0xe408a80150252))) (q (q (w 0x1c38b801d11d6 0x642cd801704ca 0xf441234015800a 0x15c41a7892c803b) (w 0xe4494809a8073 0xf744cc884504b6 0x99420988a7122e 0x9ac030403b8536)) (q (w 0xe404080b9055a 0xa6c4cc804d0136 0x166c1ee871704ca 0xbec27086b88097) (w 0xec025404d8cfe 0x201c14d80070826 0x166c00b8265002a 0xee00c80050e2e))))))))) (q (q (q (q (q (q (q (q (w 0x123422a80390135 0x17404080871832 0x12e38b88dd121e 0x77c02582930559) (w 0xa6c00e863304d6 0x14e2cd8265030a 0x23434680470095 0xbdc029811b0d6a)) (q (w 0x166c14d82650e2e 0x5ec07380828097 0x14c08d816d0102 0xb5420c83950726) (w 0xa6c00e804b122e 0x12e2cd8265030a 0x333a029c293055d 0x6ec403804b0742))) (q (q (w 0xec0038017002a 0x1438b80190b36 0xd6c01480528077 0xa6c13281df011a) (w 0x9a459b89088053 0xa4c1ac8243054e 0xa446e88270206 0x9940c2829b003a)) (q (w 0x184416780a48053 0x24e4014868d04d6 0x23ac10c80250dc6 0x61414d801d0076) (w 0x99400a81bb100e 0x642cd8007002e 0x4a002c0050e2e 0x16ac005800f0022)))) (q (q (q (w 0x27fc4da40078b76 0x15aa009c89f0fe2 0x4c1ba81311be2 0x200409988208027) (w 0x26c002801305a2 0x2bec1ee88d50002 0x1a542978a7f0d12 0x95c0f5857518a6)) (q (w 0x2da43738b750dc6 0x26c002832d000e 0x3242009c6fb0002 0x1ad200ac06f0646) (w 0x9ac348828515b2 0x22cc01e889e802f 0x22b401e88988033 0x1fcc0338892804b))) (q (q (w 0x29fc46a88ab116a 0x3ba014c6e716ea 0x7ac2ba80290652 0x29fc12b852f0032) (w 0xcb45ba800716d2 0x1b9c3718c53062a 0x94000809b15f6 0x792003c0050026)) (q (w 0xb0c09740138a5a 0x6631d807102e6 0x2b2471287970391 0x6b415586090b6e) (w 0x404d80070ada 0x2b245794001800a 0x1e2ba82550bde 0x23fc012cc75104d))))) (q (q (q (q (w 0x142d18def0fca 0xa638c8001100e 0x9a433c821b0d79 0x229c4a888448077) (w 0x438c803b04be 0x1b410984ca807b 0x12e28685390fca 0x23fc3f28015114d)) (q (w 0xf46a980f9104e 0x42f981fb0e32 0x23fc3f24015800a 0x140e5808f104e) (w 0x34c17080010e32 0x15243b5403d989a 0xf46a9885f1ae2 0x34c626804105c2))) (q (q (w 0x7ec00a8909155a 0x1c6446e80050be6 0x201c014804b0002 0x243c46e8c8b000e) (w 0x1b8c00287190df6 0x2b2400940078002 0x4e2ba82550bde 0x97c449813b1061)) (q (w 0x7ec0b88d530076 0x2c200ac0050be6 0x53c0bb82010a46 0x14b429c87d300da) (w 0x3fc15f88b3002a 0xa600088bb000a 0x23fc3e981cf1125 0x5407c88131a92)))) (q (q (q (w 0x24c200ac0050be6 0x1043008c0f0de6 0x544f188b31706 0x22dc00285f303f6) (w 0x1fcc31d80011176 0x2dc1cf40159156 0x99c08684e705f6 0xf6455806d115a)) (q (w 0xb5401e89e3091d 0x1a5435386a3073a 0x184403b806d17c6 0x14b429c81e50fa6) (w 0xa400a850d0a46 0x22d431d80130fe6 0x1400388ad1156 0x2b8467c40078dc6))) (q (q (w 0x954012822b0b7a 0x1c64002857500e6 0x18c19a40138002 0xffc21481771aa6) (w 0x168c1ab854b0a82 0x5638c8001100e 0x1743f282770059 0x287c16981cf04ea)) (q (w 0xec12f88a7108a 0x1c640008269006e 0xb637181448053 0x438c8029114e) (w 0x123c6ea82528053 0xb8406785490eae 0x313430084330a7e 0xde46e8909155a)))))) (q (q (q (q (q (w 0x5401b804b0051 0x23746458013100e 0x1438c86fb121e 0x1c2ca80010dc6) (w 0x5629183188027 0x54014c6e317f9 0x5600080050aea 0x199c27880190045)) (q (w 0xec41d782bf1026 0x22dc2ca80ff06ae 0x224c0f188308047 0x1b8c01d825f1542) (w 0x18fc1218092806f 0x3a43f988930562 0x13c434980190e16 0x22dc2ca86e30cce))) (q (q (w 0x445d87f30046 0x114c0624023800a 0x204c07c801909ea 0x22dc2ca80370046) (w 0x1faa00cc7f30c76 0x303c498803f08ae 0x22dc4f188b31706 0x1742011c8ab0c76)) (q (w 0x148c29681d10cce 0x1fcc01180190bce 0x22ac45d88b5002a 0x1c2ca8013115a) (w 0x1ca003c001000a 0x1dc40414013804a 0x5f409140159096 0x11ac60382dd0ace)))) (q (q (q (w 0x1b8c0ef80d1011a 0x660b485330ae6 0x8ac38c80130df5 0x1400080071676) (w 0x5411288b28027 0x114401a402382d2 0x1834589817902f6 0x354401188930a66)) (q (w 0x22b445d88b51676 0x5400c80130ec2 0x40038b3b02d2 0x27c48e4013800a) (w 0x565b485bd0b5a 0x7ec0b881310c19 0x5441380f91676 0x1bec0008807000a))) (q (q (w 0x5600980070e32 0xdc00cc6451125 0x8e3f980050a66 0x20c042802b180d) (w 0x11ac40980f901e6 0x77c3c9877f0cce 0x2cec0fd85330ae6 0x40028b690b2a)) (q (w 0x140118019115a 0x4c00a88b50fe6 0x1c645c34007800e 0x1e00080070432) (w 0xc2c22480c7027d 0x4e4b283f90ab2 0x1bbc0f6803902f2 0x5637185050e16))))) (q (q (q (q (w 0x119c5878a270145 0x5045a686bb027e 0x209c00a823b100e 0x140409881e91c92) (w 0x374c5bc81ed03f6 0x1b3c56485b915c2 0x25cc282870b0dde 0x1c304856d0052)) (q (w 0x5600080050dc6 0x5a40bc80130105 0x2de40f68ac91c92 0x1bbc2b68ae11ba6) (w 0x1b8c4b985050e16 0x119c51382b28027 0x5045a686bb027e 0x204c009823b0fe6))) (q (q (w 0x16e437780150e32 0x2b240fd870b03da 0x4c4280850516f2 0x392401481e915c2) (w 0x15b43048dd312e6 0x1c00080050dc6 0x143459384888027 0x270c02740158bde)) (q (w 0x16d467c852316f2 0x142bd80150b52 0x1c6404d890f08aa 0x1c36d80010026) (w 0x8e35f82a48033 0xc843af819b071d 0x270c20087b9108a 0x13c4291820f04c2)))) (q (q (q (w 0x16e434b8cf9085e 0x8c00a85a90b6a 0x250438887e507ba 0x1c002857b0bba) (w 0x289418284551222 0x644848d570d12 0x4c04d80731916 0x438c890f11ba)) (q (w 0x5600a80048033 0x37c0048e210aa9 0x1afc36d839d035e 0x7943768593002a) (w 0x17bc11582210a5a 0x142bd8ac90be2 0x1dd441840099156 0x18942918b791386))) (q (q (w 0x1c002857b0012 0x18ec009809b08aa 0x2600c88ab116a 0x243c009844d0135) (w 0x445380010e32 0x237464580e10e32 0x26c00480010e32 0x113444940158026)) (q (w 0x109c07140198c76 0x9631d84550eaa 0x22ac45a80190fe5 0x4c04d8009002a) (w 0x243c00980548013 0x33e43c981df1212 0x131438c8b510b52 0x400480070006))))))) (q (q (q (q (q (q (w 0x9f451e4015800a 0x22d427b88311126 0x1e4c0ef8b7907ba 0x224a00cc0030c4a) (w 0x26c00c87f3013a 0x77c45a88b30026 0x545a886250f26 0x400480070006)) (q (w 0x2a5467c4007800a 0x1c82004c6490a76 0x5c0618629059e 0x1b34370868d04d6) (w 0x330447540138dde 0x4ec10e8844802b 0x1c641628175104e 0x229c03880050002))) (q (q (w 0x5401085f303f6 0x2dd45568acd0026 0x86434680091212 0x1c70c88dd11d6) (w 0x4002852d0e32 0x16f40c98826802f 0x540108071002e 0x2ab44848acd0026)) (q (w 0x8645ba868d0012 0x386438c88dd11d6 0x4e0008007000a 0x15ac18781ef07f1) (w 0x33e423786310a16 0x1c4436686ef0026 0x1470c821916ea 0x400386e10d1a)))) (q (q (q (w 0xc3c4c940138e32 0x321c00484790a02 0x38643248b1d121a 0x26346871116ea) (w 0x21d413580710e5d 0x15b40fd88070136 0x14b42f785f30af6 0x1a3470c8cf90b6a)) (q (w 0x1b3400988dd0dc2 0x14003871916ea 0x15b45da40158002 0x1ae43368602802f) (w 0x92c07a87e50282 0x24245ba86ef0d1a 0x243c9826b0a46 0x23740028007002a))) (q (q (w 0xf0a00cc7190002 0x229c1588de301d2 0x1c45ef88451a56 0x26c00c802100e6) (w 0x543c9826b002e 0x1a34011801311ba 0x1c640048b750d9e 0x2b340008005000e)) (q (w 0x1c00080050012 0xc2438540098e32 0x14cc32780cd13d2 0x1a3400280090027) (w 0x2a52004c0070dc2 0x4ec6a440158c92 0x7ec6a9817501f2 0x15d43f9889300e2))))) (q (q (q (q (w 0x22b445585ef0be6 0x14b40048b871b9e 0x152a00cc005000e 0x30744d3836d01d2) (w 0x13a440986b9044a 0x22cc00c85950cce 0x794296801513c6 0x1c4445688bb1c32)) (q (w 0x1b3c6e7868d0046 0x140048b750dde 0x29200ac001000e 0x18c4285830f00a2) (w 0x1c44366801508de 0x1a340028b8716ea 0x5600480070dc2 0x6603889e702e9))) (q (q (w 0x15b40fd87f30136 0x14b42f785f30af6 0x5470c862503ca 0x22ac00280071b9e) (w 0x643f940218012 0x2b246b9857b03f6 0xb1c4f483088033 0x47415940238d1a)) (q (w 0x224c1fc805f1502 0x1a3438888b70dc2 0x16e440986470dde 0x373c00b809b0032) (w 0x8c32488b31156 0x270c004800716ea 0x15ec00080210a46 0x9a015c015000a)))) (q (q (q (w 0xac402f8de301d2 0x214c4188d1f1126 0x22cc01587f300e2 0x16e440980230c92) (w 0x148c00b809b0032 0x2dd46e786470042 0x22ac45b8007000a 0x1b8400980150012)) (q (w 0x1e00280070d1a 0x105c0fd8aff127d 0x229c2d183570742 0x142ee88eb100e) (w 0x2600383fb0002 0x3fc1ab86f5025d 0x229c4cf88448027 0x8e414b4015900e))) (q (q (w 0x114013870a8033 0xa4724850508ce 0x86371856d12e6 0x25cc38885050051) (w 0xa6c53540238ada 0x1c0028009004f 0x95447185648013 0x4c42ba8a4d048a)) (q (w 0xf741f98375002a 0x1410c88a70012 0x2600382650002 0x2c008800f0061) (w 0x27646078adc802b 0x1fc43ff8429020a 0xae40187f91002 0x226445082bf113d)))))) (q (q (q (q (q (w 0x208415f881e8063 0x8c415440359032 0xac49a8035006f 0x15d400a84cd01aa) (w 0x1b8c38786ed0052 0x145bc8009000e 0x14f422a816e806b 0xd404d819f01ba)) (q (w 0x140038265004e 0x112c49c819e806b 0x1c00280350c76 0xbec0548816806b) (w 0x19fc12183a10762 0x1bb400a835906ae 0x26c371870f1272 0x233c3fb853d01fe))) (q (q (w 0x145bc8027006a 0x9e004800704ca 0xd60ec82550029 0x18445c086891be1) (w 0x1ffc33680d28073 0x148c349803b0d72 0xdd40988039002a 0x9943fc88010fe2)) (q (w 0x9c48b844b07ba 0xe60028007006a 0x139c1ab83a1038d 0x9a412e86790c26) (w 0xc644c8d270062 0x4dc22980691435 0x20fc01980130502 0x267c57c8841106e)))) (q (q (q (w 0xe401883730086 0xfcc1ee8009006a 0x9c48b844b05ae 0x4e2ae8005000e) (w 0x20dc41f80671079 0x3540158031133e 0x2400984cd048a 0x245c22583f307ba)) (q (w 0x260028007004e 0x26c06e853d0a51 0xae4cf87f68027 0x20d401582450069) (w 0xfcc0098009112e 0x1c002802707ba 0x291c34e83568013 0x349c49c82cb0676))) (q (q (w 0x1400380011132 0x1bb400a4027852a 0xae3718b790e1e 0xdd4400813b107d) (w 0xf741f98c930063 0x1c01a80270056 0x1f9a019c009000a 0x1fe43308a05148e)) (q (w 0x1c0008005100e 0x200449a8820806b 0xdc0168039921e 0x140198245004e) (w 0x2452f80070002 0x14f400688ce8067 0xcc04d819f01ba 0x2ba004c00914be))))) (q (q (q (q (w 0x242019c72b069a 0x2a4c14982ad0766 0xdf400c8a4706ca 0x1448b83f104b2) (w 0x1c137826500b6 0x2413280330012 0xb467a403b800e 0x2de438786ed19fa)) (q (w 0x804265403d8dc6 0x17ac70d87d10a1a 0x4645fd403f8dc6 0x10629186930d76) (w 0x2044021c1fd1aa5 0x1c467a803f1472 0x22643f8889715fa 0xf448b833b0082))) (q (q (w 0x1c004805b14be 0xde201fc0050076 0x11613e8b130ea2 0xfc1ee83f30062) (w 0x1c004805b007a 0x2d02018c03b14be 0xcec1be81fb03fa 0x28e440889391aa6)) (q (w 0x16c44c87f1112e 0xc401b803b0012 0x354a01ec005000e 0x37fc330834d1b96) (w 0x1bbc46b88e51002 0x1b8c395870f005a 0xfe52f800700b6 0x20046ff80431041)))) (q (q (q (w 0x11441f88d711ca 0xf401f83dd07e6 0xec52f8031006e 0x1c004805b000a) (w 0x115431d82728063 0x37429e88cf0ff2 0x16c018809b033e 0x82004c0070012)) (q (w 0x102413181190b3a 0x315c34981d9080e 0x22c68c891707e6 0x8c0f48e490052) (w 0x1b8c2b68dd312e6 0x860048007000a 0x2f540f88a4f0029 0x8e2bd805b046e))) (q (q (w 0x225c45084550111 0x1fda014c0210136 0x8c471c4031963e 0x237449a88170077) (w 0x9940008031089a 0x1c44344872b000e 0xec01c4031800a 0x994000872b0062)) (q (w 0x26c0148005000e 0x1c00480230042 0x8244834029800a 0x50c07b817103f6) (w 0x2002018c0bd0c76 0xec4d58031126a 0x35400a85a90e56 0xa402388d51c0a)))))))) (q (q (q (q (w 0x26c132854716f2 0x1c00480230042 0x2042014c0050002 0x2bf40f38d450116) (w 0x240028c551872 0x1c1ee80210136 0x20fc05d87de8063 0xa201dc8d71002)) (q (w 0x1c00480230062 0x9940194029800a 0x2baa019c0070052 0x381444b88a108aa) (w 0xfe03d82a6807b 0x10e0558a3b0e15 0x20043fb8d570ffd 0x134344882302e2))) (q (q (w 0xf401f82690086 0x3a409280830d9e 0x7c089836103f6 0xe9c52380190916) (w 0xfcc1f8837d04b2 0x9bc019891707da 0x99401180290716 0x26c0048007000a)) (q (w 0xc9400a40198042 0x8e2bd823717aa 0x386c059814f1021 0xa645185dd0b12) (w 0xbc36486cd15d5 0x13d401480150b6a 0x108c26786db0a1a 0x11543b6889f091a)))) (q (w 0x225c450802500e2 0x151c00088a70fe2 0x26c00380090046 0x84002801914be) (w 0x53 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,15369674953),(2,224),(3,192),(4,15436775624),(5,119860593524869),(6,3837386685926861103145),(7,119860593524871),(8,119860593524883),(9,117661972545598),(10,119860593524789),(11,1040455223410860239),(12,15436677160),(13,591803348973201785918426710068),(14,9298028309044511604789),(15,7121289985948788359208),(16,15436800200),(17,8301994213152579067957),(18,37782732347147741896818713),(19,7933054798382617763881),(20,1035941177415090229),(21,118211191750709),(22,968331101401964585),(24,1035937878277029941),(26,64079931457128765361397784),(27,123708817023133),(28,9298194926836017578037),(29,69520614037122975039012886),(31,574460400068223070638363279400),(32,69521536595029432684879913),(33,340323245408115425150941594821218654093444),(36,70126183909212793113837608),(45,12953264180),(50,33249297426088229165522985),(65,9798992004),(75,47832715681823),(77,1753174),(81,7859159749997756579892),(82,1108012515215130758),(89,144297005566901784471458764106456038424592),(95,118210788909191),(99,1135037413527888044),(100,117658347577367),(108,591806975566278765160168956039),(110,14363033654),(114,8302030245798761136152),(117,64078898313310363392876566),(128,127008694149313),(140,1071982619355644077),(171,1044947826982265005),(178,117661972529180),(207,126458200227942),(223,1013430876397641887),(230,869298093988085920),(231,328793011448389649),(239,15638011944),(282,1135037413527748797),(300,95118829191208),(306,12953460776),(309,15638257704),(311,106115287646248),(330,101715026550825),(339,8560118009300832780328),(355,127558852673712),(393,2535563670041617366103649683841049),(412,106115556941876),(422,106115557081140),(425,5755775993855332311065),(429,127557242003632),(432,9002857885867223318580),(446,106115557072948),(453,16443416628),(476,106115557081245),(492,360328107062009881),(503,972894630990356532),(581,1112492474402897972),(610,123709353992393),(634,57181517520975),(710,8302021238598835273780),(746,1892542),(772,123709488275657),(773,1013428127148810399),(835,1135037413527748780),(904,1949886),(917,1556655),(931,184664628830322705),(950,3800421132488487018521),(967,127008090284233),(994,900803498021822473),(1004,981902380739707084),(1041,711652309847171095),(1065,391830211957825544),(1163,12953575596),(1178,68723033743385),(1180,14429986988),(1268,130857454665901),(1276,184665178586136593),(1283,68010194285547029902073876),(1297,86867257270295),(1306,130857454641328),(1308,702645110458204181),(1312,16443564239),(1315,8301904129064263073949),(1327,126457259827241),(1331,123708548317337),(1353,954848893111279751),(1357,120410818732189),(1407,247715573772001300),(1434,1062977070509400240),(1436,123709555286176),(1437,123709488177312),(1446,238708374383042582),(1448,123709823819977),(1466,2048231),(1468,1695934),(1517,184665178586120209),(1527,1013428677374386329),(1554,591805464962424588981524570308),(1564,47832917008409),(1575,56628540153878),(1578,869299741644218392),(1589,954848886466486293),(1614,463918594066292761),(1658,119860593524790),(1662,1035947774888738918),(1673,7121168344774290382871),(1721,123709823770784),(1735,117661972496408),(1791,8486204919017993052181),(1803,5829819668180561502217),(1804,1892571),(1805,1013430326641827997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1970120 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xbe40080650fed 0xc4c54d83e5107d 0x243c48588d70072 0x1a240178c9d1872) (w 0x2de401180010e22 0xbe0028a5f000e 0x200441f80970625 0x313c487890b11ae)) (q (w 0x16d429681bf1046 0x8c014802f002a 0x24003800116f2 0x6400280210136) (w 0xcec02080228053 0x1401489170062 0x8e00c8009000e 0x16a42c680e9140d))) (q (q (w 0x150c05940298846 0x6fc4178a230e8e 0x13d40148cf50b6a 0x1db41ec84cf0a1a) (w 0x225c4508455004a 0x177445188a70fe2 0x1400485470002 0x8c02d801914be)) (q (w 0x96010809b000e 0x297c400800d0fed 0x1c440fd801a801b 0x1c42d481750e56) (w 0x2de464e88d719fa 0x16c0068143000a 0xce420b401b800e 0x7ec0fe83451042)))) (q (q (q (w 0x1c40e781750fbe 0x6fc64e88d7107e 0x50c00d85b50a5a 0x245bc8025001a) (w 0x8c02d8019000a 0x6e010809b000e 0x17ca014c27d06f1 0xdc67e402f8b52)) (q (w 0x14e4429802f1042 0x20fc01d80710472 0x34411802911ae 0xfcc19d8041004a) (w 0x16c00d83dd122e 0x8404d80190046 0x2600380050012 0x44007800b0105))) (q (q (w 0xb1c51a85230017 0x1a3470c826b04ca 0x3e2ea8008801b 0x1b8405280bf0c61) (w 0x465ba86cd0d1a 0x66296867f0d71 0x4c008846f0016 0x245c1f983f10676)) (q (w 0x3864003800f07ba 0x3e004868d000a 0x5d2008c57b17dd 0x8e43e28c551446) (w 0x4414a841b03f6 0x1ae408c809b046a 0x400a8523002e 0xfcc006868d1c32))))) (q (q (q (q (w 0x3c2ea89170676 0x4600380050012 0x101c2fa854f1ae5 0xbcc36783610146) (w 0x29041be86b916ea 0x6400580110a46 0x3c2ea89170676 0x140048e190d1a)) (q (w 0x299c3fc4009800e 0x2459d809b0a7a 0x15e459c400f800a 0x24002800f0023) (w 0x55c70d87d8801f 0xd6c00383b9039a 0x2cec29986bb0d2a 0x592009c009000a))) (q (q (w 0x77c1328013126a 0x14f4003800111d6 0x1459d809b001e 0x327406e40138012) (w 0x5e0808015833e 0x26c00780110026 0x2400380051676 0xa4c20382a6801f)) (q (w 0x55c17980d90056 0x1a5459a81011272 0x77c29982650d76 0x32429e80ea8027) (w 0x24009809b1b1e 0x3c11b82270462 0x2d42009c005000e 0x309421d800b0b52)))) (q (q (q (w 0x77c132835b0d76 0x18242bc85330202 0x2400380050026 0x3c11b80268017) (w 0x4e00380050016 0x1c11b82950069 0x385a00cc00f000a 0x64635817715fe)) (q (w 0x7ec49c82cd0026 0xa5400e8239044e 0x3c118800b046e 0x4e0008007000a) (w 0x4c04d80151b1d 0x3c11b80090202 0x4e0058005000e 0x563f88353105d))) (q (q (w 0x208200ccc4f1001 0x208c00c8c9d169a 0x182404d8101002a 0x7ec004800b0026) (w 0x3c11b82270462 0x122005c005000e 0xd34523801f1526 0x99400686bb0d2a)) (q (w 0x14137853303be 0x1c005805b0012 0x28e45ed87d0801f 0xb2009c7f11132) (w 0x4c40080158c7a 0x2cec0fd82310472 0x1400485730f1e 0x1c005805b001e)))))) (q (q (q (q (w 0x23946ff8afe8033 0x4c3058015107e 0x2cec0fd82310472 0x1400485730f1e) (w 0x1c005805b001e 0x5c6c740138032 0x1400780130136 0x1c005805b0012)) (q (w 0x96401f8048801f 0x309421d8687059a 0x9bc2bc800d0d2a 0x2cd429986bb0006) (w 0x3c30481df04ca 0x240058001000a 0x344c4fc400d800e 0x16c2ee87f10fa2))) (q (q (w 0x34304809b0016 0x1c002823903f6 0xdda009c009001e 0x16c304809b1046) (w 0x9f400382270016 0x2400780110026 0x2d4200ac00d000a 0x10a00bc69301ca)) (q (w 0xbcc24583610d9e 0x1314063823507de 0x8c41c5857916a2 0x1ae400180110472) (w 0x14cc003800b0002 0x60028009001e 0x1c00084090e21 0x24002800f0022)))) (q (q (w 0x1c4448b840713d2 0x2c02d8533002e 0x1c004800f0022 0x543ef4001800a) (w 0x208c000817500d6 0x26c005805b0026 0x89c0fd800d0c12 0x1400880070472)) (w 0x140808009001e 0x9000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h28 h41 h44 h58 h59 h60 h64 h81 h91 h111 h120 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s1970120 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3933,(R u1 Z6 1),(R u1 Z6 1)⟩,Z782,(R (R Z1627 u28 28) u160 160),(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z181,Z4038,Z181,Z181⟩,Z954,Z1818,Z2797⟩,⟨⟨Z476,Z4139,Z476,Z476⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R Z3205 u128 128)⟩,⟨Z601,Z1437,(R Z2272 u124 124),Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3954,(R u1 Z44 1),(R u1 Z44 1)⟩,Z810,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z286,(R Z4058 u91 91),Z286,Z286⟩,(R (R Z1013 u28 28) u148 148),Z1862,(R u120 Z2886 120)⟩,⟨Z503,Z1196,(R u120 Z2043 120),Z3318⟩,⟨Z645,Z1500,Z2344,Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3975,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R u1 Z842 1) 21),Z1753,(R u60 Z2661 60)⟩,⟨⟨(R Z352 u69 69),Z4084,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1041,(R u101 Z1894 101),(R u121 Z2931 121)⟩,⟨Z521,(R u120 Z1226 120),(R u57 (R u41 Z2074 41) 57),Z3417⟩,⟨Z698,Z1536,Z2372,Z3887⟩⟩,⟨⟨⟨Z149,Z4017,Z149,Z149⟩,Z924,(R Z1791 u33 33),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z440 65),Z4115,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1083 21),(R u101 Z1935 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨(R Z559 u91 91),Z1325,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3545⟩,⟨Z743,Z1558,(R u64 Z2445 64),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3940,(R u65 Z21 65),(R u65 Z21 65)⟩,Z788,Z1640,Z2577⟩,⟨⟨Z185,Z4042,Z185,Z185⟩,Z969,(R (R Z1839 u44 44) u164 164),Z2806⟩,⟨⟨Z484,Z4146,Z484,Z484⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R Z3210 u128 128)⟩,⟨Z609,Z1447,Z2276,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3961,(R u65 Z63 65),(R u65 Z63 65)⟩,Z815,Z1726,Z2641⟩,⟨⟨Z293,Z4066,Z293,Z293⟩,Z1018,Z1868,(R u120 Z2892 120)⟩,⟨Z507,Z1214,Z2048,Z3323⟩,⟨Z654,Z1512,Z2356,Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3983,(R u65 Z115 65),(R u65 Z115 65)⟩,Z897,Z1758,(R u120 Z2674 120)⟩,⟨⟨Z396,Z4093,Z396,Z396⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u121 Z2936 121)⟩,⟨Z529,(R u121 Z1268 121),Z2135,Z3427⟩,⟨Z709,Z1540,Z2376,Z3897⟩⟩,⟨⟨⟨Z156,Z4022,Z156,Z156⟩,Z928,Z1799,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z459,Z4119,Z459,Z459⟩,(R u85 Z1104 85),(R u101 Z1939 101),(R u121 Z3137 121)⟩,⟨(R Z564 u91 91),Z1337,(R Z2220 u105 105),Z3551⟩,⟨Z752,(R Z1577 u63 63),Z2474,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3945 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,Z792,Z1653,Z2589⟩,⟨⟨Z189,Z4048,Z189,Z189⟩,(R (R Z984 u81 81) u91 91),Z1845,(R u120 Z2839 120)⟩,⟨⟨Z492,Z4158,Z492,Z492⟩,(R u85 Z1168 85),Z2018,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨Z613,(R u85 Z1475 85),(R u101 Z2311 101),Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3966,(R u65 Z68 65),(R u65 Z68 65)⟩,Z819,Z1731,Z2646⟩,⟨⟨Z300,Z4070,Z300,Z300⟩,Z1030,(R u37 Z1875 37),(R u120 Z2901 120)⟩,⟨Z512,(R u120 Z1218 120),(R u120 Z2053 120),Z3328⟩,⟨(R Z666 u69 69),Z1519,Z2362,Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3993,(R u65 Z126 65),(R u65 Z126 65)⟩,Z903,Z1765,(R u120 Z2680 120)⟩,⟨⟨Z403,Z4104,Z403,Z403⟩,(R u85 Z1066 85),(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨Z538,Z1288,Z2161,Z3491⟩,⟨Z719,Z1544,Z2380,(R Z3902 u91 91)⟩⟩,⟨⟨⟨Z161,Z4026,Z161,Z161⟩,(R Z933 u81 81),Z1809,(R Z2776 u56 56)⟩,⟨⟨Z465,Z4126,Z465,Z465⟩,(R u85 Z1108 85),Z1958,Z3158⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1358,Z2253,Z3609⟩,⟨(R Z772 u111 111),(R u127 Z1588 127),(R (R Z2484 u111 111) u128 128),(R Z3924 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3950,(R u1 Z38 1),(R u1 Z38 1)⟩,Z804,(R Z1657 u128 128),Z2593⟩,⟨⟨Z262,(R Z4054 u91 91),Z262,Z262⟩,Z992,Z1853,(R u127 Z2849 127)⟩,⟨Z499,Z1180,Z2029,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z617,(R u85 Z1484 85),Z2333,Z3753⟩⟩,⟨⟨⟨Z87,Z3971,Z87,Z87⟩,Z823,(R Z1737 u33 33),Z2651⟩,⟨⟨Z333,Z4074,Z333,Z333⟩,Z1037,(R u101 Z1889 101),(R (R u120 Z2909 120) u128 128)⟩,⟨Z517,Z1222,(R u120 Z2057 120),Z3385⟩,⟨Z671,Z1529,Z2368,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4001,(R u65 Z130 65),(R u65 Z130 65)⟩,Z920,Z1782,Z2689⟩,⟨⟨(R u41 (R u1 Z415 1) 41),Z4108,(R u41 (R u1 Z415 1) 41),(R u41 (R u1 Z415 1) 41)⟩,(R u21 Z1077 21),(R u37 Z1915 37),(R u121 Z2979 121)⟩,⟨Z545,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R Z2167 u105 105),Z3521⟩,⟨Z723,Z1550,Z2391,Z3907⟩⟩,⟨⟨⟨Z175,Z4032,Z175,Z175⟩,Z943,Z1813,(R u120 Z2792 120)⟩,⟨⟨Z472,Z4133,Z472,Z472⟩,(R u85 Z1112 85),(R u37 Z1970 37),Z3192⟩,⟨Z592,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2260,Z3635⟩,⟨(R Z776 u111 111),(R Z1600 u91 91),(R u121 Z2516 121),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3934,(R u1 Z15 1),(R u1 Z15 1)⟩,Z783,Z1633,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z182,Z4039,Z182,Z182⟩,Z956,Z1819,Z2798⟩,⟨⟨Z478,Z4141,Z478,Z478⟩,(R u21 Z1140 21),(R u101 Z1987 101),(R Z3206 u128 128)⟩,⟨Z602,(R (R Z1443 u91 91) u124 124),(R Z2273 u124 124),Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3955,(R u1 Z45 1),(R u1 Z45 1)⟩,Z811,Z1712,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z287,(R Z4059 u91 91),Z287,Z287⟩,(R (R Z1014 u28 28) u148 148),Z1865,(R u120 Z2888 120)⟩,⟨Z504,Z1199,(R u120 Z2045 120),Z3319⟩,⟨Z647,Z1506,Z2345,Z3811⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3976,(R u1 Z102 1),(R u1 Z102 1)⟩,Z883,Z1754,(R u60 Z2662 60)⟩,⟨⟨Z373,Z4086,Z373,Z373⟩,(R u21 Z1044 21),(R u101 Z1895 101),(R u121 Z2932 121)⟩,⟨Z522,(R u120 Z1227 120),(R u57 (R u41 Z2076 41) 57),Z3422⟩,⟨Z700,Z1537,Z2373,Z3888⟩⟩,⟨⟨⟨Z150,(R Z4018 u91 91),Z150,Z150⟩,Z925,Z1796,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1085 21),(R u101 Z1936 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R Z561 u91 91),Z1331,(R (R Z2217 u105 105) u111 111),Z3546⟩,⟨(R Z746 u143 143),Z1559,(R u64 Z2451 64),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3941,(R u65 Z23 65),(R u65 Z23 65)⟩,Z789,Z1644,Z2579⟩,⟨⟨Z186,Z4043,Z186,Z186⟩,Z972,(R (R Z1842 u44 44) u164 164),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,(R u85 Z1157 85),(R Z2009 u111 111),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨Z610,(R u21 Z1449 21),(R u37 Z2285 37),Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3963,(R u65 Z64 65),(R u65 Z64 65)⟩,Z816,Z1727,Z2642⟩,⟨⟨(R Z295 u69 69),Z4067,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1019,Z1869,(R u120 Z2895 120)⟩,⟨Z508,(R u120 Z1215 120),(R u120 Z2049 120),Z3324⟩,⟨Z657,Z1513,Z2358,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3985 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,Z898,Z1760,Z2676⟩,⟨⟨Z400,Z4094,Z400,Z400⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121)⟩,⟨Z531,(R u121 Z1271 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3445⟩,⟨Z710,Z1541,Z2377,Z3898⟩⟩,⟨⟨⟨Z158,Z4023,Z158,Z158⟩,Z929,Z1800,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z460,Z4122,Z460,Z460⟩,(R u85 Z1105 85),(R u101 Z1940 101),(R u121 Z3138 121)⟩,⟨Z565,Z1338,(R (R Z2222 u105 105) u111 111),Z3602⟩,⟨Z753,Z1582,Z2476,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3946,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z794,(R Z1654 u128 128),Z2590⟩,⟨⟨Z190,(R Z4050 u91 91),Z190,Z190⟩,(R (R Z988 u81 81) u91 91),Z1847,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z495,Z4159,Z495,Z495⟩,(R u85 Z1169 85),Z2022,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨Z614,(R u85 Z1478 85),(R (R Z2325 u105 105) u111 111),Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3968,(R u65 Z69 65),(R u65 Z69 65)⟩,Z820,Z1732,Z2647⟩,⟨⟨(R Z326 u5 5),Z4071,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1031,(R u37 Z1879 37),(R (R u120 Z2906 120) u128 128)⟩,⟨Z513,Z1219,(R u120 Z2054 120),Z3351⟩,⟨(R Z668 u69 69),Z1524,Z2365,Z3822⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3995,(R u65 Z127 65),(R u65 Z127 65)⟩,Z904,Z1771,Z2683⟩,⟨⟨Z404,Z4105,Z404,Z404⟩,(R u85 Z1068 85),(R u37 Z1910 37),(R u121 (R Z2945 u105 105) 121)⟩,⟨Z539,Z1305,(R Z2164 u105 105),Z3495⟩,⟨Z720,Z1545,Z2381,Z3903⟩⟩,⟨⟨⟨Z164,Z4027,Z164,Z164⟩,(R Z934 u81 81),Z1810,(R Z2777 u56 56)⟩,⟨⟨Z469,Z4127,Z469,Z469⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R u64 Z3172 64)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2254,Z3610⟩,⟨(R Z773 u111 111),(R u127 Z1589 127),(R (R Z2485 u111 111) u128 128),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3951,(R u1 Z39 1),(R u1 Z39 1)⟩,Z806,(R Z1658 u128 128),Z2594⟩,⟨⟨(R Z271 u5 5),(R Z4055 u91 91),(R Z271 u5 5),(R Z271 u5 5)⟩,Z995,Z1855,(R u127 Z2850 127)⟩,⟨Z500,Z1182,(R Z2034 u56 56),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z621,(R u85 Z1487 85),Z2340,Z3754⟩⟩,⟨⟨⟨Z88,Z3972,Z88,Z88⟩,Z824,Z1749,(R u60 Z2655 60)⟩,⟨⟨Z334,Z4077,Z334,Z334⟩,Z1038,(R u101 Z1890 101),(R (R u120 Z2910 120) u128 128)⟩,⟨Z518,(R u120 Z1223 120),Z2059,Z3386⟩,⟨Z688,Z1530,Z2369,Z3854⟩⟩,⟨⟨⟨Z139,Z4003,Z139,Z139⟩,Z921,Z1785,(R u120 Z2692 120)⟩,⟨⟨(R u41 (R u1 Z421 1) 41),Z4109,(R u41 (R u1 Z421 1) 41),(R u41 (R u1 Z421 1) 41)⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R u121 Z2980 121)⟩,⟨Z547,(R (R (R Z1313 u25 25) u58 58) u154 154),(R Z2168 u105 105),Z3522⟩,⟨Z724,Z1551,(R Z2408 u63 63),Z3908⟩⟩,⟨⟨⟨Z176,(R Z4034 u91 91),Z176,Z176⟩,Z944,Z1814,(R u120 Z2793 120)⟩,⟨⟨Z473,Z4134,Z473,Z473⟩,Z1128,(R u37 Z1971 37),Z3193⟩,⟨Z596,Z1431,Z2262,Z3637⟩,⟨Z777,Z1606,(R Z2537 u81 81),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3935,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z784,Z1635,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z183,Z4040,Z183,Z183⟩,Z957,Z1822,Z2799⟩,⟨⟨Z479,Z4142,Z479,Z479⟩,(R u21 Z1142 21),(R u101 Z1996 101),(R Z3207 u128 128)⟩,⟨Z603,(R (R Z1444 u91 91) u124 124),(R Z2274 u124 124),Z3661⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3956,(R Z61 u130 130),(R Z61 u130 130)⟩,Z812,Z1723,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨Z288,(R Z4060 u91 91),Z288,Z288⟩,(R (R Z1015 u28 28) u148 148),Z1866,(R u120 Z2889 120)⟩,⟨Z505,(R Z1206 u56 56),Z2046,Z3321⟩,⟨Z648,Z1507,Z2348,Z3813⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3979,(R u1 Z103 1),(R u1 Z103 1)⟩,Z894,Z1755,Z2663⟩,⟨⟨(R Z375 u136 136),Z4088,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1046 21),(R u101 Z1896 101),(R u121 Z2934 121)⟩,⟨Z524,(R u120 Z1228 120),(R u57 (R u41 Z2080 41) 57),Z3424⟩,⟨Z703,Z1538,Z2374,Z3895⟩⟩,⟨⟨⟨Z151,Z4019,Z151,Z151⟩,Z926,Z1797,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z446 65),Z4117,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1086 21),(R u101 Z1937 101),(R u121 Z3039 121)⟩,⟨(R Z562 u91 91),Z1335,(R (R Z2218 u105 105) u111 111),Z3547⟩,⟨(R Z749 u143 143),Z1565,(R (R Z2457 u44 44) u176 176),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,Z790,Z1646,Z2583⟩,⟨⟨Z187,Z4044,Z187,Z187⟩,Z981,(R (R Z1843 u44 44) u164 164),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z489,Z4149,Z489,Z489⟩,(R u85 Z1159 85),Z2011,(R (R u127 Z3259 127) u128 128)⟩,⟨Z611,(R u21 Z1461 21),(R u37 Z2291 37),Z3670⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3964,(R u65 Z65 65),(R u65 Z65 65)⟩,Z817,Z1728,Z2644⟩,⟨⟨(R Z296 u69 69),Z4068,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1027,Z1870,(R u120 Z2897 120)⟩,⟨Z509,Z1216,(R u120 Z2051 120),Z3325⟩,⟨Z660,Z1517,Z2359,Z3818⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3987,(R u65 Z117 65),(R u65 Z117 65)⟩,Z899,Z1761,Z2677⟩,⟨⟨Z401,Z4100,Z401,Z401⟩,(R u85 Z1062 85),Z1905,(R u121 Z2939 121)⟩,⟨Z532,(R u121 Z1280 121),Z2154,Z3446⟩,⟨Z716,Z1542,Z2378,Z3900⟩⟩,⟨⟨⟨Z159,Z4024,Z159,Z159⟩,(R Z930 u81 81),Z1801,Z2753⟩,⟨⟨Z462,Z4124,Z462,Z462⟩,(R u85 Z1106 85),(R u101 Z1941 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z566,Z1339,Z2250,Z3604⟩,⟨Z756,(R u127 Z1583 127),Z2479,Z3922⟩⟩⟩,⟨⟨⟨⟨Z35,Z3948,Z35,Z35⟩,Z795,(R Z1655 u128 128),Z2591⟩,⟨⟨Z191,(R Z4052 u91 91),Z191,Z191⟩,Z989,Z1848,(R u127 (R u120 Z2841 120) 127)⟩,⟨Z497,(R u85 Z1170 85),Z2024,(R u127 (R Z3263 u111 111) 127)⟩,⟨Z615,(R u85 Z1481 85),Z2329,Z3750⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3969,(R u65 Z70 65),(R u65 Z70 65)⟩,Z821,(R Z1734 u33 33),(R u60 Z2649 60)⟩,⟨⟨Z331,Z4072,Z331,Z331⟩,Z1035,(R u37 Z1885 37),(R (R u120 Z2907 120) u128 128)⟩,⟨Z515,Z1220,Z2055,Z3373⟩,⟨(R Z669 u69 69),Z1526,Z2366,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3997,(R u65 Z128 65),(R u65 Z128 65)⟩,Z906,Z1773,(R u120 Z2685 120)⟩,⟨⟨Z405,Z4106,Z405,Z405⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1911 37),(R u121 Z2977 121)⟩,⟨Z542,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R Z2165 u105 105),Z3505⟩,⟨Z721,Z1546,Z2386,Z3905⟩⟩,⟨⟨⟨Z173,Z4028,Z173,Z173⟩,Z936,Z1811,(R u120 Z2790 120)⟩,⟨⟨Z470,Z4128,Z470,Z470⟩,(R u85 Z1110 85),(R u37 Z1961 37),(R u64 Z3174 64)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2256,Z3613⟩,⟨(R Z774 u111 111),(R u127 Z1595 127),(R (R Z2486 u111 111) u128 128),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3952,(R u1 Z40 1),(R u1 Z40 1)⟩,Z807,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R Z272 u5 5),(R Z4056 u91 91),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1001,Z1858,Z2851⟩,⟨Z501,Z1188,(R Z2035 u56 56),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨(R Z643 u5 5),(R u85 Z1493 85),Z2341,Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3973,(R u1 Z90 1),(R u1 Z90 1)⟩,Z825,Z1750,(R u60 Z2656 60)⟩,⟨⟨Z335,Z4080,Z335,Z335⟩,Z1039,(R u101 Z1891 101),(R (R u120 Z2911 120) u128 128)⟩,⟨Z519,(R u120 Z1224 120),(R u57 (R u41 Z2067 41) 57),Z3390⟩,⟨Z689,Z1532,Z2370,Z3866⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,Z922,(R Z1787 u33 33),(R Z2697 u124 124)⟩,⟨⟨(R u65 Z434 65),Z4112,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1080 21),(R u101 Z1933 101),(R u121 Z2981 121)⟩,⟨Z551,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2170,Z3524⟩,⟨Z730,Z1553,Z2435,Z3909⟩⟩,⟨⟨⟨Z177,Z4035,Z177,Z177⟩,Z945,Z1815,(R u120 Z2794 120)⟩,⟨⟨Z474,Z4135,Z474,Z474⟩,(R u21 Z1130 21),(R u37 Z1972 37),Z3201⟩,⟨Z597,Z1432,Z2264,Z3641⟩,⟨Z778,(R u64 Z1615 64),Z2541,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3938,(R u65 Z19 65),(R u65 Z19 65)⟩,Z786,Z1638,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z184,Z4041,Z184,Z184⟩,Z968,Z1831,Z2804⟩,⟨⟨Z481,Z4143,Z481,Z481⟩,(R u21 Z1144 21),(R u101 Z1997 101),(R Z3208 u128 128)⟩,⟨Z604,(R (R Z1445 u91 91) u124 124),(R Z2275 u124 124),Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3959,(R u65 Z62 65),(R u65 Z62 65)⟩,Z813,Z1724,Z2626⟩,⟨⟨Z289,(R Z4063 u91 91),Z289,Z289⟩,Z1016,Z1867,(R u120 Z2891 120)⟩,⟨Z506,Z1213,(R u120 Z2047 120),Z3322⟩,⟨Z651,Z1511,Z2354,Z3814⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3981,(R u1 Z104 1),(R u1 Z104 1)⟩,Z896,Z1756,(R u60 Z2667 60)⟩,⟨⟨Z395,Z4090,Z395,Z395⟩,(R u21 Z1049 21),(R u101 Z1898 101),(R u121 Z2935 121)⟩,⟨Z528,Z1229,Z2117,Z3425⟩,⟨Z705,Z1539,Z2375,Z3896⟩⟩,⟨⟨⟨Z155,Z4021,Z155,Z155⟩,Z927,Z1798,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z455 u105 105),Z4118,(R Z455 u105 105),(R Z455 u105 105)⟩,(R u85 Z1103 85),(R u101 Z1938 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R Z563 u91 91),Z1336,(R (R Z2219 u105 105) u111 111),Z3548⟩,⟨Z751,Z1570,Z2472,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,Z791,Z1649,Z2588⟩,⟨⟨Z188,Z4045,Z188,Z188⟩,(R (R Z983 u81 81) u91 91),(R (R Z1844 u44 44) u164 164),(R u120 Z2838 120)⟩,⟨⟨Z491,Z4152,Z491,Z491⟩,(R u85 Z1166 85),Z2016,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨Z612,(R (R (R Z1470 u25 25) u61 61) u157 157),(R u101 Z2310 101),Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3965 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,Z818,Z1729,Z2645⟩,⟨⟨(R Z298 u69 69),Z4069,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1029,(R u37 Z1873 37),(R u120 Z2898 120)⟩,⟨Z511,(R u120 Z1217 120),Z2052,Z3327⟩,⟨(R Z665 u69 69),Z1518,Z2361,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3990,(R u65 Z118 65),(R u65 Z118 65)⟩,Z901,Z1763,(R u120 Z2679 120)⟩,⟨⟨Z402,Z4103,Z402,Z402⟩,(R u85 Z1064 85),(R u37 Z1906 37),(R u121 Z2941 121)⟩,⟨Z534,(R (R Z1282 u81 81) u91 91),Z2156,Z3488⟩,⟨Z718,Z1543,Z2379,Z3901⟩⟩,⟨⟨⟨Z160,Z4025,Z160,Z160⟩,(R Z932 u81 81),Z1808,Z2770⟩,⟨⟨Z463,Z4125,Z463,Z463⟩,(R u85 Z1107 85),Z1957,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z570,Z1340,Z2251,Z3608⟩,⟨Z767,Z1587,(R (R Z2482 u111 111) u128 128),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3949,(R u1 Z37 1),(R u1 Z37 1)⟩,Z796,(R Z1656 u128 128),Z2592⟩,⟨⟨Z247,(R Z4053 u91 91),Z247,Z247⟩,Z990,Z1849,(R u120 Z2842 120)⟩,⟨Z498,(R u85 Z1171 85),Z2026,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z616,(R u85 Z1482 85),Z2330,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3970,(R u65 Z71 65),(R u65 Z71 65)⟩,Z822,(R Z1735 u33 33),Z2650⟩,⟨⟨Z332,Z4073,Z332,Z332⟩,Z1036,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2908 120)⟩,⟨Z516,(R u120 Z1221 120),(R u120 Z2056 120),Z3375⟩,⟨(R Z670 u69 69),Z1527,Z2367,Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3999,(R u65 Z129 65),(R u65 Z129 65)⟩,Z908,Z1775,(R u120 Z2686 120)⟩,⟨⟨(R u1 Z408 1),Z4107,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1076,(R u37 Z1913 37),(R u121 Z2978 121)⟩,⟨Z543,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R Z2166 u105 105),Z3517⟩,⟨Z722,Z1547,Z2389,Z3906⟩⟩,⟨⟨⟨Z174,Z4029,Z174,Z174⟩,Z941,Z1812,(R u120 Z2791 120)⟩,⟨⟨Z471,Z4131,Z471,Z471⟩,(R u85 Z1111 85),(R u37 Z1969 37),Z3178⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2258,Z3632⟩,⟨(R Z775 u111 111),(R u127 Z1599 127),(R Z2487 u128 128),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3953,(R u1 Z43 1),(R u1 Z43 1)⟩,Z809,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z284,(R Z4057 u91 91),Z284,Z284⟩,(R (R Z1011 u28 28) u148 148),Z1859,(R u127 Z2852 127)⟩,⟨Z502,Z1194,Z2042,Z3317⟩,⟨(R Z644 u5 5),Z1496,Z2342,Z3757⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3974,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R u1 Z836 1) 21),Z1752,Z2657⟩,⟨⟨(R Z350 u69 69),Z4082,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1040,(R u101 Z1892 101),(R u121 Z2930 121)⟩,⟨Z520,Z1225,(R u57 (R u41 Z2070 41) 57),Z3412⟩,⟨(R Z695 u142 142),Z1533,Z2371,Z3868⟩⟩,⟨⟨⟨Z147,Z4013,Z147,Z147⟩,Z923,(R Z1788 u33 33),Z2700⟩,⟨⟨(R u65 Z437 65),Z4114,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R u121 Z2982 121)⟩,⟨Z556,Z1319,(R u41 Z2183 41),Z3525⟩,⟨Z742,Z1554,(R u64 Z2443 64),Z3911⟩⟩,⟨⟨⟨Z180,Z4037,Z180,Z180⟩,Z946,Z1817,(R u120 Z2795 120)⟩,⟨⟨Z475,Z4136,Z475,Z475⟩,(R u21 Z1131 21),(R u37 Z1973 37),Z3204⟩,⟨Z598,Z1434,Z2267,Z3642⟩,⟨Z781,(R u64 Z1622 64),Z2560,Z3932⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
