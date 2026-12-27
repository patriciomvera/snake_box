import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 548899) (lf 57349) (lf 57349)) (lf 132504104607889) (lf 1540282755446259734) (lf 1720444884831944766)) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (lf 35738356146207) (lf 9298167940976811278492) (lf 3490077)) (node (node (lf 153933104447496) (lf 139653278580836) (lf 153933104447496) (lf 153933104447496)) (lf 127007486189767) (lf 1892455) (lf 3457357)) (node (lf 15637749897) (lf 7449731143) (lf 110620845065368920025317422) (lf 3375485))) (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (lf 170428463464470) (lf 136903762026697) (lf 141304358904033)) (node (node (lf 1812127763) (lf 2031683) (lf 1812127763) (lf 1812127763)) (lf 175926223028284) (lf 69825364418639) (lf 3309867)) (node (node (lf 51131384569877) (lf 139654083887216) (lf 51131384569877) (lf 51131384569877)) (lf 12101532530700077023300) (lf 130857387475110) (lf 3178845)) (node (lf 7315267629) (lf 53331750395977) (lf 13577312605488510992464) (lf 98965710602256))) (node (node (node (lf 9597689991) (lf 16912810108) (lf 9597689991) (lf 9597689991)) (lf 1548349) (lf 1810525) (lf 3195139)) (node (node (lf 5704687637) (lf 117661971955796) (lf 5704687637) (lf 5704687637)) (lf 1630403) (lf 53332690051153) (lf 3506487)) (node (lf 86441664369572064459407374) (lf 1695949) (lf 128108608430249) (lf 3457381)) (node (lf 4228243471) (lf 132505178579145) (lf 1666398938913718322) (lf 123155772080156))) (node (node (node (lf 9740205138888510980100) (lf 139650057355316) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106115557187741) (lf 105180088500219139439820828) (lf 3326221)) (node (node (lf 253975) (lf 16644751446) (lf 253975) (lf 253975)) (lf 125907571875973) (lf 9445746397716005126304) (lf 3293509)) (node (lf 55528894275589) (lf 7315628109) (lf 68727060930637) (lf 3342703)) (node (lf 35737416605713) (lf 6107619411) (lf 8523849851) (lf 14227767326)))) (node (node (node (node (lf 1204357) (lf 14227767331) (lf 1204357) (lf 1204357)) (lf 483379) (lf 999917878962077846) (lf 140754603065566)) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (lf 8523341883) (lf 53332690034775) (lf 3522847)) (node (node (lf 17044376608787) (lf 138553901154406) (lf 17044376608787) (lf 17044376608787)) (lf 127008023109831) (lf 57731273252903) (lf 3391829)) (node (lf 876591) (lf 16040730831) (lf 132507192058063) (lf 3473789))) (node (node (node (lf 10000343173) (lf 1376323) (lf 10000343173) (lf 10000343173)) (lf 12953493673) (lf 1117015867454570696) (lf 141304224751841)) (node (node (lf 84672462880915) (lf 17046683715) (lf 84672462880915) (lf 84672462880915)) (lf 12953575601) (lf 105784551419033653416149022) (lf 3211569)) (node (lf 6936696433977169445004) (lf 114912455614661) (lf 62129454243913) (lf 3318163)) (node (lf 12685025453) (lf 53331750395921) (lf 9445818464107210014928) (lf 116557896908816))) (node (node (node (lf 10134610055) (lf 13087703092) (lf 10134610055) (lf 10134610055)) (lf 33539064504349) (lf 68725718605909) (lf 3293443)) (node (node (lf 83418980840616371454885892) (lf 14227955796) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 55531042054213) (lf 1585320401457348688) (lf 3277119)) (node (lf 123708011454609) (lf 1695939) (lf 136905372803241) (lf 3408231)) (node (lf 11879702695) (lf 132505178579089) (lf 2039989) (lf 131951865233436))) (node (node (node (lf 92918464454789) (lf 116561118134336) (lf 92918464454789) (lf 92918464454789)) (lf 106115557073053) (lf 139103322218715) (lf 3277077)) (node (node (lf 712727) (lf 126458870415456) (lf 712727) (lf 712727)) (lf 47834058006599) (lf 106993846205060452603936802) (lf 3293511)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 110016382146554406048989228) (lf 3457393)) (node (lf 11216124835161333678124) (lf 51132995510293) (lf 8523833403) (lf 15435874334)))) (node (node (node (node (lf 1597575) (lf 15302156388) (lf 1597575) (lf 1597575)) (lf 11363464594523139899412) (lf 123709622509781) (lf 140203706269886)) (node (node (lf 10035389090457605750792) (lf 15302418532) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 96114251527134608856825886) (lf 69825498701911) (lf 3326245)) (node (node (lf 10404369013426366930962) (lf 2031723) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 8486466157489704943750) (lf 13208364209366475784230) (lf 3539285)) (node (lf 1433763) (lf 13893165199) (lf 132507191861423) (lf 3383707))) (node (node (node (lf 1006706695) (lf 14362673238) (lf 1006706695) (lf 1006706695)) (lf 12886376616) (lf 8255152219) (lf 141303956250849)) (node (node (lf 5704425491) (lf 123158724870216) (lf 5704425491) (lf 5704425491)) (lf 12953460897) (lf 123710025162959) (lf 3424565)) (node (lf 8117414157133615890572) (lf 7969930299079227113608) (lf 136904835916005) (lf 3473761)) (node (lf 1433647) (lf 62128917192721) (lf 9445818464106941382832) (lf 10469228572))) (node (node (node (lf 13355901063) (lf 123157382692916) (lf 13355901063) (lf 13355901063)) (lf 68723839311925) (lf 53332555767837) (lf 3449251)) (node (node (lf 117108525670533) (lf 138552693194836) (lf 117108525670533) (lf 117108525670533)) (lf 55531042021381) (lf 141302345490593) (lf 3440961)) (node (lf 319523) (lf 1053962173398220994) (lf 909419) (lf 3539303)) (node (lf 11745419407) (lf 132506252353681) (lf 1876181) (lf 286750))) (node (node (node (lf 24740957921293) (lf 126456722931776) (lf 24740957921293) (lf 24740957921293)) (lf 9298023808194401697964) (lf 123709890928845) (lf 3473689)) (node (node (lf 5838725143) (lf 16644833376) (lf 5838725143) (lf 5838725143)) (lf 56629748359175) (lf 57731139018789) (lf 3424585)) (node (lf 6912532487) (lf 13758931085) (lf 1957999) (lf 3359091)) (node (lf 132504104607919) (lf 12544200348022960848916) (lf 1711436586065690684) (lf 16912449566)))) (node (node (node (node (lf 1089541) (lf 16107462768) (lf 1089541) (lf 1089541)) (lf 1387141674136010772) (lf 136904298930391) (lf 141304359002305)) (node (node (lf 7674638256168252850312) (lf 1925187) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1581121) (lf 69825498701855) (lf 3162411)) (node (node (lf 119859250946194) (lf 17046683755) (lf 119859250946194) (lf 119859250946194)) (lf 44535120453641) (lf 130857454854310) (lf 3473751)) (node (lf 1417261) (lf 53331750412361) (lf 9372026984762365821102) (lf 3506559))) (node (node (node (lf 1543626759) (lf 1376363) (lf 1543626759) (lf 1543626759)) (lf 94905178124558541550665754) (lf 14967087323) (lf 9482770506747171700928)) (node (node (lf 3557007381) (lf 131954818023496) (lf 3557007381) (lf 3557007381)) (lf 581699) (lf 140202699579599) (lf 3359031)) (node (lf 10551960965571011592206) (lf 8560262142083443753096) (lf 132506789404873) (lf 3228003)) (node (lf 7449485359) (lf 132505178595529) (lf 1007667) (lf 10469531676))) (node (node (node (lf 4899020807) (lf 15772057652) (lf 4899020807) (lf 4899020807)) (lf 33538661785629) (lf 68725718556749) (lf 3383707)) (node (node (lf 2080563219) (lf 126458199326806) (lf 2080563219) (lf 2080563219)) (lf 125907840344261) (lf 141302345441441) (lf 3547567)) (node (lf 1368227) (lf 7315529805) (lf 1958123) (lf 3211631)) (node (lf 16040452239) (lf 8855446076609906966672) (lf 2040041) (lf 12885426206))) (node (node (node (lf 86321394720901) (lf 16644571200) (lf 86321394720901) (lf 86321394720901)) (lf 69823350956091) (lf 121510330736797) (lf 3277083)) (node (node (lf 1543675913) (lf 15301697636) (lf 1543675913) (lf 1543675913)) (lf 98530627489893313900199942) (lf 13134550210374361710628) (lf 3244363)) (node (lf 783718705347707014) (lf 5436465223) (lf 69826572574799) (lf 3252619)) (node (lf 132504104607917) (lf 52232641372183) (lf 1153060608667254972) (lf 12080021539))))) (node (node (node (node (node (lf 155655) (lf 1335363) (lf 155655) (lf 155655)) (lf 434227) (lf 12617996332616565440534) (lf 1720444884026638398)) (node (node (lf 43432789811215) (lf 14227767363) (lf 43432789811215) (lf 43432789811215)) (lf 69823350956079) (lf 9298154428528259072156) (lf 3522845)) (node (node (lf 18790662152) (lf 15435915366) (lf 18790662152) (lf 18790662152)) (lf 127008023060679) (lf 57731273482279) (lf 3178833)) (node (lf 8560081976655523119240) (lf 7449862223) (lf 110621361578709332567638062) (lf 3391869))) (node (node (node (lf 2483200005) (lf 17046986878) (lf 2483200005) (lf 2483200005)) (lf 170427658059798) (lf 136904298930377) (lf 141304358904001)) (node (node (lf 82814444134824463330082835) (lf 2031811) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1441187619047702576) (lf 52232641437727) (lf 3326251)) (node (node (lf 10478164998020038606868) (lf 16913465468) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12101532526851584983048) (lf 1908841) (lf 3277149)) (node (lf 4094009381) (lf 62127843418185) (lf 13577312605488510992432) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 17047027838) (lf 10134560903) (lf 10134560903)) (lf 35738222026805) (lf 53332555817045) (lf 3227907)) (node (node (lf 29139004465157) (lf 123159530176596) (lf 29139004465157) (lf 29139004465157)) (lf 1613893) (lf 1585320401457348688) (lf 3522871)) (node (lf 106113677893777) (lf 1679555) (lf 132506789388489) (lf 3506533)) (node (lf 7449600047) (lf 114912724066449) (lf 2072825) (lf 125354795368476))) (node (node (node (lf 92918464454791) (lf 12885450816) (lf 92918464454791) (lf 92918464454791)) (lf 103916399665309) (lf 105181121531399715726917660) (lf 3457297)) (node (node (lf 5838725143) (lf 138552827412566) (lf 5838725143) (lf 5838725143)) (lf 8412634141899923931268) (lf 9445746397715736690848) (lf 3342661)) (node (lf 10773132750418740527108) (lf 100344827939109294114897932) (lf 68727060930605) (lf 3375473)) (node (lf 62126769446957) (lf 5839151123) (lf 8389615707) (lf 14362001438)))) (node (node (node (node (lf 1335429) (lf 14228414548) (lf 1335429) (lf 1335429)) (lf 417811) (lf 122060287959190) (lf 140754603065534)) (node (node (lf 26939175854089) (lf 15033172035) (lf 26939175854089) (lf 26939175854089)) (lf 4228243487) (lf 69825498701915) (lf 3178789)) (node (node (lf 32437673631771) (lf 139653412798566) (lf 32437673631771) (lf 32437673631771)) (lf 127008023044231) (lf 13208364209916567371846) (lf 3424597)) (node (lf 10994736881380318609442) (lf 14027448463) (lf 132507192058031) (lf 3506557))) (node (node (node (lf 13221568645) (lf 1597608) (lf 13221568645) (lf 13221568645)) (lf 16711688373) (lf 1794139) (lf 141304224751809)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (lf 12953575585) (lf 105785658228184424664121374) (lf 3244337)) (node (lf 8117288054694580748428) (lf 110514274869385) (lf 62129454227529) (lf 3375457)) (node (lf 15906250925) (lf 62128917192777) (lf 9445818464107210014896) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 109963242962996) (lf 11208351879) (lf 11208351879)) (lf 68723570860085) (lf 68725718605853) (lf 3326211)) (node (node (lf 99516339626131) (lf 15772319828) (lf 99516339626131) (lf 99516339626131)) (lf 46734143692805) (lf 193520556818512) (lf 3350935)) (node (lf 105563922071696) (lf 1794255) (lf 132506789159081) (lf 3424615)) (node (lf 12819243183) (lf 132506252353737) (lf 2072805) (lf 16644276252))) (node (node (node (lf 110510650499205) (lf 117660629778496) (lf 110510650499205) (lf 110510650499205)) (lf 139101174472861) (lf 123709890977949) (lf 3375385)) (node (node (lf 47830836371475) (lf 15033262176) (lf 47830836371475) (lf 47830836371475)) (lf 56630151028807) (lf 1876069) (lf 3342663)) (node (lf 1368103) (lf 14027432077) (lf 110016824881924623630434348) (lf 3482023)) (node (lf 11216124826914795126800) (lf 1531274456545771588) (lf 2072701) (lf 876574)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 1387141674136125476) (lf 119311441764553) (lf 141304359002361)) (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 140200686117051) (lf 53332690001951) (lf 3211559)) (node (node (lf 10404369013426501148690) (lf 2031851) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1646665) (lf 128108608413863) (lf 3359063)) (node (lf 1532079) (lf 16040845519) (lf 140203773452495) (lf 3408255))) (node (node (node (lf 1543577607) (lf 15033761888) (lf 1543577607) (lf 1543577607)) (lf 4228358203) (lf 6376087635) (lf 141303956250817)) (node (node (lf 29139004465171) (lf 125357748158536) (lf 29139004465171) (lf 29139004465171)) (lf 9445602264933595480224) (lf 140202833862871) (lf 3473717)) (node (lf 52231030431767) (lf 8560226109437932765320) (lf 128108608659657) (lf 3490145)) (node (lf 3288719399) (lf 101553310987325458780586000) (lf 9445818463007429755056) (lf 11275567132))) (node (node (node (lf 13356032135) (lf 125356405981236) (lf 13356032135) (lf 13356032135)) (lf 35738221912093) (lf 68725987057741) (lf 3482023)) (node (node (lf 810733704834072708) (lf 139652204838996) (lf 810733704834072708) (lf 810733704834072708)) (lf 97926090784102505085681668) (lf 123709890961617) (lf 3473729)) (node (lf 417827) (lf 1679437) (lf 876643) (lf 3309929)) (node (lf 16040452263) (lf 8855446076609906966728) (lf 1876149) (lf 1335326))) (node (node (node (lf 42333143965709) (lf 12885778496) (lf 42333143965709) (lf 42333143965709)) (lf 1564735) (lf 123709890928797) (lf 3490073)) (node (node (lf 5838659591) (lf 138553498501216) (lf 5838659591) (lf 5838659591)) (lf 56630687948871) (lf 59930162274341) (lf 3457353)) (node (lf 10847144907794593103878) (lf 15906611405) (lf 69826572574823) (lf 3391859)) (node (lf 106114751766697) (lf 1531274456545656852) (lf 1711436586065559612) (lf 17046683678)))) (node (node (node (node (lf 872488965) (lf 2031651) (lf 872488965) (lf 872488965)) (lf 4228276263) (lf 136903762043081) (lf 141304358969585)) (node (node (lf 7674638256168252833928) (lf 1597547) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738356260913) (lf 69825364451415) (lf 3195179)) (node (node (lf 1286173) (lf 17047576702) (lf 1286173) (lf 1286173)) (lf 57729259986953) (lf 1071984270166769830) (lf 3490135)) (node (lf 3288703013) (lf 62127843434569) (lf 9372022478413690945710) (lf 3539327))) (node (node (node (lf 4764852231) (lf 1925288) (lf 4764852231) (lf 4764852231)) (lf 12819341499) (lf 14832853147) (lf 9482761497348356702400)) (node (node (lf 5704491029) (lf 16644636744) (lf 5704491029) (lf 5704491029)) (lf 680003) (lf 1144037465621479630) (lf 3408183)) (node (lf 10551960982613777399830) (lf 647245) (lf 132506789404841) (lf 3375461)) (node (lf 4228243495) (lf 132506252353743) (lf 811091) (lf 109961632350236))) (node (node (node (lf 1140924421) (lf 131953475846196) (lf 1140924421) (lf 1140924421)) (lf 68723570810925) (lf 51132995575837) (lf 3178761)) (node (node (lf 188435) (lf 14362173526) (lf 188435) (lf 188435)) (lf 112713432342661) (lf 9445746397716005191888) (lf 3178821)) (node (lf 1351717) (lf 5436448781) (lf 1941613) (lf 3244399)) (node (lf 1450033) (lf 5839167571) (lf 2040025) (lf 548894))) (node (node (node (lf 95118293082253) (lf 138551351017536) (lf 95118293082253) (lf 95118293082253)) (lf 4362592303) (lf 139103053652125) (lf 3293467)) (node (node (lf 153933104447496) (lf 131956697071716) (lf 153933104447496) (lf 153933104447496)) (lf 98531217785703672605851654) (lf 13134568224772871192612) (lf 3260747)) (node (lf 11879653543) (lf 6376005711) (lf 69826572574767) (lf 3449251)) (node (lf 106114751733905) (lf 1540282755446358086) (lf 2089087) (lf 12080930868))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959857203) (lf 122609976533143) (lf 14093884496544365527102)) (node (node (lf 113809185431687) (lf 14228676692) (lf 113809185431687) (lf 113809185431687)) (lf 69823350956063) (lf 9298167940976408625308) (lf 3359007)) (node (node (lf 18790645768) (lf 131956831289446) (lf 18790645768) (lf 18790645768)) (lf 118210990497927) (lf 61029942616135) (lf 3342673)) (node (lf 385069) (lf 14027448519) (lf 110621361574202983892762670) (lf 3416479))) (node (node (node (lf 4630683653) (lf 12080971828) (lf 4630683653) (lf 4630683653)) (lf 170428463366166) (lf 1008925627905638600) (lf 141304358772929)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (lf 175926223028272) (lf 69825364418591) (lf 3457327)) (node (node (lf 10478164998020038557708) (lf 17047683198) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 12101532530700077023240) (lf 62129454243941) (lf 3342685)) (node (lf 7315234853) (lf 44535388905489) (lf 13577312605488242360368) (lf 13087408144))) (node (node (node (lf 11208302727) (lf 105565196386356) (lf 11208302727) (lf 11208302727)) (lf 35738222026781) (lf 68725987057755) (lf 3252619)) (node (node (lf 46732801187861) (lf 125358553464916) (lf 46732801187861) (lf 46732801187861)) (lf 46734412161093) (lf 1585320401457348688) (lf 3359035)) (node (lf 123705863938193) (lf 1794253) (lf 132506789388457) (lf 3539301)) (node (lf 7449468943) (lf 132506252353741) (lf 2040037) (lf 126454307012636))) (node (node (node (lf 110510650499207) (lf 13087801408) (lf 110510650499207) (lf 110510650499207)) (lf 139100906021021) (lf 105181121517887267174711324) (lf 3490067)) (node (node (lf 188423) (lf 139652339056726) (lf 188423) (lf 188423)) (lf 8412670172895966150788) (lf 9445746396616225063072) (lf 3162439)) (node (lf 10773348923200854310916) (lf 14027432133) (lf 68726792429645) (lf 3408241)) (node (lf 62126769446929) (lf 1744981) (lf 8389615675) (lf 15033171998)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (lf 1482805) (lf 118761685827734) (lf 140754602934462)) (node (node (lf 26939175837705) (lf 15033983072) (lf 26939175837705) (lf 26939175837705)) (lf 8523341871) (lf 53332690034719) (lf 3227941)) (node (node (lf 50029859676187) (lf 16107044971) (lf 50029859676187) (lf 50029859676187)) (lf 7896134315035445444742) (lf 13208364209916567371814) (lf 3473749)) (node (lf 1433773) (lf 14966972615) (lf 140203907735759) (lf 3539325))) (node (node (node (lf 13221601413) (lf 13423149128) (lf 13221601413) (lf 13221601413)) (lf 16711590057) (lf 6376104027) (lf 141304224686273)) (node (node (lf 1946329107) (lf 116561655005256) (lf 1946329107) (lf 1946329107)) (lf 17248559295) (lf 123710025195735) (lf 3375413)) (node (lf 8117414157133615939732) (lf 114912455598217) (lf 1621357445551800392) (lf 3408225)) (node (lf 15906349229) (lf 53331750363153) (lf 8892402629997261095088) (lf 16644177936))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 35738221977645) (lf 53332555767885) (lf 3350935)) (node (node (lf 117108525670547) (lf 131955623329876) (lf 117108525670547) (lf 117108525670547)) (lf 55530236715013) (lf 193520556802128) (lf 3375425)) (node (lf 123158188531856) (lf 1925327) (lf 136904835670185) (lf 3457383)) (node (lf 16040468655) (lf 123709085524113) (lf 2072789) (lf 138548935098396))) (node (node (node (lf 110512261111941) (lf 123158187999296) (lf 110512261111941) (lf 110512261111941)) (lf 103915996946589) (lf 121510733455517) (lf 3408153)) (node (node (lf 5838659603) (lf 15772418144) (lf 5838659603) (lf 5838659603)) (lf 56630687899719) (lf 59930162520101) (lf 3375433)) (node (lf 3154436103) (lf 14832738501) (lf 139104396091597) (lf 3506545)) (node (lf 132503030849705) (lf 1531274456545771540) (lf 68726792364093) (lf 16107044894)))) (node (node (node (node (lf 1597587) (lf 1335403) (lf 1597587) (lf 1597587)) (lf 1387141674136125460) (lf 136903762043093) (lf 141304359002353)) (node (node (lf 7674638247921714299016) (lf 15436636262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 140200686117039) (lf 69825498701903) (lf 3227943)) (node (node (lf 120407060603027) (lf 16912449643) (lf 120407060603027) (lf 120407060603027)) (lf 44535120453701) (lf 131407143297191) (lf 3408215)) (node (lf 1925307) (lf 16040714383) (lf 140203773452463) (lf 3441023))) (node (node (node (lf 2617319431) (lf 15302197348) (lf 2617319431) (lf 2617319431)) (lf 4094124083) (lf 6376087579) (lf 141303956119745)) (node (node (lf 46732801122323) (lf 126457259802696) (lf 46732801122323) (lf 46732801122323)) (lf 1597507) (lf 140202833862863) (lf 3506485)) (node (lf 52231030431759) (lf 8560262138234951729288) (lf 128108608659625) (lf 3514795)) (node (lf 4228259887) (lf 101553901283135817486237712) (lf 1007715) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 68723839311917) (lf 53332555702301) (lf 3514795)) (node (node (lf 954862087049461892) (lf 123159664394326) (lf 954862087049461892) (lf 954862087049461892)) (lf 97926681079912863791333380) (lf 141302345474257) (lf 3506497)) (node (lf 811043) (lf 5436448837) (lf 1007723) (lf 3178861)) (node (lf 12819226767) (lf 8265082710607389065360) (lf 1745077) (lf 1376286))) (node (node (node (lf 9887652997286160605188) (lf 15772155968) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4362592315) (lf 139103322218701) (lf 3522841)) (node (node (lf 10134634630) (lf 139653010145376) (lf 10134634630) (lf 10134634630)) (lf 47834057990151) (lf 13134568226422340206660) (lf 3162443)) (node (lf 127005338443943) (lf 15906480269) (lf 62129856897103) (lf 3506547)) (node (lf 132503030833321) (lf 990910679573102740) (lf 14020088513050138345532) (lf 1376291)))) (node (node (node (node (lf 1409359877) (lf 2031779) (lf 1409359877) (lf 1409359877)) (lf 1396149972701069334) (lf 123709622493385) (lf 141304358969569)) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (lf 1441187619047702576) (lf 52232909938719) (lf 3244331)) (node (node (lf 51129237069845) (lf 16644964464) (lf 51129237069845) (lf 51129237069845)) (lf 44535120437257) (lf 127558852591782) (lf 3539287)) (node (lf 4094042157) (lf 44535523123217) (lf 1974385) (lf 10939924496))) (node (node (node (lf 2617434119) (lf 16107503728) (lf 2617434119) (lf 2617434119)) (lf 12819325083) (lf 14967070875) (lf 3162371)) (node (node (lf 3556941829) (lf 138551887888456) (lf 3556941829) (lf 3556941829)) (lf 811075) (lf 1144036915530088654) (lf 3424567)) (node (lf 10551960982613777399822) (lf 745551) (lf 136904835915977) (lf 3391845)) (node (lf 3154436111) (lf 123709085573265) (lf 811059) (lf 116558702215196))) (node (node (node (lf 4899020805) (lf 16644472884) (lf 4899020805) (lf 4899020805)) (lf 68723570810909) (lf 68725718556701) (lf 3227913)) (node (node (lf 5838659603) (lf 15772336214) (lf 5838659603) (lf 5838659603)) (lf 125908377215173) (lf 8302034753247350751392) (lf 3227973)) (node (lf 29140078338053) (lf 6241755205) (lf 68727060930661) (lf 3285391)) (node (lf 35737416622097) (lf 6107603027) (lf 17249018073) (lf 1597470))) (node (node (node (lf 112710479126669) (lf 139650862661696) (lf 112710479126669) (lf 112710479126669)) (lf 4362592287) (lf 9298167940976811344076) (lf 3326235)) (node (node (lf 153933104447496) (lf 16644866148) (lf 153933104447496) (lf 153933104447496)) (lf 98531217821735768159698950) (lf 13134568226422339960868) (lf 3293515)) (node (lf 11342766217) (lf 7449747535) (lf 69826438291535) (lf 3187075)) (node (lf 132504104607913) (lf 1540282755446358038) (lf 1720444884832075870) (lf 12885426211))))) (node (node (node (node (node (lf 1106053) (lf 13423108168) (lf 1106053) (lf 1106053)) (lf 3557187603) (lf 122060287959238) (lf 140203773386943)) (node (node (lf 113261375774854) (lf 14362001475) (lf 113261375774854) (lf 113261375774854)) (lf 4228341791) (lf 1826911) (lf 3490079)) (node (node (lf 1269787) (lf 16644882534) (lf 1269787) (lf 1269787)) (lf 127007083520135) (lf 61029942616103) (lf 3375445)) (node (lf 483375) (lf 14966989007) (lf 140203907735783) (lf 3441021))) (node (node (node (lf 4630814725) (lf 12886278208) (lf 4630814725) (lf 4630814725)) (lf 1396149972701069334) (lf 1117012018962530504) (lf 141304224751857)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 175926223011888) (lf 69825364353055) (lf 3178801)) (node (node (lf 121506840682645) (lf 139654889193596) (lf 121506840682645) (lf 121506840682645)) (lf 12101532530700077006856) (lf 57731273498697) (lf 3211615)) (node (lf 7315365933) (lf 62128917192781) (lf 13577312604388730732592) (lf 109960827043856))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (lf 68723839311931) (lf 53332555816989) (lf 3260675)) (node (node (lf 46732801122309) (lf 126458065109076) (lf 46732801122309) (lf 46732801122309)) (lf 55530505183301) (lf 193520556818524) (lf 3277117)) (node (lf 123708011454621) (lf 1925325) (lf 136905372803273) (lf 3359079)) (node (lf 91277957943850287122137102) (lf 123709085556881) (lf 2040021) (lf 10469859356))) (node (node (node (lf 110512261111943) (lf 109964048269376) (lf 110512261111943) (lf 110512261111943)) (lf 106115557138589) (lf 123709890978005) (lf 3227925)) (node (node (lf 5838659591) (lf 125359358771296) (lf 5838659591) (lf 5838659591)) (lf 1630279) (lf 6913040483) (lf 3227975)) (node (lf 125905692598437) (lf 14832771277) (lf 68726792429613) (lf 3441009)) (node (lf 11215908654132681342992) (lf 51132995624981) (lf 8523833435) (lf 15301640222)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (lf 33538661720085) (lf 122060220711062) (lf 1153061708313116862)) (node (node (lf 44533509398537) (lf 15301640259) (lf 44533509398537) (lf 44533509398537)) (lf 8523341855) (lf 53332690001999) (lf 3309861)) (node (node (lf 10404224882845128286226) (lf 16108052592) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8486430125394151096454) (lf 13208337187768711561254) (lf 3490133)) (node (lf 1532077) (lf 16040714439) (lf 140203907735727) (lf 3359103))) (node (node (node (lf 1105927) (lf 14228455508) (lf 1105927) (lf 1105927)) (lf 16711688361) (lf 6241869907) (lf 141304224555201)) (node (node (lf 3556941843) (lf 117661166649416) (lf 3556941843) (lf 3556941843)) (lf 12953559217) (lf 140202833862875) (lf 3391797)) (node (lf 8117414155484147122316) (lf 8560262142083443769540) (lf 132506789404901) (lf 3440993)) (node (lf 15906218125) (lf 62127843385361) (lf 9445818464107209818288) (lf 139647641436176))) (node (node (node (lf 11208417415) (lf 117659824472116) (lf 11208417415) (lf 11208417415)) (lf 35738221977629) (lf 68725987057749) (lf 3416479)) (node (node (lf 99516339626117) (lf 16644735060) (lf 99516339626117) (lf 99516339626117)) (lf 55531042086981) (lf 141302345490653) (lf 3408193)) (node (lf 303139) (lf 1794243) (lf 893035) (lf 3506535)) (node (lf 12819226791) (lf 132505178546321) (lf 2072757) (lf 139648446742556))) (node (node (node (lf 110512261177481) (lf 125357211287616) (lf 110512261177481) (lf 110512261177481)) (lf 139100905906333) (lf 139103053766813) (lf 3424537)) (node (node (lf 47830836371463) (lf 131956428636256) (lf 47830836371463) (lf 47830836371463)) (lf 47833655336967) (lf 59930430971973) (lf 3408201)) (node (lf 6912598055) (lf 15906480325) (lf 9298226494919463764140) (lf 3539313)) (node (lf 106114751783057) (lf 1531270608053633044) (lf 1711436586065690716) (lf 2031646)))) (node (node (node (node (lf 873787397950718084) (lf 1925283) (lf 873787397950718084) (lf 873787397950718084)) (lf 1387137825643986964) (lf 123709622509769) (lf 141304359002337)) (node (node (lf 7674638256168252850316) (lf 876611) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105565935583406) (lf 53332689936415) (lf 3309863)) (node (node (lf 120409073885339) (lf 16913358972) (lf 120409073885339) (lf 120409073885339)) (lf 40136939708425) (lf 130857454854342) (lf 3424599)) (node (lf 1053944579064430754) (lf 1712209) (lf 8855513644349823500462) (lf 3473791))) (node (node (node (lf 4764803079) (lf 15436415078) (lf 4764803079) (lf 4764803079)) (lf 4228341787) (lf 104576584825608357357961242) (lf 141303419248833)) (node (node (lf 1946329093) (lf 13422649416) (lf 1946329093) (lf 1946329093)) (lf 565315) (lf 140202699612375) (lf 3522869)) (node (lf 10551816850382935736334) (lf 8560262142083443769480) (lf 136905372803303) (lf 3539297)) (node (lf 3288719375) (lf 123709085573321) (lf 1007699) (lf 105563585773596))) (node (node (node (lf 1140924423) (lf 12080472116) (lf 1140924423) (lf 1140924423)) (lf 68723839311901) (lf 68725987057693) (lf 3547567)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 117111747322053) (lf 123709890896033) (lf 3522881)) (node (lf 1351843) (lf 6241787981) (lf 1941739) (lf 3309933)) (node (lf 16040583343) (lf 8855378520966094717072) (lf 2105593) (lf 12080021534))) (node (node (node (lf 9887797121270329483268) (lf 131954281152576) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35738356244511) (lf 123709890863261) (lf 3244315)) (node (node (lf 14362534022) (lf 126459138850916) (lf 14362534022) (lf 14362534022)) (lf 56630687883271) (lf 13134568226422340206628) (lf 3195211)) (node (lf 127004935774343) (lf 1695823) (lf 62129856897071) (lf 3539315)) (node (lf 106114751766673) (lf 1761367) (lf 1711436585126035516) (lf 1376419)))) (node (node (node (node (lf 2483101701) (lf 16912449571) (lf 2483101701) (lf 2483101701)) (lf 170428463464486) (lf 136904298930389) (lf 141304358969537)) (node (node (lf 1812111379) (lf 16107724912) (lf 1812111379) (lf 1812111379)) (lf 1441187619047702576) (lf 69825364451359) (lf 3260715)) (node (node (lf 51131384569883) (lf 138554572243056) (lf 51131384569883) (lf 51131384569883)) (lf 57729259970569) (lf 1071984270166769830) (lf 3391835)) (node (lf 3288702989) (lf 62128917192783) (lf 62129856946225) (lf 11275468816))) (node (node (node (lf 4765048839) (lf 2031784) (lf 4765048839) (lf 4765048839)) (lf 104466222637210) (lf 122060556427418) (lf 3187075)) (node (node (lf 5704425477) (lf 139651399532616) (lf 5704425477) (lf 5704425477)) (lf 1614019) (lf 1843297) (lf 3473719)) (node (lf 10551960982613777367054) (lf 12175328519692063703106) (lf 136904835915945) (lf 3424613)) (node (lf 7449468967) (lf 123709085556937) (lf 679987) (lf 117658213859356))) (node (node (node (lf 4899086345) (lf 138550545711156) (lf 4899086345) (lf 4899086345)) (lf 95509714830349899919622172) (lf 68725718491165) (lf 3293453)) (node (node (lf 2080563207) (lf 131955757547606) (lf 2080563207) (lf 2080563207)) (lf 117111478853765) (lf 9445746397716005191840) (lf 3260741)) (node (lf 55528894341157) (lf 7315497029) (lf 62129722662989) (lf 3309935)) (node (lf 62126769446959) (lf 5704933395) (lf 16712016089) (lf 13422362654))) (node (node (node (lf 918828892453707908) (lf 13422362691) (lf 918828892453707908) (lf 918828892453707908)) (lf 8523358271) (lf 9298167940976811344028) (lf 3440925)) (node (node (lf 18790662164) (lf 138553766936676) (lf 18790662164) (lf 18790662164)) (lf 118211393167559) (lf 1062977070777794724) (lf 3342667)) (node (lf 11879653513) (lf 6375989319) (lf 69826438291503) (lf 3219847)) (node (lf 132503030800529) (lf 1540278906820018198) (lf 1720444884832075838) (lf 12886237248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfea494c27d0541 0x1cba495c2f3091e 0x131c496c66f0ef6 0x24be060844f01fe) (w 0xa3c498c5e10c01 0x24d61ed83fc9267 0x24de2f785b707d5 0xa4e1498295032d)) (q (w 0x1cf214ac5b70c01 0x24ee3b289398f0a 0x19ac32c87130801 0x124c49fc103127b) (w 0x250e24984009283 0x80c4a2c0c10429 0x252625c8406928f 0x1bb44a5c7910e25))) (q (q (w 0x253e3c886b8929b 0x254e11089518cd6 0x3044aac20301fe 0x256624c893292af) (w 0x1cb44adc7850f05 0x257e26385ef12bb 0x25861b8836d025d 0x18f431f868b02c9)) (q (w 0x3a407f4963800a 0x259e2b985fe92cb 0xff44b4c94b0cd5 0x25b602f810312d7) (w 0x18044b7c5b90441 0x19543ca86c112e3 0x25ce38b871b0ca2 0xd424bac5bf07f9)))) (q (q (q (w 0x8824bbc4b5095e 0x25ee07889798406 0x1e3a4bec3db07d9 0x26063c0897f8f22) (w 0x3c4252897307f9 0xbfc204498387b6 0x256c3b244098962 0x261e2d085ef130b)) (q (w 0x250a4c4c0b90429 0x170c42f494381c6 0x17242e789229317 0x18ac314886c931b) (w 0x23cc31a887a931f 0x139c285498f931e 0x212c210884c9323 0x1e44383499390ba))) (q (q (w 0x1dec33f49958e26 0x84610881250d62 0x265e32c87710b81 0x21ea4ccc7850d9d) (w 0x21f24cdc61f0c26 0x18ae4cd89270c56 0x1caa4cdc77f0ded 0x267e3c7899d8f22)) (q (w 0x26541f749a18996 0x26963bd86b09347 0x21e24d3c72d0991 0x18ac49189250c32) (w 0x1d343b587188c33 0x26a64a786ac8c57 0x1c224d5c5bb09f1 0x26be39689ad8f0a))))) (q (q (q (q (w 0x26c632786af042d 0x13324cec99d0e25 0x87a4d9c64f0e5a 0x26cc38449b58d72) (w 0x1cce39a87329367 0x266435749b78daa 0x1e6439984c89373 0x26f6181840c9377)) (q (w 0x1c2a4dfc5e10bf9 0xfc433f89c18ef6 0x1ad410b467f824a 0x26d24e1c70f0caa) (w 0x268430049b58cb2 0x271e2f085fe938b 0x18024e4c6d50549 0x27362f089cb84fe))) (q (q (w 0xa924e7c7910d99 0x27463c786590d9a 0x253c36649d38bfe 0x7040de821e93ab) (w 0x275e16b83f48383 0xa924ecc203042d 0x184c45f49db84e6 0x1e443b149dd917a)) (q (w 0x262e2e4898a93bf 0x1a024f0c9d50549 0x173446746818caa 0x16aa4f2c5c313c7) (w 0x1ca437e49e783fa 0x27a60c5833f0d42 0x27ae45d85c91095 0x5a4f6c5c91049)))) (q (q (q (w 0x193435149ef860a 0xa541fd46a38316 0x27ce2b9860293e3 0x27d619a8365066d) (w 0x5a4fbc7850d5d 0x17e2451c81d1146 0x1ad223dc47b0ada 0x27ee38789f98e6a)) (q (w 0x1c324e1c9c307dd 0xfbc4fec7410ed6 0x3341fa49ff89f2 0x1e3a500c2d708f2) (w 0x274430149cf939e 0x28164dc82a69407 0x1c3a4d9c9b307e5 0xb044f74a078e6a))) (q (q (w 0x1d1e3c8874693df 0xfba504c5e70c01 0x1a840c54a0b8b7e 0x277e4ef878e8d43) (w 0xe3c2cd4a0d8bfe 0x28461b785a8941f 0xe3421c836d06a1 0x10fa509c4e309ca)) (q (w 0x27444b34115822a 0x285614a83fc93a3 0x1abc110864f0d75 0x1f4c3ee8016942f) (w 0x28664ea82a08fbb 0x1ae41114a1b8446 0x26943c34a1d8cb2 0x287e3bd8786934b)))))) (q (q (q (q (q (w 0x22b2510c9a50be5 0x11e44eb4a238b8e 0x289e4dc8214944b 0xa82514c27f043d) (w 0x187c4694a2b8d9a 0x286410f4a2d90d2 0x26643c14a2f84fe 0x852518c2a11333)) (q (w 0x266c3ac4a338b7e 0x27c251ac581067e 0x194432a87950e36 0x124410f86bd0d82) (w 0x1dec38b49f184fe 0xfec51bc7950e2f 0x16e42df89cb1473 0xa924f8c49113e2))) (q (q (w 0x1dec3784a3b850a 0xc9451fc72f147b 0x1af2521c4cb1483 0x291e3ca8a458ef6) (w 0x190a524c601043e 0x1434e8a4b8ef2 0x1452586f8949b 0x1e0c2f94a4b867e)) (q (w 0x25742f94a4f8c9e 0x84a529c4cd14a3 0x1de437c4a558406 0x29662da84f694af) (w 0x87a52dc27f0549 0x80c10f4a5d8b7a 0x994137819694bf 0x7460e8808684cb)))) (q (q (q (w 0x2712137c99f0c01 0x192a4e2c2850932 0x16ec27a464b8c9a 0x1c2439e83eb0c9b) (w 0x1cd438d473d8c9e 0xfec531c6c114c3 0x196439584c694cb 0x29a61fd8a678e26)) (q (w 0x43a535c44f07b6 0x9fc52f410f813e 0x29be2f085f294db 0x178424c828f1491) (w 0x29c61d584ca9493 0x17ca539c95d0999 0x26dc1504a758f02 0x89253cc4c714ef))) (q (q (w 0xfec38d86550d82 0xb9c42783db01d2 0xfaa1fdc273090e 0x1ae4384821d0b7e) (w 0x1cac39686590c9e 0x1f5c16480e1098e 0x214c1fd83031096 0x113c0b585c90b8a)) (q (w 0x219a10ec273090e 0x9441fdc86f0592 0x1ab4383894707e6 0x80c10f86b90cb2) (w 0x113c0b58303045e 0x5640e7817904e6 0x29ee10e80c100a6 0x196435c827314bd))))) (q (q (q (q (w 0x8bc4354a7d8e0e 0x1964356894704a2 0x16fc1ed821f0d72 0x9cc2278a7d07da) (w 0x171453d4a7f8182 0x73c0bc821d14fe 0x876029816b02b2 0x182a53dc22f1061)) (q (w 0x17ca10ec515043a 0x26e41504a7f9462 0x80c1288a81842a 0x1ae452f4a838182) (w 0x2a1e3c08a858cb2 0x1822544c3ab0999 0x131a10ec515043a 0x6ac2d44a5194a2))) (q (q (w 0x299c4a141ab8b62 0x80c1288a1a9517 0x171c426886901c2 0x73c0bc822d045e) (w 0x5ac0ac860b04e6 0x171c3f04a1b80a6 0x2a143664a1b9436 0x298c2004a858542)) (q (w 0x286e28a8a1a951b 0x6ae2d481ab0add 0x7260e4817b02f1 0x17c210ec21d1435) (w 0x9441538a1b9332 0x80c1288a2e951f 0x8bc427886b1523 0x5ac0ac8179045a)))) (q (q (q (w 0x2a5653182229527 0x2a5e07482030802 0x158c2f84a998922 0x250607189409537) (w 0x1fca54ec59f0be1 0x2a444344a9f8926 0x5ac116822f109a 0x2a8e055812e9543)) (q (w 0x20ba33ac6570ce9 0x8742e388d31542 0x2a9652487e09543 0x156c2ae89e710b5) (w 0x15742d5885a954f 0xb241f54aa98ab6 0xc0c2df89eb1557 0x27c413f8a93043e))) (q (q (w 0xb9c35e822f108a 0x5d4227805302d6 0x76c52d49eb8b92 0x17bc5538aa9108a) (w 0x27c62f086d10f0e 0x27aa549c0bb0f69 0x21844f886510e16 0x113c28a85130b92)) (q (w 0x27ac2e2885293d7 0x27064e0878693d7 0x27c62f985b707d9 0x194432a87870e1e) (w 0x251c553c6b10d6a 0x21f4556c2511553 0x236c18188b6955f 0x1a740b2818b0592))))))) (q (q (q (q (q (q (w 0x190c31f86450d16 0xa3407280050c7a 0x53c0138a870446 0x85410b825b0496) (w 0xadc2df83db07be 0x1ac438583f307da 0x1e1c32c86510d72 0x22e2543c0c10f02)) (q (w 0x1f8c181886713ce 0x145428982c90aba 0x5ac1018a490ab6 0x3041f683db07e6) (w 0x190c00249e7889e 0x1a7415d86438c8a 0x13b40b0818b0b82 0xa3406d80e5029e))) (q (q (w 0x1ad410f8223042e 0x196432a86b90ee2 0x1f9c4f387070e1e 0x2a4406082031492) (w 0x153c2f9824b04b6 0x113c0b58a870bde 0x8bc55744ed8bc2 0x27ac06085c509da)) (q (w 0xfb2276c44f045a 0x1e1c2df86510e16 0x191655385f3042a 0x2a8410e84ed1085) (w 0x1dc60e781788e17 0x1c2c1018a490fa9 0x87455084ed02d6 0x16c41b4856e8e17)))) (q (q (q (w 0x1c2c4f649e78b56 0x87610e8aa109da 0x13b642582c910a5 0x191606082510c89) (w 0x17ba385c5d70439 0x195c361435f86be 0x276606089d88d87 0x62a32bc6570d6d)) (q (w 0x8bc41646b7949a 0x27b6117883493d7 0x852526c22f1049 0x3042dc8a87954e) (w 0xc82322c64504a2 0x1a740c54aa18756 0x17bc4e083ec8d3b 0x2abe2db85ee954f))) (q (q (w 0x2ac6383878107da 0x2ace2dc85bf154d 0xcfa55ac5b509e9 0x98c0cb46f98df2) (w 0x26642fb426384da 0x26662db85f284db 0x193c384878307d6 0x1da63b587688e13)) (q (w 0x13342d38ab78e62 0x133451f83209573 0xb242958320947f 0x23fc30989009577) (w 0x184c30d891e957b 0x249c3138920957f 0x170c45e4abf957e 0x218411688429583))))) (q (q (q (q (w 0x2b162e189269587 0xa5a4dac9b50dd9 0x2b264f38ac7831e 0x2b2448f83ab1575) (w 0x5ec42f8203136a 0x23fc0bc822d045e 0x170c13981cf122e 0xb9c5608ac50c16)) (q (w 0x144c029816b02b2 0x21020e7c3030a2a 0x2b0642f89b5845a 0x102a562c0ff0182) (w 0x19c42ee8ac501ae 0x132c24386f30ca6 0x2aec37886510e5e 0x2b161738abf0756))) (q (q (w 0x2b26060822d10c1 0x2b2407f80e10fe5 0x19c456286131086 0xeac55d86f30ca6) (w 0x2af44ee8abf05ce 0x73e2e28303039e 0x194e35787850cd9 0x85a4eec9390ddd)) (q (w 0xa3c4ab4abd8182 0x27845144abf81c2 0x1dac37949e184fe 0x2a4a562c6710de7) (w 0x16e44e54a938182 0x1ae43c78a291593 0x132c395878f8cb2 0x2b3636882a49597)))) (q (q (q (w 0x1f52567c05f0f3d 0x2b461158825157e 0x2b4e082892d0999 0x41256ac0e10449) (w 0x2b5e0608a5f12a2 0x40a56cc5b90c01 0x26b43364adb92a2 0x1ae456a87f095bb)) (q (w 0x2b8613f816b15bf 0x18f631f863d0009 0x23fa31fc2031581 0x2b8e45e82c90b8a) (w 0xa5424385dd0815 0x3044ab83ef01ae 0x1e5457189b510be 0x5ac51486bd0ca2))) (q (q (w 0x1964383863f04fe 0x18fe0e7830315c2 0xe5c56584990fe1 0x1b3415281db0b62) (w 0x196456f465184fe 0x5ac13f863f0ca2 0x73c48f85150a26 0x217c55f87f08c7f)) (q (w 0x18fc43d81cf0456 0x19461478ad48c7f 0x1ada35ec22f1081 0x36c126824303be) (w 0x28bc4f0805900ba 0x217c1018ad712ae 0x21ec13f8841045a 0xc0c45e816b0d7a)))))) (q (q (q (q (q (w 0x18fc452881f122a 0x73e38585c3039e 0xffa31fc94b0d59 0xf6c074896512d2) (w 0x217c06082e70e17 0x207e0e788e3136a 0xffa4b4c6bd10f5 0x3a410189b5952a)) (q (w 0x28be2488a6a9453 0x27a2535c3db1451 0x17bc2f9854f034e 0x54c2dc820904f6) (w 0xadc247848906aa 0x131c2668223044a 0x1cac3c086c107d6 0x1c6c32c86550e0e))) (q (q (w 0x113c07483ff0e26 0x124c5454acb87b6 0x5ac1738aca9517 0xfb456e80fe9597) (w 0x1fcc30f87d895af 0xb9c2278a8b1596 0x2af2517c2e7145e 0x1f8a0a9c14f02a6)) (q (w 0x187c47282031492 0x113c0b5864510d6 0x29260e7821d145e 0x213a545c487098d) (w 0x8745178a49045a 0x28bc41881cf103e 0x73e0e7881f043a 0x207e32c871307fd)))) (q (q (q (w 0x1c2a517c3ed0e0e 0x1dec3374a498182 0x3fc565c6d10cdf 0x892570c2a515bf) (w 0xf6c56b4ae384fa 0x7260ac81c895cb 0x182a0e7c5c3039d 0x16fc11147718ee2)) (q (w 0x16fc1ff4ae787fe 0x1ae43898ae695d3 0x2bae56581028e27 0x9fc53f4aed854e) (w 0x19543c54a7f8bc2 0x193c3c185ee8cab 0x15742e288c495df 0x9443c088cd0be2))) (q (q (w 0x234c51686590c36 0x3a454c85b70e26 0x2f408246599452 0x5ac17386588e27) (w 0x234410e85c9109a 0x234a32cc5c3039e 0x18cc30d88691522 0x1cac0708a1c9453)) (q (w 0x2a6624384cb0fc2 0x2a6430882731509 0x234c51682510406 0x28a446683ab154a) (w 0x230418188ad0406 0x2344426821d0cb2 0x170c0e7851502d6 0x25a0e7c5c70b92))))) (q (q (q (q (w 0x16e42f9421d80f6 0x1abc3c18659842a 0x27e410a464f8c9e 0x1fc24fcc0ff0ce6) (w 0x26742654a298926 0x2b14081499d8802 0x267424987d6945b 0x1e2c35a8658950b)) (q (w 0x26de4db84cc9533 0xf4a552c3ab1339 0x2bc604c809306d6 0x2bce52f827d0fe5) (w 0x2a1e12e80c5150d 0x17ba57ac27d14bd 0x96c2f84af78aba 0x266c3934af98ac6))) (q (q (w 0x298c1ff499b867e 0x2bda113c22715f7 0x124454f4afd8f16 0x17f44ef85a2953f) (w 0x2c06211883295ff 0x1dc602981590ee1 0x235c4628a6b10a5 0x21a453588449607)) (q (w 0x2a5c4714a6b90d6 0x2a3a582c5c31316 0x15740f283ef0b6e 0x230446f87ab14fa) (w 0x1c2c42747ab952e 0x2c0c58287ab109a 0x8523d5c5c514d6 0x27541124a6b9352)))) (q (q (q (w 0x2ac3d54a7d854a 0xdc400b80950152 0xefc19c82c305b6 0x65411e89e712ee) (w 0x21c2e185c5031e 0x5ac21180f7052e 0x121c30582e702b2 0x18241c6830d0b8e)) (q (w 0x8b40ba822f02fa 0x145428981c90ee2 0x214207bc0530582 0x121c07b88d5152e) (w 0x8b4173816b0c12 0x3de28a81cf0ee2 0x8940cac95101fd 0x214446180e10182))) (q (q (w 0x5ac30484b30fca 0x3dc30582730b8e 0x73c28a8771045a 0x1e1435d8af281ef) (w 0x21f412889470d5e 0x249c4698843045e 0x5ac56185c30b8e 0x171c46940f781ee)) (q (w 0x1e4435689470393 0x239407482230d72 0x21f4128816b0606 0x23d431489270c6a) (w 0x144e10180f7039e 0x1c3c2f885b707dd 0x1ad43bd87350f0e 0x3044a382c90d62)))))))) (q (q (q (q (q (q (q (w 0x171c48088d30aba 0x248428988bf0b8a 0x18d443e82510c62 0x73c47a8629124e) (w 0xa9a289cac301ee 0x95c153451595be 0x1ac622e8a868d5f 0x1e0c3c286bb15e9)) (q (w 0x1ae43c8873a8ee3 0x17c42da8a5f09ea 0x14ac164827d0ee2 0x157418188b10fca) (w 0x3c44da46b984a2 0xf6c10182e702d6 0x5ac35c88d50fca 0x171447385c71186))) (q (q (w 0x1724428861b11de 0x1874479861f10da 0x73c07b85130c26 0x1294142860081ef) (w 0x1ae62de84f68a27 0x1dc64be89c10be5 0x1e0e2d883690b55 0x1eae0708adb15a9)) (q (w 0x28342d1497784fe 0xbb42528400941b 0xffc2dd850a950f 0x2b561d78324951f) (w 0xfb256dc5730bf9 0x4344f44adf88ba 0x1dec3ca410b8216 0x2bce298851c821b)))) (q (q (q (w 0x101a50fca1f0e7d 0x12b42034af58962 0x2c16259860c9607 0x2c1e49a899507d9) (w 0x9861308269032d 0x2b161928ac501f9 0xc8a584c48309b5 0x15fc4f44b0b93ba)) (q (w 0x16ec2874b0d8afa 0x2c464a68322961f 0x28ba589c77b0ecd 0x24ca517c3db05da) (w 0x1d3c2874b15894a 0x89c38d85bd0e6a 0xefc272422787fe 0x17d23a7c4750e37))) (q (q (w 0x2c661f88b179382 0x13d239fc77b0e7d 0x4343a54b1b93fa 0x1d363b5874c821b) (w 0xc4c1ed84ed07dd 0xeec25884e2963b 0x12b423584de963f 0x2c8e2ae85f09643)) (q (w 0xfc2592c31d09f9 0x1dac3a04b2793f6 0x1bc658986f08e83 0x2c4e0b582e70a39) (w 0x24d2587cb0f07fd 0x10442054b29946e 0x237c17688b89657 0x12945948b14965b))))) (q (q (q (q (w 0x11c28e4b1581e2 0x17bc4c285a69653 0x2cbe1d78326930b 0x150e2a183cb0b61) (w 0x42a325c64b0009 0x1c6091812500e2 0x102a085c4e70a19 0x1b6436b4b318966)) (q (w 0x2cce1d785a68daf 0x143a59ac3d10135 0xff259bc2ed09ce 0x17842528513146e) (w 0x2ce618b83ee946f 0x2b7a3a5c77b0e95 0xf6c583477b818a 0x2cee4a68324960f))) (q (q (w 0xa8e2ae826d0545 0x195638786550bed 0x144a344c6d90d11 0x9cc30645138bc2) (w 0x1b72387c5b90442 0x1b7616a833f14ae 0x166a025c04b03a1 0xb0418841d18ab2)) (q (w 0x165e2ac85968623 0xc32187c2c1061d 0xafc172430d8582 0xb8e15f82e285cb) (w 0x5e2204c4170811 0x15642cc415982b2 0x155e2ab856e82f3 0x283a0abc15702d1)))) (q (q (q (w 0x153c2b541698ab2 0x15a62a785688ad7 0xb520b9c15102e5 0xae417c42d5856e) (w 0xbf615c82fc85f3 0x58a17dc2b905f5 0x15442c14163829e 0xb4e15b82d28adf)) (q (w 0x16022c1c5510b09 0x154c27445818aa2 0x5960a7816489d3 0x2a1a2c2c527166d) (w 0x3c4571459981c6 0x283e15f8a128b37 0x258a509c5511619 0x1924002414f829e))) (q (q (w 0x190632080048c93 0x28a002c6470009 0x1a640c540a38cca 0x199634d818a8c8f) (w 0x71a0c5c69f0315 0x1b1411c41c78d4a 0x1a6637a833e8473 0xcfa34dc6f7067d)) (q (w 0x1bf419f469f8df6 0xcfe37f833e8d4b 0x10da1b1c70106c5 0x1ce427444378e3e) (w 0x1b163b985c089d3 0x170237ac7770b81 0x1e4434245c18eea 0x8e63c882388d0b)))))) (q (q (q (q (q (w 0x1b1221bc785086d 0x1dac33146c58f0a 0x71e3b581c68cc7 0x19ca1b1c76b06c5) (w 0x1cd434346738e6a 0x28e39a80a28d0f 0x1b92341c6d90d05 0x1df432346d98efa)) (q (w 0x1a663be86988c8f 0x1992320c77f0c81 0x1dfc34d46658efe 0x19763bc865c8d37) (w 0x1a32333c7790ccd 0x1de434a468d8ef2 0x1b963bc86e68d2b 0x1b7a274c77909d1))) (q (q (w 0x1d7400246df8eba 0x62e3ae818a800b 0x197a34fc75d0d3d 0x1ca433d465f8e52) (w 0x1b8639486e08cf7 0x1922373c7290dd1 0x1ca435246498e52 0x1a4636586908d4b)) (q (w 0x198233ec6cb0cf9 0xd2400b46618d96 0xafe15f80168693 0x5a365c89b002d) (w 0xb0400b42b5856a 0xd0e1a180168583 0x5a1a7c34f002d 0x224400b46e99056)))) (q (q (q (w 0x1bee44080168def 0x5a37ec885002d 0x229c00b46ff90ca 0x1c7e45580168e03) (w 0x5a394c89f002d 0x225400b47359112 0x1d7644680168e73 0x5a3b5c849002d)) (q (w 0x541a840178f4a 0x1dce4028350802b 0xd42006c00d06a1 0x205c3b940118022) (w 0x1b2e40a86ca86a3 0x13a215ac8030569 0x1fdc374415582aa 0x1ba640886f689d3))) (q (q (w 0x1bf237bc8070df5 0x1ffc37f46fb9016 0x1bfe41087008dfb 0x1ca2380c8230e3d) (w 0x203439a471f9032 0x1cd640987388e53 0x1daa39cc80f0eb9 0x1e7400b475d8ff6)) (q (w 0x93c12887cc802f 0x4400a88a28ed7 0x1b3a3b9c913001a 0x93c22e82a70c9e) (w 0x3c41104775818a 0x1b0c110477784fa 0x2cca3bec79b0ef3 0xcda3bfc1e50aba))))) (q (q (q (q (w 0x21523c2c3cb0a96 0xa5a3c8c84b05da 0x1e76304860d03ae 0x10041f182ef0c85) (w 0x127435247a587fa 0x15cc42a47ff8946 0xb2445f480390b6 0x80c3bb48059202)) (q (w 0x94412b87b4900f 0x20461dd84da901f 0x9f43ef4813896a 0x80c535897a902b) (w 0x24d240cc27d102f 0x35c206482392e6 0x13dc2da85ee9057 0x292a424c93912b6))) (q (q (w 0xfca432c3df07ba 0x2b741f948818176 0x852444c105110b 0x22364fb89ad1416) (w 0x7be0fb81ef032d 0x28220fbc0db0c85 0xe9c19f48918916 0x12342634895873e)) (q (w 0x1ade10486b69137 0x207448981ef0f59 0x22444cf84c683df 0x88240ec4430916) (w 0x229e06d889f8416 0x22ae221848b098d 0x3fa44dc4431135 0xfb24b1c0b101b2)))) (q (q (q (w 0x1cac4d6897f052a 0x1dca14ac4c70e5a 0x18341c98a09896e 0x16fc1104a4b8c16) (w 0x26b44a783ed14af 0x38407f866d0cd6 0x2c360028668950f 0x2522599c37100fd)) (q (w 0x1bc41934b3785fe 0x2b60568648967b 0x2cfe27385730a15 0x3400880150df9) (w 0x3400887009683 0x1ac04d4b439236 0x1ec049406b80f2 0x2d1e1d384cc968b))) (q (q (w 0x8820fbc0e503ed 0x1a2409d4b4981c2 0x25fc4b84b4b8f36 0x25c639b872b0d86) (w 0x223c452855d09e9 0x13325a6c2b7057a 0x17c448a4b4f889e 0x2c8a5a8c54f0aaa)) (q (w 0x113c4244b538bc2 0x62c3644b558aba 0xb8a148c2330522 0x17ba364c371005a) (w 0x17942f94b578aaa 0x6d40dc85fe96b3 0xaec15b83ea96b7 0x1a643aa856a96bb))))))) (q (q (q (q (q (q (w 0x191c353456b8a9e 0xed434c87028eab 0x2d86181840696bf 0x1b8a5b1c0e10fc1) (w 0xadc01282d30c96 0x1b8e30a8608804b 0x8925b2c6150c19 0x2d5a5b3c1b50366)) (q (w 0x6742fb4b578a9e 0x1594167873c96d3 0x2db61238b5896d7 0x42a586cb0d0191) (w 0x21925b7c1b90366 0x2d741f683f3059e 0x1aae32186aa96e3 0x16c2169c35505a5))) (q (q (w 0x139c27a4b738b0e 0x2dde088813c96eb 0x2de62aa85510bf9 0x145a012c3e90049) (w 0x161c29c8b7b8606 0x159c0ce85f096fb 0x2e0613c82a096ff 0x13f25c1cab50be1)) (q (w 0x9dc1504b858bda 0x6dc5bb4277848e 0x2e1e1d6832696ef 0x2dfe2b38a5916fd) (w 0x26f25b4c1a116d1 0x19cc07f4b898826 0xdc61b882e49717 0x1cf25a0c8751681)))) (q (q (q (w 0xa925c6c35506b2 0x19843824b8f8502 0x1de1ad8077076a 0x88a1adc5e90bfd) (w 0x163430443b581c2 0x1c1600a82c08cc3 0x15a635287570ad1 0x40a3abc7610b01)) (q (w 0x91c5c04b91925a 0x3400887289703 0xcc2394c8dd002a 0x10c3b983c105ae) (w 0x2cdc203840d096e 0x290426648dd860a 0x2e4e1ee83ea9483 0x2e5633786d10541))) (q (q (w 0x4fa5cbcacb0209 0x2b241104b998d0e 0x1832564c94f12fe 0xc9a5cdc6230526) (w 0x182a5cec6710de6 0x2e7e31181f90526 0x18025d0c2cd0645 0x287c27a4ba392fe)) (q (w 0x14e42c38782974b 0x2e9e3118587173e 0x143a5d4c41316c1 0xc0c19b4bab8e92) (w 0x2ebe5238958975b 0x131a518ca3114dd 0x12644934bb186f6 0x161c3044bb38fe2))))) (q (q (q (q (w 0x1d425dbc61b176b 0x286c15047518d86 0x125424586a49437 0x2eee52388a69773) (w 0x2ef608189510449 0x2efe24a848b0df1 0x2d0e48d80151685 0x180a415c2e71055)) (q (w 0x9f43d54bc18f36 0x1b0433980fa8f57 0x2f162ae85a69787 0x131a5e3c38507a5) (w 0xea42664bc9889e 0x7e40f881969797 0x113c2ae873c83f3 0x2f3649c84f48e7b))) (q (q (w 0x1c1617f83050e09 0x243c00a80110e3d 0x2f464a78220979f 0x2adc2644bd38d9a) (w 0xb6c19c4bd58b4e 0x2f5e2f185ee85b7 0x9542b1826d054d 0x27d4172833497b3)) (q (w 0x2b2613f8ac897b7 0x147428b81d302b1 0x2b363378acc97bb 0xae19b802b065d) (w 0x8925efc2e5065d 0x26bc1f64be1929e 0x75c2cb49af898e 0xcc25f1c60d0c12)))) (q (q (q (w 0x17844e84be58086 0x131c4cf85fc93a3 0x2fa6172833097cf 0x4c25f5c58d0355) (w 0x267c4984bed80fa 0x2fbe07087e2933f 0x2e1a5f8c38902f1 0xdfc2654b8780be)) (q (w 0x2e3a5f9c3990642 0x13bc1f54b8f83ba 0x2fd65b782a489df 0x13d25fbc27d0fdd) (w 0x220a5fcc2c70aca 0x9f41104bfb96ba 0x16417e4bfd81c2 0xbe217ec3270642))) (q (q (w 0xb3c49b4bff807e 0x30064ad89ad0aca 0x4fa5d8cbb10999 0x7aa601c0e104fa) (w 0x5bc10f47558eaa 0x5c4111421f84f6 0x1a8434e864903ee 0xdf41bc850a980b)) (q (w 0x15be3ac856e980f 0x132a3acc1e1054d 0x12dc2034c09892e 0x30360d281629817) (w 0xfca571c0e115c5 0x1462607c2d1017e 0x3de2fd851701ee 0x462608c2510be1)))))) (q (q (q (q (q (w 0xeac2614c13814e 0x12141a2847e982b 0x12161d684ca88ff 0x138a60bc3a90991) (w 0x1b143c94c19876e 0x15cc2f08afe9837 0x1e4c4ad8b2295ff 0x307e1c68310983b)) (q (w 0x28362ae85e11419 0x308638c87690b41 0x2cf61d78b3d0efd 0x2c662da85bb1631) (w 0x16dc3a18a0707e1 0x2c6658c85f509ea 0x308e53087990bfd 0x2ca25cfc587173d))) (q (q (w 0x252c1fe4045808a 0x16dc1fe4b298e56 0x2ca659484c6984b 0x293e2f08a4f0f25) (w 0x169a613c94b1269 0x124c5944c298762 0x15d4175850a9857 0x29442db8b28985b)) (q (w 0x18f436d82d4985f 0x29ce53985f68db7 0x1462618c4870c19 0x22020e7c517039e) (w 0xbb420048818592 0x9be13784c69867 0x192a61ac531039d 0xcfc3d280dd01ce)))) (q (q (q (w 0x1a3437c4c378df2 0x18ac2874c3982c6 0x277e4ef85a08c57 0x48a61dc57315b6) (w 0x187c3064c3d820e 0x2cbe02f8b2e8c3f 0x2a3e4a58747151d 0x16ca613cc270cd5)) (q (w 0x4342ff4c3f8796 0x31062438934821b 0xfca621c64d07dd 0x149427b4c458592) (w 0xf845944c4789ce 0x17da624c4450912 0x114c2b08a8912ba 0x2da65b482a69897))) (q (q (w 0x5bc35b4c4d84aa 0x1ade1128221114e 0x105c627c3cb09c5 0x10b421983ec98a3) (w 0x315607483fe98a7 0x102a62bc2030429 0x29c21e8c5981ea 0x176e21e85db0816)) (q (w 0x218c62dc22f1051 0x317e116882898bb 0x221407f4c61908e 0x318e05380f4910b) (w 0x2d72632c67501fd 0x3046304b5d889e 0x315438e867512ca 0x319e44382b90576))))) (q (q (q (q (w 0x3fa634c22d108d 0x171c4414c6b8172 0x1b32637cc6718db 0x9f4152481f903e) (w 0xffc07887da98e3 0x176e2ed8c6e98e7 0x2d74383894b18e5 0x17fa639c2bb0572)) (q (w 0x1e4c3c0829f153a 0x94436289970d9e 0x178415e82bb0406 0x15c461a4a9d84fe) (w 0xaec15c8c54986b 0x31de4fd821498eb 0x136a63cc58f0c1d 0xfd263dc3cb082e))) (q (q (w 0x138263ec0d105be 0x265c5154c7f87a2 0x188445485e104fe 0x80c15e82bb09b6) (w 0x176c4504a2b84a2 0x164c18085168bb7 0x9444cb8a749903 0x29d615e82bb0406)) (q (w 0xad2641c4b50c1d 0xeec642c015001a 0x2c9e5938214990f 0x852644c9ad07d5) (w 0xf146434c8b818a 0x2f7e0158bde990f 0x2282646c7790e39 0xef42714c8f8b86)))) (q (q (q (w 0x324e32b87449923 0x131a64ac4150815 0x9f4070897192e2 0x265c3568214992f) (w 0x2d261018b489933 0xaec5a486c50d75 0x1f6c1478203057a 0x3276309860c9937)) (q (w 0xadc15d80c5164d 0x327e2e388a0964f 0x186c650ca891139 0x21fc4d6872d0c12) (w 0x103c20d838f16ba 0x328e22784b90816 0x1c1c4cb820318c1 0x178415e82bb16ba))) (q (q (w 0x22846318ca31152 0x220c64788a51116 0x2f4c1504ca3993e 0x221a652c25117a7) (w 0x106c5b04ca39946 0x165c26683ab10fe 0x1834308861b113a 0x32822cbc193047a)) (q (w 0x106c43f830f176e 0x165c609840b081e 0x113c3ed89591152 0x1cb4383897f110e) (w 0x22944458b5d135a 0x1cb45e445979106 0x22944458b5d135a 0x165e4418597090e))))))))) (q (q (q (q (q (q (q (q (w 0x2566181853d13e9 0x22842ed8ca30b2d 0x220c6398c8f193e 0x323c452888b193e) (w 0x2d8644c8c868b2f 0x29d444e84411456 0x25ea515c5e1153a 0x221c13e8a6594ca)) (q (w 0xaec15c84b30fb6 0x306c4e64a75890e 0x121c53a88a90bc2 0x29d610182bd0576) (w 0x8b4117884710c6 0x2c543ed4c139052 0x106420f88871106 0x28ac6304c1b914a))) (q (q (w 0x165c60d8c5b10c6 0x228464788a50bb6 0x100e07484028bb7 0x22842ed8c131149) (w 0x100a2edcc8f0b2e 0x2d22201c2bb0572 0x178464d4a2b851e 0x306e0a384e09827)) (q (w 0x31d262dcc631661 0x30462d88871346 0xadc15d85c71106 0x22842cb85db1152) (w 0x31d406089a28bb7 0x106420f88871106 0x211c2ed82b70576 0x228462f88a10b2e)))) (q (q (q (w 0x101c028840a8b2f 0x176e06083ee80a3 0x251a62dc41500a1 0x211c4318c7384a2) (w 0x1c4432b822d045e 0x10644458b5d1052 0x220c2e188a500a2 0x1a1c3604b5d98b6)) (q (w 0x2ff413e813b18b7 0x80c3ed8c7581c2 0x41c4148c69090e 0x165e2cb8c5d16ba) (w 0x2d76027841b0819 0x24ee27a893b0b41 0x2f6a5f8cbf1066d 0xc1c2e385c5008a))) (q (q (w 0x176a634c0070a7a 0x2d322edc2b70576 0x223c295832113ba 0x31ba447c2b70572) (w 0x17c08145978b2e 0x31be24889cc969b 0x2ff22cbc5971141 0x316c1104c878d86)) (q (w 0x80c3624c9b8276 0x32861df84dc993f 0x1ee40a382670259 0x110405580bb108e) (w 0xaec5fd83ef0bb6 0x2d82133c883056e 0xb741fa4b618022 0x328e25984da97f7))))) (q (q (q (q (w 0x2d82642c0111909 0x32125b0c3bb1132 0x72c2d748999132 0x3216120812c8b5f) (w 0x2262653c4ad087d 0x183a654c4ad0962 0x2c9a655c3870712 0x2294593c7b904ba)) (q (w 0x11d6220847508ee 0x218a656c3030a3d 0x22a4452889d153a 0x187431486310c6a) (w 0x26b42e38266995f 0x12cc44384030e2a 0x165c2438c131152 0x220a133c8a51142))) (q (q (w 0x218a23ac47108ea 0x11d426d8a7504ce 0x80c6578c8f114a 0x95454d42679142) (w 0x22841338c6088eb 0x80c13f822084cf 0x2c9a54dc0e914eb 0x2992593c44108d6)) (q (w 0x22a645487db051e 0x121c15d82b9095e 0x226425a88a894cb 0x121c15d82b914ca) (w 0x22a66308ca9110e 0x2292609c0e11785 0x195c10a85c304a2 0x220c06083f10e22)))) (q (q (q (w 0x20a411788630b8e 0x110445082b70576 0x136c62f88470406 0x99e45082671152) (w 0x22841338caf18c1 0x22a61018b2684cf 0x221c1168a65108d 0x22a445248879952)) (q (w 0x170c423843f1106 0x221c2cb822d0b8e 0x223a2cbc8291142 0x21fc443c5c30b8a) (w 0x22645b083b7113a 0x99c1cb88a10b2e 0x2284443889c8b2f 0xf141df887f072e))) (q (q (w 0x319a133c2670b2e 0x99c20f88830832 0x1b0c5e042679142 0x2f745ae851c8b2f) (w 0x180a443c53d0606 0x113c322488f9342 0x2294133888b1133 0x317462f88470b86)) (q (w 0x1f404d426798da 0x402454c3c9114b 0x2f3438a49a195ba 0x2c9e1dc85b094cb) (w 0x1d5644b88010ea9 0x101a400c493098d 0x99c4504897861e 0x2d761e5833884cf)))))) (q (q (q (q (q (w 0xb925b0c2510541 0x2f06197802b06de 0x2faa5e6c0c112c9 0x2fae31083410776) (w 0x1bea62ec9750445 0x232c008800d002a 0x31860e6817898bf 0xce41c780470621)) (q (w 0x10b419f4c67865e 0x161c28f4c8f86c2 0xa2414689e88a3f 0x113c2f08be69953) (w 0x30b62948c2c97cf 0x32be05a80c70c95 0x42653c469194d 0x882658c3b7077e))) (q (q (w 0x252c4a780e912ea 0x243c0068bce9967 0x84c0d285f6921f 0x2f3e4ad89f704b6) (w 0x9c60c6819304e1 0x32d613f84911429 0x24d265bc22d0fe9 0x294265cc6c114c2)) (q (w 0x3fa65dc45704ae 0x2a541fe4b95972a 0x32de65b881a952b 0x17fa65ec5870c15) (w 0x113c4be4cbf948e 0x188c2c389e692fb 0x2c9e2c68b269983 0x5de0bb83070a39)))) (q (q (q (w 0x2d1a07bc58701ed 0xe5c1974b47889a 0x1fe2661c2c305ce 0x13920a9ccb702a6) (w 0xa1415047f9870e 0x11961ab8464996f 0x1f4207bc53701ed 0x8bc3fe47d195c6)) (q (w 0x33162278aa88ffb 0x1ab44a781510fa1 0x20220a8c7f50ffa 0x5460a885c702a6) (w 0x206a0a9c26b08f5 0x1744364415182a2 0x1aa364c13107ea 0x552035c145079a))) (q (q (w 0x18b40a94155857a 0xaf6310881282a7 0x323a3e8c41b12b1 0x149459f47f58a9e) (w 0x1dfe295877e8ffb 0x2faa404c4591801 0x104c46e434d869a 0x206e0cd8b7e9027)) (q (w 0x2cf246ec1e317b1 0xd1c5d349598a56 0x2cf622c8b6a868f 0x1eb259fc3571719) (w 0x228a5b5c83f00de 0x10325bfc83f00ce 0x113419f4b8d814a 0x2dc05644438886))))) (q (q (q (q (w 0x58410b40ad82a2 0x1b6e0a886da816f 0x31725d3c62118fd 0xffa5ecc94f1296) (w 0xbb45f5c3e301ba 0x85c64984f89803 0x13841e5842698bb 0x309c07f4c7f89be)) (q (w 0x323e0748a2e984f 0x16fc2f989c115bd 0x1d543554c938b72 0x1432355c15103d6) (w 0x1d560dc81b514ba 0xeac52ec55d14e5 0x3326176850a998f 0x107426d4ccb89ce))) (q (q (w 0x3741fe4ccd8796 0x11cc0a384e4999f 0x334631b83cb083a 0x157454488490e59) (w 0x1a6c39384aa99a7 0x1c9e17683fe8957 0x13d266ac94d18a9 0x157e2dd82c70abe)) (q (w 0x1b6c19f844907d5 0x88a36dc1510c96 0xfaa66bc0ed0416 0x256c4d6845906be) (w 0x336652c8b2286bf 0x13823fcc7f909bd 0x169266dc3c508ee 0x17ca66ec1b3037e)))) (q (q (q (w 0xc0c5814cdf84aa 0x179c24d85fc99c3 0x38c24e83fc99c7 0x339e37582fa99cb) (w 0x54424d84a113d1 0x33ae36b829e99d3 0x40a4a2c2051289 0xd5c2634ced81c6)) (q (w 0x5440384cef8996 0x284e0a88a1280e3 0x1231ec1510c79 0x544320400582a2) (w 0x21960a888648c83 0x190a325c1510c95 0x544324464382a2 0x1a860a886a08c93))) (q (q (w 0x1a72351c1510d45 0x544323469d82a2 0x19960a886648c8f 0x1e920c5c1510315) (w 0x5445b847a582a2 0x27a60a889e896e3 0x2c32012c1510049 0x5441484b0d82a2)) (q (w 0x7de0a881f68523 0x1ada602c1511809 0x54461b46b782a2 0x32a60a88ca8986f) (w 0x27a20a8c151195d 0x2b645404caf8732 0x5ca56cc2850932 0x192a678c6490d2e))))))) (q (q (q (q (q (q (w 0x2cc09d813d0072 0x4f2059c0c3023a 0x544088813b0072 0x1c840598465016a) (w 0xdf419f86990cfa 0x154426384cb19de 0x1b5439986cd0d0a 0x2ce2998b7a8073)) (q (w 0x180c15088a10071 0x18042f488911262 0x2d656c82850932 0x27a2061c6490d41) (w 0x31b208ecb5f03c2 0x1b3c01c89ad0bb6 0x17a456c80b50542 0x180c49888910c02))) (q (q (w 0x2a0201cc499050a 0x16f428840b58182 0x1e6c36b82a082a3 0xe6142803906fb) (w 0x1196030863d0cb5 0x2dda288c6490d1d 0x192432186a10cee 0x176e0748c268a67)) (q (w 0x5400680110e71 0x192c19f45e991da 0x196e0a182b28c7b 0x15fc1468cbf14bd) (w 0x2e43de467d82de 0x1ce658584f48d0b 0x23b634c872108c1 0x84c10a8023029d)))) (q (q (q (w 0x2b660718c26829f 0x2c2e24784890df1 0x19625bbc1b90b01 0x256c4fb845d018a) (w 0x2dee4ea89288cb3 0x322a636c27d0442 0xb1431e4c8b849e 0xfd40148330997f)) (q (w 0x3a4110402985be 0x92c4f44cf38406 0x33de297851899eb 0x33e637c86e505f5) (w 0x283267dc5e112cd 0x127c5094a0d8ae6 0x27a267ec5ff1262 0x182c48d4cff8ac6))) (q (q (w 0x34060748bd89237 0x1382673c64b19cd 0x295c62a44e188e6 0x340e011816294af) (w 0x3416121824d0d45 0x2832683c9b9053d 0x14444b4a0d8a4a 0x342612a89e8912f)) (q (w 0x2c3e17b80f3161d 0x17ba685c68d0d39 0xb4c686c5e30892 0x343e351876085a7) (w 0x20ea688c57713d1 0x170c48b4d13845e 0x286650c8cf2922f 0x1564139827f1235))))) (q (q (q (q (w 0x2d42e388ca8ab3 0x216412882030ab2 0x245c6898875045a 0x78c4f445599076) (w 0x88404e814e9077 0x2c8c0b88203042a 0x17841288a6d08ea 0x256c3cd86570d86)) (q (w 0x27613f8cfb0f26 0x17fa2acc5d70ab1 0x175e2b985e1183a 0x259a42cca651269) (w 0x1e5c59185a30536 0x1d1c3a6895b0ec6 0x17842b9855d0e92 0x13d44ee832090eb))) (q (q (w 0x245e3968a889197 0x1df248dcb97054d 0x27344b9877d92ea 0x2aaa4eec27f01d2) (w 0x2b6a532c5ef1382 0xe8c2d34a399472 0x344e0608aa8983b 0x345667d89cf053d)) (q (w 0xfba026c04d061d 0x9cc6794d178592 0x346e0578c049a33 0x13d268ec0db01fd) (w 0x2232606c4f9181a 0x30e268fc0c10592 0x11245c94c398ace 0x19043544d218592)))) (q (q (q (w 0x348e0f5805d00b2 0x1372692c1bf0d45 0x1a8c44a4d27879a 0x178c21685ee9a53) (w 0x132c22288949a57 0x39c3254d2d898e 0x92c2f84d2f81ba 0x178456d4d318bca)) (q (w 0x9540f1829e9a67 0x113622684cc9a6b 0x3a401b803515cd 0x34de01f864a95cf) (w 0x1a4a69cc16309f9 0xdfc1904d3b8cca 0x34ec0b94d3d86f6 0xa0c13c86a09a77))) (q (q (w 0xd7e1ed835e84f3 0x14322b5c8ab0ad5 0x25d43bb48ab8b6a 0x2f2a69fc49301e2) (w 0x70c2d24bcb88a6 0x2c3e0b88b0e8b4b 0x35060dd81c30a19 0x169a6a1c3970661)) (q (w 0xb244d541a7834e 0x15662ac89129357 0xffa489c03708c9 0x3516697864b05ee) (w 0x1a7e34f872308c5 0x2d026a3c5670be1 0x17c26a4c46b08ee 0x9fc2ff4d4b8bca)))))) (q (q (q (q (q (w 0x8418b86dc9a9b 0x314c1ff810106fe 0xfb41f7835d126a 0x62c3634d4f87b6) (w 0x38c3eb425f84be 0x9340af82188d8f 0x351e12a8d469aa3 0x354e29c83cb065d)) (q (w 0x265a6a5c2471a95 0x16826aac5550aa6 0xcfa1c0c3790702 0x161c28b45e78bce) (w 0xba416a4d578a5e 0x1c8439186990dbe 0x1be216ac35d08c6 0x17ba231c4590892))) (q (q (w 0x161c67b46df8b72 0x42407580a299ef 0x3b6076889e8147 0xa4a084c1210541) (w 0x15640cb41218ab2 0xa4e2ac8a0e832f 0x99244fc55913cd 0x156413142658ab2)) (q (w 0x9862ac826084c7 0x320d5c5590355 0x1564008400d8ab2 0x562ac80148023) (w 0x7e24f3c5591735 0x15645cf41f98ab2 0x1c162ac8704941f 0x33025cdc5591961)))) (q (q (q (w 0x343ae45598ab2 0x32c613d86a0973f 0x32a44f482870955 0xefc1db8b429953) (w 0x5400887349983 0x14ec28f4d59801a 0x356e4ca87268a3f 0x2e7e00a8011173d)) (q (w 0x3576006801509d1 0x84a6afc2510bed 0x34dc1ff4d618b72 0x9f4078859b01da) (w 0x1a8269bc4ab067e 0x1eca6b1c243049a 0x3044284d6584ae 0x35a617783fe9acf))) (q (q (w 0x35ae251849d1a6d 0x216a6b6c4e709f1 0x35ac3eb4d6f8182 0x35ce2b8860e9ae3) (w 0x30fa6b4c0f31ad1 0x157427e4d758a96 0x35e602b81029aef 0x32a26bdc0e301fd)) (q (w 0x7d40cb4d7d84b6 0x7d62a5818303da 0x18226bfc1470fb1 0xc441c68d81871e) (w 0x10de2f184368623 0x16c24edc1db13b5 0x35726c1c3cb0a96 0x6ec0b94d5d8022))))) (q (q (q (q (w 0x335e66b80ed1b0b 0x192a65fc2cb197d 0x353a6c3c0b1017e 0x17fa6c4c3ef0592) (w 0x167c14f4d8b8af6 0x17c457c82790bfe 0xa7a6c6c5e104a2 0xa7a5bbc5ff16ee)) (q (w 0x190c2314d8f96b6 0x364e0d181649b23 0x2c5a6cac3570641 0x2c5e3bd845d04ba) (w 0x1fba6cbc0bb0f95 0x366e4788d998926 0x1a7a51bca370fad 0x17c4ac4d9d86ba))) (q (q (w 0x30d442a49598592 0x1dca56dcadb0bfa 0x336c1dd8c3588d6 0x336e31084e309be) (w 0x367e1de83c70ee5 0x252c1f780bf1ad5 0x19ac4d68b3d129e 0x17c4b68ced0cda)) (q (w 0x368607482c907b6 0x12d425784770ee5 0x18841e88cdb09ca 0x2b744b24cdb828a) (w 0x368e1ed83ef15bb 0xdec1c18c2118a9 0x35aa610c4ab06fe 0x253c4a58cb3167a)))) (q (q (q (w 0x2e5436686cf017e 0x9f407483db1252 0x35ae3158c54967b 0x2b7a6d2c0f11855) (w 0x1f2c1ed8d9715ba 0x1a7e167869e95bb 0x2b7e1ed8d5b1555 0x353a6adc0f10fdd)) (q (w 0x1b044d6867314c2 0x7941514d4f8d76 0x2ad655a8af68547 0x1de26d3c94b18a9) (w 0x339a3bcc7110b7a 0x252c1128c55007e 0x3a43a2873b0d86 0x36ae35d82209b53))) (q (q (w 0x13dc1f485bd1092 0x2c405f8da91aee 0x2e2a424c0e907b6 0x5c41134d7781d2) (w 0x1d44085422785ee 0x35dc36088a69b5b 0x260c3f24daf8c96 0x308442c4db184fe)) (q (w 0xf6c22c844907d2 0x40a42cc55d01d2 0x1c546a24db395ce 0xbdc0b8862a9b6b) (w 0xbcc4ce462b9a8a 0x2b5a6dbc48f073e 0x5bc2864db9889e 0x158467f45778aee)))))))) (q (q (q (q (q (q (q (w 0x11ac23b801499ff 0x2c6e58d83ea9b77 0x2c6c50385b515f9 0x18aa57ec55d07d6) (w 0x30ac3eb462b89ce 0xfbc00f89a09b7b 0x361c6d782d113fe 0x89c2738459067e)) (q (w 0x17fa4d0c3db01d2 0x17b469c49ff837e 0x5b45f04d3984aa 0x17fc5bb85810d9a) (w 0xfc62a4b7784fe 0x1e543618717044a 0x36a469c8b770f36 0xf6c05880bf1b0e))) (q (q (w 0x3a413f88230942 0x2b9c17d4b778bc2 0x19d44a5810118aa 0xfbc38887070d86) (w 0x208c25083db16ee 0x160217dc0e904fe 0x1e6411285ff037e 0xbec1f48d770d82)) (q (w 0x1a9434686e50ebe 0x178422c8463067e 0x9fc411849b0942 0x159467442fb81d2) (w 0x17bc5b68cdf037e 0x25fc3c582250bfe 0x1c443838a070d86 0x4023afc5e104fe)))) (q (q (q (w 0x260c3f7482395ce 0x8b4114887904fe 0x1eb46d087ee9307 0xf9445d842719b6) (w 0x2b7449288f107ee 0x360c0bd851895cf 0x5ee2a586210b0e 0x13d405f85670d6d)) (q (w 0x1b0c4d6893907de 0xbcc62a871d0e2a 0x3a41ed82271342 0x1c2a5bbc4e70892) (w 0x26845bb82f307d2 0x5ec48387ef04fa 0x8a443c844915ce 0x8b449288f111fa))) (q (q (w 0x1b345fa4be1931a 0x1afc4a786a10e9a 0x2c405f86b70c92 0x2a1c1238255044e) (w 0x241c3f78b3d04fa 0x24944788ae702f6 0x3a4114887917c2 0x26341ed822d11fa)) (q (w 0x5b402c8bbc82f7 0x116423189e90c86 0x32cc37642278892 0xe6c17484a31576) (w 0x2cf41238255044e 0x3a405880bf0fde 0x22ec5fb82c91b46 0x24d42de8c8c844f))))) (q (q (q (q (w 0x3a41ed8c2110b2 0x216622484590aba 0x128c34781631091 0x212605f855d0ffe) (w 0x33b411280350a65 0x19ac3618689054a 0x24d4659871d0d9a 0x2cf412382551092)) (q (w 0x2fc1f48b7710b2 0x112422c80e90162 0x19cc0ef89c88a67 0x91c12a80ff0d46) (w 0x30842518b3d067e 0x3a41ed85330bb6 0x14ce22484590aba 0x2e0c12a8d0b1a71))) (q (q (w 0x256c2ed80bf07d2 0x308449a87151272 0x14cc13a827d04f6 0x116422482270626) (w 0x46c2ae80e907b6 0x1adc673422795ba 0x34d41128c55007e 0x1e0436b86c31296)) (q (w 0x308419e8d2b0f1a 0x25bc57b453381d2 0x32cc38e87810d86 0x361a35bc0e9126a) (w 0x95419f88490c56 0x14cc59e849d0946 0x14ce2ae83db0162 0x14cc5598bd11561)))) (q (q (q (w 0xb3c2ae80e90d6e 0xf6c57e82d10592 0x21e4133822717ee 0x24744c6822d0452) (w 0x23f4133898302f6 0x26546b4417b845a 0x13e2113c3db1556 0x1fba315c3eb0ef2)) (q (w 0x3a41ed844f1856 0x17ba0bdc17b045a 0x2c6c50385b50f16 0x1de62b282cf07d6) (w 0x34f20bdc17b1319 0xfba424c2e919aa 0x40a42cc1010042 0x25be02f81e5159a))) (q (q (w 0x5ea4c1c1df0549 0xbbc588417b8ba6 0x2c4462a49959ad2 0x26546c3833f05d2) (w 0x34e4150499587b6 0x212465986cd0e76 0x361c324833f0d1e 0x11641ed899500b2)) (q (w 0xfa405f80b10892 0x216c58a8532932b 0x110426d83cb0fae 0x212c21180bf08b2) (w 0x121c42e8851132a 0x187451b8860932b 0x214407483db132a 0x99c42e822f108a)))))) (q (q (q (q (q (w 0xd4678499582f6 0x40c1128b671393 0x1b3433586c3054a 0x265449a8cb30e3a) (w 0x2c405f83e916ee 0x8bc42280e904ce 0x36424cac17b10ba 0x4046b4884900ba)) (q (w 0x19d44a58cb3114e 0x2c7438887070d86 0x214c07483db0592 0xa940ef82fa9093) (w 0x1b544d08d3713d2 0x954168894f1296 0x19ac339837f048e 0x1c2c2ed8b951b46))) (q (q (w 0x11244ca884901fe 0x3a413383db08b2 0x214c42e822f108a 0x6140b142fb82f6) (w 0x1a5c112862b02e6 0x192436187410d1e 0x2aac11387110e1a 0x89e1ed82c915be)) (q (w 0x1d7c361894b1ae1 0x1de41f587110e0e 0x1545de462b87b6 0x27a46c38b5d02da) (w 0x91c12a833f10b6 0x2cf424e84a30a66 0x18ac16187d7094a 0xf6c3bc822f108a)))) (q (q (q (w 0x89c42584230a9a 0x99c07480b1017e 0x14ce0bd885d10a2 0xce402380f70621) (w 0xfac1e582c3065e 0x2184383885b0c3a 0x14cc4ee8cb30d6e 0x89c425854d0846)) (q (w 0x99c1ed80b1017e 0x8bc42280e907ee 0x2b5c0bd885110ba 0x214c07483db05f6) (w 0x2e74081422782f6 0x2174113898a85f7 0x9f43eb422782f6 0x8bc42282270a67))) (q (q (w 0x2cea113c17b10ba 0x1714113462b80b2 0x262a113c17b10ba 0x5ec42e8227089e) (w 0x3a411383db1b7a 0x11dc61a417b82f6 0x12bc25a8772844f 0x1d7e1648b1a8d6f)) (q (w 0x984134858f113d 0xa0e1418d8e8ef3 0x1a72424cc650f19 0x164080489f83be) (w 0x2686060817a932b 0x28de13f80e912ad 0x8522cfc59f1821 0xc3250bc0d7142e))))) (q (q (q (q (w 0xefc3b94ab18b26 0x25d64ba82149567 0x2aea566c2ef0c79 0x4340854add8dde) (w 0x28a456c87f08217 0x28a60b58222821b 0x87a56cc49315b1 0x26946af4adf8d86)) (q (w 0x1f62573c45d1916 0x11244f44afd962a 0x6ec1484b1188b2 0x2c5667982230523) (w 0x26b439688010fb1 0x79448d4b1b87da 0x2cee1e284e49237 0x16ca59ec4870bb5))) (q (q (w 0x121c6134b778782 0x2b960608ae4973b 0x96c4a34bd181c6 0xa2c14389f70d46) (w 0xcfc5e689570cda 0x309c07188a10946 0x3045e884590892 0x5ec3f7892301c6)) (q (w 0x2e5e5cb82a097c3 0xa3c4bd84a51971 0x108c6274c2181d2 0x30ae5e08c3e984f) (w 0x30d65e68653128d 0x30d2627c0e915ad 0x30d2632c17b04a2 0x112414584a31afa)))) (q (q (q (w 0x2b5c4ab85db08b2 0x319443187d901c6 0x12fc0bd83db0182 0x19ac4a78806986b) (w 0x3043f880e301fe 0x30d60bd8c3510f6 0xa4265cc27d12ad 0x33cc1118cd584b6)) (q (w 0x281c24886c31532 0x2f441f68b070e22 0x80c22780c101d2 0x5ec1ed8c6510da) (w 0x4344794a99986a 0x2a640bd80c1186a 0x2a6634a8b0a821b 0x4365f0822f0219))) (q (q (w 0x2f8617b82f30c79 0x168261ac1e50549 0x1a7c1f64c658de2 0x27dc4d68c8b07de) (w 0xffc01382d48d3f 0x322c10b83ef07da 0x1b044fb89ad14c2 0x80c1ed82210d76)) (q (w 0x3236646893485ab 0x1fba66dc1dd1405 0x1a7c6d54ad995b2 0xf6c250849b04fe) (w 0xbdc4da469f8406 0x9d46584cdf82e2 0x126c13f82d49963 0x342e120813085ab))))))) (q (q (q (q (q (q (w 0x34de24e84a31b39 0x251a69cc37f1b39 0x3042ed4d3d8cae 0x322c3298bcc9ae3) (w 0x9344a34bcd8406 0x9d413d89f70d46 0x255c56b866d0886 0x251a645c0ff091e)) (q (w 0x34dc6d14d7784b2 0x1a8269bc8a10236 0xa1c14589f71aee 0x116c4ab866d0ffe) (w 0x2f4469b87cb18d6 0x30445085eb0fde 0x68c12f445b81d2 0x43422d85da8347))) (q (q (w 0x30456c817b0182 0x1a7c16a425f82f6 0x36c44c742d581d2 0x18a430988f50bd6) (w 0x2a7a34fc10d04be 0x43412f869f0c26 0x50608881408c27 0x184e0bd86131ae1)) (q (w 0x17ac0bd82d51ae1 0xb5608682671342 0x35c234fc66b01fd 0xb560bd82d50922) (w 0x263e2d08ab70995 0x26860748cb90fe5 0x30413383db1915 0x315254fc0e91ae2)))) (q (q (q (w 0xfbc1f68c531a72 0x1aec36089ad14c2 0x2684306827319e6 0x35c45e68487153e) (w 0xf6c16a82670182 0x184c08685eb02f6 0xb561398956821b 0x26d2309c0f319bd)) (q (w 0x146428b816b05ce 0x11a62348d5c9343 0x32fa54fc2ed0e15 0xa3c6464ab7856e) (w 0x13c41f74ad9894a 0x1c5432b89ad13b2 0xf6c07489350e3a 0x194c08043ef8182))) (q (q (w 0x2b660788ad889e3 0x2f3647e852b1239 0x1c25e8c229107d 0x116a038c12500e6) (w 0x172c47e83ef1b32 0x1ce488883f04be 0x23f212fcbd110b9 0x4437b43ef8b96)) (q (w 0x251a22dc015001a 0x1a2c2e5c9d91b26 0x2f4664f88568def 0x314e1cb81ff0b65) (w 0x10fa645cbc10b65 0x1d3c2344c8d822e 0x327e659866a88d3 0x85265fc5751a21))))) (q (q (q (q (w 0x337e101827f1a0e 0x3382016c02d1665 0x12dc2074b33882e 0x961ae802499c3) (w 0x309a2afc52b0abd 0xaec4324c278c62 0x21961f08ce48577 0x339a43ac52510e9)) (q (w 0xf8c0514ce58572 0x324e22e8c928147 0x33e236ec2b70db9 0x153c67f4ce78572) (w 0xae615c8be099f3 0x32fa5f0c0e11971 0x5bc3aa4cb98aa2 0x32fe0018cd68eab))) (q (q (w 0x1de2669c52b19a5 0xaec36d47798c46 0x332e2938cca8db7 0x1de232cc25d0cb1) (w 0x2cf426d426b84d6 0x335e4d68d168ef3 0x1f9267fc8b70219 0x153467f4d0797c2)) (q (w 0x2f843ef4cff8a46 0xee42c885b09a23 0x170c039885c8b23 0x1d603a836280e7) (w 0xd8e1df83b70019 0x19aa287c7510a1d 0x173c0394d37943a 0x160e687858280e7)))) (q (q (q (w 0x26d2687c4b51831 0x34e60748d6b0b7a 0xec61d889b71869 0xa944dbccb30d99) (w 0x252c3378db29ad7 0x1b343688d77929e 0x15fc2cb821e9afb 0x77c351459784fe)) (q (w 0x25ac07f4d8f83c6 0x3fa06ec3e301ba 0x171c417493d927a 0x364e49680fe9b23) (w 0x367624980e30996 0x368603c80d10261 0x1a820e5c1cb032d 0x1a82122c24504a6))) (q (q (w 0x1be2129c24904b2 0xff43d283e10abe 0x36a61b282e29b47 0xce26d5c2050429) (w 0x3344514daf879a 0x36ce2e388689b63 0x93410c819b054d 0x36fe03989e49b7b)) (q (w 0x337a6e0c27d1431 0x1eda6e1c24d03c6 0x10745fd4d7f9afe 0xc941638acc97f7) (w 0xbbc49f4327864e 0x32d2566c0e700b2 0x8bc4174cb581d2 0x526e3c8691b8b)))))) (q (q (q (q (q (w 0x80c5fe4dc9822a 0x21f411788429b97 0x373e1f083fc9b9b 0x3be32180ef0f49) (w 0x27a2667c3e3199d 0xe240084dd188aa 0x1a8c3ab4dd386ca 0x3fc3298c568eaf)) (q (w 0x3a405c89f89bab 0x252c4ba4dd78406 0x3fc336866b13ee 0x3c4546897a92eb) (w 0x2a343bb4dd9851e 0x34fa3bbc20301e2 0x22ea546c94f1296 0x31d269fc7ad00be))) (q (q (w 0x25204fc20b013e 0x634563407f80fe 0x1a7e5ec869e958f 0x143a192ca2d0649) (w 0x143e4da82230b76 0x143a514ca290a39 0x2ed2287cd390b7e 0xb404a4a2d895e)) (q (w 0x31d60748dd4805b 0x346269cc4a51bb1 0x38c4ba4d198d86 0x30e10480c292eb) (w 0x136a287c0e90a1d 0x376e20e8dd9876e 0x136a069c0a501a5 0x33ca6eec41d077e)))) (q (q (q (w 0x327c6bd4a6b94d6 0x11542664c9f84fa 0x25cc3be8a1488ab 0x20023bec28f01e2) (w 0x25ce54688018e56 0xa9c15081e31961 0x11561d38454942b 0x3ae3d280eb01dd)) (q (w 0x1602077cb791231 0x22520e1c5fd0386 0x17f626584c7088e 0x260a3d2c57319c5) (w 0x28541228b7984f6 0xba46d14d7b8d4a 0x377e01a86429b47 0x37862a88ccb1205))) (q (q (w 0x161434d81bf0add 0x28522b7cde11996 0xfe45144245848a 0x3a463543f985ce) (w 0x2f4057864a8d37 0x2f6428484009453 0x12943be4ccb9296 0xee41e0800c8efb)) (q (w 0x2e8602e8ba08773 0x378607382f70801 0x2b607f80ad0489 0x1002122c1451a4d) (w 0x18b443c4d279b46 0x191c353462d8c4e 0xb2439e4da383d6 0x105c203473d8a56))))) (q (q (q (q (w 0x150428e4de38966 0x94450d4de58606 0x37a62598ba89bcf 0x306a6f5c411080d) (w 0x4cc07f4ded8c6e 0x379e1428de68267 0x3fa519ca3307d9 0x14f428b4def8182)) (q (w 0x1e342cf85fe9be3 0x337c356865712fe 0x167e2f08203042a 0x42a66fc4930fc1) (w 0x17d2085c28d02de 0x31422e8215134a 0x29846c44df384ba 0x36261ed8673140e))) (q (q (w 0x1dee0628c770ef5 0xc3a63bc61717c5 0x1446314df580a2 0x2382653cca70816) (w 0x27940398ca70b86 0x13b46218852994f 0x37de49487f29887 0x101a6fccdbf11c1)) (q (w 0x12c46ec4dfb85fe 0x37f61648b749bb3 0x37ea6ffc0731061 0x30626fdc4b1082e) (w 0x354a60cc4170962 0x243c6ac82bf0e0a 0x105c0088015001a 0x37fe6ff882e9ab3)))) (q (q (q (w 0x3806394807318bd 0x329a648c4b11921 0x3d44de4ca7895a 0x380e00380f4937b) (w 0x2fc082802107e5 0x1cb44d687370cea 0x381e12e8dd69c0b 0x38262c983090a2d)) (q (w 0x382e2b1855d029d 0x76081801d01fd 0xbde0b882f70a1d 0x19bc453801d0c95) (w 0x383636686d1129e 0xd46018c5b0b35 0x2f2458680318062 0x1cac04f801d0206))) (q (q (w 0x124c5468c9f0cd6 0x23c2654c0381d2 0x32cc335872b0206 0x377c081408f81d2) (w 0x19d44538225003a 0xcfc5e587370d86 0x1a74351808f091e 0xa9412a824703ba)) (q (w 0x23e0748c490542 0x40c5e580350c79 0x229c112848f003a 0x253c659866f0e66) (w 0x23c36686d10daa 0x1a72047c0e91892 0x2dc231ecc4d16da 0x303c07f81050066)))))))))) (q (q (q (q (q (q (w 0x355c0298cf68067 0x7740ef8b5e96e3 0x1c245b68d0896bf 0x8bc274470992b6) (w 0x2e8e5d186cc9797 0xe612880390fc1 0x33e2521c3ad1485 0x2a92607c5e50bc6)) (q (w 0x32e42d04aa585da 0x1c9c219856e98b7 0x24e44a5874717f2 0xc94336866b06f6) (w 0x139c280893f0206 0x33d2219c2ed0a4e 0x80c5354bf984b6 0x12e425b8b9e94d7))) (q (q (w 0x33de235835099eb 0x33da6efc10d09d1 0xd746ca4cf788ee 0x12a64cd84a89b2b) (w 0x13cc1fa84410bed 0xbac190499b8586 0x11dc6504e0f980e 0x38461ef83ec9943)) (q (w 0x1c6a709c385061d 0x8b4274471b88e2 0x3856007800b0026 0x1fda70bc2e90801) (w 0x1cf44d347f7845e 0xd6a70cc3ab089e 0x158449b42898512 0x3d4207435b858a)))) (q (q (q (w 0x14345ff850a926f 0x2f5e2228bd697ff 0x27dc49c86b9016d 0x171c37d46b982c2) (w 0x18fe31f8c549c37 0x1f4a70ec4b31655 0x251c356894f17fa 0x171c405820304a2)) (q (w 0x1bf44108e150eba 0x3c00580130fee 0x119c26f47d38b86 0xfa42fb47f7895a) (w 0x20860f282a687d3 0x3856238846706a1 0x228a70fc0350201 0x3c009800b0fa6))) (q (q (w 0x3e20c84068017 0x14860b585210e69 0x17ca007c00f1145 0x12cc00747d38892) (w 0x285412a8cb0801f 0x2c160800e9c43 0xd242e18772801f 0x388e005834f0686)) (q (w 0x228a712c06f0669 0x121c49b4e278b8e 0x32961018ca4926f 0xd3c1a485c90ee5) (w 0x1bea714c00b0686 0x386a715c4151132 0x101c24384c7089e 0xa8436a87331c56))))) (q (q (q (q (w 0xb04714875d04a2 0x388c37f800f0bd2 0xd0c1a783490ee6 0x9f43ee400f8016) (w 0x15c4290400f801e 0xb04501878f13e6 0xa94366897f0016 0x164061452184fe)) (q (w 0x40c00e88a70442 0x24da061c66f148a 0x145a3c7c00b0582 0x27cc2b887350a7e) (w 0x14fe00582c10c06 0x17a2301c0d70185 0x180c206841914e2 0x106c2a68e248c07))) (q (q (w 0x1e64399860308b6 0x77c00b853f0f2a 0x1e3c29081e503c6 0xad4365827f09d2) (w 0xd2416082bf069e 0x3c380800b0686 0x11641ad400f9146 0x2c405f8648856b)) (q (w 0x145c0e9817886b7 0x1b945ff45218a3a 0x180e5e58b408a7f 0x8bc5a04701801e) (w 0xd3c1a487008e6b 0x1c06451800b0686 0x2be412d815f1ac1 0xcd403783d88f1f)))) (q (q (q (w 0x226439a43d9865e 0x116c45184230bd2 0x380437f86fb09d2 0xd0c1a787011c4e) (w 0x246a2f4c00b0692 0x5c37e80c104a2 0xcd402a806f045e 0x1bfc2f487730a9a)) (q (w 0x13a471386fb1c02 0x116c38082c1057e 0x2c1a18349069e 0x5c116875c802f) (w 0x2b7200bc4e91146 0x2e0a274c3ab0e7a 0x256c68b84fd041e 0x13f616489ad1272))) (q (q (w 0x1c0439486cb1bbd 0x2c1a783430692 0x30c200bc0170a56 0x5c30145e984e6) (w 0xd0c1a485c50dd2 0x5e70d800b069e 0x33221a4c0e91549 0x5c45146038ae6)) (q (w 0x1ba625880508d97 0x2ed237fc4ad00a1 0x16dc1ff47018c42 0x1b5c33a80ac8e6b) (w 0x16dc2da875e815b 0x190605786408ebf 0x99c0768cf31619 0x139c6a08bf49237)))))) (q (q (q (q (q (w 0x243c0068016926f 0x12bc1df8b9b002a 0x187426f87f909ca 0x187468740178846) (w 0x11cc23588d318be 0x251a487c42308ee 0x25d231fc3db0c7e 0xc045ef49758182)) (q (w 0x9743bd49f38a7a 0x32fc54c8cce8ef7 0x24e44d583ea9407 0x369c39d49ab935a) (w 0x114c266473b85da 0x24a54cc3a114e3 0x40a1c5c09b0716 0x2a960748a550ca6))) (q (q (w 0x267256ec7350bdd 0x40a5a0c48f0732 0x1640b88b9b9a6e 0x2fd62dc8b229797) (w 0x1d0432b87890426 0x1d162ae8c470e8a 0x101a618c28b19e1 0x40a28bc5170726)) (q (w 0x3201ec059007a 0x2bd265fc47908da 0x12ec2054cc98612 0x2cea25dc341068a) (w 0x29c0944b3b88e2 0x10ec08c4d37814a 0xc1c03283328233 0x10ee1bf8ce680cb)))) (q (q (q (w 0x1aa40738d7903d5 0x6d435086650c92 0x2fea073c2a70542 0x12b4205466588e6) (w 0xeec31884da97f7 0x354e1818d529a83 0x2c5e2dc85bf162d 0x2a021f7c5c307dd)) (q (w 0x9fc6b0c2030172 0xd2c2404d7984ae 0x1bc3d044818682 0x377e24c87d69b4f) (w 0x1c1638282ff0019 0x14841a0838913e5 0xd9c5cf49f39be2 0x10021c3c439070e))) (q (q (w 0x3a44a58d011626 0x31b42dc8a1a9627 0xf1c1de8b9e9be3 0x7660ec80869c03) (w 0x28c2136c26d0d5d 0x1d7c5324a31850a 0x24cc4c08af68ebf 0x95c5184e1b8bc2)) (q (w 0x286c2dc8bd29c47 0x38a62ae880f1c4b 0xc3a715c5791621 0x101c5da8051069a) (w 0x21d43fe45d98bb2 0x200665988009c5b 0x1192717c1d7032d 0x229c081801d186a))))) (q (q (w 0x1a72718c84701c2 0xf145cf453f8a7e 0x12b47004e338776 0x2e7a71ac4df09ca) (w 0x38d42358c9108ee 0x171c4264e35828a 0x2c644e088809c6f 0x1ed44078a9308ba)) (w 0x13b44ac87a11c6a 0x214c2ae85c7109a 0x171442283131316 0x1c73)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(5,163),(6,119860593524869),(7,7932757550916841644097),(8,119860593524871),(10,119860593524883),(11,77078208559968937636864160),(14,18790662149),(18,3431418694817707868166),(20,66498890031625530464845957),(21,8560262142083443769477),(22,515042602433362833698198765704),(24,3468379734761185288199),(25,841883855432596268745663037460),(28,64077754475573353858474037),(30,153936527155207),(34,127558852092039),(37,13825794191),(38,1035941177416278159),(40,122060287959175),(50,70126220870269782511984775),(53,8301940153461960220805),(56,386578382959305066761281567924922548912145),(57,16979255381),(58,578524555094182224912445523076310490021892),(59,277323052425788736680382013444),(63,4219246330294658328979492876386436),(71,309517049934625056153391317009),(78,38388006967746290856239157),(79,423374101181276179),(81,129660504112334830194294803),(86,8782563164869021272275956292304902),(89,1071983720276877513),(90,3136239260595290284082),(91,11363649242107861958661),(97,1042377552306031885563141128214),(105,810733704968315012),(110,51682885140499),(115,3568500366627193245553119710929085336419188740),(117,983027757818548728225922801668),(118,170430141284371),(119,210023767433310),(123,140204444623079),(132,11806335077677747380245),(133,38387896273771601955954735),(134,6235476935654773530689),(135,10404224882845128286229),(138,999920078253432979),(140,121508518387858),(142,1248986025796747394734326425294449235749904430),(144,1148524020670759074),(153,1261060126694170644),(160,389329884951174371177438964367626783047694),(167,6247229765882061438279230744051718),(168,13208364209364596580390),(169,1139543210634780829),(170,218259904036963),(171,1026919682631049348),(172,95668787273862),(177,1315079681447600132),(178,1315106069726666756),(180,1144045712428294318),(185,1324114368627269638),(187,1044962120633229447),(188,1144046262788145326),(189,6235476935654773530676),(197,1806001728584532012),(202,20871036948),(203,102266259734690),(209,307041168638452088749129244700),(211,111225344837124888237309997),(213,633901471333153050184327495884),(224,170427658133519),(225,7748786679091591283086777245089855),(227,128452426897000134244352014),(228,139654687866964),(229,860289795288826018),(231,1121527164670107745),(232,1144045712428351662),(236,131405465116806),(247,1116998822943662096),(250,596747854320938922644857962632),(251,218257487486980),(252,1085473625552068770),(264,227799103071384261606796066828),(270,62870636653085369849487502),(271,1396172513696170031),(275,1117016417478754461),(284,124826092160020613624643610),(290,68010268698602296885616785),(297,14905446626656480772125),(303,16644579380),(304,869298643609600157),(305,851279847053607069),(306,1139514621251829917),(307,67),(309,5172611206156221633643797888123037),(310,37782916774043986845630493),(311,4686022487209388245054),(312,1135012671898681519),(315,1441220604597854239),(316,14905541226988472623148),(321,115464222261428487545389103),(324,210015244632123),(328,311992928795602618697113722910),(329,77379554463061318557016224),(330,38386973864503724162400276),(337,309519165702405851792303161361),(346,114860497212371975625351241),(348,262474421489161483201370275844),(349,32039670540121858879045636),(350,9408924968811891458255),(351,887298196832829572),(352,896305396087570564),(361,7708117872316008457067274237943812),(362,105009065140246),(365,70125667467949770584162437),(369,1026932878649892996),(370,1026937276964839556),(379,57181517570055),(380,12027664488512367419398),(381,3837283095438514372616),(382,6653437518339196800118881595760708),(390,963883583378350214),(391,1035941177416278150),(392,9445881510102470025350),(402,3837283095438648590344),(403,29961965646353279914391515904291907012083186728964),(415,15053020595190753755202),(417,923326993851793540),(419,77077913371520365246292130),(420,4169428084752600719433),(422,77078319244940828349309135),(423,986377388634980484),(424,119860593524899),(429,1824004582758588422),(431,15385147574503235821645),(433,1013429776953188485),(440,1026937276494618756),(446,210560839303228),(448,13577312604388730724423),(451,1004424226965717044),(453,7637744768020833730696),(472,4169401060404111065105),(474,170427658059807),(476,1085487370991116421),(492,39881545947237950569739523907477078185),(500,114852565035843692616187925),(503,2072676),(508,93700311349767708835635250),(509,8412616123095850721344),(513,188022797295683),(516,1013428127551529110),(537,20937876512142583823452369077993127944),(539,126035128804232467466305562),(541,262474119442187531080121769990),(545,123314344747336099095494722),(550,1585320400853270605),(554,1585329197751574557),(557,981897982156275784),(561,119688268305299409180672066),(562,21763099804354644795244548),(564,5192923324204937818043848685060256),(570,14020088513050473668653),(573,9445872508949925167261),(575,1135030266232471708),(576,1135030266232430748),(578,1585320401457192977),(596,2150173131189928875084353894891550),(597,2555846082366163931527589801771038),(605,9371954914522669097110),(624,77379554490085665703985309),(628,37783101282034714451451974),(630,8412616116498780954676),(631,102762716530385040918093906),(632,169876023050248),(638,8458074322377402419127344983253045),(647,468430991934406694),(648,1319590975911280644),(649,14093884498192089227295),(650,292766964349321236),(651,8560329700476840435910),(655,9408924972108949561510),(656,9372026980913873797318),(665,98960409092148),(671,3991983132392807325053002493891056829720805420),(673,77380144857962415681773744),(683,1135037413527748780),(684,5172638443557316751253578446143660),(687,13134590742770001485897),(692,2271899778577775274351287710793772),(693,479138676634410564464328488649847200038956),(695,3992146471252161624255490651304732565120294978),(699,13208377720715449483311),(704,13503521126143398363182),(705,311994441502579288907440308268),(706,13208332683068834390054),(712,77380144830928721678827695),(715,4685936917165254262831),(716,12618144960200697258015),(717,1396163717603049503),(719,314474553079606475709112295444),(722,111225344837124888371527727),(727,77380144857966262831538351),(736,1927607717301207090),(741,11364509455477562056708),(747,38388006967746293205024828),(748,348491517981190417885922833582779950358728),(749,51682885672980),(755,123315119627687931564097602),(756,140754601893951),(766,1010265461698437987236542169117),(769,886403455692537632955101274185),(777,463918595878305799),(780,141295700901952),(783,1148554809076883646),(789,12654934852911363571719),(790,141304224686144),(798,980563370873363782899528638510),(799,391859901523525685),(800,14499438108649581494276),(801,1787965337157812228),(802,563000536660975669),(803,1751958533056086060),(804,1823994134176776196),(805,1842008532686258180),(806,13134568226422340083780),(807,15385147558008749203476),(808,170432825442335),(809,2531609),(810,1535796199658586172),(811,3547445),(812,1878069769794920477),(813,77378373754336014173970577),(814,3252489),(815,3318029),(816,1153061708514443471),(817,3481873),(818,8449622212786611527828),(819,3252501),(823,3449113),(825,3514649),(826,3547417),(829,3318043),(830,572024229797994543),(831,227806659927749087301724176396),(832,3514653),(833,3547421),(834,954848888547090453),(835,3514655),(836,3547423),(838,3252517),(840,3350821),(842,3252519),(844,14352044320389790793794),(845,153937466794013),(846,1783483730447679532),(847,423386196278951956),(848,1819512527466643500),(849,1842030525603495980),(850,14942340130748496445506),(853,2271773491464582780496249394085892),(855,1441220604597764125),(856,562996686222671901),(859,1148554259522642124),(860,126034501659974902866935813),(862,138555176788092),(865,3547447),(866,1878068121400131634),(867,98961885397015),(868,544758907139040309621623595156),(869,80273342496881),(875,3547457),(876,3187015),(877,3791296842547965798876687812898302277837701124),(878,262473514794756239832910438404),(879,1711436585126035507),(880,3318085),(881,1148557009375576286),(882,3252551),(883,3318087),(884,1013428677844263047),(888,3023177),(889,3481929),(890,1945622115810689074),(891,14316060564865128243204),(892,14610298737421724516418),(893,954843394345042004),(894,864771401797632064),(895,1013430327178879111),(896,1148550411634614494),(898,8043748802220925706402),(900,4649875532691232542930499839874992763935662126),(901,47834460635156),(903,11438134387407160565782),(905,153935184723973),(907,3449175),(909,77379554463064067738771616),(911,1080944183911415920),(915,12618036865013211799574),(916,981902380337037398),(921,3514721),(922,1540298698364862486),(924,267426484283635815526437519368),(925,1607841697659240521),(926,126035128889805808591347785),(927,3449189),(928,3481957),(930,37783101291044111051563044),(931,3383655),(933,3449191),(934,3481959),(935,77380587521266241387438240),(936,2941239),(938,13209264929842041069615),(939,277332120402588641210264829996),(940,1441187618913361937),(942,810728206269186100),(943,309517654655852345189689081929),(948,3481969),(949,1134992872366907445),(952,37783433282890147018801172),(953,136354073264332),(954,4612068860133399461917),(955,3468379737512246419487),(956,633893310309008307946192019476),(957,4612068869479248314397),(958,8523538463),(959,111225787599526599590420497),(961,9445818464106941358256),(962,72846082639502610793832584),(967,114859316620751259287593005),(968,8486403092793753395252),(974,1153061707239129274),(978,14093884491596093415511),(981,35736678293512),(1000,9187518998432538239112),(1001,14020088513048997437500),(1006,80273342496798),(1018,15053034108739421585474),(1019,77379554476576516559511712),(1020,9445746396616225054880),(1022,13208440776058035019846),(1023,122407650373614628820762655),(1024,3579091739247999696927),(1025,8855473082259450224692),(1026,9371972920119111884869),(1027,1396163717603172383),(1028,1878069770868924493),(1031,810733703222796349),(1032,77380144799411771899838671),(1033,77078171670978891817230471),(1034,109955995148351),(1035,3210012724991264808980),(1036,3210026235790146920468),(1037,114861087508177387602190381),(1038,572010485097603134),(1039,1445703314645237782),(1040,1441214007528095761),(1041,103374595819432220255485959),(1045,118761684787223),(1053,18777495598732707710884520403124232238),(1060,25568657428),(1068,102769025226775806978719749),(1074,188022595969055),(1082,108505778346419773397311553),(1088,12544240884268099248157),(1090,414377899525849108),(1091,1121523315238314152),(1092,414377899525832712),(1094,15384967400829514850324),(1095,4685968444013859700798),(1096,1720444883154198590),(1098,123314603042287727034376258),(1099,8486502191785355886792),(1100,563003285440045109),(1101,1585320401255964703),(1103,119687825583426245176467500),(1105,136349240836228),(1106,62871706577752443885592712),(1107,20804255763),(1108,72845344589573134576918664),(1109,13208422760010325221414),(1125,267426484283635819374929559620),(1134,563012082002829357),(1142,2150173130585465956269840052797468),(1159,616562149795838891867031715924),(1161,21763284487969263985958916),(1163,1873559573903409225),(1165,767549121592844631576680644612),(1172,175926223011871),(1173,12618036870511105556559),(1174,2892057),(1175,4612122919273994035222),(1176,1720444885033271358),(1177,1720444885033271327),(1178,1540282755446382614),(1179,108210667240147478123126831),(1180,3416421),(1181,279807698323500494243930701892),(1182,423386198426435604),(1183,423386198426435592),(1184,436896997308620808),(1185,1540284404713701407),(1186,1387155418501308469),(1187,169330495422517),(1188,1148536666665377990),(1189,3383639),(1190,2810185),(1191,3383607),(1192,2547993),(1193,154485544861718),(1194,34088417411092),(1195,46733405364246),(1196,37783101282028116576313361),(1197,3416445),(1198,3121505),(1199,4612235516962065334364),(1200,7564052382712138514580),(1201,153937332396051),(1202,18791194644),(1203,14093884496544566927422),(1204,138555176222784),(1205,1265563178176757782),(1206,3468379744109852803089),(1207,4169292959169445543953),(1208,4685909895569302077462),(1209,436899747228819487),(1210,3468379745758248083487),(1211,571992889354346504),(1212,170428463489046),(1213,1396163717401845791),(1214,12544348973408069525524),(1215,3383679),(1216,3137917),(1217,1441214007528112175),(1218,309521886228293921513503588400),(1219,309521886228302930912586989648),(1220,1387141674136125469),(1221,16711122996),(1222,1482876),(1223,34156213174255431157792848),(1224,13208364209916567396422),(1225,977380080823631924),(1226,1261048029314711559),(1227,1860053722890649650),(1228,1711436584052219964),(1229,7707850503865366739109016880250917),(1230,3579091736498750930966),(1231,1589840495839526974),(1232,71939646596699985308696598),(1233,1544781406935744532),(1234,3121461),(1235,1873550777609060432),(1236,2548021),(1237,1032473428561973810413603160100),(1238,3416405),(1239,3579091739247865643028),(1240,1878030185027371028),(1241,3579082728199984545812),(1242,3210102802481169088534),(1243,176477925204030),(1244,2629941),(1245,1724931989905834064),(1246,8523368657784314937478),(1247,1720444885033402462),(1248,3121493),(1249,25692699239112873404039188),(1250,4686022487208448499743),(1251,1720444885033402430),(1252,30830043577577798159638532),(1253,1720444884831944769),(1254,1720444885033271361),(1255,3137857),(1256,38388006967746290789105712),(1257,4686022494354267422768),(1258,2629943),(1259,8117540287063462060180),(1260,169330495365156),(1261,175934679687233),(1262,572025878461734977),(1263,14130714927699797540944),(1264,571992890159792166),(1265,16980574292),(1266,2072660),(1267,9408924967160811716770),(1268,262470492037476332793191841836),(1269,136902621012040),(1270,136904500060260),(1271,7933005284632488460420),(1272,114860497212360430753120276),(1273,42208039780443733308574319003521589446),(1274,8560262140434176327816),(1275,3416373),(1276,270245118055989268),(1277,2793781),(1278,2924885),(1279,14093884496541143916583),(1280,7969952819276588228755),(1281,6937351639313526013236104986640403),(1282,169878909059120),(1283,3514709),(1284,9408956492909435797708),(1285,1531270607113969684),(1286,38388006967746293205024816),(1287,9408924972108614082722),(1288,77380144857964063808397509),(1289,314470321470415540720478142508),(1290,14906410425567597305916),(1291,5571195966426087571476),(1292,391848905870377013),(1293,4612235516959917588540),(1294,227052506890262),(1295,3121509),(1296,1391681012522254396),(1297,136902620119112),(1298,7969952819276588228756),(1299,1445688469291941908),(1300,1842008535035191302),(1301,170432825565215),(1302,9445881516150925041883),(1303,31133234447846165530722324),(1304,4686035995257544867871),(1305,102770058275970783923052564),(1306,2271904730338006202848682145497134),(1307,572004987136647221),(1308,314473646385412919117069566022),(1309,1441221704109391903),(1310,3449161),(1311,31435650392705809278091332),(1312,31435650392705809278091272),(1313,31435650401709160040374280),(1314,3449143),(1315,3137847),(1316,47834460635189),(1317,9445881519998141825214),(1318,136902151143476),(1319,1724948484660625468),(1320,4612235510914550038588),(1321,4612235510914415722556),(1322,169328817643556),(1323,12618969110135272095766),(1324,13134635782615975370788),(1325,175930383802416),(1326,37783101282034714921271356),(1327,170428463489062),(1328,3514711),(1329,2810167),(1330,309521886043794948981476966473),(1331,188572754493532),(1332,3579091739247999860806),(1333,391847256468660244),(1334,1396185707835727910),(1335,1711437685778513980),(1336,1585335794821365837),(1337,4612172460519632535612),(1338,1396185707835727894),(1339,194068164886588),(1340,3579091739246523301948),(1341,136903560536150),(1342,292768063861080086),(1343,572025878327337020),(1344,2398355985748044693524),(1345,562996687028076597),(1346,54405240942865765259182102),(1347,414377899123269652),(1348,1585329197751697481),(1349,193529012559964),(1350,1860039978256965663),(1351,124825649627337670324174870),(1352,572025876515299366),(1353,98966516178965),(1354,3468379744108309430294),(1355,423386198426689574),(1356,1585335794821341257),(1357,1396185709312221237),(1358,4686036006802551218229),(1359,463918596079820820),(1360,99136086640987943144570948),(1361,8117414155484147056661),(1362,391846156487131144),(1363,37783433354950489835978772),(1364,4612100396326377136148),(1365,12544240884268099321929),(1366,4612100396326712680468),(1367,1711436585126035539),(1368,77077839584549018143350918),(1369,9150598490336890831049),(1370,7708197100478707265419444872773700),(1371,262470492295739760873408970758),(1372,34156139369260889183748144),(1373,99136086627470547662479430),(1374,1387155418031472676),(1375,69824693051423),(1376,138555176222772),(1377,139654687866932),(1378,31435023117833409252196360),(1379,12886466733),(1380,1860056471401144342),(1381,2629913),(1382,51682885574663),(1383,92368641007625),(1384,1121502421362663509),(1385,436899746758688776),(1386,99136086640974748803276808),(1387,414377900465373204),(1388,572004987136524319),(1389,63475687685751986537701670216299954228),(1390,940937797626638517488289628182),(1391,1950115267862741039),(1392,292768063860949012),(1393,170428664692767),(1394,414379000178581526),(1395,37782916742518788984291357),(1396,1540278906014556182),(1397,21542125576),(1398,292766964349321224),(1399,1878069772278399068),(1400,4868332964281059952614886513688712),(1401,1121523316177813670),(1402,1013428677844263110),(1403,14020088513050473963612),(1404,14020088513050473570349),(1405,1400667318371532822),(1406,7084121750182459777088),(1407,314474553079800153585719427120),(1408,1121515617717125216),(1409,1013430327178879174),(1410,1153061707440644286),(1411,3468402264857574031380),(1412,42540407589477549259031706479166587036),(1413,119687567288493311217205314),(1414,207993875794555023565875363844),(1415,13209409045030117236743),(1416,2535563671855448907461402672087084),(1417,1860114204955754583),(1418,421971072473048146018559324612163436527638),(1419,4612172453919945285661),(1420,63140865368410444705342629295335899156),(1421,475398294931304449783636688916),(1422,841868142126996347231526092820),(1423,77380144799408473029337248),(1424,77379554476576516559077533),(1425,14020088513050473963580),(1426,881445952805698026144964837385),(1427,77380661380308926490812592),(1428,3579091739247999860758),(1429,1013431976379195542),(1430,8855401035659521876039),(1431,12101573076290862874641),(1432,1148541614534877334),(1433,1040455223679312073),(1434,72846082459336082153635976),(1435,1148536666665377993),(1436,102761830983071316857487369),(1437,77380144799408472895103136),(1438,122601385664532),(1439,15385052987366054699085),(1440,3579060206902843064342),(1441,1144034165945630846),(1442,53199119357155448965939336),(1443,1585329197751640141),(1444,170428463489055),(1445,14130629332913430413334),(1446,153936527015953),(1447,1585335794821406800),(1448,208924121587772),(1449,14020097521898996146236),(1450,1032479775865302696979031826468),(1451,208915598762076),(1452,1711436584052031547),(1453,1720444884831576111),(1454,72846340934460285912645768),(1455,17614096561584327188257083269163917359),(1456,1441220604597878837),(1457,14227767319),(1458,1148557009375445182),(1459,170427591024662),(1460,114859759342597481028878381),(1461,136352931848208),(1462,1711436584052072507),(1463,13208337187768912715823),(1464,1148550411634647175),(1465,77380661380308928101482672),(1466,13134568226422474448964),(1467,77380144848956864352297136),(1468,175929444278319),(1469,170978420686879),(1470,1148550411634532553),(1471,1117003218305491076),(1472,1441221708136063035),(1473,940942028867007175288410374204),(1474,881451090740431394915691765796),(1475,12101532540045925842961),(1476,1040449725718405270),(1477,28789882900),(1478,972895730300788883),(1479,1441187618040832017),(1480,23689609224),(1481,1531274456948449348),(1482,292768064666255380),(1483,292768064666238984),(1484,15827729787694709129230),(1485,27490341011464),(1486,1004350551363862548),(1487,981897982156111924),(1488,12101532542244949114885),(1489,1445725307562344510),(1490,14056905430107817787460),(1491,77077913344508114605703313),(1492,1040453574143418569),(1493,15348159500319019548710),(1494,70126220906306276918108296),(1495,1400689311489990687),(1496,193520556802127),(1497,1144052852139499615),(1498,1153061708514517214),(1499,1148554810352263390),(1500,122408425186410819356295234),(1501,25703202835),(1502,34087410778120),(1503,119688342092277903713206338),(1504,586853704731496090487578239174),(1505,170975534678024),(1506,111225787599528250737033264),(1507,8855446076609772716231),(1508,1585335794821480533),(1509,463910897149198343),(1510,1117024664284897353),(1511,15385147558008279416877),(1512,15385395272484083482706),(1513,292768064666484758),(1514,279807093712985205293581991984),(1515,1711436585126076507),(1516,1860038328989302806),(1517,574473094970082794893887996036),(1518,1044962120431894662),(1519,574473094970082798742581878982),(1520,46733606690847),(1521,9445881515601102094542),(1522,65289669010057028514799751),(1523,4686036005155297280085),(1524,4624924243810295344893577338617988),(1525,188022327394323),(1526,66498484090639526938181777),(1527,14362001431),(1528,5152326322788259254326881546518664),(1529,106397573658627413702680644),(1530,14020088508101865996339),(1531,16643530815),(1532,2535563670948496279326199803977774),(1533,1013430327178879126),(1534,170428664791071),(1535,7261909808262209505806627541467208),(1536,1540287703248609299),(1537,309514329482501465620753932316),(1538,51509735027119074660946957828498800644),(1539,13208337187768711651407),(1540,1585320400517718047),(1541,1148538315999994054),(1542,881501563393400308432514744324),(1543,37783470270965980770877486),(1544,14020088513050138124341),(1545,170976138657800),(1546,12987016787982040137801),(1547,12986944728738600427537),(1548,9445746393866841956512),(1549,77379554490089513994952861),(1550,111225344855152481960271920),(1551,1035950524204638342),(1552,572004987136548895),(1553,1544804499364626494),(1554,1540298698834763798),(1555,9187564039927510933664),(1556,111225344855152483302244369),(1557,348489191426497603892315798599155198771376),(1558,13208377720165357969481),(1559,37782510954696409709248534),(1560,252559717614706628177313185796),(1561,12618036868861838041110),(1562,1441214007528112145),(1563,56826646987983072070380302455825514500),(1564,170159296342097310289177305555532859613188),(1565,314473646385435442613838397520),(1566,10478448742390829391892),(1567,77380144848956865694474416),(1568,1540353673946374166),(1569,59157542396255108758592005536152453140),(1570,12544240884268099248148),(1571,13134590746619634556964),(1572,563003285842878486),(1573,4612194978516762697788),(1574,14020966716625669070893),(1575,414379000178819092),(1576,77380144799411771564171424),(1577,77380144848956861935919185),(1578,188022327492678),(1579,169328817643540),(1580,999917878961651846),(1581,500914421643819640010504582637496452988972),(1582,257522057164172478927826354196),(1583,981901280825409620),(1584,1144046262788145329),(1585,10403111046),(1586,12138466567739165966416),(1587,591805464962424588981524570308),(1588,1121523315305422983),(1589,153935184896022),(1590,292766964483612694),(1591,14093884498192760496193),(1592,175926222913567),(1593,1387177410411634741),(1594,47832782774292),(1595,77078356133924276428062926),(1596,9445881516150320775343),(1597,77380144799411771899830473),(1598,8117540287063193264261),(1599,5192910949640395843681501287448736),(1600,1148545463832142025),(1601,9445881514501254799550),(1602,8117288054694580748349),(1603,238048629899295),(1604,1878051627853299780),(1605,42540184500304882955576795958911484080),(1606,999920078253678749),(1607,3800443658184346378260),(1608,77379554463065167384281233),(1609,4612068857384486019092),(1610,1121518367436087446),(1611,4685909895569302102047),(1612,36875853429412795251048468),(1613,3468267136524163956758),(1614,1148557009912316094),(1615,423386198090965012),(1616,68010268680581851062206621),(1617,77380661308244735987212496),(1618,562985691710398486),(1619,1139534415481471191),(1620,17614218290707897049534109230584676396),(1621,1153061706366836926),(1622,8781695141207319584934),(1623,17614238560735380151456110419145769004),(1624,1819512527936544812),(1625,227055460081726),(1626,14094852773212156780609),(1627,1441221704109490207),(1628,279808000370424893023302664236),(1629,4612235510914549817373),(1630,1153061708514517182),(1631,995412629462950021),(1632,9371959419221405409406),(1633,8560262138227098968133),(1634,4612122914324513988628),(1635,37783101282034714921214012),(1636,1040455223477985487),(1637,15237483539476121313302),(1638,77380144799411771899814089),(1639,188022797295635),(1640,8892344070555641061533),(1641,37783101282034714921213988),(1642,2555893127108827505275501581492254),(1643,15385039467770878173204),(1644,7708197100478707265419444872511524),(1645,38387453479834795660140561),(1646,13577312602188096593959),(1647,954816453692547156),(1648,1148538315932745878),(1649,1720444884026613847),(1650,30830486416546749686530052),(1651,262474119257666047147497807878),(1652,2576128491667288936085707345477676),(1653,1950094376940568624),(1654,153937466613768),(1655,193520556818509),(1656,30830043577577798159613956),(1657,170430141284405),(1658,9408843898519966613556),(1659,1013431426018992285),(1660,309519165997544756919495245870),(1661,14093884498193834369086),(1662,519972560685230346670207241320874834755615),(1663,75264229214905186262777921),(1664,227055460081702),(1665,1315079681447600149),(1666,15089914069593136472110),(1667,1008859098793910325),(1668,20771337592410081520240230993746149422),(1669,8117288054694178029629),(1670,1711436585126027349),(1671,77380661308242536359862432),(1672,900766659550650421),(1673,563000536660934709),(1674,314474553079777614144354091056),(1675,12544240880419607224340),(1676,238057085919285),(1677,421967749342159459622588177011004198264836),(1678,18790645779),(1679,15385039467770274086965),(1680,12544348975607361216585),(1681,2271810634803806764752605657825289),(1682,15089936610131060293671),(1683,484618917284410936155224662267531169546244),(1684,2292174757820739162940200808988716),(1685,1711436585126060123),(1686,1010265462141191375150966882370),(1687,1842020080779714564),(1688,1711436585125765173),(1689,14093884498193834369118),(1690,11806479219254303899693),(1691,6936696433976968110220),(1692,572004986129915935),(1693,32040297616812779986280454),(1694,238049972158517),(1695,136352864796681),(1696,75264524615086170844102863),(1697,7969898772232433369169),(1698,1012738319093439253098075930628),(1699,14020088513049668362285),(1700,8302030241949530955840),(1701,1711436585125814331),(1702,1720444884832075841),(1703,770030744659466993303550083092),(1704,11363649248705133256724),(1705,72846304040972139433107652),(1706,227056332455986),(1707,1148550411634647238),(1708,4564081967666118052877509807964262),(1709,16643710999),(1710,119860593524904),(1711,14020088505352482988085),(1712,292768064666509341),(1713,14905446628856040955950),(1714,756690507694350397),(1715,1008905279020638229),(1716,1540278906820042759),(1717,423386198091218992),(1718,13134550211474074664996),(1719,1080962874132307989),(1720,51682885673013),(1721,1153061707239112815),(1722,77380144848953015792959657),(1723,1896242498112765959),(1724,572025876515299357),(1725,6490650879657268016648745269075997),(1726,176477454909447),(1727,8301899612812734611484),(1728,1153061707239252167),(1729,77380144857960215047700649),(1730,1324114369768120326),(1731,1842018981268070406),(1732,1062184593451192378466970550292),(1733,14093884496544566591535),(1734,67133762608537995128238390456628027445),(1735,15089945617330784911409),(1736,16711483476),(1737,23689609236),(1738,12101532537847171063878),(1739,136349911523349),(1740,136345952182359),(1741,136354475008087),(1742,436896997979709460),(1743,1117016417277452433),(1744,66498779238544706290983045),(1745,33853833920188962826453008),(1746,436899747228958751),(1747,7416401858482093326352),(1748,1026935627428962436),(1749,1387141674538803220),(1750,11474370266987869544486),(1751,70125999545369695016329352),(1752,9150544413602230616196),(1753,136902083248192),(1754,1030089729150913121985339998212),(1755,4169428084752130891798),(1756,4612122914325990129684),(1757,1013431426018943123),(1758,11807303351597028188180),(1759,2072663),(1760,391848905736101919),(1761,4685981937217804017684),(1762,136903426318420),(1763,136903425425472),(1764,8191345273908451582099),(1765,170428664815647),(1766,139654687866944),(1767,1540282755714834454),(1768,17614238568165740544017971682778382365),(1769,1076480171736342663),(1770,32988905783316),(1771,47832782774301),(1772,77379554481080116186833097),(1773,77379554490089514330611913),(1774,77379554490089514330595529),(1775,810717758425391156),(1776,1540287703718486023),(1777,1148541614467653830),(1778,1040449724912836774),(1779,38388007008281436214435871),(1780,9408879932815282184393),(1781,1013431976379195590),(1782,72846082666534654589804701),(1783,153937332576278),(1784,37782916652445147639046166),(1785,37783433354946639397535773),(1786,69521425955105635424600263),(1787,1441291527191535676),(1788,16980574422),(1789,123709488226505),(1790,107598382910852910686052425),(1791,139102583947432),(1792,8302016732799110881332),(1793,10134634629),(1794,194069977014277),(1795,68725315641373),(1796,1148545463832207567),(1797,51177813418727112107920468847133605894),(1798,15090882344062843797510),(1799,886464203882927368394676707396),(1800,1531274456545263635),(1801,1035942826683719814),(1802,1013431426489106595),(1803,12617996332616364138518),(1804,37783101282034715055530057),(1805,38388006967745193223880735),(1806,1148541614467752086),(1807,1261029337617039367),(1808,122113314260296803700711487),(1809,4686035995257544630301),(1810,4612172442925433061398),(1811,117107787350148),(1812,445705566861896850216478818326),(1813,172884213875458018691234231915361341915180),(1814,38388006967746293205090369),(1815,1076465326785659042),(1816,435612942923158280314616003668395709161478),(1817,8892344073304956895284),(1818,633893310161429836368423559220),(1819,136901277941812),(1820,348490520512486807998484023392454757130292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ac25985c50bb1 0x20ac1914e3b9316 0x28f433784ed0206 0xa942e386d1109a) (w 0x1e8402f83130b8a 0x20ae3eb82851c6a 0x26b45c08d2113d1 0x19b436883a5073a)) (q (w 0x13b408180c305f6 0x3842e2884d10a6 0x211c0f081dd0b8e 0x17c189898b10ae) (w 0x1e843eb882b050a 0x216c71d88611c6a 0xe9642283131c72 0x1ed44c5845d1c6d))) (q (q (w 0x21841d2880f14fe 0x211471c885b1c76 0x29341d2c3131316 0xebe1d782fa9057) (w 0x5ec427822f0749 0x214c42b852b104a 0x187407b885b0b8a 0x2f8a1d2c5c7109a)) (q (w 0x12cc20382ff0606 0x27ca5c0c4170c3a 0x14f4211859d09d6 0x38e642585c70606) (w 0x2cc0ba817d17e1 0x167471c885315e6 0x212c181853d0846 0x138a059c84b110e)))) (q (q (q (w 0x6b47174bf18556 0x6b611d85b30b62 0x7c62d481f103a1 0x2b6a717c44f1099) (w 0x130c429872b12fe 0x262c2f0844f1c32 0x12445834adb8756 0x38ee2928b749c73)) (q (w 0x1ff442a4e3d8aba 0x1f5a71fc2e70606 0xf6c2278e419b4a 0xf6c2278da49c87) (w 0x2936526885c9c8b 0x1b6a723c2610565 0x1cf448b46db95ee 0x7c60f885b28e7b))) (q (q (w 0x2e9248bcadb1099 0x14ac5558af70b76 0xc4c42984ed0aba 0x2b6e2b889be9557) (w 0x102a5d2cd930999 0x37d46054e4999ea 0x7661ca81d89beb 0xe5602e80590c85)) (q (w 0xd9419685d105c5 0x2dc418642e387ea 0x1a4c6c2430d9aae 0x2ed2196c2230442) (w 0x15744c24b718c46 0x7942e288530a56 0xedc42d87a11096 0xe5c5cf8e331c02))))) (q (q (q (q (w 0x21142f083670882 0x261642e898b149a 0x21344078a930ee1 0x11044c2846708d6) (w 0x262c52688450bc2 0x21242f9477190ba 0x21344078a9301ae 0x1104233846b0816)) (q (w 0x101a424c98b0bc2 0x213c4248b9f070a 0x21741b383870ee2 0x1dc62698a4d108a) (w 0x1f5c07187350be5 0x281c3c587071296 0x21264c583db07da 0x216c42982a30f41))) (q (q (w 0x110461385c5079a 0x9cc4c5880f09ae 0xe1c3b888610c1a 0x2934422846b09aa) (w 0x157458c44d790ba 0x214c276885b0a56 0x212c3c885c501ee 0x281c3c5884909ae)) (q (w 0x203c54983db07da 0x1104233846b109a 0x218452688451316 0x212642e88510ee2) (w 0x212c13986c712dd 0xedc655885b0f42 0x21245cf8e331c02 0x1354526884506ce)))) (q (q (q (w 0x1356428877110c2 0x384a424c3851291 0x212a1d2c313074a 0x14460583a509ae) (w 0x13544278849173e 0x2144269877110c2 0xe9642e8367070e 0x17bc4c885bf09dd)) (q (w 0x256c3a3870f0442 0x1cb439586c3135a 0x171442984cd0e6e 0xc0c42a85c7109a) (w 0x262c1d28441072e 0x18242b8860d04e6 0x21741c3840b01ae 0x384a269cc0b05ce))) (q (q (w 0x302c26983d3176e 0x12fc1b3838700a2 0x134e42e834b074a 0xe941cb86c71509) (w 0x1a8a26bc2e709ab 0xa945b68c4d03ba 0x1b5c4ad8809067e 0x134c26b884e89df)) (q (w 0x134c26a884e89af 0xb0c64486ba89ab 0x5ac0ac83d9044a 0x31a429e80e90a3a) (w 0xd9c22080f707a6 0x9cc42e83a5097e 0x13bc396415987b6 0xf3c3d084cd0e6e)))))) (q (q (q (q (q (w 0x21543c88be305e6 0x215c42384d502b2 0x21141d28441072e 0x9cc215834b149a) (w 0xe1c306860903ae 0x262c26b84d3109e 0x214c42e8e3710ba 0x13320acc85d0b8a)) (q (w 0x1104236880f14ee 0xfc2848cf0879f 0x3a41128c5516ce 0xfb4058882502f6) (w 0x213442b884707b6 0x1cb44d687370d86 0x1aaa1ecc72b1296 0x35c07f80b116ce))) (q (q (w 0x134e17382f119c2 0x54610f81b302a1 0x54406180e50d55 0x211442b8847114e) (w 0x2154269859d149a 0xf542ce8bb70112 0x213c20d884b07a6 0x18242b88e0507b2)) (q (w 0x1b0c1b384bf0696 0x1cbc39587470cea 0x256c6268b6d054a 0x9cc1e7884d0e5a) (w 0x1cdc36b83870c1a 0x5641cb8441099a 0x211442e898b074a 0x25cc3eb4151949a)))) (q (q (q (w 0xa144cf84c882b3 0xf563eb83cf8932 0xe941cb89c50fad 0x21842f08a4d108a) (w 0x54642e898b02a2 0x11f21ecc415080d 0xd9c25f81510b8e 0x21744c583a50bd6)) (q (w 0x132649589e882a3 0x110424889bb18dd 0x21341ed8e4089a7 0xd9c5cf844108da) (w 0x297442944d5874a 0x203c42d84410ba2 0x186c2f584d508fe 0x293442284d310c2))) (q (q (w 0x54442e83971316 0x1f5a23fc3a5097e 0x211408d88471806 0x12fc23f8481149a) (w 0x21744c585eb074a 0xd2c1ec847c88ff 0xf4e1b383d3178e 0x186c430844107a9)) (q (w 0x11fc427815107a6 0xe5c1c38a4d108a 0x12fc42e898b0bd6 0xd471843d3874a) (w 0x29344228ae30206 0x211413e86750d86 0x1cdc5a743d5949a 0xf5642e898b07aa))))) (q (q (q (q (w 0x1b541ecc733169d 0xf5642e898b07aa 0x142c5ba82cf1971 0x1b3436787471272) (w 0xf5223ec4e70a4a 0x218430d885b0626 0x262c5268845079e 0x35c3eb8e3710ba)) (q (w 0x213c1e9841b0816 0x21741d2815108fe 0x5461cb8441070e 0x31da1c3cae30fad) (w 0x80432d43a58966 0x163425c86e2879f 0x70e0e1860087a7 0xf5624a83990985))) (q (q (w 0x11fe271815109bd 0x29fa240c48d13d1 0x14944c844c3901e 0x25fc4e544d390ea) (w 0x13562f084c70e56 0x1f5c13f849912e1 0x18dc59d44d781ae 0x12b42588b9e89df)) (q (w 0x196e2e3885c8b1b 0x13e45d08bf31871 0x24e4379873716ea 0x149c33686710cea) (w 0xa0468444f989ce 0x1b1e13b82a5054e 0x3022371c14509b9 0x75404347718732)))) (q (q (q (w 0x24e44ad8b8283ab 0x5e60eb81789257 0x26b4429855d1885 0x193468b41d79272) (w 0x24e44d682c90aba 0x1034053812a8c9b 0x1b64381412b971a 0xde40f283b305f2)) (q (w 0x134c61d8aff007e 0x15cc29288750a1a 0xbe62ae85e109ce 0x128413c83610d49) (w 0x26fc2ff85f10be6 0x195c4bf878d19c6 0x19021d9c5e10d5a 0x6a40e544d3817a))) (q (q (w 0x2e43df41a98476 0x14042b741cb909e 0x36406f86428477 0x15be2dd8c5c8a1b) (w 0x20fa320c6cb0e3d 0x28ea29ac5350a62 0x31464946cb95d6 0xf6c3bd40c58d62)) (q (w 0x248c35887ca8db3 0x2382358c8cf10ba 0x10da381c8cf00e6 0x357221bc3dd0892) (w 0x27a238fc46708e2 0xa842fb81b506b2 0xd666268b6d054e 0x2e9a4b7c0b90209))))))) (q (q (q (q (q (q (w 0x6c434e4971828a 0x32470f82248363 0x199e33381f70c86 0x131c2658445195d) (w 0x2a644f4497399de 0x31340b189aa930b 0x88a4cfc95b0592 0x17c24ddc2211b0a)) (q (w 0xa7e12a829f0342 0x26fe23384710ee5 0xf6c0748afb0449 0x29762e18df8938b) (w 0x376253bc4711bb9 0x105c6a94a85882e 0x27654e809c95d7 0x180a28bc3090a2d))) (q (q (w 0x6a40d646038a52 0x31612e80c48353 0x35620d6c5510ead 0xba45a0475786a2) (w 0x26ae16489aa953b 0x1a7a075c40301d5 0x6245af469f81d2 0x2006249880095f7)) (q (w 0xeba136c25704d9 0x3945e543af80be 0x47657d811c95ff 0x349a31ecb570c79) (w 0x18742ec44038806 0xd665ab83588bb3 0x2f4257dc0cd13ad 0x217a58cc5550aa6)))) (q (q (q (w 0x1884516485f8182 0x2c5e58b877a945b 0x6aa3acc2550eb1 0x189460d4a119422) (w 0x2d5e00686409683 0x1d8419f849b0385 0x10b42f941c38bce 0x12cc20345e78bc6)) (q (w 0x144c4e78cb68ec3 0x40c0728d868a27 0xe842264b5f820a 0x192c6c38d1c889b) (w 0x2d7e5af805d00b2 0x113c1ed80e91651 0x2e362f08af69653 0x8824c4c25d1311))) (q (q (w 0x116a119c2350466 0x14211ac3bd078e 0xdf46a6445b8966 0x6ec654437d84fe) (w 0x33cc11183fd06fe 0x80c4a7894b18aa 0x10ec1fe4ba781d2 0x2ed60748c550877)) (q (w 0x20545dbc22f10cd 0x3a4110882d1176 0x141c6118c54978f 0x8b442545078a12) (w 0x2f1e5e382031176 0x2f2e1de84b109b9 0x1fc42e38be111a1 0x2fc25f9c96917a3))))) (q (q (q (q (w 0x2fcc5604bf19092 0xf6c4d187269583 0x268e5f087f08e4f 0x80c5404bf391a2) (w 0x306e0f28a5a9807 0x308e197836d17bd 0x248a61ccca10e09 0xfe42ed4c439582)) (q (w 0x2dca637cd4f0e16 0xf7c55b4b738c46 0x2ade1f983ed07ba 0xa8263bc65b1099) (w 0x22545384c8984ea 0x34b42478489067e 0x6bc1ba855694e3 0x324e3108ccc86eb))) (q (q (w 0x1a844f486e105a5 0x113c63b42d386aa 0x15c42f08d4c8dc3 0xb9c28f851b10c2) (w 0x262c38a879307fe 0x33aa654ca4d108a 0xffc27d871d0bda 0x26ec17481630b7a)) (q (w 0xcfc0c2827b16ce 0x1164678868f0d2e 0x2c405f835b1b0e 0x13b458e83eb1a42) (w 0x2114189884710ae 0x262c42980e9149a 0x1b0c28081859c6e 0x1c7433a803d0e3a)))) (q (q (q (w 0x5ac6548939135a 0x1b0c0c243eb81d2 0x15c42f08d4d0f36 0xb9c28f851b10c2) (w 0x262c1f583ff1ad2 0x26b42808a4d108a 0x3a40b58ca91272 0xfae24889dc830b)) (q (w 0x3a45de89131389 0x147e721898a89f7 0x190c53880351721 0x2f4a489c69d0d46) (w 0x207a58ec2470412 0x5bc0b682a519ca 0x2fc27d891303be 0x2b5c46e848f0162))) (q (q (w 0x23c22783db1652 0x29c2047c0e9163a 0x5b427dc7331c1a 0x77c1528a7d0daa) (w 0x13ec36a416d81d2 0x23c33344fb81d2 0x19d406180ed003a 0x29c439b872f0d86)) (q (w 0xa8434e86a304ae 0x5b40748b1d1a6a 0x211c4c58a4d108a 0x35dc27d408f90ae) (w 0x215c04786cd0da2 0x23e074898b108e 0x3220b6c0e91af9 0x3fc01a8037138a)))))) (q (q (q (q (q (w 0x400180e90206 0x88401f8ae88003 0x19ac4a7894b044a 0x95c0c586690002) (w 0x34d415282a103be 0x60748b1d02da 0x21840bd890f002d 0x14044b385090f22)) (q (w 0x1a740a2869502e6 0x77c40783ff0f42 0xa842dc85bf03ca 0x8941108d35054a) (w 0x253c4a5897f0daa 0x167442b866b0ce6 0x29344228b1d104a 0xbb40b940c99316))) (q (q (w 0x1a7432e869500c2 0x1b6a27dc1e503be 0x5ec1af84630636 0x246c1bf86430b72) (w 0x26b44ad80ed0442 0x1b34367894f1966 0x209442384fb054a 0x7407f8103163a)) (q (w 0x214442b80010192 0x95412b80e9011e 0xc6e4c58a4d108a 0x13ee4a7894b14ad) (w 0x5cc6008a6301d9 0x197434a864300c2 0xa940f281df0d3a 0x211c18d84fb0d9a)))) (q (q (q (w 0x32400e8103163a 0x23c42888570002 0x2934422825501d2 0xd6c71b40619316) (w 0x18453e81df0d42 0x3fc58e884704aa 0x214442b80010192 0x2114074898b011e)) (q (w 0x179c19f4061949a 0x13ec4ad856106fe 0x1b3c7068a1b1966 0x2f4c15085b90d9a) (w 0x211c42b800100c2 0x3a452688451316 0x293429988448003 0x1e6c6a640018002))) (q (q (w 0x8944e286c30a0a 0x9fc07483db0a0e 0xbbc6c38d8880c3 0x70c35287530a5a) (w 0x1b04361835f0f36 0x339a064c5e10d76 0x2bcc654818506be 0x324112816b007e)) (q (w 0x216c2a4884705ce 0x128413f80e907b6 0x18442a89dd0936 0x215c0bd898b0bc2) (w 0x3492064ca4d108a 0x8840e18d4d0412 0x1b0c1af8799053e 0x1c5453086cd0f02))))) (q (q (q (q (w 0xffc27d89c50e3a 0x9fc25080610192 0x442385e113ba 0x21340bd83db1316) (w 0x293442288570b8e 0x3dc42d406181d2 0x32603088610002 0x1a84321835b10b1)) (q (w 0x82410d829f0d3a 0x5bc28186c50416 0x3b64ad89ad02e2 0x3b42dc85330441) (w 0x19d40648855070e 0x1c7438a86d70d86 0xf6c4c5884718aa 0x215c2e3884d02f6))) (q (q (w 0x3260748a4d108a 0x2f04076c17f1ae9 0x108c2e283cb0f0a 0x152431885010f22) (w 0xb9c2e3800110b6 0x5cc07b885482e7 0x2184064800110b6 0x6aa000c82500c2)) (q (w 0x101c2e28061871e 0x209431884190a92 0x262c2f5846b173e 0x1064318858d09b6) (w 0x35d2064c001109e 0x2b1c0a5855703fe 0x29fc430860d0bb2 0x32440788250b8a)))) (q (q (q (w 0x163423f84db0882 0x2934422898b0bd6 0x18c4000884f0832 0xdcc0768b5c8193) (w 0x343408840ed86da 0x30fc350855b0cf6 0x351c0ed8b6704ae 0xa9415088a70276)) (q (w 0x1b5c361868912b6 0x38458e879b0f26 0x1f5c2f08285139a 0x136c24384b310c2) (w 0x21144c5885701da 0x3243188419149a 0x214c2e3884d0a92 0x5ce000884f0b8a))) (q (q (w 0x351c5b3803d0d55 0x8944538b4d003a 0x19d44ad8b1d054a 0x1e4c07086d70d86) (w 0x121c4e687d70f36 0x9fc4c585e10b3a 0x130a0bdca4d108a 0x5ec26d844108ee)) (q (w 0x149c42a80f710c2 0x214c0b9884b1056 0x2934422898b0b8a 0x18c4000884f0832) (w 0x10fa064c8250192 0x2fec37f817398c6 0xf140a88e330b1a 0x442784190192)))))))) (q (q (q (q (q (q (q (w 0x117432a88808193 0x1e8471a87b5101e 0x2134429855d12b2 0x293442285c70b8a) (w 0x216c000884f0832 0x1e820bdc98b0192 0x274471481e51c6a 0x38443080b310aa)) (q (w 0x17144298b8104fa 0x21144c5817b1096 0x44278419149a 0x5ee3eb80c910b6) (w 0x29fa0c2c35b0d41 0x27045c641c388ba 0x82642985e11556 0x362c49884a71621))) (q (q (w 0x256c4bf84751a96 0xb9c55d86ef0dda 0x215c1cb8e011606 0xa142ae85e1108e) (w 0x25643d082090fae 0x213442585c510a6 0x1064064885b0cb6 0x21144c58001109e)) (q (w 0x5ec30e8861149a 0x2c8c0558d0a8437 0x214c295895b03ae 0x1e4c49941d79096) (w 0x121c2c6807d03ae 0x5143eb821b09ba 0x824220845d0f6a 0x171442989590f42)))) (q (q (q (w 0x106452688451096 0x262c2f080c910b6 0x1874430865b109a 0x75e000884f02f6) (w 0x203c0a28dbb09b9 0x3c2c687d71252 0xbfc42982e105b2 0xcdc19c8e3f060a)) (q (w 0x306c3d083cd00de 0x1e6c3ca86d70e96 0x200c412854d1a9a 0x17840eb83130166) (w 0x216c0bd861d10c2 0x442784190192 0x652688451316 0x321a059c36909fd))) (q (q (w 0x2f244af87370b72 0x2d545d540c9889e 0xb9c273852502e2 0x1f4419b816310aa) (w 0x1be4037868b0c86 0x1e8405f80b10d32 0x2a1c46e8497091a 0x213422780c90762)) (q (w 0x153442388570b8e 0x262c2e288530aba 0x9f4000885106a6 0xb6a0b1ca4d108a) (w 0x58c3eb417b80da 0x95424b89e882c7 0x2f545b68bd70aee 0x113c4ad87470546))))) (q (q (q (q (w 0x30a442687650ec6 0x215427385250b8e 0x157442388570606 0x79400088511316) (w 0x75e526884504fa 0x21343da844f04d9 0x53400785c70256 0x1f5c0eb89f500ce)) (q (w 0x15742a6800110a2 0xd4c4c585c510a6 0x7941b58151072e 0x21140b183c30f42) (w 0x95450a4067949a 0x142c2ba8cb90d4a 0x256c3a38bd71a96 0x1dbc3b287630dae))) (q (q (w 0xb9c27385251852 0x1b43e8833510aa 0xd943d081e500ce 0x215c1a981630786) (w 0x21140008851108e 0x214c2ae854d149a 0x3922033c98b0b8a 0x38b4430812b81ea)) (q (w 0x2114173830310aa 0x262c2e28853149a 0x58e003800900ce 0x14945ba83d90e85) (w 0x262c2ae800110a2 0x164c605800c83af 0x75c42a81cf13e6 0xb0c16f8397109a)))) (q (q (q (w 0x1b40b18335066e 0x16742a6800110a2 0x58e03385c510a6 0x145c2038cf50a41) (w 0x75e2ce854d0606 0x218432d8e2f1c35 0x21444c5848719ea 0x30d46d342098002)) (q (w 0x2134172847d0672 0x5442e388dd163a 0x29c06b843f0882 0x1c14007842b0816) (w 0x82420382e7060a 0x1f5c13e81d710aa 0x214c2ae806702c6 0x262c42387fb0b8a))) (q (q (w 0x3e2a68a4d108a 0x5442d9817f0671 0xb94563843f0aae 0x171c2e2860d014e) (w 0x293430d8cf51c92 0x19e2a6898b0bd6 0x113c52684d71089 0x21444c5865b109a)) (q (w 0x121c13741518002 0x113c0a8840b02c7 0x178432d827f109a 0x1fec382806710c2) (w 0x21144c5800110a2 0x1d74007885b149a 0x54425d4067860a 0x75e033800110c2)))))) (q (q (q (q (q (w 0x4ec05581070151 0x9f40708a870d12 0x101454587d70e6e 0x21144c5844f090e) (w 0x2a60008851149a 0x5342d983751a6d 0x258419c806f02fe 0x6a43eb8a871526)) (q (w 0x183405280a704e6 0x113c2e280a90816 0xf040eb861b18ee 0x1fec182875d00ce) (w 0x2144526898b0bd6 0x3c42d854d0002 0x5fc1e08c8a80cf 0x17142038bdb19ea))) (q (q (w 0x2a62a6861b0b8e 0x21343cc87331791 0x178432d8ddf1396 0x214403380a910c2) (w 0x2934422898b0002 0x58a033c00f10b6 0x2934422827f0bc2 0x262c32d884d089e)) (q (w 0x3162054c00110a2 0x19c05480070012 0x341dc817a8153 0x4ec1a2812a8277) (w 0x1c0548861166e 0x3c42d80670012 0x1264137400f8a9a 0x18f4710898280cf)))) (q (q (q (w 0x2c402c83950c92 0x19d44ad80ff0206 0x2a2439b872d0dae 0x2144370898a8153) (w 0xa14033412b8002 0x121c173840680cf 0x225a09dce1909d2 0x218407b861b0cc2)) (q (w 0x4ec42d840b02a2 0x171c42685c510a6 0x4428800f1096 0x1b5c4cf414d9316) (w 0x2fc39b872d0d1e 0x9f45438bc906b6 0xc3c3eb8527005e 0x211442380f710aa))) (q (q (w 0x4ec42d812b149a 0x171c42685c510a6 0x4428800f1096 0x5341c684871316) (w 0x58c26a886082c7 0x4ac52688451316 0x534243800110a2 0x149c49b80c282c7)) (q (w 0x159c42a86d70e8e 0x3dc39b872b0e5e 0x21845e480c904fa 0x103406b81510fae) (w 0x216c0a6848702c6 0x171442688530276 0x215c007884b0b8e 0x262c0008851108e))))) (q (q (q (q (w 0x26ba007ca4d108a 0x19ec1ee8437021e 0x91c12a82791426 0x32ec1378be70e5a) (w 0x43e2f084c714a2 0x562007c00f1049 0x262c2e3884d089e 0x44288a4d108a)) (q (w 0x2ae2007c00f109e 0x40c2fb831f0536 0x1cdc396867512b6 0x1d209dc3ab1512) (w 0x17dc32f86a504aa 0x1b5c056895b1c42 0x2a2439b872d0e62 0x9ec13a8cf90756))) (q (q (w 0x40c02c801d169a 0x113c5018b0c80eb 0x16403a845308ae 0x291407f8103003a) (w 0x211c42b87170cde 0x262c0748c49153a 0x2934422800110a2 0x2a2422986a480eb)) (q (w 0x2b6368872f1c42 0x16422b8beb1619 0x74081813b062e 0x1c5c337807501fe) (w 0x9d413d80ad19f2 0x3a40478a9d1892 0x21444c5884710ae 0x216c52688450002)))) (q (q (q (w 0x213c280884b01ee 0x3c000842507ca 0x1d41f5886080eb 0x4428898b109e) (w 0x73a03aca4d108a 0x1cac29b897f15b6 0x214448b8bc910b6 0x23e4c5884d0002)) (q (w 0xcfa056c72d0899 0x19d4404813b96be 0x215c6a6879b0f26 0x17845268845108e) (w 0x377c047414d9316 0x4428800f082a 0x23e03a884b10c2 0x2a40fb8b790d39))) (q (q (w 0x1cdc36b88dd1c0a 0x2a24396895b16da 0x213404780f710b6 0x215c03a84150256) (w 0x212c007898b108e 0x2934422800110a2 0x4ac39e884c80eb 0x2144007898b082a)) (q (w 0x1b5452d408f8002 0x5345af81b90ce6 0x2a65268845108e 0x2d7a056c8090159) (w 0x2a605487090cda 0x293442283eb1315 0xcfa0a6c00110a2 0x43c24a848b0152))))))) (q (q (q (q (q (q (w 0x213403384ed015a 0x53442784150256 0x262c42388570bc2 0x21140008851001e) (w 0x21544258853149a 0x314c3d0406780ea 0x1cb42ad8b87169e 0x1c344d68a650de6)) (q (w 0x21442f18d2107ba 0x17742ef898b0002 0xbac51f40a9801e 0x2a4412410f8732) (w 0xc644d940a98a4e 0x5361788d871112 0xcfc0a684f916bd 0x13b4056810f0152))) (q (q (w 0x4ac047884d10b6 0x3c4238857082a 0x149c4c5800110a2 0x1d442a884b10a6) (w 0x2a6544823a811f 0x1bb437987470e62 0x30341f1873a815b 0x2b41918ba1072a)) (q (w 0x139c42388570df2 0x44288527021e 0xe842b288ca815b 0x12241f08a688257) (w 0xcfc34880ac829b 0x211c42b810f0256 0x262c0a6852709ce 0x2a72056c00110a2)))) (q (q (q (w 0x1cac054412b81d2 0x2a638c894b0e9a 0xe5452083ab0865 0x1be469780a91802) (w 0xb1c166812b067e 0x211c42b814d015a 0x149c00088511316 0x2b3426083248153)) (q (w 0x2b6697864b072a 0x3fc11d8e211235 0x1b5c36186750e9a 0xc600871d0e32) (w 0x29344228d2f015a 0x1be435284570a4e 0x211c42b8453067e 0x442880a9088a))) (q (q (w 0x1d1c11d40ad9316 0xb3439c86ed0aba 0x211c056805d1742 0x114c222852709ce) (w 0x4428898b0152 0x10943c883e50256 0x2144007808f109e 0x215442588530002)) (q (w 0x19e2e2806700ea 0x264c000851f10a1 0x19c20d884f0626 0x115c2664001801e) (w 0x40c06f8d86801f 0xcfc37c8395020a 0x226c226877112c6 0x333c00e82b880cf))))) (q (q (q (q (w 0x1d6249894301c6 0x2652047c0e30801 0x11cc37140a981ca 0x37e1a58be2815b) (w 0x2172095c4171871 0xe4402640018002 0x5361a88704809b 0x20a8c391009a)) (q (w 0x36c60241598452 0x1bfc374801082c7 0x73e20887f68353 0xe0c4f48d8b0ad1) (w 0x15a20ebc9310bfe 0x2822104c9e903be 0x8bc41e421b8972 0x8ee11580008453))) (q (q (w 0x14f4634830317b9 0x37a136c423045e 0x113c1f6426f896e 0x34406686408537) (w 0xa7e0608cc481a3 0xff46aa81330521 0x33cc12d8e390446 0x113c1018c5701d2)) (q (w 0x195c33a86c307b6 0x25f4383894b0e22 0x20c414c82918182 0x37fc62142a3845e) (w 0x8bc417822f0546 0x3012151c23b0b8e 0x27dc4a7894704b6 0xf7c168866d0cd6)))) (q (q (q (w 0x22146f7828b050e 0x80c0708a8715ae 0x1f54166c44f0182 0x20d441b884105b7) (w 0x17144438839105e 0x99c15185c30b8e 0x25ba151c23b045e 0x20b216fc9890ca6)) (q (w 0x2d72151c22f0546 0xf2c1498c1f008e 0xa4c07b88428527 0x13942e28c23184e) (w 0x210a170c5470796 0x20cc61382e10966 0x8bc580822f0c66 0x8a415185c713d6))) (q (q (w 0xbc60608b0685c3 0x317c1c985c50355 0x1104243854705e2 0x18cc1e584e50872) (w 0x29740748c270846 0x13c44c443178b8e 0x15417887bd0172 0x11dc1b68ac116ba)) (q (w 0x3a418b874f08e2 0x309c24382030a8e 0x18cc1e584e50882 0x30f411f42f18846) (w 0xabc0fc86b50d02 0x16cc12e89890552 0xdcc56087bf0396 0x151c106874f08ee)))))) (q (q (q (q (q (w 0x18cc1e584e50882 0x2f0a0e5c80d0846 0x7e60708a2b00aa 0x23043f183370182) (w 0x72c39485c7071a 0x10e4101854705e2 0x108c31983cb09ca 0xdcc0a641cb984e)) (q (w 0x9b42e38c2303e2 0x10e40e58c190b8a 0x108c1e58c2709ca 0x20cc2a385fb0c66) (w 0x8ec11482a3045e 0xa520e5c9eb05c2 0x2ebc51541f18932 0x20c4148882e847f))) (q (q (w 0x20e416d42a39066 0x210a154c841105e 0x156c6f985e1160a 0x20cc0a38c3f0f66) (w 0x18cc15882ab0552 0x80c420882f0a8e 0x1dec0a387b28553 0xa6441883db0546)) (q (w 0x20da157c203105e 0x210415782a9110e 0x27ac2e18267106a 0x26c20e5c5c50396) (w 0x37bc6dc866d0b7e 0x171c0e542a98182 0x8a40e5c23b045e 0x5bc3aa81c68453)))) (q (q (q (w 0x70614681c10afe 0x71e25b811513dd 0xac60a3847309bd 0xb865158a471265) (w 0x88411981bb0345 0x11c44eb41a38446 0xbc65d880328467 0x120a18bc3730aad)) (q (w 0xbfc2588a851bd6 0x1a1218cc3410696 0x139218dc0011526 0x31ea191c4e30872) (w 0x10741194345895a 0xd7e69889e88467 0x231a0d2c1a50431 0x90c4a243698182))) (q (q (w 0x247c44c88cc870f 0xe46060897c871f 0x1eca1d8c419194d 0x18321dcc82f162e) (w 0x17846f343d9895e 0xfae4d28c1087c7 0x1d7a202ca670801 0x2522212c55d0a56)) (q (w 0xf1c27243098612 0x1d043c58b828857 0x1a8a21bc70d140e 0xfac10a443984aa) (w 0xfae12885bf0b6e 0x14ac16484371a2d 0x2a7437c44378aba 0x3e605780f9072a))))) (q (q (q (q (w 0x3362226c64b14e1 0x11f62ae893912b6 0x3208cc1190251 0x144a094c47708d6) (w 0xe4469447f84a2 0x226414840399132 0x122e0398c430907 0x252c33988231769)) (q (w 0x1ad422c8449129e 0x3044a386450d5a 0x310c12883db01d2 0xfac21b449b80e6) (w 0xfae060855d04a2 0x1fca21bc6cf1bed 0x210c117887d17c2 0x12ee07083ae8973))) (q (q (w 0x225cc4b91585 0x12e40e444c1845a 0x358c65889828973 0x373a261c649142a) (w 0x256c55a44d58912 0xc9a26bc55d1272 0x253c4a586f31406 0xbec3358671058e)) (q (w 0x99c54e8c490206 0x385c61b432781d2 0x3fc4a889ba89d3 0x99c35280f90d2e) (w 0x1640748a9d0406 0x88c66a821481f3 0x3a436086b519e6 0xa446d944ed8406)))) (q (q (q (w 0x170c116887b0002 0x1a8c53880e68523 0x84c5a882a70336 0x256c33987330d9a) (w 0x1aec360894f13ee 0x39e12880bd015e 0x1a8c60887f50be5 0x256c4a58b510e6a)) (q (w 0x19b4335819b091e 0x40c5528aed127e 0x88c6788035007e 0x286413d827501ce) (w 0x80c074826704a2 0x140462180bd015e 0x1fc2073c2911b7e 0x3fc3358a8d1b7e))) (q (q (w 0x94462b44f981d2 0x19b44fb84f909ff 0xa4407480e701fe 0x256c36a8b6881cf) (w 0xa4612a866d0ce6 0x130227cc2751639 0x6ec4e4450381ce 0x140e11785028a0b)) (q (w 0x3ce07982ef0801 0xcd428d8dd3066d 0x142e13e87e08a0f 0x380a1afcaf906bd) (w 0xf9c27e45178012 0x14ac2ae84d70c9a 0x13f62e4823087cf 0x24aa28dc5931905))))))))) (q (q (q (q (q (q (q (q (w 0x8e228fc55d0592 0xe0c0d68a35086a 0x13d42dd8424835b 0x11f211cc7870e7e) (w 0x256c2ae892b1336 0x11f652c8c10886b 0x13d641682c9105d 0xb021e1c3c30671)) (q (w 0xaa094c1291b76 0x3a45f7402b86c6 0xc1c022833486c7 0xc1e6b28840808b) (w 0x13e021804f0a0d 0x209a283c55d1435 0x445ab4307860e 0x2c8411a84e28a43))) (q (q (w 0x11ac2904235828a 0x1482296c4771b76 0x5142154521802a 0x2c8464885208857) (w 0x1b8a299c1450856 0x8e45c64537878e 0xe0419042398aba 0x16363b286ef0736)) (q (w 0x20d22eec3dd0849 0x40a2efc83d0a56 0x3dc25c463d81c2 0x1064435464b84fe) (w 0x14ac11c465590da 0x105445742398592 0x9f454344158842 0x22b420d88c08cb7)))) (q (q (q (w 0x17240004415882a 0xbc622882f08b93 0x21a232ec24f1ac1 0x2ada32fc7d9157e) (w 0x194c05b4661935a 0x1aea329c05d0e26 0x190c4dd83df19ae 0x199e133869503ee)) (q (w 0x2f0a2b7c56f1385 0x7dc3338a7500b2 0x199e060820304ce 0x2a02329c0bd0ca5) (w 0x2f467846698486 0x9fc5e98a8101b6 0x3252342c20304ce 0x654515468b890e))) (q (q (w 0x126c436469181c2 0x1a5646188d511d6 0x21ac34bc8991181 0x170c2e48c4301ce) (w 0x39e2e485010d2a 0x14f41178c6917b9 0x1c17280448d33 0x1160be851c800f)) (q (w 0x17142e3800717ba 0x26f407346db8a7a 0x2f7436d8bdb0012 0x171c00383130d32) (w 0x39a003c53d0b8a 0xd469d40e78626 0x19d44bc81010376 0x96c125871d0d86))))) (q (q (q (q (w 0xf6c31f83ff136a 0x23ac46180e90182 0x20ba34cc20311aa 0xa8a36dc29901ce) (w 0x1b6c43482a3845e 0x170c62186990906 0x14042e482e70606 0x2264151886a8db7)) (q (w 0x1a6436d86e19182 0x1c17383031886 0x170c2e485010b8e 0x1a6637088d4800f) (w 0x1b6e2e18c430b92 0x310c2e482990545 0x140c11842a38b86 0x83428082a30d2a))) (q (q (w 0x8c618986db0b92 0x1af2151c22f0fa9 0x5f43e846958b86 0x1c2e380e71bca) (w 0x1bc1e14007845e 0x221c2e3823081cf 0x2bf425c4007800e 0x5f643485c31582)) (q (w 0x18742ed85e912a9 0x1c07480c102fa 0x5f643585c910d2 0xf6c2aa85531931) (w 0x8c610180c10936 0xc4c2808dc10fc2 0x170c56085c904a2 0x1b3c49487e28787)))) (q (q (q (w 0xf0c460894713ee 0x2b042e4817d04a2 0xfe4589417d8b86 0x18fc4a386ad129e) (w 0x171c0be43c38406 0x2f6c022888682fb 0x1714599802b0b8e 0x1c29e817d0606)) (q (w 0x31840bc82b2808b 0xf6c31f89a10482 0x14820bcc0e90406 0x5e4417417d877e) (w 0x2b042e482af1062 0x16742e3826d0b86 0xc0417383130452 0x18d41178c6917ba))) (q (q (w 0x5e629e8007008a 0x16740a3852d002d 0x20c21fcc3130452 0x97435ec82f0c7e) (w 0x9b42e18ac10b92 0x31a45ee82e70b8e 0x14f40038045045e 0xc040bc83f90f66)) (q (w 0x1141178c6917ba 0x20ba003c53d000e 0x108421188c30a06 0x8bc4364045800e) (w 0x120c41983c304a2 0x310c211853d008a 0x1a642e485c3000e 0x106c21084230b92)))))) (q (q (q (q (q (w 0x1e2e180071886 0x4141f9831d0999 0x170c16f8ac0808b 0x297a0bcc5c90406) (w 0x44c0c3823719e2 0x3940fb81230cee 0x97405c826701c2 0x1ad434086ad129e)) (q (w 0x25e2089c2031312 0x8408982230a0a 0x1dec1f983dd07be 0x2e4133850108ba) (w 0x1ad450386ad129e 0x44e2e482031312 0x5e40898b6301fd 0x262435a86730172))) (q (q (w 0x172410185c31582 0x170c4d141138b8e 0x1a542e1887b0b92 0x48e2e385c311a2) (w 0x1f620bccd93169d 0x19d4439826700ce 0x311438889ad0e5a 0x304003889910ce)) (q (w 0x171443785c9089e 0x8de09185c91132 0x1e3423e426d9b66 0x84c35986570e82) (w 0x2bc1ca42df84a2 0x2ff43f043c38206 0x1b344a785c90406 0x171c28585c916c2)))) (q (q (q (w 0x8de091823704da 0x8bc3ea80e11109 0x1724060844f0592 0x171c6e289ed0246) (w 0x8dc2e2800713d6 0x9b600389ea846f 0xf1407085df05f5 0x13943ea8acf072e)) (q (w 0x20d416484770856 0xfe46648d5c87f3 0x18d420c81471642 0x8bc13688330f66) (w 0x171c6e2426d8b8a 0x6b46a6426d84da 0x273422c82831a8e 0x12e41f985e1035b))) (q (q (w 0x3dc503878d0c96 0x1ad432b86cf0f26 0x251c68f87c90d5a 0x1ef418d83eb0592) (w 0x1f1c3e182510b8e 0x99c28087bb0f6e 0x17240038203041a 0xfe613f8ca48507)) (q (w 0x352426f8abf1afd 0x102c06b83f910d2 0x347c3c944219992 0x1f843ef82511396) (w 0x121c17087d90fce 0x172431885e10842 0x10861418419000e 0x19b422c84490275))))) (q (q (q (q (w 0x15741f382390b1a 0x21a443b83fb0a56 0x99c433887310de 0xf9e13f8a828277) (w 0xf9c46285071199 0x108409d825104fe 0x170c56080070bc2 0x1dfa09dc26d0b92)) (q (w 0x231446687a90ed2 0xa8405a86d3115a 0x14ac25d43e784a2 0x21dc3ec87a30592) (w 0xf9c433886f10d2 0x14b4306853304e6 0x1874259830901ee 0x1724101813b0972))) (q (q (w 0x9b41418419000e 0x4ee2e385c31582 0xfac141c5c71185 0x170c56085c911de) (w 0xc2643680071162 0x1b3c3c9878d0359 0x347c35686571552 0x171c46180c1128e)) (q (w 0x178413f83090b3a 0x80c13385010972 0x239c47580071162 0x2b042e4886d04a2) (w 0x3dc47741ad8b86 0x239c00388b107d6 0xa0c2e18ac10b92 0x9b409d886d035a)))) (q (q (q (w 0x44e08982370b8a 0x4ee2f0827f1435 0x9fc6a689cf16c1 0x9f465241ad8bc2) (w 0x172411bc3630fc6 0x9b608985c311c6 0x9b4184ca7b10d5 0x39434241138226)) (q (w 0x2a4413f8bd3037e 0x6b61018251035a 0x17c4136c9a518ad 0x15ec4ef8d8a86c7) (w 0xfc50e43e7851a 0x16408183250cd6 0x6e435043eb81ca 0x1e3c69885a10b4e))) (q (q (w 0x1afc4fb895b0ed2 0x40a210c55d0d76 0x3e4193447d872a 0x3a462482030ca6) (w 0x44c281883881f3 0x2a2426b872c864f 0x120e2958453058e 0x1724280832701f1)) (q (w 0x120c1d5852b0226 0x944117887281f3 0xf467843278b92 0x2bc36186750446) (w 0xc9c5a883630f1a 0x14042aa81891072 0x3a42e1820304ce 0x24aa0c4c1130b92))))))) (q (q (q (q (q (q (w 0x26ec35d8421063a 0x16426986490d26 0x1574133810301fe 0xc7610186530a56) (w 0xb1c2db85e3174d 0x256c495878f1646 0x99c336866b13ee 0xc72163c52b0aba)) (q (w 0x3a416380ff015e 0x88c0dd8d3a858f 0x255407f866b129e 0xe1018003015e) (w 0x1cd42af839b06bd 0x33c41778d6907d6 0x88c20181bb1a56 0x256c4a7894b19e6))) (q (q (w 0x99c336866b1272 0x194c295855d01d2 0x24e4592431d8406 0x1a4c4dd86bb0842) (w 0x16410784d30c92 0xc18e810301fe 0x624163825b0496 0x1404295865301f2)) (q (w 0x44c074820304ce 0x2f1a07cc55d0b92 0x22b4060896512a2 0x44c00385c90b8e) (w 0x1c07c882d01f2 0x20bc0608c6e81f3 0x20d441c85310b8e 0x3a42e4820304ce)))) (q (q (q (w 0x171c46241898226 0x3a42e48dd50182 0x8bc43742c78226 0x6242e282c704a2) (w 0x1f8207cc0f90b92 0xb1e12881899b82 0x137c3fc84af0a41 0x3e4560431d8856)) (q (w 0x2ce41ff40f98b86 0x19d438a8a070202 0xf6c37a86c50b82 0x154c2e388c90182) (w 0x44c2e480e90406 0x1f7c56c88ac864f 0x1b0454d87d886bf 0x99c0608d8915b2))) (q (q (w 0x21a21f5c0e90406 0xfae1f587e108fe 0xd7c2f083271b8a 0x12e42e38203000e) (w 0xffe2e481130246 0xfac1ff8ad90545 0x80c2e3835f064e 0x17842e48113000e)) (q (w 0x3de07b81230972 0x251c128822f10ed 0x3046c4883d0d6a 0x3dc48685c7119a) (w 0x3e408980e904ce 0x288a07bc5c90246 0x9443258a6b0182 0x3dc11488b910ce))))) (q (q (q (q (w 0x1c08980f90246 0x14c0c140078b92 0x319c5e0832b0622 0x56c0ed8d83187e) (w 0x27dc3668213053a 0x201c13e86bb129e 0x3de1e583f70406 0x1f8207cc27314d5)) (q (w 0x170c560825101ee 0x22b443484230b8a 0x8b400085c7000e 0x3de2ce82290c3a) (w 0x8c411185090219 0x18fc356894f1aaa 0x3a41018251128e 0x4361ed80731886))) (q (q (w 0xd346a48b9d09b5 0x1edc21185c50796 0xf6c3bd810d10ce 0x3dc06080731886) (w 0x80c2ce822901d2 0x3de30e822d0002 0x2403781ff00fd 0x3d40a58ac7010e)) (q (w 0x183422d8b311a92 0x18241a680ed0b1e 0x17141e58c5109b6 0x21ac43386550966) (w 0x1674114861d097e 0x30fc56383168013 0x1834139829d03b6 0x412885eb09b6)))) (q (q (q (w 0xf2c30e85c5045a 0x2ff43f1407f8846 0x17142ec41138966 0x44c03f88af0832) (w 0x1ab44fb894f0d9e 0x17ac0048251128e 0x3dc101859d0452 0x285a03fc22d0002)) (q (w 0x1834598831b04e6 0xc1463d834d0252 0x202c25985c5080e 0x9444608415115a) (w 0x170c560800900fe 0x42e3820301ee 0x2eda004c61d045a 0x22b420c88af021a))) (q (q (w 0x1fe11680010b8e 0x12cc2038d8117c5 0x8bc433810d115e 0x171c00388ad00fe) (w 0x2430e822d0002 0x87c0b1870e81ef 0x1794356894f0226 0xd8c4a3815f02c2)) (q (w 0x944292855d05be 0x21ac46b88df0182 0x80c46d88d91182 0x2e04133810d0227) (w 0x171c004822f0b8a 0x18741168001000e 0x62407b85c31582 0x170c560811304a2)))))) (q (q (q (q (q (w 0x8bc2e28b8104ce 0x171c11680010012 0x62630e80f7000e 0x14b2109c0c11ba9) (w 0x108c30e80171a1e 0xa2c2518b10802f 0x35fc2ed895515ae 0x84c12d824b002e)) (q (w 0x3041ed877b0f6e 0x624434887301d2 0x171c00382030226 0x1714117822d0002) (w 0x187413380091702 0x2607b85c31582 0x205465285cd1581 0x22b411680e90002))) (q (q (w 0x3de004854d19fe 0x44e259861d0c19 0x6262038d81112d 0x1f7c0708ca50245) (w 0x22bc08982730982 0x3de004854d01ee 0x2c22089c4b30311 0x2f8c30483410712)) (q (w 0x3dc5db421381be 0x2eda004c0090a9a 0x22fc00388b5013a 0x3de45c84c10012) (w 0x1f12118c98116a5 0x27413f880f1ac2 0x21a2151c001000e 0x17cc437845d0ba2)))) (q (q (q (w 0x9743c9895b16a6 0xa8c43887b71a66 0x178411780070002 0xa8e243822d1582) (w 0x1ebc4c489b91041 0x72216fc25700de 0x8b4000820315ce 0xc5e117887d0aba)) (q (w 0x17440f2877511a5 0x10da18dc3cd0f5e 0xce416e88d30cb2 0x410182df0636) (w 0x95c18b8901045a 0x24151887d0f9e 0x3dc211822f0a9a 0x35e426040f79582))) (q (q (w 0x3dc43b89210f92 0x3de5608009045e 0x1302151c9290fd9 0x1e6c36b82a304a2) (w 0x21dc4908487139a 0xa8e56080090452 0x34c41c0816105a5 0x311c0858c3b1c76)) (q (w 0x15cc133855d0ffa 0x1da43ca874b1272 0x256c2f08af90f2e 0x1f62169cd330f26) (w 0x34cc3cd86c31456 0x1c438800910fa 0xa8c2438ac1045e 0xb4e29282d285bb))))) (q (q (q (q (w 0x273216ec2dd0981 0xfa410a42318462 0xb7e4fb895b1256 0x2c4465c83811321) (w 0x17dc6a58d0d08b2 0x1e3218bc5250aba 0x1d9410f83171a7a 0x99c16f86bb0e92)) (q (w 0x149448c855d0406 0x1c485874502be 0x8c40e4831b84a2 0x2ff43f9423184a2) (w 0x251c4d48203064f 0x24021afc0090657 0xb7426082310b8a 0x242438ac10546))) (q (q (w 0x30433288c68713 0x9fc2cf88f70156 0x9441188389013a 0x2400382dd0982) (w 0xa8c07b8ac1090e 0x22d404e84c081ef 0x2407b88bf000e 0x3dc5db82a31582)) (q (w 0x5fc2a140f78b86 0xe341c98bdf0f0a 0xa4a118c3cb0682 0x3b461183510e0a) (w 0x8c41e584e50646 0x6342ab8c3e8527 0x2f7c0d58169039a 0xd7c46942a38796)))) (q (q (q (w 0x170c56082510276 0x4ee11680010012 0x35fc0608c131455 0x46c09d887d10d2) (w 0x7d407380550296 0x30fc0ab855b06de 0x74c0c681910326 0x8b40008169039a)) (q (w 0x1714151817b0526 0x18c42ce82290b86 0x108c2a480070012 0x2d72073c0f70796) (w 0xf2c2d88a1102fe 0x7340738c2a8277 0x8c42e2813b03a2 0x108c3188549000e))) (q (q (w 0x2407b85c30796 0xb843ef40e78b8e 0x8b400085c317a2 0x219c00488bf090e) (w 0x39c07b859d0452 0x4086886681cf 0x3de456822d045e 0x168c373819b04f1)) (q (w 0x1da45ff8cfb188e 0x1e24603897f0e7e 0x2e344c387810f0e 0x15742b9887509ce) (w 0x118a09dc5e10a4a 0xbe41bf8bff0dca 0x15cc292813b08b2 0x22e456088751c5a)))))))) (q (q (q (q (q (w 0x18d4318862910ce 0x139c45b887f097e 0x306a09dc007116a 0x1f7c3d38bfd13aa) (w 0x80c32e87bb046a 0x130445780e704fe 0x1fc00488bf0276 0x22b407b8bb71172)) (q (w 0xd041dd806082af 0x15242e18407112e 0x3dc457813b02ae 0x2445f80e7000e) (w 0x18627588ad00fe 0x171c03085c51165 0x1fe08684c080c3 0x3de004822f10fa))) (q (q (w 0x2b041288a05128d 0x239411683b10002 0x7942e388d301ee 0x24841e68cc10f5e) (w 0x108c2a68b5d0672 0x24030822f10fa 0x33041948b0281ef 0x1ab44a78326821b)) (q (w 0xec45608251128e 0x4101822f10fa 0xc6c560413b845a 0xdb448084db0c52) (w 0x248409d8b4305b2 0x8b4000822f10fa 0xa8a09dc423021a 0x170c2e28c7b01da)))) (q (q (q (w 0xcdc17f813b0c62 0x108c2a68007021a 0x1fc472410d91a6 0x39c469810d00ff) (w 0x24030822f10fa 0x2ff207bc5c701ee 0x80c3f980fb12a2 0x102c00080d70182)) (q (w 0x108c073807f045a 0x8bc43e80f700aa 0x240e4800900c2 0x256c5fa82de80ff) (w 0x330c2d040f78aba 0x15cc71685251c76 0x2c8c3c3873f0fd2 0x32dc3b285e10aba))) (q (q (w 0x1fb2086c2510d9e 0x43412886cf196e 0x436003854d0846 0xf2c15180ed09b5) (w 0x108c2a680070c62 0x17c42798a0a81db 0x26b44ad8219042a 0x1784060810d13ee)) (q (w 0x273c67d410d84a2 0x1f9c09dc285196e 0x3b408688f711f6 0x2b0412880070b8a) (w 0x1fc03080e70012 0x1e6c67d410d8b86 0x55e515828f0d86 0x2b0443b81698fb2))))) (q (q (q (w 0x8bc00388710b86 0x5ec2e280ec82f7 0x39c004810d0b86 0x436260807f00c2) (w 0x1714076809d1199 0x1c463822f10d2 0x8b400085c31582 0x1840738009021a)) (q (w 0x94453f400980fe 0x262e3800880ff 0x223a073c0070fd1 0x9fc2b985971a52) (w 0x4366d68a6c81db 0x137c1df84ad1ab9 0x5ee60c841709ca 0x8a441b81570001))) (q (q (w 0x210c41f80070456 0xefc27187d50966 0x30640bd84691082 0xab4155882d082e) (w 0x4115883e82ff 0x210c67d87930cb2 0xf2c41b883d01be 0xc8c2568b330f66)) (w 0x21040bf8d5d08d6 0x5ec38f8469105e 0xab413984171832 0xbdc82d0556))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,32040297616816628276838419),(2,1805979735667294212),(3,2040039),(4,136904298537032),(5,163),(6,119860593524869),(7,1585335794821365789),(8,119860593524871),(10,119860593524883),(11,77078208559968936361459869),(14,18790662149),(18,3431418694817707868166),(20,66498890031625530464845957),(21,70125999554385140944257157),(22,515042602433362833698198765704),(24,3468379734761185288199),(25,841883855432596268745663037460),(28,9371900821291441594421),(30,153936527155207),(34,871612556682188538033277050900),(37,13825794191),(38,126457260597391),(39,574474001738252496559116836999),(40,122060287959175),(48,1121520015696535624),(50,70126220870269782511984775),(51,871594416375427377095636434975),(53,8301940153461960220805),(56,386578382959305066761281567924922548912145),(57,16979255381),(58,6937277362911205783909408464011295),(59,277323052425788736680382013444),(63,572025878327337013),(71,1540282755446259743),(78,4686036006804967137333),(79,423374101181276179),(81,129660504112334830194294803),(84,153936526999559),(86,68010268680586249578455185),(89,8560320689428623818916),(90,3136239260595290284082),(91,11363649242107861958661),(97,1042377552306031885563141128214),(98,68725181423645),(100,37782916796577929578946591),(104,1080981019094589574),(105,810733704968315012),(110,51682885140499),(111,9445881515601102094555),(115,16710942750),(117,119998505593084561550729220),(118,1416251145350903106201095692500763927640424492),(119,210023767433310),(121,1540282755446284295),(123,1032479775865302696978226315317),(124,860235361610539028),(132,11806335077677747380245),(133,38387896273771601955954735),(134,314470019275912685749587583014),(135,31435871776159289402007620),(137,77380661330765482903134408),(138,999920078253432979),(140,547226323740569426758552666252),(142,152464114477142015958780081212701322723377),(144,1148524020670759074),(145,2039932),(148,68010231742054406217244806),(149,4564091872093458728512109260570781),(153,1261060126694170644),(157,38388006967746290789089311),(160,389329884951174371177438964367626783047694),(166,8043748803320638677191),(167,6247229765882061438279230744051718),(168,8486484176836352336015),(169,1139543210634780829),(170,218259904036963),(171,4686036006804967039007),(172,12953395252),(177,51509735027119074660946957828498841604),(178,1315106069726666756),(180,58033125377509005353025589),(182,21542658055),(185,999920078253383814),(187,1044962120633229447),(188,4612122914325855911956),(189,8302003213204874133576),(190,8855450585157538005193),(194,262468980437398880948345544710),(196,77380661330763833635692744),(197,1806001728584532012),(202,20871036948),(203,102266259734690),(209,6287854018300656283507998377345046),(210,11363685274753373151252),(211,111225344837124888237309997),(212,1013428677844238471),(213,633901471333153050184327495884),(214,572025878998425653),(216,1783521666820161580),(224,1052357243690982083009507115055),(225,4686035991409254170653),(227,5172559208745083154613084496306308),(228,139654687866964),(229,1121528811319328840),(231,9445746396066402181280),(232,1144045712428351662),(234,113262516625542),(235,34894767858756870265132534910787480476180216758316),(236,16040190086),(247,1116998822943662096),(248,38386973855492675073204244),(251,218257487486980),(252,617062971495145492),(260,148380726276937133354443399985792811409452),(264,227799103071384261606796066828),(265,42540468503560562944404174660529979548),(269,1148554259388358860),(270,62870636653085369849487502),(271,1396172513696170031),(275,1117016417478754461),(276,136902150586440),(281,1013427027905683604),(283,963839045505916981),(284,38388006967745193089605705),(285,16711688244),(287,572025878662783007),(290,68010268698602296885616785),(297,14905446626656480772125),(303,16644579380),(304,869298643609600157),(305,851279847053607069),(306,1139514621251829917),(307,67),(309,5172611206156221633643797888123037),(310,209460992057364),(311,9445881515601102069975),(312,1135012671898681519),(315,1441220604597854239),(316,14905541226988472623148),(321,136904230830164),(324,210015244632123),(328,1265580220942393389),(330,38386973864503724162400276),(333,12544348973407935283220),(335,563003285440004149),(337,2854841154172281938008480652315249655596810441),(340,4612122914324044087318),(343,64685353638157011561455669),(344,77379554490087315307241629),(346,114860497212371975625351241),(348,262474421489161483201370275844),(349,32039670540121858879045636),(350,9408924968811891458255),(351,887298196832829572),(352,896305396087570564),(355,7821982485040664682549),(358,2535563674878353837887173131935775),(361,2576175538829649066693219569958965),(362,105009065140246),(365,3407754330463636680275614677614645),(368,572025878461456415),(369,66498890031626076663390340),(370,1026937276964839556),(376,7140250064340820585500926894383124),(379,57181517570055),(381,3837283095438514372616),(382,6653437518339196800118881595760708),(387,1135012670489198653),(388,136903559659584),(390,77077913371533560258347208),(391,1035941177416278150),(392,9445881510102470025350),(395,284383377088762633030765248297158144730067910848266284),(396,77380550627777544346738844),(398,5192928280498714375092290679185553),(401,9445746396066469249184),(402,3837283095438648590344),(405,9371513489731107651637),(406,14463643525751221960710),(415,15053020595190753755202),(417,923326993851793540),(418,77380144799410672321093833),(419,77077913371520365246292130),(420,4169428084752600719433),(422,77078319244940828349309135),(423,986377388634980484),(428,63144820480369490933441471402446692412),(429,1824004582758588422),(433,4612235516959581970452),(436,1035944469373296661),(440,1026937276494618756),(442,138554371768461),(446,572024230267854908),(448,13577312604388730724423),(451,1387155418836852789),(453,7637744768020833730696),(455,76171182027701718755057717),(456,12544348973408069525557),(458,1787969188669833225),(466,77078356133924276428005582),(471,4169432575156343193617),(473,51344007512730298545539453113579569196),(474,170427658059807),(476,64079267248214381263732789),(481,119996218102232283177205781),(487,77380144655278989489971345),(489,1148557009375387855),(490,12987079838376689000521),(492,1153061707440677054),(497,4686036004053637832735),(499,38387896287284599928258607),(503,2072676),(508,572025876515299350),(509,8412616123095850721344),(513,59157582676319694354885823030704128004),(514,3579091739247999762454),(516,1013428127551529110),(530,37783101282031965672456265),(537,20937876512142583823452369077993127944),(538,8458299659200478544801664596746300),(540,123617277219031559224901678),(541,465523892287816603229916375061740881362950),(545,123314344747336099095494722),(550,58488567395543243858346433611403673604),(554,1585329197751574557),(557,1148541614534877319),(562,21763099804354644795244548),(570,14020088513050473668653),(573,9445872508949925167261),(574,14647975842557651501074),(576,17614238573113873849913672600012554271),(578,1585320401457192977),(581,53332153114677),(589,32040297747438611536027701),(596,2150173131189928875084353894891550),(597,2555846082366163931527589801771038),(609,53171412006145085557749892663562256388),(612,3813571725788089097428966604677465285943738412),(617,1769950940997263366),(618,1540284404982276118),(619,126035128889807458127282244),(624,77379554490085665703985309),(628,56826646987983072070371293606833209348),(630,8681183309035657821827841774567444),(631,72846082639509208333557920),(632,169876023050248),(634,954873083440439365),(636,68723839295510),(637,1860034479557951510),(638,16711680168),(639,1387177409069359124),(645,116553870221375),(646,1787965338030366724),(647,468430991934406694),(648,1319590975911280644),(649,4686035992508765798431),(650,292766964349321236),(651,1237125),(653,9445881510652964102334),(655,1032479775865302696978226421820),(656,131956026753228),(662,1080987620459790493),(666,15638257893),(667,68010268698602297154052241),(671,3991983132392807325053002493891056829720805420),(684,5172638443557316751253578446143660),(692,2271899778577775274351287710793772),(693,479138676634410564464328488649847200038956),(695,257522056684557133011378012180),(699,13208377720715449483311),(704,13503521126143398363182),(705,311994441502579288907440308268),(706,13208332683068834390054),(710,125732454690528032190963780),(712,77380144830928721678827695),(715,4685936917165254262831),(716,12618144960200697258015),(717,1396163717603049503),(719,314474553079606475709112295444),(722,111225344837124888371527727),(727,77380144857966262831538351),(740,2039860),(741,11364509455477562056708),(747,38388006967746293205024828),(749,51682885672980),(750,37783101282031966075134025),(755,1711436584253612092),(756,140754601893951),(766,1010265461698437987236542169117),(769,108203546837467422681391177),(777,463918595878305799),(780,141295700901952),(783,1148554809076883646),(789,12654934852911363571719),(790,141304224686144),(798,18790735880),(799,391859901523525685),(800,131951194325124),(801,1787965337157812228),(802,563000536660975669),(803,1751958533056086060),(804,1823994134176776196),(806,1032479775865302696978226421780),(807,15385147558008749203476),(808,170432825442335),(809,454903698096013317),(810,9187455935386055524416),(811,3547445),(813,414377899324596244),(814,35738289086493),(815,954868682642161717),(816,1032474032692810695355735900166),(817,3481873),(819,8052431080251026670218921285951492),(820,2398355985198288879636),(823,3449113),(825,3514649),(826,3547417),(829,3318043),(830,572024229797994543),(831,227806659927749087301724176396),(832,3514653),(833,3547421),(835,3514655),(836,3547423),(837,1121514519010656351),(838,3252517),(840,69822545387540),(843,64685353331873199203819573),(845,153937466794013),(846,1783483730447679532),(847,51682885287956),(848,1819512527466643500),(849,1842030525603495980),(850,14942340130748496445506),(853,2271773491464582780496249394085892),(855,1441220604597764125),(856,9298276022417515315250),(859,1148554259522642124),(860,126034501659974902866935813),(862,7896161319032365482037),(865,3547447),(866,1878068121400131634),(867,53171655395067583412431608611286155295),(868,544758907139040309621623595156),(869,4685765755088364814344),(875,3547457),(876,4612077878327770497053),(878,262473514794756239832910438404),(879,1711436585126035507),(888,3023177),(889,3481929),(891,14316060564865128243204),(892,14610298737421724516418),(893,954843394345042004),(894,864771401797632064),(895,1013430327178879111),(896,1148550411634614494),(897,139104865665236),(898,8043748802220925706402),(901,47834460635156),(903,11438134387407160565782),(905,153935184723973),(909,77379554463064067738771616),(911,1013431426489106600),(915,31133049971391631775154196),(921,3514721),(927,3449189),(928,3481957),(930,37783101291044111051563044),(931,3383655),(934,3481959),(936,2941239),(939,557138912068617926376648736870),(940,1441220604597739537),(944,1148541614534877382),(948,3481969),(949,1134992872366907445),(952,1585320400450560031),(953,136354073264332),(955,3468379737512246419487),(956,633893310309008307946192019476),(957,4612068869479248314397),(958,8523538463),(961,9445818464106941358256),(962,72846082639502610793832584),(967,114859316620751259287593005),(974,1153061707239129274),(978,14093884491596093415511),(981,35736678293512),(1001,14020088513048997437500),(1006,80273342496798),(1023,122407650373614628820762655),(1024,436899747228794911),(1026,9371972920119111884869),(1028,1878069770868924493),(1032,77380144799411771899838671),(1033,77078171670978891817230471),(1035,3210012724991264808980),(1036,3210026235790146920468),(1037,114861087508177387602190381),(1038,572010485097603134),(1040,1441214007528095761),(1053,18777495598732707710884520403124232238),(1060,1148536666665394383),(1071,1135006070466060309),(1074,188022595969055),(1082,108505778346419773397311553),(1090,414377899525849108),(1092,414377899525832712),(1094,15384967400829514850324),(1095,4685968444013859700798),(1096,1720444883154198590),(1098,123314603042287727034376258),(1100,563003285440045109),(1101,1585320401255964703),(1103,119687825583426245176467500),(1105,136349240836228),(1106,62871706577752443885592712),(1107,20804255763),(1108,72845344589573134576918664),(1109,13208422760010325221414),(1125,267426484283635819374929559620),(1134,563012082002829357),(1142,2150173130585465956269840052797468),(1172,175926223011871),(1174,2892057),(1175,4612122919273994035222),(1176,1720444885033271358),(1178,1540282755446382614),(1180,3416421),(1181,279807698323500494243930701892),(1182,423386198426435604),(1183,423386198426435592),(1184,436896997308620808),(1185,1540284404713701407),(1187,169330495422517),(1188,1148536666665377990),(1189,3383639),(1190,2810185),(1191,3383607),(1193,154485544861718),(1194,34088417411092),(1195,46733405364246),(1196,37783101282028116576313361),(1197,3416445),(1198,3121505),(1200,7564052382712138514580),(1201,153937332396051),(1202,18791194644),(1203,14093884496544566927422),(1204,138555176222784),(1205,1265563178176757782),(1206,3468379744109852803089),(1208,77077913344508114605678737),(1209,58488567378209363114513462012817031212),(1210,3468379745758248083487),(1211,571992889354346504),(1213,1396163717401845791),(1215,3383679),(1218,479138343962291101425352960164701283926060),(1220,1387177408264028189),(1221,16711122996),(1222,1482876),(1223,34156213174255431157792848),(1227,1860053722890649650),(1228,1711436584052219964),(1230,3579091736498750930966),(1234,3121461),(1235,1873550777609060432),(1237,126034354072506568654004260),(1238,3416405),(1241,3579082728199984545812),(1242,3210102802481169088534),(1243,176477925204030),(1245,11438305440068817567750),(1247,1117016417478811854),(1250,391859901523542054),(1251,1720444885033402430),(1254,1720444885033271361),(1257,4686022494354267422768),(1258,2629943),(1260,169330495365156),(1261,175934679687233),(1263,14130714927699797540944),(1264,571992890159792166),(1265,16980574292),(1266,2072660),(1267,9408924967160811716770),(1268,262470492037476332793191841836),(1271,7933005284632488460420),(1272,114860497212360430753120276),(1275,3416373),(1276,270245118055989268),(1277,2793781),(1278,2924885),(1279,14093884496541143916583),(1280,7969952819276588228755),(1283,3514709),(1286,38388006967746293205024816),(1287,9408924972108614082722),(1288,633901471333153050184327495877),(1289,314470321470415540720478142508),(1290,14906410425567597305916),(1293,4612235516959917588540),(1295,3121509),(1296,1391681012522254396),(1298,7969952819276588228756),(1299,1445688469291941908),(1300,1842008535035191302),(1301,170432825565215),(1302,1148550411634614491),(1303,31133234447846165530722324),(1304,4686035995257544867871),(1305,102770058275970783923052564),(1307,572004987136647221),(1308,314473646385412919117069566022),(1309,1441221704109391903),(1310,3449161),(1313,31435650401709160040374280),(1316,47834460635189),(1317,9445881519998141825214),(1319,1724948484660625468),(1320,4612235510914550038588),(1321,4612235510914415722556),(1322,169328817643556),(1325,175930383802416),(1327,170428463489062),(1328,3514711),(1333,391847256468660244),(1334,1396185707835727910),(1335,1711437685778513980),(1336,1010265462141191375150966825026),(1337,4612172460519632535612),(1339,9445746397715535339721),(1340,3579091739246523301948),(1341,136903560536150),(1342,292768063861080086),(1343,572025878327337020),(1347,414377899123269652),(1348,1585329197751697481),(1350,1860039978256965663),(1351,124825649627337670324174870),(1354,3468379744108309430294),(1355,423386198426689574),(1356,1585335794821341257),(1357,1396185709312221237),(1358,436896997912944662),(1359,463918596079820820),(1360,99136086640987943144570948),(1361,8117414155484147056661),(1363,37783433354950489835978772),(1364,4612100396326377136148),(1366,4612100396326712680468),(1367,1711436585126035539),(1368,77077839584549018143350918),(1369,9150598490336890831049),(1371,841831266642862133021270769670),(1374,1387155418031472676),(1375,69824693051423),(1376,16913473660),(1378,31435023117833409252196360),(1379,12886466733),(1380,1860056471401144342),(1381,2629913),(1382,51682885574663),(1384,1121502421362663509),(1385,436899746758688776),(1386,99136086640974748803276808),(1387,414377900465373204),(1390,940937797626638517488289628182),(1391,1950115267862741039),(1392,292768063860949012),(1393,170428664692767),(1394,414379000178581526),(1397,8892371098751414640836),(1399,1878069772278399068),(1400,4868332964281059952614886513688712),(1402,1013428677844263110),(1403,14020088513050473963612),(1404,14020088513050473570349),(1405,66498890031623881197068435),(1407,56629748187143),(1409,1013430327178879174),(1410,1153061707440644286),(1411,3468402264857574031380),(1413,119687567288493311217205314),(1414,207993875794555023565875363844),(1415,13209409045030117236743),(1416,2535563671855448907461402672087084),(1418,421971072473048146018559324612163436527638),(1420,229260254863442),(1421,475398294931304449783636688916),(1422,562985691710447638),(1423,77380144799408473029337248),(1424,77379554476576516559077533),(1425,14020088513050473963580),(1427,77380661380308926490812592),(1429,1013431976379195542),(1430,8855401035659521876039),(1431,12101573076290862874641),(1432,1148541614534877334),(1433,1040455223679312073),(1434,72846082459336082153635976),(1435,1148536666665377993),(1437,77380144799408472895103136),(1438,122601385664532),(1439,15385052987366054699085),(1440,77077323035185856701276317),(1442,53199119357155448965939336),(1443,1585329197751640141),(1444,170428463489055),(1445,14130629332913430413334),(1446,153936527015953),(1447,1585335794821406800),(1452,1711436584052031547),(1453,1720444884831576111),(1454,72846340934460285912645768),(1455,1842126184927273026),(1456,1441220604597878837),(1458,1148557009375445182),(1459,170427591024662),(1461,136352931848208),(1463,13208337187768912715823),(1464,1148550411634589889),(1465,77077913376038258994585776),(1466,13134568226422474448964),(1467,77380144848956864352297136),(1469,170978420686879),(1470,1148550411634532553),(1471,1117003218305491076),(1472,9408961005855583166665),(1474,881451090740431394915691765796),(1476,1040449725718405270),(1477,28789882900),(1478,14020097521898996146268),(1479,1441187618040832017),(1481,1531274456948449348),(1482,292768064666255380),(1483,292768064666238984),(1484,15827729787694709129230),(1485,27490341011464),(1486,1004350551363862548),(1489,1445725307562344510),(1490,436899746758705172),(1492,1040453574143418569),(1494,70126220906306276918108296),(1497,1144052852139499615),(1500,122408425186410819356295234),(1501,25703202835),(1503,119688342092277903713206338),(1506,111225787599528250737033264),(1509,68010194893611054184792209),(1510,1117024664284897353),(1511,15385147558008279416877),(1512,1135044003617054773),(1513,292768064666484758),(1516,1860038328989302806),(1519,574473094970082798742581878982),(1520,46733606690847),(1521,9445881515601102094542),(1522,65289669010057028514799751),(1524,4624924243810295344893577338617988),(1526,66498484090639526938181777),(1528,5192928275965131853058043905843391),(1529,1135023662651940917),(1531,16643530815),(1532,2535563670948496279326199803977774),(1533,1013430327178879126),(1534,170428664791071),(1537,292768064666509332),(1538,51509735027119074660946957828498800644),(1540,1585320400517718047),(1541,1148538315999994054),(1542,881501563393400308432514744324),(1543,37783470270965980770877486),(1546,12987016787982040137801),(1547,12986944728738600427537),(1548,9445746393866841956512),(1549,1441221707330756625),(1550,111225344855152481960271920),(1552,572004987136548895),(1553,574473095154568256077478568134),(1554,1540298698834763798),(1558,13208377720165357969481),(1559,37782510954696409709248534),(1560,252559717614706628177313185796),(1561,12618036868861838041110),(1567,77380144848956865694474416),(1568,1540353673946374166),(1569,2064508),(1570,12544240884268099248148),(1572,563003285842878486),(1573,4612194978516762697788),(1574,14020966716625669070893),(1575,414379000178819092),(1576,77380144799411771564171424),(1578,188022327492678),(1579,169328817643540),(1581,500914421643819640010504582637496452988972),(1582,257522057164172478927826354196),(1586,12138466567739165966416),(1589,153935184896022),(1590,292766964483612694),(1592,175926222913567),(1593,1387177410411634741),(1594,47832782774292),(1596,9445881516150320775343),(1597,77380144799411771899830473),(1598,8117540287063193264261),(1599,5192910949640395843681501287448736),(1600,1148545463832142025),(1602,8117288054694580748349),(1604,175926223011899),(1606,999920078253678749),(1607,3800443658184346378260),(1609,77077913344508114606137545),(1610,1121518367436087446),(1611,4685909895569302102047),(1613,3468267136524163956758),(1614,1148557009912316094),(1615,423386198090965012),(1616,68010268680581851062206621),(1617,77380661308244735987212496),(1618,562985691710398486),(1621,1153061706366836926),(1622,8781695141207319584934),(1624,1819512527936544812),(1625,227055460081726),(1626,14094852773212156780609),(1627,1441221704109490207),(1628,279808000370424893023302664236),(1630,1153061708514517182),(1631,995412629462950021),(1635,37783101282034714921214012),(1636,1040455223477985487),(1637,15237483539476121313302),(1639,188022797295635),(1640,8892344070555641061533),(1641,37783101282034714921213988),(1645,38387453479834795660140561),(1646,13577312602188096593959),(1647,954816453692547156),(1648,1148538315932745878),(1651,262474119257666047147497807878),(1652,2576128491667288936085707345477676),(1654,153937466613768),(1655,193520556818509),(1656,30830043577577798159613956),(1657,170430141284405),(1659,1013431426018992285),(1660,309519165997544756919495245870),(1661,14093884498193834369086),(1662,519972560685230346670207241320874834755615),(1664,227055460081702),(1665,1315079681447600149),(1666,15089914069593136472110),(1667,1008859098793910325),(1670,1711436585126027349),(1672,900766659550650421),(1673,563000536660934709),(1674,314474553079777614144354091056),(1676,238057085919285),(1677,421967749342159459622588177011004198264836),(1679,15385039467770274086965),(1680,12544348975607361216585),(1681,2271810634803806764752605657825289),(1688,1711436585125765173),(1689,14093884498193834369118),(1690,11806479219254303899693),(1691,6936696433976968110220),(1692,572004986129915935),(1693,32040297616812779986280454),(1695,136352864796681),(1696,75264524615086170844102863),(1697,7969898772232433369169),(1698,1012738319093439253098075930628),(1699,14020088513049668362285),(1700,8302030241949530955840),(1701,1711436585125814331),(1702,1720444884832075841),(1704,11363649248705133256724),(1706,227056332455986),(1707,1148550411634647238),(1709,16643710999),(1710,119860593524904),(1711,14020088505352482988085),(1713,14905446628856040955950),(1715,1008905279020638229),(1717,423386198091218992),(1718,13134550211474074664996),(1719,1080962874132307989),(1720,51682885673013),(1721,1153061707239112815),(1725,6490650879657268016648745269075997),(1727,8301899612812734611484),(1731,1842018981268070406),(1732,1062184593451192378466970550292),(1733,14093884496544566591535),(1734,67133762608537995128238390456628027445),(1735,15089945617330784911409),(1736,16711483476),(1738,12101532537847171063878),(1739,136349911523349),(1740,136345952182359),(1741,136354475008087),(1742,436896997979709460),(1743,1117016417277452433),(1744,66498779238544706290983045),(1745,33853833920188962826453008),(1746,436899747228958751),(1748,1026935627428962436),(1749,1387141674538803220),(1751,70125999545369695016329352),(1752,9150544413602230616196),(1754,1030089729150913121985339998212),(1755,4169428084752130891798),(1756,4612122914325990129684),(1758,11807303351597028188180),(1759,2072663),(1760,391848905736101919),(1761,4685981937217804017684),(1763,136903425425472),(1764,8191345273908451582099),(1765,170428664815647),(1766,139654687866944),(1768,17614238568165740544017971682778382365),(1770,32988905783316),(1771,47832782774301),(1773,77379554490089514330611913),(1776,1540287703718486023),(1777,1148541614467653830),(1780,9408879932815282184393),(1782,72846082666534654589804701),(1783,153937332576278),(1784,37782916652445147639046166),(1785,37783433354946639397535773),(1786,631418941461512557183219908808),(1789,123709488226505),(1790,107598382910852910686052425),(1791,139102583947432),(1794,194069977014277),(1795,68725315641373),(1796,1148545463832207567),(1797,51177813418727112107920468847133605894),(1799,886464203882927368394676707396),(1800,1531274456545263635),(1801,1035942826683719814),(1802,1013431426489106595),(1806,1148541614467752086),(1809,4686035995257544630301),(1810,4612172442925433061398),(1811,117107787350148),(1813,172884213875458018691234231915361341915180),(1814,38388006967746293205090369),(1821,13134590746619634556996),(1822,13134644792563942072388),(1826,563003285574426655),(1827,633883637795466583818462560413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c324825b0d41 0x2214013828b050e 0x255c6dc8aff1baa 0x113c3ea80e10552) (w 0x1c41b88391052 0x304101859d0396 0x5fe6c8822b0002 0x64600384190225)) (q (w 0x20cc2e1817f1081 0xc4c319819102ff 0x1bda0c9c59d0396 0x13d416586b50c8e) (w 0x26d43938d8902de 0x310c060824b04b6 0x20bc6ff86bd07b6 0x80c18988391052))) (q (q (w 0x73641882ed01d2 0x7320e9c25d1ba9 0x72c00388370b8e 0x64e0c9823b0b3a) (w 0x156c2f685f91081 0xfcc6fe82410882 0x149c4d689391a3e 0x170c42041f58182)) (q (w 0x64c5688842845b 0x1aec51587d48463 0x171441a82c903ea 0x1c41b85cd105e) (w 0x210c2ce81cb0c66 0x7d611580010326 0x2c8458f84ef1ab9 0x16643d98831028e)))) (q (q (q (w 0x1b044fb8a611312 0x107c3ea8a2b0d76 0x7d44208231105e 0x20dc11580010406) (w 0x16740e58633000e 0x5fe0bf81931086 0x64e00384af01bd 0x7320e5c0b903a5)) (q (w 0x20dc11580010322 0x20b42e38635000e 0xabc00b83b8839b 0x7342e288350aba) (w 0x20c41ed817f107a 0x205a0e9c5c7105e 0x12cc5f141f584e6 0x5ec30f4231966e))) (q (q (w 0x8ac00081d30966 0x18320bdc1cd0626 0x10641d284b317e2 0x1c0bd88411bfe) (w 0x5ee2e3863502fe 0x3845a480c10329 0x1f54147898b032b 0x5ec42185c7105e)) (q (w 0x1c0ab8836839b 0x210c3ea817f107a 0x8ac00081cd02f6 0x192434785ca82f7) (w 0x171416d883482ff 0x20e4414822b0002 0x5ec4198007106e 0x15dc3a883b482f7))))) (q (q (q (q (w 0x5ec6c841cd82de 0x58462e417b845a 0x5ec41f416185a2 0x50c10088a483a7) (w 0x11e42098afa8403 0x8b65b385a48457 0x8d602e80bd0201 0x6160b781710309)) (q (w 0xaa11dc5391959 0x11c709402b9666 0x13403d821d0126 0x1362f38358808f) (w 0x37c210ec5d50001 0x38413e883d0aba 0x5ec27e4293904e 0xab62588d4082f7))) (q (q (w 0xabe2c785af0c15 0x9f4543818515c5 0x1b3c29280f685a3 0xb6e1ca871285b3) (w 0x16fc10281b50991 0x36f42228b61054e 0x193c4a586d5042a 0x19b4335867313ee)) (q (w 0x114c32741b584a2 0x29ca0dac66d036a 0xb4216ec3a70ac2 0x2c743358291129e) (w 0xb4216fc0e104fa 0x1b5c361895b189a 0xb7c03387370e5a 0x113c13e80e1163a)))) (q (q (q (w 0xd2c25b8df485a3 0x178c2228a5085bf 0x36c00d864885f3 0x3fc082812501ca) (w 0x1b5c33a8683142a 0x1c443c689f08637 0xc6e12b831a864f 0x117419386830249)) (q (w 0x35610680d4824b 0x2067c0cf0001 0x173c00040cb8196 0xd662e9800086a3) (w 0x21afc98d0001 0x834138400184c6 0x9c61068d6684c7 0x34a1b6c20d1add))) (q (q (w 0x83435840d3841a 0xe26106885e86ff 0x102a106c20d1631 0x231a1c6c4d109b2) (w 0x12a21d2c8cf000e 0x17842ff89310706 0xec606d86488707 0xee60b781df13c1)) (q (w 0x2ee42218e05168d 0x341432480ed092a 0x3946e18d630486 0x207406080b501b6) (w 0x170c47140b592ae 0x105c181876081db 0x185c20b823087d3 0x248c2e6870307d2)))))) (q (q (q (q (q (w 0x2e453542318246 0x23846e0821c87d7 0x1b3c49443ff9bd2 0x95c1ff4407886a) (w 0x149420343ff90f2 0x10743f783ff120e 0x95c2e888fd123a 0xffe11888790f96)) (q (w 0x1dcc6e48177069d 0x38ec29189071902 0x20fc3678939086a 0xb0c63e855d1042) (w 0x9143d6887907ea 0x8cc35b841d08e6 0x5dc128821c82ef 0x23f4005887907fe))) (q (q (w 0x5de118891d0ba2 0x183412e80b903e9 0xca46f1821d11c2 0x1f2c4df83f509b6) (w 0x8cc35b841d0562 0x1a0403841f58c4a 0x29ac62b828b0d6a 0x244412f825d0172)) (q (w 0x5243d683771142 0x138c6ed84410f96 0x7d418c88e1076e 0x8cc35b841d0562) (w 0x5dc3f786250bd6 0x5f2038c5c70462 0xa4c3ea4177876e 0x242f58307106a)))) (q (q (q (w 0x209a0bec2310626 0x20820fac3130012 0x20f441a879f05b2 0x17244178251106e) (w 0x5f400b814503ea 0x1c418980070012 0xb3c26b40098462 0x256c6868b1113d2)) (q (w 0x105c5d6417d8aba 0x8544d2831683eb 0x1d243a2815f0b72 0x94429280f70eca) (w 0x157415381df06c6 0x149407b86cf0182 0x275457140f784a2 0x5dc59980de8463))) (q (q (w 0x37e25984e318a2 0x89c5908ab309c9 0x10e212fcc19082e 0x57c3a24293848e) (w 0x114c16e42d984b6 0xc1e63e8db085bb 0x197218bc413166d 0x324a18cc7ef04fa)) (q (w 0x3341a143298966 0x2c0c0bb434398fa 0x1482014c4170052 0x241a1a7c7570b3a) (w 0xd3c59983638b8e 0x10c320434f9bf6 0xc0c01480a50662 0x8cc1b18aeb1712))))) (q (q (q (q (w 0x105c1a783bf05ae 0xc145f2840c8053 0x8cc05280f4869f 0x105c1df82d7069e) (w 0x248c1698924814b 0x121c48e891111fa 0xc4c0528e1d1656 0x171c2e680290ba2)) (q (w 0x28ac3f74029843a 0x2624356894f014b 0x249418387cb0406 0x8742e385cd1246) (w 0xb5c1a780290652 0xa61198417077e 0x3d45fd814d0819 0xa420b8dfb0352))) (q (q (w 0x102c053843e829b 0x37ec0a68015095a 0x20fa014c4170052 0x178467e414d8f0a) (w 0x543828af48353 0x11c423384170026 0x37ec29040138052 0x8ce014847108ce)) (q (w 0x4c07a80430299 0xbfc20482330b8e 0x152c38f4043882e 0x3416082bf065e) (w 0xf2c02180111c2a 0x119c23880130466 0x2302009c4170052 0x12dc30440299b7e)))) (q (q (q (w 0x29e05389608087 0x2d1207ac0731885 0x5360c787ad03de 0x63c13481190261) (w 0x27dc4d68a328233 0x24e45c289aa831f 0x1d046b641ef8592 0xafe53d88e08467)) (q (w 0x21e2160c4471ba1 0x366447042d38632 0xd3e3be87ee8653 0x5640e94363924a) (w 0x1d6432807482b3 0x114c2b08aaf1b49 0x74e2498cef12ba 0x23b21dbc6a30bf9))) (q (q (w 0x2fb21ffc49f094e 0x1e3457c440788f2 0xece2f086570766 0x2952204c17709b5) (w 0xe6c2d044158336 0x2c0c37f830e883f 0x3374455430f8832 0x127c253833e8843)) (q (w 0x1c1a5830e8857 0xc6e18d8326861f 0x1361bd82510099 0x11ec132c2af04c9) (w 0x2522157c3c10ada 0x17b41f943278e0a 0x5ee0bd883e8697 0x187409381930811))))))) (q (q (q (q (q (q (w 0x313a00bc009002e 0x3d422e83db0176 0x64e1208dd4824f 0x23821b1c36311c1) (w 0x5ea1e0c8bb1866 0x2afc3f7422f845e 0x255221bc8cf0813 0x10fe306843984e6)) (q (w 0x1832030c0611059 0x2afc49244438242 0x12cc21f4447919e 0x173446780c10c5e) (w 0x1fbc22387ef01c2 0xafa21fc5c30b9a 0x1734014843f00e6 0x170c4674029887e))) (q (q (w 0xa60148158857f 0x21e221fc9290fdd 0x37043f744478b86 0x11a65f087e288c7) (w 0x230215fc073057d 0x111c2e682bf08d2 0x25ea15fc3510052 0x8cc3864447850e)) (q (w 0x8ce62282c90a4e 0x253c4bf89ff14bd 0x18c451428d851a 0x76c049817b00d2) (w 0x59e0b3817a88e3 0x91223fc54502f5 0x178c3e94483882e 0x25cc3b884808953)))) (q (q (q (w 0x12b625987008903 0xe9225cc5271bf9 0x14040038923089e 0x1464558851c8977) (w 0x13262df8ad68983 0x27e226bc9df0bfd 0x9fc05a44d98182 0x4f205ac2030772)) (q (w 0x1e6a09ec4a70106 0x2d2c30043b98d12 0x13ce29d817a89d7 0x27a227ac54b02f5) (w 0x5ea27ec4a7093e 0x337c461417582ea 0x14162e888fc8a07 0x17da283c54d02f5))) (q (q (w 0x16c2284c25d08ae 0x161c1868a0f070a 0xc3629786231aae 0x1e0a1c2c0f117b1) (w 0x8ea297c60b13b6 0x2e64360423b8b16 0x3c6249897b01e2 0x14c631181210565)) (q (w 0x328a299c529120d 0x60c0bd45398c42 0xbe62f382f88307 0x358a29dc54902f5) (w 0x2f843ee453d8b2e 0x1bf22a1ce270df6 0x7522a1c543045e 0xf2c0bb40498092))))) (q (q (q (q (w 0x7561c880f482ef 0x4a21c8c41d0e35 0x11dc29b412999ee 0x8061e482008a6f) (w 0x2f8a06fc41701bd 0x391407a4545800e 0x152e2a885828a93 0x15a2085c57f0215)) (q (w 0x51418e454d8a9e 0x147e295851e863b 0x167a063c0c702c1 0x684104416184a2) (w 0x7ce0f9817a8343 0x5ea0fdc1fb02f5 0x15040bd41fd83fa 0x7fe0ff817a8413))) (q (q (w 0x5ea0f6c1ed02f5 0x1a40bd406f80de 0x18e031817a80d3 0x5ea0c0c18102f5) (w 0x2ec178406d80da 0xe06d80028177 0x75a0bdc2510369 0xd2c68f41b58a9e)) (q (w 0x26b406082c90972 0x150c45141d79272 0x368a178c8a30b92 0x15066a3834b96b6) (w 0x150e0ff81451669 0xfc176823519e1 0x40400f82168a9f 0xf2c0fa4553817a)))) (q (q (q (w 0x365c12b831a83eb 0x192218dc9110f96 0x19fa2abc35b1c22 0x8400d82110b7e) (w 0x8a4439401f803e 0x170c43d40219222 0x126464b42118452 0x157e5138a148933)) (q (w 0x22ec47082ed011d 0x228422e831a811f 0x35c1fc431b8f96 0x48c4e684870816) (w 0xab2205c4190b92 0x94423142ad8832 0x34fc56a44639246 0x37522b4c8bb0f5a))) (q (q (w 0x1f2c12e87ef01c6 0x121c6ad893e8b07 0x107e2ba841e8b2f 0x10604d8041012d) (w 0x11840f385611839 0x1a8c32387250d4e 0x166665f8c7c812f 0x1664605846d038d)) (q (w 0x9f460141c7862e 0x21b22d2c2510b3f 0x95c0e145af845e 0x141c0ad81828387) (w 0x29b455e81db02d6 0x1b5c361865714b6 0x15cc1d945c18406 0x174e1258daa8b9f)))))) (q (q (q (q (q (w 0x145422c82811075 0x128c24e8205172a 0x25d426c80c1155a 0x13da140c25101c6) (w 0x17d228ac56702be 0x24e44ad84f7041e 0x1e7227bc5bb0b6e 0x11be25b846f191a)) (q (w 0xbc225bc4f516ed 0x360068011002a 0x742008c4b11021 0x13d425b85a903da) (w 0x74649c84b8802b 0xfd20f6c171156d 0x153c20044b19b52 0xf6429044b7999e))) (q (q (w 0x51c72343d98a36 0xeee1dd800c8a9f 0x13cc0fe8b730f06 0x322d4c587145a) (w 0x104458f81cf1676 0x137c2338176839f 0x32233c41d09c6 0xe4423384b5095e)) (q (w 0x13941b9800c8723 0xdce20b8c190646 0x12f2155c2ab1609 0x138c19181ab0726) (w 0x363c19f432389de 0xcfa233c6c70727 0x6740d344b59a0a 0x58e6de8162833b)))) (q (q (q (w 0x26403e80850a41 0xef429040418082 0x316a020c041078e 0x21622284530bda) (w 0xf4c23782af0019 0xe7c60441a78c2a 0x4dc2468110855f 0x11ac0954137827e)) (q (w 0x1bc1228145066e 0x4ae20b800b079a 0x11dc23583270019 0x188463d84170016) (w 0x266414d42458966 0xa6e22789ad12b6 0x37a193c0e11bdd 0x145460242ab8556))) (q (q (w 0x147418581d8897b 0x32025c04b0a32 0x3824006430b878a 0x10e2c386230086) (w 0x4c4034811501a9 0xf1c03d80930a42 0x1e0c02140938a5a 0x7f4311858709e6)) (q (w 0x3cc6678cf08087 0xf7c4cb40d58516 0x92c5ac420b8416 0x87c0b180fe878f) (w 0x17c69141638406 0x18c034864089c7 0x1a63b4808480c7 0x2bc2042c27708cd))))) (q (q (q (q (w 0x280438244678286 0x104c2cc81c713de 0x622272c00b062e 0x12b431084110026) (w 0x13be31282b08313 0xd9c171834301a5 0xcd4197804f00da 0xb5c20983031712)) (q (w 0x1b6104804f8016 0x1f82050c0a10221 0x15446a642e3889e 0x814334432f8aaa) (w 0x19bc3998066840b 0x4fa19ac6d10daa 0x9c36e40a18142 0x1b5c32b8dbc827f))) (q (q (w 0xd9e5f087ee8687 0x11fc47e45198b86 0xe642be888e88ff 0x354409f451d892a) (w 0x4fe4fb888d0432 0x1cdc3618dcb0fdd 0x146628c89e48a43 0x141218cc3190f95)) (q (w 0x31b22a8c9070a4a 0x80c3f7855581c2 0x15f628c892304a2 0x14321e1c3c31729) (w 0x1be41e180d905b6 0x1b5433787330ee2 0x3661288b610da2 0x71c1838a250ee5)))) (q (q (q (w 0x2c2098813166e 0x78c0118d1a85b7 0x87c52a84ff04ea 0x1b0c32b8b61054e) (w 0x8e10182510dae 0x944183c2030aa9 0xf0c2e382e28787 0xec42af42e38afa)) (q (w 0x394060820309b2 0x2f421d8c20309b2 0xb8e2be851905c6 0x9441e1c3070fc1) (w 0x69e00581a68a33 0xc3e3188345061d 0x3841fc430b8616 0xf1429c87e111a6))) (q (q (w 0x1064156830f001a 0x1f821a2c5c71186 0x15122afc2510276 0x187425984db1092) (w 0x10642af88d30a8b 0x171c1d288cd1186 0x11042e18ac1068a 0xb8c683834585c6)) (q (w 0x16ee5d182a08abf 0x1b342b1897f0369 0x178413f85ba836b 0x136c243832b04a2) (w 0xc3c00683c50a72 0x106412882ad0c62 0x27dc0d281a8855b 0x81436686cf12fe)))))))) (q (q (q (q (q (q (q (w 0x1fb414283e3196e 0x696128889d06da 0x4ec3ed80f70fcd 0x2740d240f784a2) (w 0x8142ae81b48277 0x30414283e3196e 0x4ec44989050fd2 0xab412880070bc2)) (q (w 0x69620c85448277 0x944156813b0656 0x2b0422484590abe 0x4ee22083450b86) (w 0x69426d8d410615 0x69620c861d0966 0xf8c2dd836107fd 0x228448887ef050a))) (q (q (w 0x278a0dac5e104a2 0x46c0da42ad8276 0x4ec156892305c6 0x98c0438470836b) (w 0x1b2408a85a700f2 0x2f2c6cf83971b52 0x20843d680ad028a 0x157421a86cf0eca)) (q (w 0xfd42e888fd179a 0x116c0c480d1123a 0x9440da89250966 0x104445d82ad1246) (w 0xa6422088cf0026 0x21e09d82e311e2 0xbc2056c5b712cd 0x5141c5804100f2)))) (q (q (q (w 0x1f4006404180c6 0x5146cf80410136 0xd9c043404180c6 0x18e09d83190276) (w 0xf140068a2d05bd 0x1e629c82bd0796 0x21e43d823f0fb1 0x346436844f10f5)) (q (w 0x2afc3f6411590d2 0x6d62b984d68277 0x315c2e9825b13d1 0x4562e3811484c7) (w 0x3fc12580690ce1 0x8bc08a40699baa 0x1fba08ac0630b86 0x47c10a42ad8d22))) (q (q (w 0xa3c35d8c9b13ee 0x2e41018a2b01c2 0x253c0d189d8823f 0x1364336866b13ee) (w 0x68e10180e1064e 0x1fbc22885eb1222 0x18c47885cd119e 0x8fc3f742bd822a)) (q (w 0x23c415e82df9246 0x34fc52142e3822a 0x31f2185c8bb0f5a 0x64c6d0430f8826) (w 0x16469f8a290286 0x145c20782e7064a 0x17445e683131142 0x125c19f86f90a1a))))) (q (q (q (q (w 0x644508911090e 0x247418788bb0756 0x22418540198fde 0x27a4353838103ce) (w 0x2f140dc881b0c8e 0x24e44ad87691a62 0x263c265872d0e62 0x244403188790032)) (q (w 0x157422284531142 0x2f3448e83ab11fa 0x1f2c2e8830f1176 0x248c22788cf08ae) (w 0x110408a88f1057a 0x64e2e888ce8033 0x2f142d081b90901 0x1da439b878f1a62))) (q (q (w 0x19c433a89f712b6 0x79e2ae83ab0cda 0x256c09c8d310221 0x1cdc39680810d12) (w 0xddc24b82af08ce 0x28a4002833f0cf2 0x15402c80af03f6 0x2d3408180ff0f5a)) (q (w 0x2f342ae865303ce 0x2444189819311fa 0x248c48e87cb1142 0x1fbc070820311e2) (w 0xcc41cb8068800b 0x15445bf80ab05b2 0x8ac51282d7120e 0x71c47e877300da)))) (q (q (q (w 0x174420984e5062e 0x114c45080051176 0x1fbc070891d088a 0x1f2c17189250032) (w 0x248c22788cf08ae 0x18c43c88f1057a 0x27a2002c00b022a 0x37544aa824b0516)) (q (w 0x66070833f1452 0x5343b9804919c1 0x50c1008047079e 0xc9402a805f1a7e) (w 0x641bb839905d6 0x9a410180e115fe 0x188c45089110332 0x10c48388bb03fa))) (q (q (w 0x96c6ea40698fde 0x38419f80191452 0x1541008d3e8033 0xbac1cc83248103) (w 0x80c0708aff0032 0x1a44f3821b0102 0x111422988a11222 0x174447e85270fde)) (q (w 0x115c3e582db1176 0xaf4491844f119e 0x10c483844111e2 0x21e41718925000a) (w 0x16005811500c6 0x2c8c3c6867518d5 0x174459588fd01ae 0x1174467825d0bc2)))))) (q (q (q (q (q (w 0x21e401489230f96 0x1fba034c00500c6 0x1f2c0348487023e 0x34c40c54069923a) (w 0x1d9432b895b0f1e 0x15e439185a10ede 0x4462ae88ed08c2 0x1e3c6988089012d)) (q (w 0x256c3b4835307ae 0x1afc0888cc913ee 0x28ac21689070d76 0x1fbc1f382e102ae) (w 0x174447e8bcd0aba 0x12fc22084dd072e 0x24742f088a11222 0x51c08d80291246))) (q (q (w 0x10441f2806310f2 0x1fba088c0131176 0x44408ac48705c2 0x18c43c80291246) (w 0x47e34685ca8223 0x27dc3cd8d8b04c5 0xa3c25386bb0d86 0x1fbc2f082e11456)) (q (w 0x30448e88a11222 0x44446784590892 0x21e40148923124a 0x14492806900c6) (w 0x174406984b080d3 0x104470e84db0a2e 0x1f2c22e88cf0026 0x12cc01489230882)))) (q (q (q (w 0x1403188790c4a 0x2b14175801881a7 0x34fc10180e115fe 0x9bc2998d9f0fde) (w 0x248c4508911120e 0x22ec1cb891d0052 0x2ca088c62501be 0x12c04983d706ca)) (q (w 0x4840f9826902ce 0x44429a8e090c1a 0x18940a380df0966 0x12e00588cf0182) (w 0x110c02482690125 0x367c1de860d19c2 0xc843d682e703f6 0xb2432686ef165e))) (q (q (w 0x116402588fd179a 0x104446780c10892 0x37c26f83971176 0x189406981471682) (w 0x248c22080690966 0x1403188790052 0x27a2025c00b123a 0x15ec7154069894e)) (q (w 0x2cac02881728127 0x136c00883c50ee6 0x1f2c22e88cf0822 0x18dc01489230882) (w 0x12c0318879000a 0x51c0e784368023 0x21e400286370022 0x454492804b00c6))))) (q (q (q (q (w 0x21e40148923124a 0x652028c00500c6 0x233c2a787ef04e6 0x279c0c48011031a) (w 0x1431b80510966 0x12c031887903fa 0x12e11780118016 0x69443e85c70cbd)) (q (w 0x14008804b0882 0x2e4156400580c6 0xe7c26240118f96 0xb3c39b84870d4a) (w 0x19d4306825307ba 0xa2c56b888509b2 0x2a1c070832704e6 0x17343f788cf07de))) (q (q (w 0x244400289250c32 0x2e448e82991142 0x1f2c00885eb0406 0x1574282404b91e2) (w 0x233c028c78d0a12 0x9744c4829f0cae 0x2474101804b1246 0x2762025c7cb11e2)) (q (w 0x27dc4a78c05004e 0x19b433583df04b2 0xa1c56b84d9110a 0x2a1c0708c6b0516) (w 0x27a2031c9e50fde 0x1da46168cb90842 0x178c2f285630e8e 0x29cc39587310b6a)))) (q (q (q (w 0xeac5448c4b14a6 0x2ce45089111176 0x142069c5770a7d 0x97405c8c570cae) (w 0x29636180a480a3 0xa6448881a30fdd 0x173446785eb0236 0x23c416f81118096)) (q (w 0x30140b783b4822b 0x1cdc05e80af0d86 0x2a24125825b174a 0x244445d80b30756) (w 0x4e607082031142 0x2ac5bf8d431749 0x1dcc51282d71402 0x2cdc27281c70b32))) (q (q (w 0x1fbc07081390826 0x1544005891d000a 0x301209cc907123a 0xa2c1ef8027129e) (w 0x2b5c44282a90cd6 0x1fbc0708327150e 0x80c4508911000a 0x96c12580c1120e)) (q (w 0x12c09c88cf053e 0x249447881111246 0x6f409b4139822a 0x19dc34e828b044a) (w 0x2f3c08183c7072a 0x1b0c33a868912b6 0x2e9439b872d015e 0x38410183ab1512))))))) (q (q (q (q (q (q (w 0x71c027821a826f 0x22ec2098ba90412 0x244400287ef026e 0x2c08d891d1142) (w 0x125c1d389e8809f 0x24bc0bc828b07ba 0x1fbc0708a8715ae 0x30414f824b04b6)) (q (w 0x2444002804f119e 0x4e4492891d1142 0x444491804b022a 0x14031404b91e2) (w 0x1f2c05c88a11222 0x3843f7404f8406 0x248c12e89f900c7 0x80c3e580b9009e))) (q (q (w 0x44492404f920e 0x46025804f0086 0x255449282731495 0x278a027c0e10d22) (w 0x18b402741118182 0x4440a987ef0532 0x315a027c04b0022 0x11b400641119442)) (q (w 0x6043c1411588f2 0xeb456941378402 0x4e645d87ad1a7e 0x536125825b0d39) (w 0x13120a9c3a1177d 0x34fc1d68091026a 0x32048c7ad1176 0xb6c18b81c708f2)))) (q (q (q (w 0x155a09ac00b0826 0x1544678889004e 0x24427a8183026a 0x56c0b5817103d2) (w 0x191c10b83b50d4e 0x198c39b83cf0d42 0xa2c4fb89ad129e 0x19ac338867504e6)) (q (w 0x904125825b0cda 0x146ea80ff12aa 0x167414c88a11222 0x188c070820303fa) (w 0x8fc4928043120e 0x66c0a68a5482af 0x2d24048828b03d2 0x27dc4a786630e6e))) (q (q (w 0x19b433586710cea 0x38448887ad169a 0x4dc10d40919176 0xf3c1308c790b1e) (w 0x4de005862303fa 0x46410d8d37081d 0x9a403d8047080e 0x2440a181370242)) (q (w 0x2bfc26986430d52 0x2bc46781351176 0x55c05580c1017a 0x167414c88a1000a) (w 0x10c483820303fa 0x2c3f7823f124a 0x248c008804b11e2 0x7c3894011809e))))) (q (q (q (q (w 0x93c0c783b10cda 0x1734491401f8172 0x1400f88cf00a2 0x7e48e88a11222) (w 0x2a406d805d0985 0xeac5d28343020a 0x2a2439b86750dae 0x22ec2908a888087)) (q (w 0x144788879123a 0x8c0368906808f 0xc5c0e3878d001a 0x29fc2ae89251abe) (w 0x23f42e6892304a2 0x244400285d10826 0x4443c891d1142 0x196c3f7404b8016))) (q (q (w 0x11c02588cf0182 0x21e4002801f0f96 0x7c200fc8f10022 0xb4c3e54047850a) (w 0xe8425a404b8022 0x296c26683d50366 0x1cdc53688910542 0x19d44a7897f0daa)) (q (w 0x13e13f866b0ce6 0x2efc39983a10999 0xa8453c81f70daa 0x1fba028c27f17a6) (w 0x246002806d8932 0x1cdc263804d0999 0x19cc33a895b0daa 0x123406c404d8cda)))) (q (q (q (w 0x131c54c87ef04fa 0x248c4508911000a 0x1b5c21f40d98b9a 0x248c12880d90e6e) (w 0x36647888790b9a 0x15b423d83c904c9 0x18541e9846f0ee6 0x4e44918409124a)) (q (w 0x36446780c11132 0x22ec4788879000a 0x4400f804b0016 0x249404888788097) (w 0x24616987cb026a 0x133401383550575 0x1cdc4ec83ed07e6 0x19b433a89f7135a))) (q (q (w 0x11c3f740d98182 0x226449181a7124a 0x1404888cf0182 0x12c16987cb10f2) (w 0x4600888f1003e 0x17bc1ee82c50a99 0x26b44ad83ed07e6 0x11e1428294803f)) (q (w 0x23f42ae826d0bed 0x2e448e80050ba2 0xa449187cb04ba 0x13c462b404b8022) (w 0x1f2a048c25d0172 0x440148923018a 0x1e32025c04b119e 0x174447e8b8d014a)))))) (q (q (q (q (q (w 0xa44918005123a 0x12cc27740a58022 0x4420880a5124a 0xb2c08f404b8096) (w 0x26b414683f3029a 0x444336866b13ee 0x1aea052c5e10182 0xb8451584a70cc2)) (q (w 0x244405280a90fde 0xa449182390182 0x22ec467801110f2 0x34fc08240a5800a) (w 0x24740528924818b 0x1fba052c8790096 0x18943068273150e 0x233c06080a50966))) (q (q (w 0x4443c80050096 0x9cc07289528097 0xb24165860d02fe 0x26b41f683f307be) (w 0x304101866d13ee 0x12c0098436814b 0x84a08cc9250022 0x18941f480df028e)) (q (w 0x4c20b80290966 0x12c43c81190022 0x46600581208097 0x208fc00b032d) (w 0x2c1a340018016 0x4d6005826a8243 0x14c209bc00b13dd 0x2c18641398016)))) (q (q (q (w 0x2e005854e82af 0x2494259818906fd 0x2e412e81110bc2 0xa449180050f96) (w 0x80c025801110f2 0x2dc321814c82cf 0x195c14688a70152 0x1c4438386c30cea)) (q (w 0x2aa410182c907e6 0x7a054c5e10182 0x28ac17086bb094e 0x24442f080a90fde) (w 0x2aa412d859d1142 0x9cc46780c11176 0x40402a8542803f 0x1fbc06280e100f6))) (q (q (w 0x24942598139014a 0x2aa412082b3003e 0x51c0e788cf0182 0x248c450800502ce) (w 0x7f400886370052 0x7e45d88790096 0x80c49285e11be5 0x233c01489230556)) (q (w 0x51c3e5855b0026 0x7f427a8c3f06e6 0x12c00f83cb0c6e 0xfb2008c01110f2) (w 0x19ac4d6897f015a 0x16943f7401f8cda 0x462be80108097 0x2dd2015c3030055))))) (q (q (q (q (w 0x1d0439683a10ad6 0x1c344d689b3021e 0x3114164852702be 0x3040f640a58466) (w 0x2a613f8a6d0a3a 0x2a2056c595023d 0x1cdc39686c3135a 0x207419f40a9899a)) (q (w 0x31613f804f16be 0x220c117804310d1 0x2af2021c8cd1192 0x6742df868f02ca) (w 0x63c3b483ed0aae 0x16418f8657135a 0xb2c39b872d0e62 0x2a2456982b70592))) (q (q (w 0x5fa02cc3ab1366 0x2b5c4fb82c907be 0xc9c070866d110a 0x10e02c80428203) (w 0x166669820f198d 0x16d461681a1054d 0x357c6258a5305f2 0x164117886904a2)) (q (w 0x1b5c4ad8747078e 0x2a2439b872d0e56 0x23244418007118e 0x16646883ab0182) (w 0x38f2087cd071185 0x4e616483f313fa 0x420b2c5c30021 0xe6406241678b8e)))) (q (q (q (w 0x1620b9c0a90742 0x142e380430182 0x1fb2021c1650022 0x8bc43b8251060e) (w 0x1a2c2634059923e 0x193c07f872d01ae 0x594021805882ff 0x344445640438022)) (q (w 0x16611788670b9a 0x219c12883070fbd 0x4402c88bd045e 0x9c462240438086) (w 0x43c43640599186 0x30b46078d5e821f 0x1aec3a4878d043e 0x44432786570b6a))) (q (q (w 0x606128820309fe 0x231a09cc0c10271 0x30120c4c8710c8a 0x80c10581c10ba6) (w 0x62e3a380c10bc2 0x21ba0c6c6451185 0xf0a09cc8690272 0x4e412881810182)) (q (w 0x171411782670312 0x27ec6394139800e 0x21dc0c4c3f30303 0x30447d822f0592) (w 0x59c09c88cd0b8a 0x4400281651582 0x4e403088b08273 0x21c2021c0430022))))))))) (q (q (q (q (q (q (q (q (w 0x21c209cc007045e 0x170c560800702d2 0x5a6117887d045e 0x15419785c10f35) (w 0x30400f8105016a 0x242200fc27f04ce 0x234205ac90b035a 0x234a00fc09d003e)) (q (w 0x7c0c9c9271132 0x230a00fc007016a 0x23a447a88f301ee 0x171c2e2801f11d6) (w 0x10c0b4800702ca 0x58200fc0050022 0x3de13f809d06d2 0xb0c0b0c06f1b5d))) (q (q (w 0x16dc41083f10f5e 0x27dc0888a070d9e 0x234c4a380c10d6a 0x170c560825101ee) (w 0x140b4801f0026 0x44283841b000e 0x4ec466401f8086 0x7e00f892102ce)) (q (w 0x4ee4c489a50a11 0x1f620b2c5c312d1 0x17140b4c86f059a 0x594438887310da) (w 0x2e0400381671b8e 0x44021801f045e 0x226428c416784ce 0x171c2e1819597e6)))) (q (q (q (w 0x65c0c688f2832f 0x59c2e385c31702 0x44021801f000a 0x8bc2e18086803f) (w 0x10e008822f10fa 0x1c3432b815f0315 0x15bc35d87110e0e 0xfec06381d707e6)) (q (w 0x149c2e388690182 0x21cc43e886f09ce 0x99c117886710e2 0x2b042e280070406) (w 0x21e00880050b86 0xaa444280270201 0x80c06080e115fe 0x21a443188670fb2))) (q (q (w 0x1c0b2822f10e2 0x44c43640278b8e 0x186c013822f0caa 0x1c00283f7010e) (w 0x2422013c01f0022 0x14f2043c90b00fe 0x32540288649090e 0x41406b80db00ba)) (q (w 0x245413f804f12aa 0x13e1018aff124e 0x13c128804d02fd 0x13e18387f2809b) (w 0x31e45f807f1179 0x2e5a06bc5c31211 0x234c13f805100ba 0x11202ec2671192))))) (q (q (q (q (w 0x1ad4336872d140e 0x80c02e8947031e 0x232402888d2808b 0x80c02280c1017a) (w 0x24540b9404584ce 0x17613388d1124e 0x358c2bf816f0219 0x194c05780510c92)) (q (w 0x149c1018aff009a 0x21c13388ff122a 0x13a026c07f000e 0x31c026892704a2) (w 0x54c14a404d8b86 0x194c06089b30cce 0x80c47b88c70592 0x12643f0404f84fe))) (q (q (w 0x2a41d080c480a3 0x9fc027851d00a2 0x23e406080a4809f 0x1c02789031192) (w 0x13e13385eb0b3a 0x1b0c32b80b702c5 0x36401987110dae 0x81414a80e5092a)) (q (w 0x304101827f12aa 0x22dc45a88b3115a 0x17140268007009e 0x2b7c34e403384ce) (w 0x311444281f70e22 0x201412682430ca6 0x240402282030182 0x242c48c88bf11a6)))) (q (q (q (w 0x13400382670066 0x17405a40338b8a 0x22f2022c00700fe 0x64a027c8ad1132) (w 0x134019804f008a 0x102c46140338b8a 0x1e044bf8645008b 0x622026c25114de)) (q (w 0x13446980c1100a 0xcc2e385c31582 0x7c00880050b8a 0x22644844033804e) (w 0x9442aa404d918e 0x13e10188d10fc2 0x1460088197004d 0x16202ec61b0321))) (q (q (w 0x230c47388b10302 0x171c2e18ac100ba 0x9c00280510b8a 0x9e008801f0066) (w 0x37cc6bf81f916b9 0x156c1b9836f0406 0x21f410885e1002a 0x170c31882a30796)) (q (w 0x1c20d85470b8a 0x8a400988690182 0x21b46fd859d0626 0x9c18982290086) (w 0xce008801f0b3a 0xe245d980470fe1 0x171c01c88d1124e 0x293c02240398b86)))))) (q (q (q (q (q (w 0x171c128864511a6 0xcc2e180391582 0x21a2002c011000a 0x844431887102d2) (w 0xc4c11480070042 0x9c2e285c70b3a 0x170c0ca8011003e 0x582010c0110b8e)) (q (w 0x2b1c03781ff005a 0x2cc4306814b0092 0x9141e584b301be 0x186c2ce83130452) (w 0xb620d8b370a8e 0xc4c1148021021d 0x1401685c70b3a 0x16008801f004e))) (q (q (w 0x31946ca401186c6 0x28e200fc36106ae 0x36d2010c2f30942 0x345413c813f02ba) (w 0x85410c8393040e 0x30412885cf070e 0x9e19f86a507b6 0x238449180f513c9)) (q (w 0xbbc192402d800a 0xcfc0578a29072a 0xeac54e8b0b18ea 0x1894306403381d2) (w 0x28a401784c08073 0xcc63a833f0a46 0x247448888a1153a 0x1447080e91176)))) (q (q (q (w 0xbc01c88f0805f 0x88c679816b04e6 0x23840748203120e 0x1fba017c487000a) (w 0x244445088ed0946 0x11623e8b0a8087 0x315c4c480af0086 0x1aec36089f70ce6)) (q (w 0x22ec48888a1005e 0x2384074820307ca 0x34fc081402f800a 0x2ac098867300f6) (w 0x33cc53582690d82 0x51c023c2730232 0x117c47887cb0072 0x1104243802f08a6))) (q (q (w 0xbe00288e101d2 0x1da4339822d096d 0x1ad44a7894b1a02 0x315c53586ad0d66) (w 0x2534550404981d2 0xcfa028c2ef01e6 0xb0c0288a29153a 0x3a402480ab07ea)) (q (w 0x17445e640518756 0x12fc214805100b3 0x22ec48e89111142 0x14600288e10882) (w 0x238202ec0b91ba9 0x28a203fc0051bae 0x1c9420080490c56 0x23b423082e90736))))) (q (q (q (q (w 0x3a448888a100fe 0x164024c00511c2 0xf9445d891d00a2 0x17c45308c2480a3) (w 0x32cc67987810d82 0x23c431283d904e6 0x1441a9836108a6 0xb443c8011005e)) (q (w 0x1447080e9120e 0x3a41018b14805f 0x19cc001804480a3 0x114c24980510d82) (w 0xe12d824b01d2 0x16842d381b9012d 0x16602c8045875e 0x9cc67986bf0ed2))) (q (q (w 0x2444021860d06ba 0x238407483e5123a 0x51c2708397000a 0x1f2c43c88f10c4a) (w 0x24444508003090e 0x22ec00885fb11c2 0x17b412d824b000a 0xe016802f04ba)) (q (w 0x19cc530855309d1 0x10e35d86c113ee 0x1441458acd1a75 0x114c021822319e6) (w 0x96c12580e90406 0x1441458646810f 0x1184021872119e6 0x162021c0e90406)))) (q (q (q (w 0xf641398cb30ec6 0x10c1a9835d06ae 0xc04388f10c4a 0x974125825b0bda) (w 0x244445080e9005e 0x442fd891d11c2 0xb400288bb10f2 0xca2001c3e5120e)) (q (w 0x2c8c282402f800a 0x76c29585a28087 0x534159854b02aa 0x10c120824b0bda) (w 0x33cc57c82730376 0x1b0c4ad86c50ed2 0xff438e87150e32 0x244410180e9152a))) (q (q (w 0x17ec48e800511c2 0x23c43e581470c4a 0x112c2f1842d085e 0x21e4001833d088a) (w 0xe008802d1176 0x121c071896b01f9 0xc7426f87ef1a7e 0x23c43e58625028e)) (q (w 0x12ec06083db08ba 0x238400188cf084e 0xb42f5800510f2 0xe2208011120e) (w 0x1447080e9008d 0x1f2c0a380390087 0xbc617404780fe 0x3a4001802d11e2))))))) (q (q (q (q (q (q (w 0xfaa02cc00511c2 0x11cc28d87cb04e6 0x1fe00288e1137e 0x193c08887151849) (w 0x1cfc201408781d2 0x17dc3c087871296 0x2f42e888fd0aba 0x1fc0238487010e)) (q (w 0x247448880590c4a 0xb445d88790022 0x23840748003120e 0x344c4674047800a) (w 0x11e001802d008e 0x1660028d9b11c1 0x238407484390071 0x19cc0814039800a))) (q (q (w 0x33cc03d86c11a7e 0xdac1ec82730232 0x2d0401c80ab0262 0x1643128473028e) (w 0x3a443c8011090e 0x1f2c120800511c2 0x35202cc02d04ba 0x32cc6808051046a)) (q (w 0x1cac36186751296 0x1fe12d80e90e6e 0x165c1f082e90031 0x1eb469f896d159a) (w 0x3a445d89111142 0xd4c3f7800511c2 0x7ec02040878d6e 0x1adc0438407019a)))) (q (q (q (w 0x1060a38011095e 0xf641398c9b0fdd 0x4b4098810706d6 0x10401c8b410156) (w 0x23c43128473028e 0x228402c807f182a 0x442fd891d1222 0xc48388bb10f2)) (q (w 0x1447080e90406 0x11c12e87cb0482 0x2b944674039805a 0x1447080e90072) (w 0x2fe401940038006 0xce247848908a6 0xe645d85290165 0x256c020ca6115b9))) (q (q (w 0x14467c86bb0d82 0xcc01c824b04b6 0x2284244848f0926 0x143c0b780e91222) (w 0x14a400288e105da 0x35cc00f40339176 0x1f2c47681470086 0x22ec48888a100ba)) (q (w 0x189400288e101d2 0x11200fc44111e2 0xd741ab8d950de2 0x92c12d85ed11da) (w 0x1fbc251801f04ba 0x21e448888a1085a 0x22ec074852905da 0xcc243800511c2))))) (q (q (q (q (w 0x442fd802d0006 0x33e42fb401f923a 0x15c45478781078e 0x11cc0a380430c1e) (w 0x1274251805d0f96 0x5bc07488a10fde 0x1447082ed0a1e 0x189424388bb0a52)) (q (w 0xb4001803311e2 0x21e4008891d0bf6 0xf5a01cc3e5003e 0x10e65582b303f6) (w 0x13ec36087810081 0xd4c021827319e6 0x127425187ff19f2 0x1a840a384e10fde))) (q (q (w 0x974125825b0f96 0x189400f80390482 0x2284243803311e2 0x21e400885fb1222) (w 0x143c0b780e9005a 0x14a400288e105da 0xf9400188bb123a 0x36542188048803f)) (q (w 0x2bc70585f70be2 0x1894159824118ae 0x7ec0a1834911e2 0x26242b482730f96) (w 0x195c4ad86f319e6 0x1c7438a87190d86 0x44450801f0782 0x80c176802d10f2)))) (q (q (q (w 0x1447082f701d2 0x22ec48e80030a52 0x107c588401f87ca 0x1db4125825b0bda) (w 0x3046c4863f145e 0x143c0b7801f119e 0xb448888a101d2 0x14a400288e105da)) (q (w 0xe45d891d0006 0x339c01b803f1735 0x134c361832c803f 0xe7c17a87371b3a) (w 0x3a4101801f055e 0xd41cf8018803f 0x7c54b8941133a 0x228422284530fde))) (q (q (w 0x238407483131222 0x7c2024033800a 0xcc3f781d31892 0x247448888a1005e) (w 0x238407489230626 0x97407c401f800a 0x29dc05587cb07b2 0xc038841d0562)) (q (w 0x144708dbf1246 0xbe43c80110c4a 0x2d041df82d507b1 0x4431280e90006) (w 0x36fc491877b0f96 0xbc46783db0406 0xce43c800511c2 0xfb428d8d190e21)))))) (q (q (q (q (q (w 0x1f2c01984410a5a 0x233c06083db0ef6 0x23846df8923005e 0x443128203000a) (w 0x82419c402f90f2 0x51c3e5809100aa 0x3a41c8841d05ae 0xce312800511c2)) (q (w 0x5dc0198d71119d 0xbc24384af0d6e 0x21e4008801f11e2 0x241c6df89230006) (w 0x13b200fc00511c2 0x62017c0e91716 0x24ea019c0e91b6e 0x9444a833f0aea))) (q (q (w 0xcc01780af1452 0x1574222845305ee 0x28c25e402589ce 0x1ad4143894f0e82) (w 0x29ac02d86ad0d66 0x1eb412e80911312 0x52405581cd0f96 0xe4403887ef028e)) (q (w 0x139c01288f10c4a 0x22842e8855111fa 0x21e42fd891d1222 0x3a410185010626) (w 0x14470801f005a 0x62012c0110006 0x22843f785db0946 0xf6c30980c11222)))) (q (q (q (w 0x112400288e10406 0xb401288cf08b2 0x31240194025803e 0x244445087ef03a6) (w 0x238417b802d01d2 0xbe2808551000a 0x1c40a380ab0b05 0xbc47886250722)) (q (w 0x7c0168879123a 0x44001800511c2 0x13b40998cf28007 0x1c4450386c30cea) (w 0x3041ed83ed160e 0xb40128003119e 0x442fd891101d2 0x3fa001c00511c2))) (q (q (w 0x1734231401182f6 0x7e00288e10006 0xbcc4a584ab1269 0x944639863f0d5a) (w 0xa043f7402581ea 0xc00f88cf01ea 0x238448888a1123a 0x24b42424003800a)) (q (w 0xe44191401f969a 0x18dc1e585d1083a 0x31fc4a58c40805f 0x16444a382270d5a) (w 0x3a4159800b0482 0x1b643e581fd0c6e 0x13d401788cf0406 0x248c00288e10006))))) (q (q (q (q (w 0x11fc0c1400b8052 0x96c52a815b02be 0x2bc2e68c051246 0x8d40b5816f00aa) (w 0x111c54b894101fe 0x38c48888a10406 0x238417687ef0926 0xc43c81fd000a)) (q (w 0x195c4d681d5119e 0x1c7438a86c30cea 0x1fbc2498907011e 0xbe00288bb11c2) (w 0x255434f80dd1861 0x62019c49301c6 0x219426282e908a6 0x1b0453087331286))) (q (q (w 0xcc26986931376 0x2dcc47e83970ca6 0x8fc566892502ae 0x38c48888a10406) (w 0x140445d87ef0926 0x144708dbf1246 0xc279887903fa 0x2f435c402f805e)) (q (w 0xbcc00c8c050aca 0x2194667816f0a2a 0x332c2238943161e 0x253c4a58747070a) (w 0x38c336866b1272 0x6627382030926 0x119427b83a9134d 0x2c3c1fe84530aca)))) (q (q (q (w 0x252c3a38ccb00ea 0x2bc00e81030926 0xce071801901fe 0x37842298c1708c9) (w 0x74081849300ea 0x57c52a403581c6 0x33cc1458c0504b6 0xd438e86c3088e)) (q (w 0x2bc01986ad0e56 0xb400c80ff003a 0x122c46785d111fa 0x38c48888a10406) (w 0x241c01783130fde 0x255200cc00511c2 0x2dc4139843d1546 0x16ac08a81af197a))) (q (q (w 0x2c9c2ac81350ee6 0x174431181210b0e 0x381c46789250f96 0x1fbc071848b047e) (w 0x21e40fe802f09ea 0x646df89230006 0x141200cc00511c2 0x22844b88d3f0866)) (q (w 0x249400184730b3a 0x1f2c45d82ed1a72 0x1447080e30396 0x21e401489230fde) (w 0x165a017c01911e2 0x233a019c6b70102 0xc019802f1492 0x22ec1768d39124a)))))))) (q (q (q (q (q (w 0x238407181cb0f96 0xa449187ef000a 0x241c43c801911e2 0x61c0e28140805f) (w 0x3ac33b875b0b02 0x8d44328ccf0c0a 0x19ac3438a610f36 0xba465986c10d86)) (q (w 0x34e40e5828f1456 0x249425285e101c6 0x238401785010b52 0x18dc3f7859d000a) (w 0x23c401489230006 0xbe45d88790032 0x2c9c30382271bd9 0x13d40fe800b0b62))) (q (q (w 0x51c00183cb0c6e 0x249400c88f110f2 0x1f2c66888cf1842 0x1fbc07180030396) (w 0xa4491800511c2 0xbc43c801911e2 0x2e27a81608007 0x1a7413c857f19b5)) (q (w 0x6602d86430c92 0xa6001804b0059 0x279200cc0570031 0xc23180290182) (w 0x1842001c00511c2 0x2b430840298b26 0xa60148773022e 0x363415a84a90d49)))) (q (q (q (w 0x1b4c3c4870d0f2e 0x8bc001402d84a2 0xce11787b6805f 0x4ec2ae85c511ad) (w 0x142e188e30406 0xd600288df0006 0x1cdc22a8d7b1b99 0x1a6c33986750daa)) (q (w 0x1244490891904ce 0xeda01bc489091e 0x6ec4bf873701de 0x1a7c4aa866b0cea) (w 0x3a434d824904b2 0xdc13380b91bae 0x233201bc0350006 0x3d401b80398b8e))) (q (q (w 0x25a201bc003006a 0x3a44aa8273193a 0xfe24380b90006 0xe7c2e189150581) (w 0x6ec39b84c70996 0x96434f89550cea 0x375c074869b0492 0xc133803f0172)) (q (w 0xfc1278dd6807f 0xdc00180f50072 0xd601a8e07006a 0x33e46a285b70be1) (w 0x1cdc3c6827b14e2 0x13e405e80af0e3a 0x440118ca51892 0x36dc2e187cd0ed6))))) (q (q (q (q (w 0x1f143e387b901d2 0xc3e48033000e 0x4601a80050f7e 0x2e42d7824f18e9) (w 0x1f04001800511aa 0x1418440118022 0x1415f40338006 0xc0088ac1006b)) (q (w 0xde11788768023 0x460198e070021 0xa242f884a119f1 0x25fc3c68d330f4a) (w 0x19f410a86ad0cae 0xe62f085730406 0x93c002859f0fc5 0x2e41278c750172))) (q (q (w 0x48c00140118022 0x1062e38002807f 0x5bc3b6841f13d1 0x11242f6824b04b6) (w 0x18fc4da8d8908b2 0xf6c10180e9191e 0x1ec2021c52905da 0x143df82511b82)) (q (w 0x4401f802f0f6e 0x11600380d68023 0x31d450a816d1451 0x3784226404784a2) (w 0x1c7439b80bd015e 0x8e128802318ea 0x99c3528047067d 0x123c244825105ba)))) (q (q (q (w 0x3a41fc40238046 0x12628987ec808f 0x8bc436848b10d1 0x12e01980410006) (w 0x23a2028c69711a9 0xbcc51c404d809a 0xf6c22c8b1119d2 0x158467440598bc2)) (q (w 0x96c02c8b07154e 0x178401c867d0496 0x220c011403987b6 0x1c2f5804d1192) (w 0x2264020800500a2 0x8e001803f0096 0x3dc5f080e90049 0x166322844908b2))) (q (q (w 0x23ac46182810fc9 0x1402880231116 0x8e01f804b0082 0x17ac477838f0095) (w 0x8e0118041007e 0x146020802f10d1 0x99c38a820d0085 0x30417683db18aa)) (w 0xcc00181390087 0xc030803f00a2 0x5d8046 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,103915527053364),(1,2031669),(2,1761333),(3,2040039),(4,631424684523279050668852641940),(5,8892344072204908527761),(6,14631420108),(7,1585335794821365789),(8,16107405365),(9,123709488275657),(10,5192925804921273132636621099344073),(11,42374193279915638645479729773864812701),(12,172881056756101831427892342781067359559689),(14,18790662149),(15,436900845800570897),(16,38387896287281850008354895),(17,16107962421),(18,11510507473688670336888876976058226596034122072086),(19,95044101707482679588515632277955637601420427810840629),(20,5172628537014318862675250055979163),(21,70126220946839223790018693),(22,577139998327925726518373498678005742444597),(23,1581109),(24,3468379734761185288199),(25,5771886645),(26,16980385845),(27,136905304703040),(28,172884213875445638383925652472755619282964),(30,153936527155207),(31,1015861),(32,1744949),(33,37783101291036416148054069),(34,16711123046),(35,572025877991792693),(36,72540235212884004619952188),(37,15032909877),(38,76170813146918416009404469),(39,1135023659967586357),(40,5637668917),(44,2564874278049650225992569406423972102258827317),(46,1080973869315522613),(49,2031639),(50,70126220870269782511984775),(51,871594416375427377095636434975),(52,21103644603739337658778825546034151455),(53,8301940153461960220805),(54,1116962533086560321),(55,13490069641),(57,16979255381),(59,277323052425788736680382013444),(60,9408924968811891458263),(66,53171655412403580108436261442482085919),(73,21104030014093996422269803700605632556),(78,4686036006804967137333),(79,423374101181276179),(80,47525620721578902731620967330032607246),(83,61964717119177838510112915),(93,871612556682229075378531115037),(97,1042377552306031885563141128214),(100,37782916796577929578946591),(101,86321663205428),(103,86321663090740),(104,9298167925025503092800),(105,3991987216445864941503620972782266137371426860),(111,9445881507353758081184),(115,16710942750),(118,136903559970902),(120,3579060197555651731470),(122,8322211925),(132,11806335077677747380245),(133,4686022491058282995759),(142,152464114477142015958780081212701322723377),(143,12483674284),(146,4612068857383009550348),(147,5839167517),(148,8302030241950000717958),(149,70125999572398989697589393),(155,968384434159108228),(158,86442881931259165720920081),(167,6247229765882061438279230744051718),(168,8486484176836352336015),(172,1581108),(182,21542658055),(186,15503581351),(188,4612122914325855911956),(190,4649875533854591027643909413584288548213080108),(193,1044931881714614408),(194,262474421304599456974683562005),(212,63473212974265539158703144723340951583),(213,633901471333153050184327495884),(216,1783521666820161580),(218,314473646385435442613838282814),(225,572025877857574941),(228,139654687866964),(232,15385071002865149583433),(236,16040190086),(247,1032479775533247784055673954340),(250,72846340961486832418758792),(255,16174686353),(260,15638257865),(270,1744948),(275,1117016417478754461),(279,2040001),(280,176475978645535),(283,963839045505916981),(284,38388006967745193089605705),(285,8892371093252916764838),(290,9408924968811555791005),(303,77380403053824954267336861),(307,67),(315,1441220604597854239),(320,2535581006945081635034288777240607),(321,136904230830164),(328,1265580220942393389),(329,15089999660526313381934),(333,15385147560759206051860),(337,2854841154172281938008480652315249655596810441),(348,262474421489161483201370275844),(355,7821982485040664682549),(360,2535563674878206209884790857408543),(370,1026937276964839556),(376,9798992004),(381,3837283095438514372616),(382,6653437518339196800118881595760708),(392,9445881510102470025350),(397,9150287690828868132929),(410,97020208170713515693719583),(415,15053020595190753755202),(421,7748194942241286634869824764084240),(422,77078319244940828349309135),(423,16644038743),(424,2072628),(428,1876020),(429,1824004582758588422),(431,1015860),(440,1026937276494618756),(442,138554371768461),(446,572024230267854908),(449,519972560685190730473846523740230540312606),(454,1157548813722067094),(457,2292174755704676234238833057022001),(458,1787969188669833225),(466,14227914836),(473,420610109544294034534921802653665629536309),(476,3137823),(477,1085491219885859020),(500,1148544913673740489),(508,572025876515299350),(522,1387141674136117293),(530,37783101282031965672456265),(533,123315119551120690450546719),(541,465523892287816603229916375061740881362950),(564,963817604962066485),(570,14020088513050473668653),(577,68010268698601747129802897),(589,32040297747438611536027701),(598,1148550411634614487),(604,13134568225872584286281),(605,1135034113918247005),(612,414377898384998420),(617,1769950940997263366),(618,1540284404982276118),(625,277320634131324067962964557833),(629,38387896201690913341390870),(633,16175145191),(634,16175145161),(636,68723839295510),(637,1860034479557951510),(638,2576128491666883062675690609803295),(641,1008922871139590228),(645,116553870221375),(648,1319590975911280644),(649,4686035992508765798431),(651,1237125),(655,126035128889805807785943100),(663,792359005804023688162142953537),(665,1117019159009239113),(667,8302034751047588880529),(669,16712081641),(672,4259959583221098882875005880376703442772959248),(673,8892344039765556953224),(676,53332153114655),(682,35738154844191),(706,13208332683068834390054),(710,125732454690528032190963780),(717,1396163717603049503),(733,4686022485558174400572),(740,2039860),(747,38388006967746293205024828),(750,37783101282031966075134025),(756,140754601893951),(769,108203546837467422681391177),(798,18790735880),(799,391859901523525685),(802,563000536660975669),(804,1823994134176776196),(806,1032479775865302696978226421780),(808,170432825442335),(823,3449113),(825,3514649),(826,3547417),(829,3318043),(846,1783483730447679532),(848,1819512527466643500),(853,2271773491464582780496249394085892),(855,1441220604597764125),(859,1148554259522642124),(865,3547447),(869,4685765755088364814344),(876,4612077878327770497053),(879,1711436585126035507),(897,139104865665236),(901,47834460635156),(903,11438134387407160565782),(921,3514721),(931,3383655),(934,3481959),(936,2941239),(940,1441220604597739537),(955,3468379737512246419487),(956,633893310309008307946192019476),(958,8523538463),(981,35736678293512),(1024,436899747228794911),(1028,1878069770868924493),(1036,3210026235790146920468),(1074,188022595969055),(1082,108505778346419773397311553),(1100,563003285440045109),(1101,1585320401255964703),(1103,119687825583426245176467500),(1107,20804255763),(1108,72845344589573134576918664),(1125,267426484283635819374929559620),(1134,563012082002829357),(1172,175926223011871),(1180,3416421),(1182,423386198426435604),(1189,3383639),(1191,3383607),(1194,34088417411092),(1196,37783101282028116576313361),(1197,3416445),(1201,153937332396051),(1202,18791194644),(1211,571992889354346504),(1215,3383679),(1218,479138343962291101425352960164701283926060),(1238,3416405),(1243,176477925204030),(1250,391859901523542054),(1251,1720444885033402430),(1254,1720444885033271361),(1257,4686022494354267422768),(1268,262470492037476332793191841836),(1275,3416373),(1286,38388006967746293205024816),(1288,633901471333153050184327495877),(1289,314470321470415540720478142508),(1293,4612235516959917588540),(1295,3121509),(1302,1148550411634614491),(1304,4686035995257544867871),(1307,572004987136647221),(1309,1441221704109391903),(1310,3449161),(1322,169328817643556),(1328,3514711),(1342,292768063861080086),(1343,572025878327337020),(1347,414377899123269652),(1350,1860039978256965663),(1356,1585335794821341257),(1357,1396185709312221237),(1359,463918596079820820),(1376,16913473660),(1380,1860056471401144342),(1381,2629913),(1387,414377900465373204),(1392,292768063860949012),(1393,170428664692767),(1397,8892371098751414640836),(1399,1878069772278399068),(1403,14020088513050473963612),(1407,56629748187143),(1414,207993875794555023565875363844),(1416,2535563671855448907461402672087084),(1421,475398294931304449783636688916),(1430,8855401035659521876039),(1438,122601385664532),(1439,15385052987366054699085),(1443,1585329197751640141),(1446,153936527015953),(1447,1585335794821406800),(1454,72846340934460285912645768),(1458,1148557009375445182),(1459,170427591024662),(1461,136352931848208),(1463,13208337187768912715823),(1469,170978420686879),(1470,1148550411634532553),(1471,1117003218305491076),(1478,14020097521898996146268),(1479,1441187618040832017),(1481,1531274456948449348),(1482,292768064666255380),(1483,292768064666238984),(1486,1004350551363862548),(1501,25703202835),(1510,1117024664284897353),(1519,574473094970082798742581878982),(1524,4624924243810295344893577338617988),(1531,16643530815),(1534,170428664791071),(1542,881501563393400308432514744324),(1549,1441221707330756625),(1552,572004987136548895),(1553,574473095154568256077478568134),(1569,2064508),(1592,175926222913567),(1593,1387177410411634741),(1597,77380144799411771899830473),(1602,8117288054694580748349),(1604,175926223011899),(1615,423386198090965012),(1616,68010268680581851062206621),(1624,1819512527936544812),(1626,14094852773212156780609),(1654,153937466613768),(1655,193520556818509),(1657,170430141284405),(1660,309519165997544756919495245870),(1661,14093884498193834369086),(1665,1315079681447600149),(1680,12544348975607361216585),(1690,11806479219254303899693),(1695,136352864796681),(1699,14020088513049668362285),(1700,8302030241949530955840),(1701,1711436585125814331),(1706,227056332455986),(1717,423386198091218992),(1731,1842018981268070406),(1732,1062184593451192378466970550292),(1739,136349911523349),(1745,33853833920188962826453008),(1756,4612122914325990129684),(1758,11807303351597028188180),(1760,391848905736101919),(1764,8191345273908451582099),(1770,32988905783316),(1799,886464203882927368394676707396),(1809,4686035995257544630301),(1810,4612172442925433061398),(1814,38388006967746293205090369),(1822,13134644792563942072388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x21f42e28b9d002d 0xfc00880e90072 0x21c443988630846 0x8bc43580c1000e) (w 0x14001802300ba 0x2304234803980a2 0xb1a02ec0050082 0x17401f80390082)) (q (w 0x240c14087e880c3 0x22da038c0071126 0x1c13380590086 0x1d343014043897e) (w 0x9c10a802d0b7a 0x116406082510766 0x842b986450892 0x1c2010c3db0bc2))) (q (q (w 0x10400180610086 0x17401f80390046 0x1c04e88c6804f 0x1f840558818805b) (w 0xb446985c50012 0x82004c2510532 0x94428987eb0fb6 0x86128851301ce)) (q (w 0x99c3568d550049 0x80c63980e91b82 0x112422c83db04a2 0x8403880258c8a) (w 0x17401384bf0012 0xe401180410006 0x9440244009807e 0xfc00288df006e)))) (q (q (q (w 0x18fa010c0090006 0x9440038905165a 0x237c02088cd006e 0xc004803f000a) (w 0x171459e8016804f 0xa6406080270846 0x237c02088cd006e 0x844908011000a)) (q (w 0x2601180030012 0x1407682370065 0x3a44aa40118006 0x34458d886c802f) (w 0x8606083db00e6 0x1de2011c0c1153d 0xf2c2e2834d1a92 0x21f401188670846))) (q (q (w 0x1b643db87d91842 0x1cc004853b0406 0x21c400880c101ea 0x1440178003000e) (w 0x18cc01040238096 0xc02880230c62 0xa0a010c0110012 0x1b0c530879b196a)) (q (w 0x840018a9b0d82 0x11400140238022 0x5c2f4893c804f 0x27a2016c01101d2) (w 0x13546de848719de 0x252c36a873716ca 0x9cc13a827b13ee 0x19ac339867505e6))))) (q (q (q (q (w 0x3fc01680170cda 0x4407482670012 0x1aac0458102802f 0x90c3bb803b036e) (w 0x3c46b5866b049a 0x140c13e8a8d0aaa 0x5c05e80af0fc2 0x234446488c311a6)) (q (w 0x242ce80270082 0x8c07482030042 0x5bc0f540178022 0xa745a6814f0b0a) (w 0x1b3433586ad0e9a 0x32c467984fb0d7e 0x80c57f82ed01d2 0x17ac020804e8047))) (q (q (w 0xa7200bc021002e 0x13ec36686ad082a 0x192435480230a16 0x375405e80af09a6) (w 0x3a4101859d15fe 0x231c17688c904a2 0x2401a8ac10082 0xc00382670042)) (q (w 0xc42011c011002e 0x76c19b818300a6 0x33b414e815b00aa 0x27dc33986cd14aa) (w 0x9f435d86c1129e 0xfe446987e117fa 0x80c003853b000a 0x84128801101d2)))) (q (q (q (w 0x22b41e580030846 0x5c011803f0082 0x11c01240058012 0x226403983e5009a) (w 0x1c008802101ea 0x28dc00840178006 0x126a011c0050042 0x1ad46aa8d89004a)) (q (w 0x80c63980e90d5a 0x3d444c80c107b6 0x44010800504ce 0x11c56040058046) (w 0x8400480050c4e 0x5c0e480030022 0xc00286310c36 0xe6c1c940038012))) (q (q (w 0xeea002c5a10b46 0x4a46e44009878a 0x5e00183588023 0x1722010c00302b1) (w 0x8443c40238006 0x9e5bd8ae2804b 0xcda016c0030439 0x5c453e402f826e)) (q (w 0x2a1c19f811d1b0e 0x38413e889b09f2 0xce2638b4f06f6 0x9dc4a78b6713d1) (w 0x226c152866b0522 0x38413e8067066a 0x2a642638b4f06f6 0xe7c67c8aee806b)))))) (q (q (q (q (q (w 0xa1c33685b707ba 0x3fc6dc81790516 0xde070844f150e 0x30a01cc0f501d9) (w 0x24a471286d10ac6 0x24a201dc0e104fa 0xc1af403f866a 0x10e00183508083)) (q (w 0x2c32000c0030001 0xc60640458006 0x12600180ca808f 0x340a025c003019d) (w 0x28409e40038006 0x2c44215867b0106 0x91c5c782930d42 0xee4224845904aa))) (q (q (w 0x11643ac82a10352 0x1245bf802e809b 0x5bc061402f8096 0x12613f80e10ca2) (w 0x2c4271818512ed 0x2a1c638827704aa 0x1f2a025c27f1462 0xa440c2404f8386)) (q (w 0x1fbc543863d04ee 0x129c56440519222 0x1eac3f740539622 0x4600882f080b3) (w 0x5bc0c28b1115ad 0x186011887880bb 0x1b2a033c0231239 0xe4381407181c2)))) (q (q (q (w 0x16c07d40399886 0x11d435081850c92 0x19bc11088a70b72 0x5bc0b8894f12b6) (w 0x29f436686cf0da2 0x16e27c81e5054a 0x61402e82f30e15 0x1ce07483db01ea)) (q (w 0x15d43b385ed0009 0x30c264833b067a 0xec12a818500ba 0x2b8c5fe816f0b7e) (w 0x1607084f904fa 0x34d46388395113d 0x19cc36689630c7a 0x13e400286c1129e))) (q (q (w 0x241c3f780e104fa 0x233a002c9110a66 0x20241c1403b805a 0x274a03ac9ad1a42) (w 0x248a03fc9e903ba 0x23c4036844f0086 0x19bc39980ba80db 0x1b3c36886d5135a)) (q (w 0x21e4036803a8103 0x5d411d403b8042 0x1e4c2f681d080db 0x9fc2f089cd0b76) (w 0xbac1bd88ca8107 0x91c12a85ed1622 0x21e29382c909ce 0x253c4bf804900e9))))) (q (q (q (q (w 0x1b3436786d10ace 0x20c04382a11436 0x1784293810b04fe 0xee011803a8093) (w 0xcfc1238d87172d 0x1d622c84491622 0x1fba041c01711f9 0x8c47e40878a92)) (q (w 0x287c25c408b802e 0x8c470408f8bde 0x904083812e8123 0xdd42438a1b09d6) (w 0x11dc00a8c7b0ab6 0x17ac2fd82a30682 0xf2c20b80130bc2 0x5600b84f50076))) (q (q (w 0x2f7c2068001014d 0x7d4575806d16fe 0xbc009802b0606 0x5c27a84170796) (w 0x17bc2b281a88057 0x19ac4ad897f00db 0x321204bc5e10cda 0x13442dd84eb020e)) (q (w 0x27601d8487099e 0x2a1c07f8acb0099 0x38427c827f04ce 0x1b2c0f081848143) (w 0x384488826700b2 0x287c6a340598fde 0xb0c34786a1008e 0x15402b8b5d06b6)))) (q (q (q (w 0x1eb405080bf00b2 0x13e400a809d0256 0x244413387ef01c2 0xf2c017811b04fe) (w 0x42c27384f5082e 0x233c027802b120e 0x11e2f0803b0026 0x15e4ad879b00d9)) (q (w 0x1b42023c0470049 0x23c02585670186 0xec25f80490216 0x9fc13385e10116) (w 0x2c445c9404981c2 0x6cc0f089ad13d2 0x1b2c3368b3f073a 0x34fc5a682fb12ee))) (q (q (w 0x13e448882670f5a 0x233c16487ef01c2 0x25fc1a5404b9176 0x3fc5ca866b04aa) (w 0x4b202cc5e115c2 0x408f800d022e 0x1ec2d6858b0b12 0x13cc2a188a906ea)) (q (w 0x5c0a281ff07a2 0x256c4bf85408003 0x18f4365866d0cd6 0x3607085e10116) (w 0xdd411385890b59 0x3402a85430002 0x7fc02c80ab00db 0x13cc025808907a2))))))) (q (q (q (q (q (q (w 0xb44678049120e 0x22ec48885eb0076 0x13e413f808b008e 0x5c02087ef01c2) (w 0x159c0df8068808f 0xdf42dd845f0896 0x29fc013ca1b004e 0x13e402387cb04ae)) (q (w 0x22c2f087ef01c2 0x9fc020891104ce 0x6a2023c023004a 0x1b3c4bf895b1a8e) (w 0x4ac3d6804d0d9a 0xbc4838015013a 0x178420b83cb0056 0xa3c08d88a11222))) (q (q (w 0x233c22c80e109f2 0x14a024c03b005a 0x1c433581e103ba 0x24443d68d3f169a) (w 0x12e45d80e11142 0x16402a80ab0001 0x241c0258089001a 0x22c02488bb0a4e)) (q (w 0x233c48885230bd6 0x13e4147803b005a 0x1fbc023844101c2 0x2eec00c40018082) (w 0x145c1c6400d939a 0x1fa00cc01705ca 0x127c00c83531426 0x4a426e800d094e)))) (q (q (q (w 0xce419b830505fe 0x105c27c802d00aa 0xa3c070809d0076 0x1b0c02b400d8bc2) (w 0x3ec0c286510d76 0x27409587ad001a 0xbc4838015012e 0x178420b83cb0056)) (q (w 0xb446788a11222 0x38427c828f0076 0x3653f82550fde 0x77440484fd1591) (w 0x2d34365866d0cd6 0x228448887ad1a7e 0x1b200ac8bb01c2 0x5404483d103fe))) (q (q (w 0x149c54389070156 0x148c2f5800d1176 0xec01688cf1222 0x1fbc07084f9051e) (w 0x5c0458a7f04aa 0x21e402380410002 0x13e401340018042 0x3842f082571c46)) (q (w 0x1f2c3f78025051e 0x10400089111142 0x19c04880230116 0x1e52000c023069e) (w 0x51412f400d8186 0xec00988cf009e 0x42ce85eb0c72 0x271a009c5fb0532))))) (q (q (q (q (w 0x28ec04981df001a 0x469a80e104ee 0x22ec11c87ef04fe 0x244460d87ad0026) (w 0xb4467800111fa 0x352c049400d802e 0x256c4e38475171a 0x178436686cf12fe)) (q (w 0x233c00680010aba 0x23f4488827f005a 0x8c00b82670082 0x3407688e0801b) (w 0x5600688e08027 0x24e406983151c79 0x78c3c9824706f2 0x283467d85d7036a))) (q (q (w 0x14942738e2d10ea 0x5400388d90ae6 0x400985e10aba 0x9fc00688db11ae) (w 0x1df40108061002e 0x2fa2000c0230fde 0xdc2003c0171942 0x1b34084400d802e)) (q (w 0x124c4008a8d193e 0x74022401384fa 0x2a3464f866b013e 0x4e07484930026) (w 0x1b0440487330065 0x389200ac44f0d76 0x61400cc56704aa 0x2a1c27c801515c6)))) (q (q (q (w 0x5622780e104fa 0x1fba010c2471911 0xc4c4888267002a 0x20c020802d119e) (w 0x2b8c0be86ba802b 0x31c40c2849703be 0x157429280370192 0x9e010844f11ba)) (q (w 0x9c27c81850461 0x23743f780e1006e 0x2444133844f002a 0x20c020802d119e) (w 0x1c2358150802b 0xf3429b84830132 0x1eb45b5806b028a 0x9f4638805b03b6))) (q (q (w 0xb4467891104ce 0x18c20b84b30a02 0x544788245123a 0x402088e1124a) (w 0x2ff422086de800f 0x1eb44a7895b0906 0x1c02d86cd0d9e 0x24742ae87ef04fa)) (q (w 0x23c412284b300c6 0x24944888267002a 0x10401688cf11c2 0x1da003c0010106) (w 0x67c046801b06f6 0x1abc082800f098e 0x20418d866d0e5a 0x365c488829b024a)))))) (q (q (q (q (q (w 0x233c3e5845d04ae 0x7641ba8094801f 0x2c0ff8a110b66 0xf2c27a814b00de) (w 0x308c06f8305002e 0x13d431083cb00f2 0x2472005c017082e 0x3c478800b0636)) (q (w 0xc4c01688cf000e 0x20c02085eb0532 0x1e00088e1124a 0x368c5b7875116cd) (w 0x233c16887ee8017 0x22ec4888267005a 0x1d2007c0070082 0xbec0b88051073a))) (q (q (w 0x244402f8b8f0f56 0x24a412a827d01c2 0x31c449482550016 0xb24293891104ce) (w 0x22ec041802d119e 0x10407084f9000e 0x16fc6a3805c8017 0x2ff4571870f1c1e)) (q (w 0x253c3a3895b147a 0x2c36686cf0da2 0x139c13380e109f2 0x12cc29389110082) (w 0xb446782c911c2 0x188400388bb0106 0x3c4788925123a 0x10400287ef0002)))) (q (q (q (w 0x233c00388bb0a02 0x3892002c267005a 0xae2003c91d0aba 0x298400e896310ca) (w 0x1aec36088090ce6 0x64039859b138a 0x99c13e80e909f2 0x1401688cf1222)) (q (w 0x163f780830082 0x2e3c01087591309 0x19cc33a86d50e6e 0x7c5a6848d092e) (w 0x2d9c6d1400b81c2 0x95439b8c710d86 0xd419a800b048e 0x22ec3f780e1007e))) (q (q (w 0x1674488826716fa 0xb425d83a51246 0x241c02184ad11e2 0x449288e1000a) (w 0x2d1c404872c8017 0x256c3878af6801f 0x21436686cf129e 0x324243848d092e)) (q (w 0x1fbc227855d01c2 0x1042f5863b001e 0x23f448882670532 0x12fc00283a5124a) (w 0x4016800b123a 0x1bbc17e400f802e 0xb2419d88090746 0x2c442ee8392802b))))) (q (q (q (q (w 0x2c41ca401b83be 0xe6c2c682fb0c9a 0x1a7437580150036 0x31c469a81df0526) (w 0xb242ae80211252 0x144200ac27d01c2 0x2fc0588003007a 0x7bc3378ae304aa)) (q (w 0x1b444a7851f0c9a 0x1fbc00a86cd0d9e 0xfa449188bb179a 0xe9400788f10086) (w 0x23f44888267005a 0x23840028907124a 0x400b800b123a 0x19ac018863c8007))) (q (q (w 0x1fbc2498013151a 0x2e133800307ca 0x1400580870749 0x121c4db400b8006) (w 0x2fdc0d586090a5e 0x161c3108a2d0012 0x23c4492890709e6 0xb41fb87030016)) (q (w 0x400b8003000a 0x2024432843a8013 0x1b3c0b6894b09f6 0x3e07483db0d9a) (w 0xccc03283010021 0x26c03e800d0d6e 0x2dac1e6814500d6 0x31c40ed81e50f5a)))) (q (q (q (w 0x244445d8209001e 0x2c4788907124a 0x49c3e583f70072 0x23f4002802d074a) (w 0x9f4004891d0006 0x3600080170fde 0x3e4b2864d0cd9 0xbec14b83950361)) (q (w 0x13740148397047a 0x4b403d807d0d6e 0x3c05580b10262 0x109c22087ad028a) (w 0x2f34164842512b2 0x64120800d0626 0x1fbc13e800709f2 0x249448882670532))) (q (w 0xe400588f1120e 0x1f2c07483db07ee 0x1401683a5024e 0x2448e800311fa) (w 0x940118001002e 0x46 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h12 h16 h20 h27 h28 h44 h58 h59 h64 h79 h92 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3989,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1228,(R (R Z2195 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z300,Z4080,Z300,Z300⟩,Z1561,Z2379,Z3456⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4147,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1797,Z2594,Z3675⟩,⟨(R u92 Z1035 92),(R u37 Z1970 37),Z2829,Z3873⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2263,Z3298⟩,⟨⟨(R u1 Z417 1),(R Z4097 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2399,Z3524⟩,⟨⟨Z690,Z4164,Z690,Z690⟩,(R Z1839 u44 44),(R (R Z2646 u113 113) u123 123),Z3742⟩,⟨(R u21 Z1080 21),Z2022,(R Z2880 u64 64),Z3901⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4032 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1500,Z2329,Z3319⟩,⟨⟨(R u12 Z475 12),Z4114,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u101 (R u65 Z1698 65) 101),Z2437,Z3578⟩,⟨Z750,(R u101 Z1889 101),Z2683,Z3780⟩,⟨(R u21 Z1143 21),Z2049,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3952⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4049,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1529,Z2351,Z3380⟩,⟨⟨(R u27 (R u12 Z518 12) 27),(R Z4130 u60 60),(R u27 (R u12 Z518 12) 27),(R u27 (R u12 Z518 12) 27)⟩,Z1754,Z2485,Z3639⟩,⟨Z903,(R u37 Z1913 37),Z2767,Z3825⟩,⟨Z1196,(R u57 Z2076 57),(R u57 Z3106 57),(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2218 u105 105),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,(R u27 Z1566 27),Z2383,Z3467⟩,⟨⟨Z619,Z4152,Z619,Z619⟩,Z1808,Z2604,Z3708⟩,⟨(R u21 Z1052 21),(R u101 Z1987 101),Z2838,Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4020 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1431 92),(R Z2274 u76 76),Z3302⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4101,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u92 Z1637 92),Z2404,Z3546⟩,⟨Z718,Z1845,Z2653,Z3756⟩,⟨(R u85 Z1104 85),Z2026,Z2906,Z3907⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4037,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1506,Z2335,Z3325⟩,⟨⟨Z484,Z4118,Z484,Z484⟩,Z1726,(R (R Z2459 u16 16) u64 64),Z3610⟩,⟨Z823,(R u101 Z1894 101),Z2691,Z3786⟩,⟨(R u85 Z1156 85),Z2053,(R u122 (R u121 Z2976 121) 122),Z3957⟩⟩,⟨⟨⟨Z179,Z4068,Z179,Z179⟩,Z1540,Z2358,Z3417⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4134,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,Z1770,Z2511,Z3649⟩,⟨Z934,(R u101 Z1934 101),Z2776,Z3829⟩,⟨(R Z1204 u20 20),Z2135,(R u57 Z3118 57),(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1309 u28 28),Z2250,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z378 u16 16),Z4088,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1577,Z2388,Z3496⟩,⟨⟨(R Z643 u5 5),(R Z4156 u60 60),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1817,(R Z2620 u59 59),Z3715⟩,⟨(R u85 Z1065 85),(R u101 Z1997 101),Z2842,Z3881⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4024 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R u37 Z2284 37),Z3307⟩,⟨⟨(R u12 Z463 12),Z4105,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u92 Z1649 92),Z2413,Z3566⟩,⟨Z723,Z1866,Z2675,Z3761⟩,⟨Z1129,Z2031,Z2910,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4041,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1513,Z2342,Z3333⟩,⟨⟨Z503,Z4122,Z503,Z503⟩,Z1732,Z2471,Z3616⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37),Z3792⟩,⟨(R u85 Z1167 85),Z2057,(R u122 (R u121 Z2980 121) 122),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z261,Z4072,Z261,Z261⟩,Z1548,Z2366,Z3436⟩,⟨⟨(R u27 Z531 27),(R Z4138 u60 60),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1775,Z2557,Z3654⟩,⟨(R u27 Z956 27),(R u101 Z1938 101),Z2806,Z3833⟩,⟨Z1217,(R Z2142 u58 58),(R (R Z3180 u58 58) u64 64),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4010,Z35,Z35⟩,(R (R Z1314 u28 28) u58 58),Z2255,Z3294⟩,⟨⟨Z404,Z4092,Z404,Z404⟩,Z1606,Z2392,Z3517⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4160,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1825,(R (R Z2642 u113 113) u123 123),Z3721⟩,⟨Z1076,Z2016,Z2856,Z3885⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4028 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1470,(R u101 Z2304 101),Z3312⟩,⟨⟨(R u12 Z471 12),Z4110,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u37 (R u1 Z1672 1) 37),Z2425,Z3572⟩,⟨(R Z746 u16 16),Z1870,Z2679,Z3769⟩,⟨(R u21 Z1133 21),Z2043,(R u57 Z2925 57),Z3947⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4045,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1517,Z2346,Z3341⟩,⟨⟨(R u12 Z513 12),Z4126,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1750,Z2480,Z3620⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),(R u101 (R u85 Z2742 85) 101),Z3820⟩,⟨(R u85 Z1171 85),Z2061,(R u122 (R u92 Z3093 92) 122),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z284,(R Z4076 u60 60),Z284,Z284⟩,Z1557,Z2373,Z3446⟩,⟨⟨(R u12 Z567 12),Z4142,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1787,(R Z2565 u58 58),Z3665⟩,⟨(R Z983 u91 91),(R u37 Z1959 37),Z2814,Z3854⟩,⟨Z1223,Z2188,(R Z3208 u125 125),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3991,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2196 u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z309,Z4081,Z309,Z309⟩,Z1562,Z2380,Z3458⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4148,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1799,Z2598,Z3689⟩,⟨Z1038,(R u37 Z1972 37),Z2830,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4016,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2266,Z3299⟩,⟨⟨Z429,(R Z4098 u60 60),Z429,Z429⟩,(R (R Z1630 u16 16) u64 64),Z2400,Z3525⟩,⟨⟨(R Z694 u16 16),(R Z4165 u60 60),(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1842 u44 44),Z2647,Z3746⟩,⟨(R u21 Z1081 21),Z2023,(R Z2881 u64 64),Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4033 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1501,Z2330,Z3321⟩,⟨⟨Z476,Z4115,Z476,Z476⟩,Z1712,(R (R Z2456 u44 44) u64 64),Z3579⟩,⟨Z817,(R u101 Z1890 101),Z2685,Z3782⟩,⟨(R u21 Z1144 21),Z2050,(R u122 (R u121 Z2973 121) 122),Z3953⟩⟩,⟨⟨⟨Z173,Z4065,Z173,Z173⟩,Z1532,Z2353,Z3395⟩,⟨⟨(R u12 Z519 12),Z4131,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1761,Z2486,Z3641⟩,⟨(R Z904 u20 20),Z1931,Z2768,Z3826⟩,⟨Z1197,(R u57 Z2080 57),(R u57 Z3111 57),(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2219 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z359,Z4085,Z359,Z359⟩,(R u27 Z1570 27),Z2385,Z3488⟩,⟨⟨Z621,Z4153,Z621,Z621⟩,Z1811,(R Z2615 u59 59),Z3710⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),Z2839,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4021 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 Z1433 92),Z2276,Z3303⟩,⟨⟨Z459,Z4102,Z459,Z459⟩,(R u92 Z1638 92),Z2406,Z3547⟩,⟨Z719,Z1848,Z2659,Z3758⟩,⟨(R u85 Z1106 85),Z2028,Z2907,Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1507,Z2339,Z3327⟩,⟨⟨Z491,Z4119,Z491,Z491⟩,Z1727,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3613⟩,⟨(R (R Z824 u76 76) u79 79),(R u101 Z1895 101),Z2692,Z3787⟩,⟨(R u85 Z1157 85),Z2054,(R u122 (R u121 Z2977 121) 122),(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z180,Z4069,Z180,Z180⟩,Z1542,Z2359,Z3432⟩,⟨⟨Z525,Z4135,Z525,Z525⟩,Z1771,Z2541,Z3651⟩,⟨Z936,(R u101 Z1935 101),Z2777,Z3830⟩,⟨(R Z1205 u20 20),(R (R Z2138 u44 44) u58 58),Z3158,(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1310 u28 28) u58 58),Z2251,Z3291⟩,⟨⟨Z400,Z4089,Z400,Z400⟩,Z1583,Z2389,Z3500⟩,⟨⟨(R Z644 u5 5),(R Z4157 u60 60),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1818,Z2630,Z3716⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),Z2849,Z3882⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4025 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1449 21),(R u37 Z2287 37),Z3308⟩,⟨⟨Z465,Z4106,Z465,Z465⟩,Z1656,Z2414,Z3568⟩,⟨Z743,Z1867,Z2676,Z3762⟩,⟨(R u21 Z1130 21),Z2033,Z2911,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4042,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1514,Z2343,Z3335⟩,⟨⟨(R Z506 u76 76),Z4123,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1734,Z2472,Z3617⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,(R u37 (R u21 Z2719 21) 37),Z3799⟩,⟨(R u85 Z1168 85),Z2058,(R u122 (R u121 Z2981 121) 122),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z262,Z4073,Z262,Z262⟩,Z1553,Z2368,Z3437⟩,⟨⟨(R u27 Z532 27),Z4139,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1782,Z2560,Z3656⟩,⟨(R Z959 u20 20),(R u101 Z1939 101),Z2811,Z3835⟩,⟨Z1219,(R (R Z2143 u44 44) u58 58),(R (R Z3181 u58 58) u64 64),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4011 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z1352 27),Z2257,Z3295⟩,⟨⟨Z405,Z4093,Z405,Z405⟩,Z1608,Z2394,Z3519⟩,⟨⟨Z671,Z4161,Z671,Z671⟩,Z1828,(R Z2643 u113 113),Z3722⟩,⟨(R u21 Z1077 21),Z2017,Z2858,Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4029 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1475 85),(R u101 Z2311 101),Z3316⟩,⟨⟨(R u12 Z472 12),(R Z4111 u60 60),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2432 u79 79),Z3574⟩,⟨(R Z747 u16 16),(R u37 Z1873 37),Z2680,Z3775⟩,⟨(R u21 Z1140 21),Z2045,(R u57 Z2926 57),Z3949⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4046,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1518,Z2347,Z3351⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4127,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,Z1751,Z2482,Z3632⟩,⟨Z883,(R u37 Z1909 37),Z2753,Z3821⟩,⟨Z1182,(R u57 Z2067 57),(R u122 (R u92 Z3094 92) 122),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z287,Z4077,Z287,Z287⟩,(R u27 Z1558 27),Z2375,Z3447⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4144,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,Z1788,(R Z2566 u58 58),Z3666⟩,⟨(R u92 Z1020 92),(R u37 Z1960 37),Z2815,Z3861⟩,⟨Z1225,(R (R Z2191 u44 44) u59 59),Z3211,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1242 57),Z2214,(R Z3237 u59 59)⟩,⟨⟨Z333,Z4082,Z333,Z333⟩,Z1563,Z2381,Z3460⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4150,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,Z1800,Z2600,Z3696⟩,⟨(R u21 Z1044 21),(R u101 Z1985 101),Z2832,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4017 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2271 u76 76),Z3300⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2401,Z3540⟩,⟨⟨(R Z697 u16 16),(R Z4166 u60 60),(R Z697 u16 16),(R Z697 u16 16)⟩,(R Z1843 u44 44),Z2648,Z3749⟩,⟨(R u21 Z1083 21),Z2024,(R Z2884 u64 64),Z3905⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1503,Z2332,Z3322⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,Z1723,(R (R Z2457 u16 16) u44 44),Z3589⟩,⟨Z818,(R u101 Z1891 101),Z2686,Z3783⟩,⟨(R u21 Z1145 21),Z2051,(R u122 (R u121 Z2974 121) 122),Z3954⟩⟩,⟨⟨⟨Z174,Z4066,Z174,Z174⟩,Z1536,Z2354,Z3408⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4132,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,Z1763,Z2487,Z3642⟩,⟨(R Z906 u20 20),(R u101 Z1932 101),Z2770,Z3827⟩,⟨Z1202,Z2117,(R u57 Z3112 57),(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1288,(R (R Z2220 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z365,Z4086,Z365,Z365⟩,(R u27 Z1571 27),Z2386,Z3491⟩,⟨⟨Z622,Z4154,Z622,Z622⟩,Z1813,(R Z2616 u59 59),Z3712⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),Z2840,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4022 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1435 92),(R u37 Z2278 37),Z3305⟩,⟨⟨(R u12 Z460 12),Z4103,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u92 Z1639 92),Z2409,Z3563⟩,⟨Z720,Z1857,(R (R Z2672 u20 20) u60 60),Z3759⟩,⟨(R u85 Z1111 85),Z2029,Z2908,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1511,Z2340,Z3328⟩,⟨⟨Z492,Z4120,Z492,Z492⟩,Z1728,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3614⟩,⟨(R (R Z828 u76 76) u79 79),(R u101 Z1896 101),Z2693,Z3789⟩,⟨(R u85 Z1159 85),Z2055,(R u122 (R u121 Z2978 121) 122),Z3959⟩⟩,⟨⟨⟨Z183,Z4070,Z183,Z183⟩,Z1543,Z2362,Z3433⟩,⟨⟨(R u27 Z528 27),Z4136,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1773,Z2548,Z3652⟩,⟨(R u27 Z953 27),(R u101 Z1936 101),Z2793,Z3831⟩,⟨Z1215,(R (R Z2140 u44 44) u58 58),Z3178,(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4007,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1311 u28 28) u58 58),Z2252,Z3292⟩,⟨⟨Z402,Z4090,Z402,Z402⟩,Z1588,Z2390,Z3501⟩,⟨⟨Z651,Z4158,Z651,Z651⟩,Z1819,Z2639,Z3718⟩,⟨(R u85 Z1073 85),(R u101 Z2000 101),Z2850,Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4026 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1452 21),(R u37 Z2291 37),Z3309⟩,⟨⟨Z469,Z4107,Z469,Z469⟩,Z1659,Z2416,Z3569⟩,⟨Z744,Z1868,Z2677,Z3763⟩,⟨(R u21 Z1131 21),Z2034,(R u57 Z2923 57),Z3944⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,Z1515,Z2344,Z3337⟩,⟨⟨(R Z509 u76 76),Z4124,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1735,Z2475,Z3618⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),(R u37 (R u21 Z2720 21) 37),Z3810⟩,⟨(R u85 Z1169 85),Z2059,(R u122 (R u121 Z2982 121) 122),(R (R Z3963 u20 20) u79 79)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4074,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u27 Z1554 27),Z2369,Z3439⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z4140,(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,Z1783,(R Z2562 u58 58),Z3661⟩,⟨Z969,(R u101 Z1941 101),Z2812,Z3840⟩,⟨Z1221,(R Z2165 u105 105),(R Z3183 u58 58),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4012 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u27 Z1362 27) u28 28),Z2260,Z3296⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1627 u16 16) u28 28),Z2395,Z3521⟩,⟨⟨Z678,(R Z4162 u60 60),Z678,Z678⟩,Z1831,(R (R Z2644 u113 113) u123 123),Z3724⟩,⟨(R u21 Z1078 21),Z2018,Z2859,Z3899⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4030 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1487 85),(R u101 Z2317 101),Z3317⟩,⟨⟨(R u12 Z473 12),Z4112,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2434 u79 79),Z3575⟩,⟨(R Z748 u16 16),(R u37 Z1879 37),Z2681,Z3776⟩,⟨(R u21 Z1141 21),Z2046,(R u57 Z2927 57),Z3950⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4047 u60 60),(R u12 Z156 12),(R u12 Z156 12)⟩,Z1519,Z2348,Z3353⟩,⟨⟨(R u12 Z516 12),Z4128,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1752,Z2483,Z3635⟩,⟨Z900,(R u37 Z1910 37),Z2764,Z3823⟩,⟨Z1190,(R u57 Z2070 57),(R u92 Z3097 92),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z288,Z4078,Z288,Z288⟩,(R u27 Z1559 27),Z2376,Z3449⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4145 u60 60),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z1791,(R Z2567 u58 58),Z3668⟩,⟨(R u92 Z1023 92),(R u37 Z1961 37),Z2823,Z3866⟩,⟨Z1226,(R (R Z2193 u44 44) u59 59),(R (R Z3232 u59 59) u64 64),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1245 57),(R (R Z2217 u105 105) u123 123),Z3257⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4083,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u27 Z1565 27),Z2382,Z3465⟩,⟨⟨Z618,(R Z4151 u60 60),Z618,Z618⟩,Z1801,Z2601,Z3707⟩,⟨(R u21 Z1050 21),(R u101 Z1986 101),Z2837,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4019 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u27 Z1367 27) u59 59),(R Z2273 u76 76),Z3301⟩,⟨⟨(R u65 Z443 65),Z4100,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2402,Z3545⟩,⟨⟨Z710,Z4167,Z710,Z710⟩,(R Z1844 u44 44),Z2650,Z3752⟩,⟨(R u21 Z1085 21),Z2025,(R Z2885 u64 64),Z3906⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1504,Z2333,Z3323⟩,⟨⟨Z479,Z4117,Z479,Z479⟩,Z1724,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3602⟩,⟨Z819,(R u101 Z1892 101),Z2690,Z3784⟩,⟨Z1154,Z2052,(R u122 (R u121 Z2975 121) 122),Z3955⟩⟩,⟨⟨⟨Z177,Z4067,Z177,Z177⟩,Z1538,Z2356,Z3415⟩,⟨⟨(R u12 Z521 12),Z4133,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1765,(R u57 Z2490 57),Z3645⟩,⟨Z922,(R u101 Z1933 101),Z2771,Z3828⟩,⟨(R Z1203 u20 20),Z2124,(R u57 Z3117 57),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1305,(R (R Z2222 u105 105) u123 123),(R Z3261 u125 125)⟩,⟨⟨Z372,Z4087,Z372,Z372⟩,(R u27 Z1572 27),Z2387,Z3495⟩,⟨⟨(R Z639 u5 5),Z4155,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1814,(R Z2618 u59 59),Z3713⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),Z2841,Z3880⟩⟩,⟨⟨⟨Z88,(R Z4023 u20 20),Z88,Z88⟩,(R u92 Z1438 92),(R u37 Z2281 37),Z3306⟩,⟨⟨(R u12 Z462 12),Z4104,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u92 Z1643 92),Z2411,Z3564⟩,⟨Z722,Z1865,Z2674,Z3760⟩,⟨(R u85 Z1112 85),Z2030,Z2909,Z3917⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4040,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1512,Z2341,Z3331⟩,⟨⟨Z502,(R Z4121 u60 60),Z502,Z502⟩,Z1729,Z2464,Z3615⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37),Z3791⟩,⟨(R u85 Z1166 85),Z2056,(R u122 (R u121 Z2979 121) 122),Z3960⟩⟩,⟨⟨⟨Z186,Z4071,Z186,Z186⟩,Z1546,Z2365,Z3434⟩,⟨⟨Z530,Z4137,Z530,Z530⟩,Z1774,Z2553,Z3653⟩,⟨(R u27 Z954 27),(R u101 Z1937 101),Z2804,Z3832⟩,⟨Z1216,(R (R Z2141 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),(R (R Z3978 u60 60) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1312 u28 28) u58 58),Z2254,Z3293⟩,⟨⟨Z403,Z4091,Z403,Z403⟩,(R (R Z1600 u79 79) u91 91),Z2391,Z3505⟩,⟨⟨Z654,Z4159,Z654,Z654⟩,Z1822,(R (R Z2641 u113 113) u123 123),Z3719⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,Z2855,Z3884⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4027 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1461 21),Z2299,Z3310⟩,⟨⟨(R u12 Z470 12),Z4108,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u37 (R u1 Z1666 1) 37),Z2420,Z3570⟩,⟨(R Z745 u16 16),Z1869,Z2678,Z3764⟩,⟨(R u21 Z1132 21),Z2042,(R u57 Z2924 57),Z3946⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4044,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1516,Z2345,Z3339⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,Z1749,Z2476,Z3619⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),(R u101 (R u85 Z2736 85) 101),Z3816⟩,⟨(R u85 Z1170 85),Z2060,(R u122 (R u92 Z3091 92) 122),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4075,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1556,Z2370,Z3445⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z4141,(R (R (R Z563 u76 76) u79 79) u91 91),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,Z1785,(R Z2563 u58 58),Z3663⟩,⟨Z972,Z1958,Z2813,Z3841⟩,⟨Z1222,Z2170,(R (R Z3184 u58 58) u64 64),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2261,Z3297⟩,⟨⟨(R u1 Z411 1),Z4096,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1628 u28 28) u64 64),Z2398,Z3522⟩,⟨⟨Z681,Z4163,Z681,Z681⟩,Z1834,(R Z2645 u123 123),Z3735⟩,⟨(R u21 Z1079 21),Z2019,Z2863,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4031 u20 20) u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1496 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3318⟩,⟨⟨(R u12 Z474 12),Z4113,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u101 (R u65 Z1692 65) 101),Z2435,Z3577⟩,⟨(R Z749 u16 16),(R u37 (R Z1888 u5 5) 37),Z2682,Z3778⟩,⟨(R u21 Z1142 21),Z2048,(R u57 Z2928 57),Z3951⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4048,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1524,Z2349,Z3378⟩,⟨⟨(R u12 Z517 12),Z4129,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1753,Z2484,Z3637⟩,⟨Z901,(R u37 Z1911 37),Z2765,Z3824⟩,⟨Z1191,(R u57 Z2074 57),(R u92 Z3098 92),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4079,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u27 Z1560 27),Z2378,Z3454⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4146,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1796,(R Z2590 u113 113),Z3670⟩,⟨(R u92 Z1032 92),(R u37 Z1969 37),Z2824,Z3868⟩,⟨Z1227,(R (R Z2194 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),Z3988⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
