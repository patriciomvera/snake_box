import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772074038) (lf 57349) (lf 57349)) (lf 11879653541) (lf 15101206735) (lf 2072801)) (node (node (lf 1155085) (lf 138555109113976) (lf 1155085) (lf 1155085)) (lf 6863008549520194945170) (lf 68725718605853) (lf 3260715)) (node (lf 3691175955) (lf 139101174472861) (lf 123709890961569) (lf 3309933)) (node (lf 8191075032088930599054) (lf 56630687883271) (lf 17114718383) (lf 136350046027806))) (node (node (node (lf 872488965) (lf 14228676692) (lf 872488965) (lf 872488965)) (lf 3288702989) (lf 1531274456545656852) (lf 3326211)) (node (lf 113811198713999) (lf 12819292327) (lf 123709890928797) (lf 3350935)) (node (lf 118209782210711) (lf 69823350956063) (lf 1612345848116068390) (lf 3219847)) (node (lf 1368227) (lf 1477237857751449608) (lf 2056403) (lf 14362632278))) (node (node (node (lf 1006706695) (lf 117661971955796) (lf 1006706695) (lf 1006706695)) (lf 7449468967) (lf 1540282755446259734) (lf 3277079)) (node (lf 1543675923) (lf 136351657132200) (lf 69825498701903) (lf 3457353)) (node (lf 120407194820755) (lf 9371810785588751548590) (lf 16712016103) (lf 123154966773776)) (node (lf 1368103) (lf 5436448781) (lf 17114833147) (lf 11274838056))) (node (node (node (lf 1140924423) (lf 15033262176) (lf 1140924423) (lf 1140924423)) (lf 11215908654132681342992) (lf 136354476007636) (lf 3178789)) (node (lf 3557007381) (lf 35738222026781) (lf 122610245099679) (lf 3277149)) (node (lf 8117288054694580748428) (lf 5704884293) (lf 2072813) (lf 10469859356)) (node (lf 127005338427527) (lf 7449862223) (lf 210015244632126) (lf 117659824472116)))) (node (node (node (node (lf 9518817198302440767492) (lf 12885450816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385069) (lf 14027432081) (lf 2040001)) (node (lf 112710479126669) (lf 12685058227) (lf 68725987057741) (lf 3211569)) (node (lf 5838725143) (lf 139100905906333) (lf 15906414757) (lf 3285391)) (node (lf 8191210140077751713934) (lf 127007486173319) (lf 131407143362735) (lf 11275624488))) (node (node (node (lf 2483200005) (lf 15033983072) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 119311307415701) (lf 3482023)) (node (lf 1187857) (lf 12953510069) (lf 121510330736797) (lf 3473729)) (node (lf 18790662164) (lf 69823216672799) (lf 131407143297191) (lf 3359103)) (node (lf 29140078370853) (lf 1695949) (lf 1728691) (lf 15436374118))) (node (node (node (lf 4764917767) (lf 15772319828) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 119311441649815) (lf 3424537)) (node (lf 10403094675) (lf 4228358203) (lf 52232909938719) (lf 3195211)) (node (lf 1286173) (lf 1581121) (lf 136904835915945) (lf 86871887822876)) (node (lf 56628540203047) (lf 14832738501) (lf 17114816699) (lf 123156577386536))) (node (node (node (lf 1140924421) (lf 139653010145376) (lf 1140924421) (lf 1140924421)) (lf 11879686313) (lf 14832853203) (lf 3227943)) (node (lf 5704687637) (lf 68723839311925) (lf 140202699579551) (lf 3318163)) (node (lf 8117414157133615890572) (lf 14295867589) (lf 16980484301) (lf 139648446742556)) (node (lf 8486285992611741450374) (lf 14027448463) (lf 1148555359906676926) (lf 15772057652)))) (node (node (node (node (lf 1597573) (lf 123158187999296) (lf 1597573) (lf 1597573)) (lf 1925293) (lf 14698586323) (lf 3187075)) (node (lf 918828892453707908) (lf 12148056213) (lf 68725718491165) (lf 3424565)) (node (lf 47832446984211) (lf 35738356244535) (lf 129757540286628) (lf 3252619)) (node (lf 106113677910161) (lf 1035941177349128326) (lf 1958121) (lf 12215148598))) (node (node (node (lf 13221568645) (lf 1925187) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 972894631594852500) (lf 3211535)) (node (lf 114909770817679) (lf 16711688375) (lf 9298167940976811278492) (lf 3178821)) (node (lf 1269787) (lf 106115691307167) (lf 1071984270166769830) (lf 3506559)) (node (lf 11611218085) (lf 1695939) (lf 991285) (lf 16644333688))) (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 999917878962077846) (lf 3244315)) (node (lf 12013756563) (lf 16845873339) (lf 105785658223678075989245982) (lf 3342667)) (node (lf 10478164998020038606860) (lf 1597507) (lf 893035) (lf 100066027552796)) (node (lf 100617059377319) (lf 8707854109071898083468) (lf 1711436585126035516) (lf 136350717116456))) (node (node (node (lf 139273) (lf 138553901154406) (lf 139273) (lf 139273)) (lf 11879653521) (lf 14967070875) (lf 3408169)) (node (lf 117110136283283) (lf 95509714816837451367415836) (lf 1843297) (lf 3490145)) (node (lf 10551960982613777399830) (lf 954875284410613892) (lf 69826438291535) (lf 100066161770526)) (node (lf 57727649128457) (lf 16040845519) (lf 17114833089) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 136352327729216) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 14698569875) (lf 3252619)) (node (lf 87420906365063) (lf 170428463505430) (lf 121510733455517) (lf 3473719)) (node (lf 118208171532435) (lf 35738356211743) (lf 57731273252903) (lf 3473785)) (node (lf 1008911880453062800) (lf 7047094281) (lf 1941681) (lf 1335363))) (node (node (node (lf 13221666949) (lf 16912449603) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 52232641372183) (lf 3457297)) (node (lf 7674638256168252850316) (lf 16711590057) (lf 53332690034719) (lf 3342661)) (node (lf 102815008792731) (lf 105015642808479) (lf 66527500754985) (lf 92368640737296)) (node (lf 12148121765) (lf 1679437) (lf 2039929) (lf 17046986878))) (node (node (node (lf 13355901063) (lf 136353804124246) (lf 13355901063) (lf 13355901063)) (lf 35737416605737) (lf 136904298930391) (lf 3440925)) (node (lf 1946329107) (lf 16845856923) (lf 140202833862871) (lf 3424599)) (node (lf 121506840682651) (lf 1630403) (lf 1925347) (lf 116558702215196)) (node (lf 127005875314855) (lf 7449747535) (lf 1139548160517701820) (lf 105565196386356))) (node (node (node (lf 92918464454789) (lf 16912449643) (lf 92918464454789) (lf 92918464454789)) (lf 12148170899) (lf 1810525) (lf 3522857)) (node (lf 117110136283269) (lf 139100906021021) (lf 1585320401457348688) (lf 3424615)) (node (lf 88521357582479) (lf 6912925767) (lf 17114718439) (lf 117658348077086)) (node (lf 10920940892388331929608) (lf 6510223439) (lf 2089153) (lf 117659958689846))))) (node (node (node (node (node (lf 548869) (lf 136351656640566) (lf 548869) (lf 548869)) (lf 11342749833) (lf 14027448465) (lf 2072769)) (node (node (lf 86321394720901) (lf 139654620758136) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 53332555767885) (lf 3309867)) (node (lf 5838659603) (lf 103915996946589) (lf 1892579) (lf 3162479)) (node (lf 8191210140627843104918) (lf 98531217821735768159698950) (lf 16040714415) (lf 138549069316126))) (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 121510330785989) (lf 3350935)) (node (lf 96217938911367) (lf 12819292311) (lf 139103322218701) (lf 3375425)) (node (lf 118209782145159) (lf 69823216705591) (lf 13208364209916567142438) (lf 3391869)) (node (lf 1466531) (lf 1477237857751433224) (lf 2056371) (lf 15033172003))) (node (node (node (lf 1543577607) (lf 123159530176596) (lf 1543577607) (lf 1543577607)) (lf 4228243471) (lf 1540282755446259734) (lf 3293463)) (node (lf 1812111379) (lf 136352328237224) (lf 53332689936415) (lf 3490121)) (node (lf 120409073901723) (lf 9371810785588751548574) (lf 15638257833) (lf 136349106503696)) (node (lf 56628003282983) (lf 6241755205) (lf 16980599003) (lf 13087604776))) (node (node (node (lf 2751537159) (lf 15772418144) (lf 2751537159) (lf 2751537159)) (lf 11879702697) (lf 1794139) (lf 3309861)) (node (lf 5704491029) (lf 68723839311931) (lf 140202699612319) (lf 3293533)) (node (lf 8117414157133615939732) (lf 5167947781) (lf 1941709) (lf 15771861020)) (node (lf 127005875298439) (lf 14027448519) (lf 210015244501054) (lf 123157382692916)))) (node (node (node (node (lf 1106053) (lf 13087801408) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 15101206673) (lf 1843393)) (node (lf 112711552868493) (lf 12148170917) (lf 53332555702301) (lf 3244337)) (node (lf 3691175943) (lf 7084401006900703232156) (lf 129757943185604) (lf 3309935)) (node (lf 88521357631633) (lf 127008023044231) (lf 140203773255855) (lf 12080021539))) (node (node (node (lf 4630683653) (lf 15435874371) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 121510330671253) (lf 3514795)) (node (lf 10035244958226898321416) (lf 12282405033) (lf 139103053717661) (lf 3506497)) (node (lf 153933104447496) (lf 69823216607263) (lf 1071984270166999238) (lf 3383707)) (node (lf 24741763391493) (lf 1679555) (lf 137454121795762) (lf 1335403))) (node (node (node (lf 9597689991) (lf 136353669906516) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 999917878962176198) (lf 3473689)) (node (lf 12013707411) (lf 4094124059) (lf 69825364418639) (lf 3244363)) (node (lf 10478020865789331144716) (lf 175926223028284) (lf 2040041) (lf 10940022812)) (node (lf 56628540137479) (lf 15906480325) (lf 16846119099) (lf 126455112319016))) (node (node (node (lf 2751537157) (lf 15435915366) (lf 2751537157) (lf 2751537157)) (lf 106114751766673) (lf 16846135515) (lf 3309863)) (node (lf 83418980840616371454885892) (lf 35738221912093) (lf 140202699514015) (lf 3375457)) (node (lf 1302559) (lf 117111747289221) (lf 16980484269) (lf 10940039198)) (node (lf 8486322024707295297670) (lf 14966972615) (lf 17114833145) (lf 136351522422836)))) (node (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 14295916691) (lf 3195139)) (node (lf 1171471) (lf 846776247694688404) (lf 105181121517887267174711324) (lf 3506485)) (node (lf 47832447049751) (lf 35738356244511) (lf 129757942939812) (lf 3375481)) (node (lf 123705863954577) (lf 7047094343) (lf 1958097) (lf 12885426211))) (node (node (node (lf 11074117765) (lf 1597547) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 990909030104334484) (lf 3293455)) (node (lf 6493974569610265067656) (lf 16711606441) (lf 1826911) (lf 3227973)) (node (lf 10404369013426366930962) (lf 105015911309471) (lf 1071983720075411622) (lf 3539327)) (node (lf 99517145063557) (lf 1794255) (lf 1024085) (lf 16912449571))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 999917328870719638) (lf 3326235)) (node (lf 14161240211) (lf 12819325083) (lf 123710025195735) (lf 3178833)) (node (lf 10478164998020038557708) (lf 565315) (lf 909419) (lf 105563585773596)) (node (lf 96218610196615) (lf 1695823) (lf 16980599005) (lf 138549740404776))) (node (node (node (lf 2751602697) (lf 139653412798566) (lf 2751602697) (lf 2751602697)) (lf 12953460881) (lf 14698569883) (lf 3424553)) (node (lf 99516339626117) (lf 106115557187741) (lf 53332690051153) (lf 3514795)) (node (lf 10551960982613777399822) (lf 1630279) (lf 69826438291503) (lf 105563719991326)) (node (lf 10920688686960707141640) (lf 14966972559) (lf 2089209) (lf 12214362166)))) (node (node (node (node (lf 1597587) (lf 138551351017536) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 8043744303020015894674) (lf 3260675)) (node (lf 96216999387271) (lf 170427993604118) (lf 139103053766813) (lf 3506487)) (node (lf 118209782145171) (lf 69823350956087) (lf 61029808136231) (lf 3506553)) (node (lf 303139) (lf 1477237857751449668) (lf 1908913) (lf 1597603))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 3288719375) (lf 188022797295686) (lf 3227925)) (node (lf 7674638256168252850312) (lf 16711688361) (lf 53332690001999) (lf 3227975)) (node (lf 120407194837147) (lf 140200551833775) (lf 7047274537) (lf 98965710602256)) (node (lf 11611185285) (lf 5436448837) (lf 25233924200) (lf 98967321215016))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 136904298930389) (lf 3522845)) (node (lf 3556941843) (lf 9224227824150620029082) (lf 123710025162911) (lf 3473751)) (node (lf 103914386186381) (lf 1728707) (lf 2056427) (lf 117658213859356)) (node (lf 127004935774343) (lf 5436465167) (lf 2089087) (lf 12080144436))) (node (node (node (lf 92368171745412) (lf 16913358972) (lf 92368171745412) (lf 92368171745412)) (lf 12550856883) (lf 53332555817045) (lf 3162411)) (node (lf 810733704834072708) (lf 106115557138589) (lf 193520556818512) (lf 3457383)) (node (lf 122606352326799) (lf 5839052807) (lf 16040911055) (lf 123155906297886)) (node (lf 10920940892388331913224) (lf 6510223437) (lf 2072825) (lf 123157516910646))))) (node (node (node (node (node (lf 155655) (lf 138550679928886) (lf 155655) (lf 155655)) (lf 15637815465) (lf 15101206733) (lf 16980385985)) (node (node (lf 112709673787525) (lf 139654889193596) (lf 112709673787525) (lf 112709673787525)) (lf 33538661720085) (lf 68725987057749) (lf 3326251)) (node (lf 2080563207) (lf 139100905971885) (lf 15235326117) (lf 3211631)) (node (lf 8191210140627843104910) (lf 127008023109831) (lf 140203773452495) (lf 139648580960286))) (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 121510599237829) (lf 3416479)) (node (lf 113810124955783) (lf 12282290327) (lf 139103322218653) (lf 3408193)) (node (lf 819742003734659206) (lf 69823216705567) (lf 128108608413863) (lf 3416479)) (node (lf 1859747) (lf 647245) (lf 1859795) (lf 15033720928))) (node (node (node (lf 2617319431) (lf 126458065109076) (lf 2617319431) (lf 2617319431)) (lf 7449600047) (lf 119311441748167) (lf 3375385)) (node (lf 1812127763) (lf 136352328220840) (lf 69825498701855) (lf 3539273)) (node (lf 981871590655615122) (lf 9371810785588751483038) (lf 16712016103) (lf 138548129792016)) (node (lf 56628540153895) (lf 14027432133) (lf 16980598971) (lf 116559507521576))) (node (node (node (lf 73735) (lf 136354475212896) (lf 73735) (lf 73735)) (lf 11879702673) (lf 6241869851) (lf 3326245)) (node (lf 3556941829) (lf 35738221977645) (lf 140202699579599) (lf 3342685)) (node (lf 8117414157133615939724) (lf 5704818693) (lf 1941677) (lf 136349911810076)) (node (lf 6715398561535624495238) (lf 14966989007) (lf 1720444884026638398) (lf 126455917625396)))) (node (node (node (node (lf 1204357) (lf 116561118134336) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 1008921229322190992) (lf 1144052860462039232)) (node (lf 95118293049477) (lf 103915996995749) (lf 68725987057693) (lf 3309873)) (node (lf 5838659591) (lf 9298023808194401632412) (lf 129757943185572) (lf 3342703)) (node (lf 106113677910173) (lf 1035945575865442498) (lf 9372022478413690945710) (lf 12080930868))) (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 12684992653) (lf 990910679573217476) (lf 3547567)) (node (lf 10035389073414974177288) (lf 16711606453) (lf 139103053652125) (lf 3522881)) (node (lf 18790662152) (lf 106115691405471) (lf 1071984270166999206) (lf 3441023)) (node (lf 10773132750418740527108) (lf 1794253) (lf 1024121) (lf 1925283))) (node (node (node (lf 10134560903) (lf 138552693194836) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 999917878962176150) (lf 3490073)) (node (lf 10403111059) (lf 12819341499) (lf 69825364418591) (lf 3260747)) (node (lf 10478164980977407000588) (lf 175926223028272) (lf 1908905) (lf 92369446043676)) (node (lf 88859811084653856798556166) (lf 13758931085) (lf 9372081034554964132026) (lf 11275165736))) (node (node (node (lf 73733) (lf 15772467302) (lf 73733) (lf 73733)) (lf 11879686289) (lf 14832853147) (lf 3326247)) (node (lf 99516339626131) (lf 68723839311917) (lf 9371954918371161194702) (lf 3408225)) (node (lf 52228882882575) (lf 13758931077) (lf 15906480301) (lf 92369580261406)) (node (lf 1384489) (lf 16040714439) (lf 2089213) (lf 138550545711156)))) (node (node (node (node (lf 1335431) (lf 12885778496) (lf 1335431) (lf 1335431)) (lf 1925295) (lf 14698602707) (lf 3219847)) (node (lf 9961593105863934074886) (lf 1499191) (lf 123709890978005) (lf 3359031)) (node (lf 84023517546408279781031942) (lf 69823350956091) (lf 1892455) (lf 3424633)) (node (lf 106113677893777) (lf 5436399625) (lf 1958065) (lf 12886237248))) (node (node (node (lf 13221601413) (lf 16643981379) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 990910679573102740) (lf 3326223)) (node (lf 7674566190327676371080) (lf 12953493673) (lf 53332690034775) (lf 3260741)) (node (lf 10404369013426501148690) (lf 140200551866551) (lf 1908841) (lf 85771570872336)) (node (lf 12148088997) (lf 1794243) (lf 1024053) (lf 16912769148))) (node (node (node (lf 13355835527) (lf 14362173526) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 123709622509781) (lf 3375389)) (node (lf 7748434236364146507923) (lf 16845889723) (lf 123710025195679) (lf 3391829)) (node (lf 88521223397525) (lf 581699) (lf 1941739) (lf 10469531676)) (node (lf 127005338443943) (lf 5436465223) (lf 16980598973) (lf 139649252048936))) (node (node (node (lf 335881) (lf 16643981419) (lf 335881) (lf 335881)) (lf 12282405043) (lf 16846119067) (lf 3457321)) (node (lf 117108525670533) (lf 103916399665309) (lf 1585320401457348688) (lf 3539297)) (node (lf 10551960982613777367054) (lf 5839118407) (lf 69826438094895) (lf 10603749406)) (node (lf 10920940892388331929636) (lf 8781650092566125265038) (lf 17114800321) (lf 13087719478)))) (node (node (node (node (lf 873787397950718084) (lf 139650862661696) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 1744981) (lf 3293443)) (node (lf 96217938927759) (lf 1396149973036613654) (lf 123709890928845) (lf 3522871)) (node (lf 100615985488007) (lf 35738356146207) (lf 1612349146718330950) (lf 3539321)) (node (lf 319523) (lf 1477224662940811272) (lf 1071986469257216176) (lf 14227767331))) (node (node (node (lf 7231862348606289805445) (lf 17046683715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 188022797295638) (lf 3277077)) (node (lf 7674638256168252833928) (lf 105565331554472) (lf 69825498701911) (lf 3375433)) (node (lf 120407060603027) (lf 140200551833759) (lf 8121032745) (lf 100065222246416)) (node (lf 12148056197) (lf 6241787981) (lf 2040041) (lf 100066832859176))) (node (node (node (lf 7305658333200028598407) (lf 139652339056726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 123159866687700) (lf 3490079)) (node (lf 5704425491) (lf 1548349) (lf 123710025097375) (lf 3490135)) (node (lf 121506572230797) (lf 1859779) (lf 1941613) (lf 123155772080156)) (node (lf 100617059360903) (lf 6375989319) (lf 69826438225983) (lf 13087703092))) (node (node (node (lf 92368641532038) (lf 17046683755) (lf 92368641532038) (lf 92368641532038)) (lf 12282388627) (lf 68725987057755) (lf 3195179)) (node (lf 1237015) (lf 139101174472885) (lf 193520556802128) (lf 3539303)) (node (lf 105014032031887) (lf 6912794631) (lf 16040911023) (lf 126454441230366)) (node (lf 11342766245) (lf 6510223377) (lf 16980582625) (lf 126456051843126))))) (node (node (node (node (node (lf 548883) (lf 139650191573046) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 123709085556881) (lf 2040033)) (node (lf 95118293082253) (lf 1387141674136010772) (lf 53332555767837) (lf 3178801)) (node (lf 3691241495) (lf 139100905971869) (lf 15637979301) (lf 3244399)) (node (lf 8191210140627843072142) (lf 118211393151111) (lf 140203773452463) (lf 11274616867))) (node (node (node (lf 1409392645) (lf 15033172035) (lf 1409392645) (lf 1409392645)) (lf 12684992677) (lf 121510599237781) (lf 3449251)) (node (lf 113811198828687) (lf 855784546461073558) (lf 139103053717709) (lf 3440961)) (node (lf 1543675913) (lf 69823216672815) (lf 127008828350631) (lf 3539325)) (node (lf 1351717) (lf 12175328519692063703106) (lf 1859763) (lf 15435874339))) (node (node (node (lf 2617434119) (lf 14227955796) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 122610110881943) (lf 3408153)) (node (lf 10134659219) (lf 1531963) (lf 69825364451415) (lf 3162443)) (node (lf 981886983818403986) (lf 9371810785588483047582) (lf 15638257833) (lf 139647641436176)) (node (lf 56627600613383) (lf 14832771277) (lf 17114816731) (lf 117659019165736))) (node (node (node (lf 2751537159) (lf 138553498501216) (lf 2751537159) (lf 2751537159)) (lf 97318390276241) (lf 14967087323) (lf 3211559)) (node (lf 5704425477) (lf 35738221977629) (lf 122609976598687) (lf 3211615)) (node (lf 8117414155484147122316) (lf 11953868503918561476612) (lf 16980484301) (lf 138548935098396)) (node (lf 8486322024707362447522) (lf 16040730831) (lf 17114816703) (lf 12080472116)))) (node (node (node (node (lf 1335429) (lf 117660629778496) (lf 1335429) (lf 1335429)) (lf 1532077) (lf 14430150867) (lf 3162371)) (node (lf 112710479093893) (lf 12685058213) (lf 68725718556701) (lf 3391797)) (node (lf 5838921751) (lf 1564735) (lf 127558517031076) (lf 3482023)) (node (lf 123705863954589) (lf 963883583311200390) (lf 1958125) (lf 12214255651))) (node (node (node (lf 9463472261) (lf 876611) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 990910679573217428) (lf 3383707)) (node (lf 10035389090457605734408) (lf 12953510057) (lf 9298167940976811344076) (lf 3547567)) (node (lf 18790645768) (lf 106115691372703) (lf 1044962122311188646) (lf 3473791)) (node (lf 95119098552453) (lf 1925325) (lf 991317) (lf 16643981347))) (node (node (node (lf 11208302727) (lf 139652204838996) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 972895731106496662) (lf 3522841)) (node (lf 12013723795) (lf 12685107355) (lf 69825364353055) (lf 3293515)) (node (lf 10478164998020038606868) (lf 175926223011888) (lf 1925227) (lf 98966515908636)) (node (lf 88859811120685952352403462) (lf 14832738445) (lf 2072701) (lf 15771959336))) (node (node (node (lf 2751602697) (lf 136354877866086) (lf 2751602697) (lf 2751602697)) (lf 106114751733905) (lf 16846151899) (lf 3375401)) (node (lf 117108525670547) (lf 68723839311901) (lf 9371954918371161129118) (lf 3440993)) (node (lf 10551960965571011592206) (lf 14295801989) (lf 1957999) (lf 98966650126366)) (node (lf 26940786663433) (lf 13893165199) (lf 17114833121) (lf 139650057355316)))) (node (node (node (node (lf 1597575) (lf 15772155968) (lf 1597575) (lf 1597575)) (lf 1532067) (lf 14430134419) (lf 3227907)) (node (lf 9961593105864873598982) (lf 170428463505446) (lf 139103053766869) (lf 3424567)) (node (lf 100615985488019) (lf 35738356211759) (lf 61029942616103) (lf 3449251)) (node (lf 1008911880453079196) (lf 7047012361) (lf 1941713) (lf 548899))) (node (node (node (lf 11074183301) (lf 16644595832) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 1761367) (lf 3440913)) (node (lf 7674638247921714299016) (lf 16711688373) (lf 69825498701915) (lf 3293509)) (node (lf 87421711769747) (lf 140200551866527) (lf 8121032807) (lf 86871082516496)) (node (lf 11342749829) (lf 1053962173398220994) (lf 696373) (lf 17046683683))) (node (node (node (lf 11208417415) (lf 15772336214) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 136903762043093) (lf 3391773)) (node (lf 1220629) (lf 12550824091) (lf 123710025162959) (lf 3359063)) (node (lf 103914654638235) (lf 1614019) (lf 1958123) (lf 13087506460)) (node (lf 100616656707719) (lf 6376005711) (lf 16980353213) (lf 100067638165556))) (node (node (node (lf 92918464454791) (lf 16644923512) (lf 92918464454791) (lf 92918464454791)) (lf 12550840499) (lf 9224371956933029675162) (lf 3506473)) (node (lf 117110136348821) (lf 139100906021045) (lf 193520556818524) (lf 3359079)) (node (lf 122606352326811) (lf 6912860231) (lf 13503516619794991923246) (lf 116558836432926)) (node (lf 10920940888539839889416) (lf 1712209) (lf 2089185) (lf 116560447045686)))) (node (node (node (node (lf 1089541) (lf 14227767363) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 51132995510293) (lf 3318163)) (node (lf 113810124972175) (lf 12282388647) (lf 139103322218709) (lf 3277117)) (node (lf 118208171532423) (lf 69823350956079) (lf 1612349146718330918) (lf 3187075)) (node (lf 1351843) (lf 1477237857080344584) (lf 2056419) (lf 14228414548))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 188022327394326) (lf 3293461)) (node (lf 1204243) (lf 136352328237236) (lf 53332690001951) (lf 3424585)) (node (lf 102815008776339) (lf 140200551768223) (lf 1908967) (lf 105562780467216)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 2040025) (lf 105564391079976))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 11215841098488869093392) (lf 136354476007638) (lf 3522847)) (node (lf 1946329093) (lf 35738222026805) (lf 140202699612375) (lf 3539287)) (node (lf 121508719763613) (lf 1613893) (lf 1639370194860736556) (lf 126454307012636)) (node (lf 127005875364007) (lf 7449731143) (lf 210015244632158) (lf 116560312827956))) (node (node (node (lf 92368641532036) (lf 17047576702) (lf 92368641532036) (lf 92368641532036)) (lf 12550824083) (lf 53332555816989) (lf 3244331)) (node (lf 2080563219) (lf 106115557073053) (lf 15101321433) (lf 3178861)) (node (lf 7010483411371519295630) (lf 56630687948871) (lf 17114718415) (lf 10604077086)) (node (lf 11879653543) (lf 12396644407632502292496) (lf 16980582593) (lf 12214689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10ea443c3190695 0x12ac3b2488986f2 0x222e16e82e70bb2 0x223632487170ddd) (w 0xca42f1488f89ee 0x18bc36b84409123 0x12fc449c12d0c8a 0x225e25f8440912b)) (q (w 0x1af444cc72b0dad 0x18a437d85209137 0x1cac34a46298db6 0xa6444ec6450db7) (w 0x2286074889f8252 0x1c8a448c4c51121 0xf240b347238e4a 0x43c09448a3879a))) (q (q (w 0x229e0da8292914b 0x10f4454c8990c89 0x1cb42f148ab825a 0x72456c6d90c4e) (w 0x10b4217803901de 0x22c62d0842e915f 0x1ca2459c1130531 0x44c21f48b58e56)) (q (w 0x22e6456843c916f 0x225a45dc113099a 0x15843f648978212 0x22fe2b0884c917b) (w 0xcb619683310431 0x206a32bc7250cad 0x2072460c5f50bd6 0x230646088850bfe)))) (q (q (q (w 0x1baa461c7210d91 0x231e39488c58e56 0x1c5c34848c989f6 0x178428b85ba8d23) (w 0x220c2f888189197 0x1b52460c8c11102 0x158428546d58e4a 0x231646286d6919b)) (q (w 0x76429748cf8876 0x234e37986f091a3 0x235e27d88d58d56 0x236639888d309f1) (w 0x1a8a46dc31b0bc5 0x1b6c35148dd8e56 0x187e30f864291bf 0xe9c34186e90d9d))) (q (q (w 0x3c400e46438416 0x82c311868491c3 0x238e207842e8d0b 0xeda472c4ab085d) (w 0x1a3a473c4990952 0x20dc00e48e98e4a 0x4dc00e48378f62 0xcd619a821891d7)) (q (w 0x1c52394c8dd0e51 0x237635387158e2e 0x82a476c72b0ded 0xfb42c646838d06) (w 0x119c1e483b691df 0x106409e847691e3 0x18bc36b843c91e7 0xa0247bc6eb11eb))))) (q (q (q (q (w 0xaec15b81e50426 0x237c1a548f98342 0x22be47388ae91f7 0x10c2470c0f911c1) (w 0x23c421748e786de 0x3e447348f18862 0x103c1ac8119003a 0x23fe1b4842c91fb)) (q (w 0x1132480c31b052d 0x23ec14b490391e2 0x1c5c35348fb8636 0x174c21749058ce6) (w 0x172c2d545d38b56 0xe4063801c920f 0x11bc216842f089a 0x240a484c40f08d6))) (q (q (w 0xaf447c80cf0196 0x173247cc40f053e 0xaf40f285f50426 0x103c45745f58342) (w 0x16c0d08359071e 0x18ac36e843a9207 0xc6c25e82970d36 0x1b6638b86d89217)) (q (w 0xc841a6490d8e5a 0x1afe38b86be921f 0x244e1d089118dde 0x1c5c34b491589f6) (w 0x178c14b89178e5a 0x246e38886169233 0x19ca48ec3050431 0xbdc48e46738e2e)))) (q (q (q (w 0x2448d86ca85ef 0xb642e6491b874e 0x18bc34a829a923b 0x248625e843a923f) (w 0x248e09d849b08ed 0xbe617c83090431 0x178a184c1b50a19 0x131427d8925918e)) (q (w 0x1882494c321124f 0x9e406a46218c46 0x24ae13d85aa8c47 0x189c39685770bc1) (w 0x246414b84c10d2e 0x1a5e37986dc8c4f 0x143a496c1a70a1d 0xca448c492f86be))) (q (q (w 0x23541a54931898a 0x13da49ac4f71267 0x231427b48cf919e 0x24e62da87de926f) (w 0x1b74315869b0535 0x86236ec4410c57 0xba447d493b8b92 0x12f408786dc927b)) (q (w 0x225608488948dbb 0x225248ec91d0b55 0x24fe3dd876f00ea 0x23ea361c6f30d85) (w 0x18b4327494185de 0x4b24a1c12f0c9f 0x185c004494581fa 0x223c09746198c32)))))) (q (q (q (q (q (w 0x251e09c8182911f 0xdc24a4c06f0259 0x14342ce803b078a 0x252e20a8906878b) (w 0x4a24a6c6850e19 0x1bfc2af494f81fa 0x25461d386c70c22 0x142a4a9c3f70b39)) (q (w 0x18b433c43c5878a 0x18b6316869c8cf3 0x24441ce469d852e 0x75410c495589fa) (w 0x25561fe895492af 0x16aa497c1a7125d 0x82a4acc5c904fe 0x1d41cf467f8cfe))) (q (q (w 0x257636583a692b7 0x257e18182f50431 0x25862f985fb1109 0x138c4b1c13b08ed) (w 0x158428644e38b8e 0x1a3c392864692cb 0x259e0c580bc8e4b 0x228608383291141)) (q (w 0x18bc4b4c6951201 0x1b0638786c092d7 0x344140496d8c96 0x25be04382328503) (w 0x25c627d896b0dd5 0x1ce24b9c6a70699 0x13f24bac07500e2 0x25e60978977911a)))) (q (q (q (w 0xa724bdc56b0a19 0x11ec48d497d820e 0x13dc06e80e70216 0x1914375812f025a) (w 0xfec1fc89690c5e 0x2274096491b92e2 0x191a4bfc29d12e3 0x7044b446d58daa)) (q (w 0x183c0044969900a 0x4ec0c4460f8c22 0x12cc26280fd0f06 0x92c124891b025a) (w 0x1f4c0f283b700ea 0x6841e282b90ac6 0x21ec43c841d0382 0x1d9c40288390f66))) (q (q (w 0xf1602d835901c6 0x4bc03a82b90fa5 0x16dc3f643c5878a 0xd3412a83c50c23) (w 0x25a431786450d46 0xe1429385290a4a 0xf164b088050636 0xf161e282ad0c21)) (q (w 0x206a48dc2b11035 0xf161e289698c12 0xf124c0c32912f9 0x10fa1e2c5b30bf6) (w 0xdcc402810f0c56 0xf1442d82ad0382 0x18ae3878674878b 0x22a421f46758c96))))) (q (q (q (q (w 0xf161e286109307 0x24ea4c2c48709ed 0x42c096493b8ab6 0xf162d983c4930f) (w 0x1a9c324c7170c91 0x262e18c829c9313 0x24de25e89371241 0x1d421e2c5fb0789)) (q (w 0xd641c7498d890e 0x15dc18a894c931f 0x25362ef85e3048a 0x24824c8c06d025d) (w 0x1bac4c9c62f0dae 0x103c226499589f6 0x266615681e4932f 0x17324cdc6eb09ed))) (q (q (w 0xe3c1d985fb0be6 0x143a4cec05b06b2 0x268600e899f86de 0xa3c4ce85ab0826) (w 0x68429385250512 0x16c10a83590426 0x268613c89a0933b 0x103c45782b70619)) (q (w 0xd644ce838508ae 0x8342fd805b0342 0x4924cec2150426 0x11ac2d5827911fa) (w 0x10c422683c9076e 0x115c20788f1085e 0x16c4708527070a 0x8540ef83590342)))) (q (q (q (w 0x268614589a091fb 0x104c21885090b39 0x268414981bd003a 0x149c29485250b7e) (w 0x267412381a111c2 0xd6447e838f07c6 0x262409648e180b6 0xae4470899891fb)) (q (w 0x189a470c05b0342 0x82c33e86150e0a 0xc6c47d82ed05c6 0x70428a85f3109e) (w 0xf1442688470f3a 0x6840f282350bf6 0x16c15687f70572 0x203230ac8e1078a))) (q (q (w 0xf144708615056e 0x17ec42689390c2b 0x39409743c5878a 0x1c162da89688c4f) (w 0x23e42d589090be9 0x16d440245f58576 0xb9c45787668f3b 0x1e7449e88fb10f6)) (q (w 0x7040d083590e0a 0xe14207845700b6 0x2012382c3c50bf6 0x58a36ec85b0dba) (w 0x16c4c748af826e 0x1c142da86dc91c3 0x1b762fd81c106e6 0x240a382c0870171))))))) (q (q (q (q (q (q (w 0x258247cc8e108ae 0x1b7636e89038b6a 0x5a40b1808311d5 0x206a475c429084a) (w 0x231427d49398b6a 0x25b4096493d8882 0x266613680b892db 0x246a4cec32f030d)) (q (w 0x1b742fd891b8b6a 0x268e1b784329343 0x35c4d2c36f0869 0x11e43178645025e) (w 0x248449b801d0dae 0x1d41b983590826 0xa8414f8189123a 0x1e0c44980fd0b7e))) (q (q (w 0x17cc4b08895097a 0xecc1f783eb00ea 0x149c02d81a106e6 0x7643e9887b078a) (w 0xe3c2fd885b0dba 0x24b2317c05b06b2 0x1894347828706d2 0x4bc4848647076e)) (q (w 0xa7c17380e10b56 0x103c47c80750ece 0x1f4c317838508ae 0x16c0d0835910f6) (w 0xf142fd85270a4a 0x16d44d086dd03b2 0x6240ac8186853f 0x1f1c25e87d482b3)))) (q (q (q (w 0x104c13e85aa8a4b 0x18be23e89368c4b 0x3bc347c13701a9 0x2426209827d0daf) (w 0x185c004801f003a 0x1d3c1d386cb0e22 0x18bc49b848d0912 0x224c07e8103021a)) (q (w 0x1fbc48584bd0fae 0x1eec49f80750be6 0x1fb43c587db0fce 0x6840e0829f0fc2) (w 0x17ec02d835906e6 0xe141e983c50c2a 0x268430487d88c2f 0x17a230bc6150c2e))) (q (q (w 0x17cc3f7462f866e 0x18243ec890b0d97 0x76436e87e10fae 0x18541b981c10c2e) (w 0x250c37a4617870a 0x12cc47884f701ae 0xa943dd844d00ea 0xe3c22b840f0566)) (q (w 0x1b763f4805b06b2 0x70417788fb0d95 0x17d43ec48f18fda 0x123436e87d711e2) (w 0x1fb43f488f90e9e 0xe3c2078457053e 0x17ec29383590342 0x16c1e286170c2a))))) (q (q (q (q (w 0xe3e46a84fc853f 0x21321e2c72b0d79 0x1cac33745278b6e 0x104c47245f58d2a) (w 0x185e19488ba8c2b 0x58a337c5b70fed 0xb5c2d546958276 0x230c37342d985b2)) (q (w 0x18ba268c4d1074e 0x1aac1a7462f8b92 0x1b7627e86f10de6 0x1f7a373c25d069d) (w 0x16d444246f18b66 0x143c1e5850c8e57 0x230e2d988849177 0x181c43448f1909e))) (q (q (w 0x10c2485c29f11f3 0x17cc485491d881e 0x24b6177834e9217 0x24fe26683210bc5) (w 0x250e083897112f9 0x19d409749718636 0x268603a81f892fb 0x1cb24d3c09d0175)) (q (w 0x140c29749a98e2e 0x135c22549ab8a82 0x1054269844a935b 0x26c608d8836935f) (w 0xbce17982ff0431 0x190a114c22902d1 0x14b217fc5710ae6 0x26a437c49b38a06)))) (q (q (q (w 0x1bee38786fa9353 0x1c4a4dac5070861 0x4e416d49b79132 0x26ee486843c9373) (w 0x21324dec455132d 0x14ba4dfc5ad0b5e 0x188400449c180a2 0x140c29f852e8c43)) (q (w 0x271603983a29387 0xcd24e3c09d030d 0x84c18643358676 0x272639485e48677) (w 0x1ab2168c2d10b55 0xcc0b446ad8d5e 0x13344dd893e9397 0x1bdc1e2839e927f))) (q (q (w 0x1bde38b86f8878b 0x14aa37cc49f085d 0x1abc32f47178a06 0x201417787508cbf) (w 0x21c4177875e9377 0x79e0d081e6939b 0x16322e6c55b0b99 0xd641c6458d8aae)) (q (w 0xe461ac8390871b 0xdc220dc35b0835 0x6840f2437186ae 0x7ae0d081ea83cb) (w 0x6fa0f4c1a103d1 0x155c47741bf833e 0xa0616b828091df 0x73a2afc5510abd)))))) (q (q (q (q (q (w 0x6740e641cf833a 0xd9e1a98366839b 0x15da1c1c3550705 0x66c0d645778aa6) (w 0x273e089898a835b 0x23aa17fc55305fd 0x187400448eb86ae 0x184e30980088c3b)) (q (w 0x82a004c61b0011 0x19f4105461b8cf6 0x82e340820a8cf7 0xe9a33ec6c7074d) (w 0x1b341d346818d92 0x1b2636783a68d8f 0x18e21d3c6d1074d 0x1bcc32646398e1e))) (q (q (w 0x1976379865c8c9b 0x1c0a32dc6af0cb5 0x1c7c30d46af8e3e 0x19f638f867c8c37) (w 0x19ea309c7210c25 0x1c84340467b8e42 0x18ee388863a8d03 0x1aca334c7110cd1)) (q (w 0x1c4435d46b38e22 0x1ad638486b48d77 0x82a004c7090011 0x1c24363420b8e12) (w 0x18ce37486328d8f 0x1ada31fc6e90c7d 0x1ba437146b78dd2 0x1876374861c8d9b)))) (q (q (q (w 0x18d2364c6e90d91 0x1a8433246358d42 0x194e35086528ccb 0x72336c6a10cd9) (w 0xd6c00e43b18762 0xd5e1ab801c86b7 0x72350c8330039 0xd6400e435186a2)) (q (w 0xd761ae801c86b3 0x721d5c3ab0039 0x1f0c00e43b5876a 0x1b46410801c8d9f) (w 0x72371c80b0039 0x20fc00e46e99076 0x1c0e412801c8de7 0x72384c7f50039))) (q (q (w 0x20a400e470f905a 0x1c7e3ee801c8e23 0xeda00ec7570039 0x1e6c1db401b8036) (w 0x4600883b68e43 0x1c8200bc017076d 0x68c14043b78f5a 0x1a863d586a08503)) (q (w 0xd721a8c79906a1 0x1e24367435d834a 0x1b463cf86d08d9f 0x1ba2371c7950dc5) (w 0x1ee437946e98f6a 0x1c0e3d087028de7 0x1c3a384c7910e11 0x1e94388470f8f52))))) (q (q (q (q (w 0x1c7e3c6871e8e23 0x23aa00ec74b0039 0x6c41b47218316 0x1d2e43b8011002e) (w 0xa623abc3191165 0x1e7e399879b8c5a 0x1f923d5c8dd0695 0xc6440347ad86f2)) (q (w 0xbbc3a747c38642 0xd7c21947dd85d2 0x4bc36a84208feb 0x1b5624380e30843) (w 0x178a405c1010c31 0x7bc14e4821896e 0x209606f812e83df 0x26e2414c4b909ed))) (q (q (w 0x1054491482d84ee 0x352419c5c309c2 0x20fe20b883b8232 0x22ce076813704f2) (w 0x190608a80090c81 0x2084475c8c709ed 0xa62491c47b096e 0x18ac38c49d18202)) (q (w 0x275625b84f693a7 0x11ec41449d788f6 0x37407f812893b3 0x277626f874a93b7) (w 0x82e178820b0d3d 0x2752004c0090c79 0xf3404842f188fe 0x1cfc0c587528c7b)))) (q (q (q (w 0x27560e285208d3f 0x277e19484c50bc9 0x278607880f906a1 0x12ac4f1c0f7085d) (w 0x279e07c842e93cb 0x27a627384e10e95 0x1b8a4f5c0d90c39 0x27b600880170036)) (q (w 0x1bca4f7c0830179 0x27c643f8011002e 0x27ce04c80870165 0x4b2192c3250bc5) (w 0x202a4fac063020a 0x1d4096480b8216 0x7be0f7812c93ef 0x1cde0ca818d0e6d))) (q (q (w 0x19124fcc1070531 0x27f62f189fb916a 0x178a4ffc65f02e1 0x47c41b4a01916a) (w 0x48c4d84a038232 0x8e411e85e09363 0x8e411e85e4940b 0x282606b812e940f)) (q (w 0x282e14982750585 0x984506c61b0d0d 0x1b4e33e86d2941f 0x1ba2508c323052d) (w 0x3aa509c1230236 0x69c50540098012 0x285e0248520942b 0x286603580e7025d)))))))) (q (q (q (q (q (q (q (w 0xf861ee83e10a39 0x286e17e82fb0ecd 0x1c7250bc047142d 0x18643454a1d8c9e) (w 0x287e09981728d17 0x2572510c07503ed 0x3642494a2387f2 0x1b1c30c86e101ba)) (q (w 0x180c4044a2592ba 0x154c2ef4a279072 0x28ae18a85e29453 0x17b4516c6031039) (w 0x28c62fc8884945f 0x5d2517ca2f1036 0x16ea519c2390476 0x28d60968a1d943a))) (q (q (w 0xe8251bc40f0865 0xf642ef4a3980ea 0xd2a51dc4c109f6 0x3040044a3d862a) (w 0x290601d8356947f 0xd2a521c075025d 0x287a522c2e30626 0xff41d14a1f8476)) (q (w 0x261e0318986948f 0x28da524c02903ed 0x3e43744a4b86be 0x18ac38c85ba949b) (w 0x2946361871a949f 0x294e20780f70865 0x16ea520c19f1481 0xa9a46ec34f11ba)))) (q (q (q (w 0x12cc2284a558242 0x27b640b89ec94af 0x1d1a52bc37314ad 0xf242584a5984e6) (w 0x57405c4a5b8862 0x5c27384030302 0xfd252ec11f0132 0x27c201857b070a)) (q (w 0x1c342bb4a5f89ce 0x298e2e289b894c3 0x28f2532c88d0259 0x9643414a3d85c6) (w 0xc1c5054a6784ae 0x77c2964a6981ee 0x24441d14a6b8afa 0x24140fc491189f6))) (q (q (w 0x167c2f44a6d869a 0x29c6177876494df 0x114a539c6ad0695 0x244c27e4a75881e) (w 0x29de0e081f69227 0xd7c3278a09146d 0x282627d89110dea 0xd2a53cca2b0c85)) (q (w 0x4ba53dc6490d4e 0x22d42f24a7d9312 0x27264e4834c94ff 0x2a06256849b0e95) (w 0xa62541c5c50bb1 0x1b041d14a858db6 0x7140fb4a878c96 0x2f40bc80b69513))))) (q (q (q (q (w 0x4b444e898082f3 0x245c4484981820e 0x23ae47585e29517 0x2a363c184c51109) (w 0x27d44ed8a190c31 0x28661af839e93eb 0x1b22547c0171481 0x2572548c4c1096e)) (q (w 0x27c2549c4c1096e 0x1baa4f8c87f0036 0x115c2174a7f94fe 0x1ccc2f24a95881e) (w 0x250e18c8942952f 0x1dd254cc8d509ed 0x4b254dc83d09d2 0x121427b46758cea))) (q (q (w 0x2a7e24684f6953b 0x3f4550c37308a5 0x2a9644684fa9547 0xe2c2274aa7825e) (w 0x3dc07c801c9553 0x2ab654286a29557 0x2aaa557c0f106b1 0xc6c5424aab81e2)) (q (w 0x14ac12681e49563 0x19244b94ab38a5e 0x2ac4351834c92e7 0x3c42184ab18636) (w 0x2ade23585cc956b 0x177a55cc41706b5 0x5a2463c4f7118e 0x27405c4abb8112)))) (q (q (q (w 0x2640594abd84ca 0x131419089c8957f 0x291e0388a469583 0xfe41cd83dd09f5) (w 0x41c18c829887bb 0x2b161b9844a9587 0x5d21f0c3e109f5 0x97a563c1070632)) (q (w 0x72414b4a0d941a 0x72c14d4ac9862e 0x1a0c33f861d1016 0xf641ea851c9597) (w 0x2e21f0c3e1159b 0xd3a567c0bb005e 0x130c27d425b84b6 0x2b4e26f844a95a3))) (q (q (w 0x14b24c5c1071315 0x176c485c52b1216 0x179c16a85cc95ab 0x2b5e469871a8bcf) (w 0x13ea56cc6ff0abd 0xbc0484adb87fa 0xd1a017c0b90176 0x27021a1c3430426)) (q (w 0x23dc27b4347809e 0x270644c888891ef 0x2b7622683eb0721 0x1eea56fc5370f95) (w 0x6e42864ae18b62 0xa7c2964ae38aca 0x140c2864ae58a56 0x1504281850a95cf)))))) (q (q (q (q (q (w 0x2bae207844e95d3 0x2bb607c80f10d9d 0x2b924d4c9a90a3d 0x1882577c5410a06) (w 0xe9c21e8103021a 0x238e22a88e295e3 0x2bce23e84b511ed 0x16aa57ac10f087d)) (q (w 0x2be61c88af78a06 0x2be257dc31b1079 0xa0c14084750766 0xa0623984710896) (w 0x207a57cc5b3103d 0xa0614084570b6e 0x209c40f80750da9 0x1d54226845908ae))) (q (q (w 0x11d41a988f3019a 0x23ce236847108e6 0x2bf62168039085d 0x123c41385fd1071) (w 0xd4c03a84210daa 0x1d544f3881f01c6 0x11cc22681250276 0x23cc1a8846d08e2)) (q (w 0xa043ed82b90f82 0xca40b841258b7e 0x224426287330cbe 0x123e2db87da8503) (w 0x1d5c3aa813b0ee9 0xae43ed48f381c2 0x4a403a87c111e6 0x193c316810f025a)))) (q (q (q (w 0x23ce1aa8af50dbe 0x17fe47985ff1011 0xae409680750f81 0x2bd436f864f11e7) (w 0x1f6c57fc10f06aa 0x17fc41c8b018b6a 0xc6c45645ff9046 0x16d43ed4b03897a)) (q (w 0x1fcc09285fe960b 0x17fe2b78aee824b 0x1b7a583c35515e9 0x16bc40f479b8f36) (w 0x2c2e2d688389613 0xd24586c5ad144d 0x2c462d887da961f 0x2c4e0928b0f1069))) (q (q (w 0xb742f68afb0695 0x15f44d94afb8bb2 0x70446582f71056 0x16ec14b87db0a6a) (w 0x22d438a831b0b62 0x1a8c353883d0db6 0x1e642ec8afb0bda 0x232e2b087999062)) (q (w 0x2c5641c846d08ea 0x26de57a89b70b75 0x49441a8b150fe5 0x22da589cb131012) (w 0x16b458948b786aa 0xa4a092c125106a 0x2c4e2d887db037a 0x51a58ac0a7030d))))) (q (q (q (q (w 0x178a58bc2cf060e 0x12f44564b198e62 0x1b7a456c3551242 0x12fc08989ff93fe) (w 0x27fc2214113916e 0x29441cf48b786aa 0xd5429e839e93ff 0x14f43e04b1b86a6)) (q (w 0x2c7e11581be963b 0x16ea590c35513a9 0x1d429e8b1b14a2 0x2c5258dc7c114a3) (w 0x12ac2ec4b1589ba 0x1c4c44c8af49647 0x32407a8350964b 0xa4c0da82c2964f))) (q (q (w 0x2cae22a8b089653 0x16e41a582dd1651 0x17b441e4b299012 0x20aa597c31b165b) (w 0x158428685030a6e 0x16ec29a8b1d036a 0x2cbc59486a70e2a 0x2c2c58788090fe6)) (q (w 0x34658880d10192 0x16c45898b170fb5 0xa4c0d982c29627 0x232c2d18b12962f) (w 0xd443aa8b270956 0x2c4e4f08b169197 0x51c16b82cf1622 0x207c2dc81250292)))) (q (q (q (w 0x2c3c06883510b5e 0x3442d7881f1196 0x1fcc58788091616 0x1e6c58340d1824a) (w 0x1c44aa42d7821e 0x4a23cdc35306aa 0xfac22748a99152 0x115c22648cb889a)) (q (w 0x2c3e454843e92ab 0x20d2221c8a90885 0x10c258bc0d10bf6 0x115c52d4b298792) (w 0x10ba598c40f152a 0x296c2174b299652 0x2cc457f882294b7 0x20e42da87db13c2))) (q (q (w 0xd4459388e695ff 0x34441a8b1715fe 0x2c12598c7f3024a 0x2bd436f864f11e6) (w 0x103c580882291e7 0x20d458b88391662 0x2c12580c7f301a2 0x23ca598c809056e)) (q (w 0x2c0422b8823021e 0x20d458b883906aa 0x2cc2479c7f301a2 0x43c25f88b70632) (w 0x22de41384571046 0x20f441184e512a9 0x41c18c82810226 0x16d43ed82b71012))))))) (q (q (q (q (q (q (w 0x1dd445b8b290036 0x23cc06980cd026e 0x1fcc4188aff164e 0x34441a81250262) (w 0x3364138b171072 0xd2a089c53b1641 0xa061748125955a 0x2c5c41c80cd15f1)) (q (w 0x1cbc46d8b30819b 0xae458246fb8df6 0x33245bc7c10e5f 0x33606888350c0e) (w 0x10d2068c32913f1 0x16422648f3893a 0xe1c22849f98896 0x51400b8aad823e))) (q (q (w 0x129600984a50946 0x27e2247c2b9091d 0x44a57cc40f08ae 0x1f0403a853b078a) (w 0x207c1a98355091e 0x197434d43c595f2 0x2bfe18c8171091f 0x44a580c1071316)) (q (w 0x7145808a9b0df6 0x2bfc56146fb8966 0x1bec45b4a9b820e 0x20221e2c3c50262) (w 0x20e21e2c3c50c12 0x3343f983c50bf6 0x1ccc3168900878b 0xc6c577856f0bc2)))) (q (q (q (w 0x181c404883d104e 0x1bee0e086090be6 0x26aa45bc11f08a5 0x143a37dc38b0df6) (w 0x1bec4154aff86e2 0xf1606687f3078a 0x6fa37dc057089d 0x181c413456d8ada)) (q (w 0x2c16038812c9603 0x20e2456c31b1159 0x12f446d472f8e5e 0x182441e8809162f) (w 0x20f4490890d0be6 0x208c58083550be6 0x2c2a1e2c7f3078a 0x22b4586490d8bda))) (q (q (w 0xf1441a890d107a 0x243441e48ad8fe6 0x18b414c831b121b 0x2c061e288350fe6) (w 0x14dc10381db1055 0x9540f887c1036a 0x1a8c096834d00be 0xa6434d86db0c9a)) (q (w 0x1f6c41c8b2f0a6a 0x1c742d885bb0b5a 0x20d43f980cd1602 0x197458c41f1878a) (w 0x7c4586465d82e2 0x20d20f8c3c5106a 0x2c661e28b018b5e 0x5c590c38708a5))))) (q (q (q (q (w 0x1f6c5298369164f 0x1d54255813b0b62 0x2cbe20780fd1062 0x11d62e28475028d) (w 0x1e6423684a7164d 0x103c07e88310ac2 0x207c597814908ea 0x183408387751632)) (q (w 0x2c341a484f10bb6 0x20d4456882303e2 0x33400987f3078a 0x2c661e28835121a) (w 0x16c43ed836914a5 0x4c253879908ea 0x5c3068b090ace 0x2c6423884e709d2))) (q (q (w 0x41c3ba8b0d0692 0x20d4066883103e2 0x208c27887f3078a 0xc6c16b41f1915a) (w 0x209c3f985ef107a 0x181440442d783e2 0xb5e0f8882705ae 0x11c623884db0289)) (q (w 0x47c16980a5030d 0x128c0a28147002e 0x11c423684a50a02 0x15a400b44a38026) (w 0x2cac22885d9070e 0x5140a3811f059e 0x128c009847108ea 0x2cac4fc41459062)))) (q (q (q (w 0x514239801308e2 0xb5c5958822828b 0x7c441383c5106a 0x103c4f28b1088e3) (w 0x11d641185af103e 0x11d2251c5a113f1 0xb5c411814508e2 0xf1441a81f1104e)) (q (w 0x76c4e140cd819a 0x14dc41581458716 0x20d40668b0a83e3 0x180458540cd878a) (w 0xf16209842e85af 0x2b0a238c3290531 0xc6c14c44758db6 0xb5c3038834894b))) (q (q (w 0x140620a89f885af 0x2a5a2b4c5ff1055 0xc6c2f045ff8c5a 0x20ae46485e48f33) (w 0x22b620480890179 0x3aa464c6090579 0x4bc1778a670c7e 0x193c51e834b069a)) (q (w 0xc41787970d5a 0x15a42f04003800e 0xc6c37e87330226 0x17cc41e86091012) (w 0x1e3f982d7104e 0xa0c00385b30005 0x20e441e831b1192 0x18242fd85f31012)))))) (q (q (q (q (q (w 0xe3f9807503da 0xc3e085fb0e5d 0x2c6a003cb010007 0x2c3441a41138a9a) (w 0xdbc28945698006 0xc2d688348c7f 0x16ec29a863e8e5f 0xd2c35387150ac2)) (q (w 0x20e42f6883d0636 0xd2458982dd0e5e 0x15a452887c10366 0x20d4003881f0fe6) (w 0x14d44cf472f8006 0x20d4003881f0b76 0x1e5c50648098006 0xb845028797905e))) (q (q (w 0xd3410f8b230eaa 0x1fcc18d82890696 0x168c2b48007103e 0x2bec23c879b165a) (w 0x209c2b48a510ac2 0xc41a87f305ae 0x1c743568b0b0b46 0x22d439785a71012)) (q (w 0x20d452887c10366 0x158431f42898006 0x14d458e88390366 0xa2438985bb0b5a) (w 0x1c40f8003106a 0xb744538b1c8367 0x1a8c38988870b76 0x11d400188350fe6)))) (q (q (q (w 0xd4413c883b0eea 0x1fcc06689e10366 0x1c40f840f0ad2 0xc5288834819b) (w 0x10ac2eb82928367 0x144c2cf85a715f6 0x6cc3e081b50a1a 0x16b441c85610226)) (q (w 0x20d43f9871d0d5a 0x1c40f85690006 0x16ec0f88b1a800f 0x3340018835000e) (w 0x2c1c581890c800f 0x20d43f980071046 0xb5c41385690006 0xe00188351622))) (q (q (w 0x112a003c4bf09ed 0x105422640cd8722 0x143c58f850a8227 0x127c21641b38b4a) (w 0xa2619e82a683e3 0x257c16bc3371059 0x9b413282191276 0x11341c58ab888eb)) (q (w 0x15e4298456988a2 0xc8c19386428c7f 0x1d5601d81be8e5f 0x23423cdc3070ea5) (w 0x121446347f38a06 0x86417c8a829013 0x20be0878298905b 0x1054569483b8db6))))) (q (q (q (q (w 0x6bc1338206914f 0x150c3f948c980f2 0x234625e843c8fe7 0x4a2486c5b50f15) (w 0x13142f149e194f6 0x29ee2d687ae941b 0x2a0e0cd819d1441 0x26ca49fc109127d)) (q (w 0x287409449b383be 0x2a0e5278a82952f 0xaac55cc53d0f0d 0x177a569c2ad0f5e) (w 0x2a0c3d74afb897a 0x2b4c1558787055a 0x2b4e037812e9507 0x2b9a2fac5f51201))) (q (q (w 0x14dc3d381b50ac2 0x2ae62dd8ab90a6a 0x25ea580c1bd06e1 0x18ac5104b078372) (w 0x2ae43d746998d32 0x240436d87130bf6 0x1edc541878f033a 0x2ae630187930bda)) (q (w 0x17cc3db86991201 0xadc3c9819b033a 0x2a0c3c782b90f0e 0x66e15c87870a76) (w 0x1a6618d89170bc1 0x2a0c3c7819d1202 0x6742bc87b6833b 0x66c3d38aef0ade)))) (q (q (q (w 0xadc3c986070f46 0x6761e583708337 0x7da3c3c48d09f9 0x66c53d478f93a6) (w 0x13f20cdcab90f66 0x3f4229479387fa 0x1e9e0cd890c8f47 0x14b43dbc3ed131d)) (q (w 0x245e2bc8ad4921b 0x1e9e3d385fb0f65 0x43c3d9cb0311a1 0x29ee190834a93a7) (w 0x13da541c3bd0925 0x9ec4dc4ab9897a 0x1e9c2d887ae9613 0x245a0cdc19b0f16))) (q (q (w 0xec1b8478b8a8a 0x103c22a86f88f4f 0x245e20789548f5f 0x1fa4aac18b14b9) (w 0x59203ec07d0016 0xe9a03fc3c9079a 0x27aa23dc47b0906 0x2a3a4f5c19b01be)) (q (w 0x14f456f4a5d8036 0x71c03181f6951f 0x2c2e0e2829a95bf 0x10fa454c8a90879) (w 0x2c461bc8b0d8206 0x66c12f87970d15 0x147e11e851e8d17 0x10f23cbc3790a39))))))))) (q (q (q (q (q (q (q (q (w 0xde421f4b138206 0x2abe07c8aae9633 0xa6a58dc41508a5 0x8740d64b1d8222) (w 0x2c9e2d68876963f 0x9442c1838d00b9 0x1cd424687449657 0x23164628440965b)) (q (w 0x11420f8c45503e1 0x177a597c04d00a2 0x132421e4b31898e 0x169421944c98212) (w 0x2cd6084812c9667 0x2cde27d83bd09ed 0xbfa4a6c19b1299 0x66c30742ff8336))) (q (q (w 0x184e0cd86128c1f 0x1862310c19b0c41 0x66c30e46198336 0x1a0e0cd86828c3b) (w 0x19fa342c19b0d09 0x66c30d467f8336 0x19ee0cd867a8c37 0x29e2320c19b0c81)) (q (w 0x66c3214a798336 0x299e0cd8a668c87 0x82a507c19b141d 0x66c4fa420b8336) (w 0x28960cd8a2493eb 0x28fa004c19b0011 0x66c4054a3f8336 0x2b2e0cd8aca9017)))) (q (q (q (w 0x1cba578c19b15e1 0xfe4321419b8336 0x2ce62fd884c8e5f 0x1b82506c3211419) (w 0x2a0e54186c78d8e 0x2cee06080c302e1 0xdec2bb86190e0d 0x1c1e444892107be)) (q (w 0x1d124a9c25512a5 0x29cc3994b3d87fa 0x28361908a0d14e7 0x89611582250b39) (w 0x18643418651143d 0x43c45446518c3a 0x4400b8710943f 0xe9a59fc8630036))) (q (q (w 0xc445334b418c42 0x5a25a1c34b069e 0x1d620b3c16702ee 0x5a20bbc0e901c2) (w 0x255a118c231045e 0xe4422849578342 0x6ec2894b458ad2 0x132c1ba843a8377)) (q (w 0x2d2608488a8968f 0x2d2e10682130615 0x2d360ed838b0a5d 0x2d3e25d84b512b9) (w 0x221a5a8c23d0aed 0xd845a048df91be 0x2d5607c843296a7 0x1e9e28587a70a19))))) (q (q (q (q (w 0x1e9a5abc5af10ed 0xebe2ac8555075e 0x21ea3d3c53f0a59 0x16c2954b598b5a) (w 0xe2c45b4b5b8a5a 0x143415b8754916f 0x1554108854b0a16 0x180c5ac4b5d8ab2)) (q (w 0x2d765ae887716bf 0x33657c840f0199 0x14325b0c1c503f1 0x155410282018402) (w 0x2d765ae82058ab2 0x1d8a5b1c53f10d9 0xe41b847639646 0x2d9e1b9852a96cb))) (q (q (w 0x1d5628687550a15 0x8462ac85550422 0x2b945b4c60710c5 0x2d625b5c5590aae) (w 0x19e44d04b598c02 0x2db629e85bb0e3a 0x1102558c10f1561 0x2db2581c4bd1606)) (q (w 0x2dac43b87cf04aa 0x155c2ac852d0382 0x2db650086a296d7 0x14fc5b54b6f869a) (w 0x15642aa830896d7 0x2dac184c5b10fd2 0x14b25b8cb6b0a86 0x2dc443b854903fe)))) (q (q (q (w 0x7fe5b585590aae 0x2bf20f8c40f03e1 0x8022a4c49f081e 0x2d22100c5590aaa) (w 0xb943424b6b81d2 0x103c1d74b7185be 0x16ac55883af90ae 0x156c28682110516)) (q (w 0x205c12a85590aaa 0xab41084ab196ba 0x804558880116e7 0x2dd630c8a929563) (w 0x190a5bbc07514d9 0x2dee1718b7985da 0x2ac443b8b5910c5 0x2df613a821096b3))) (q (q (w 0x71c06080290c81 0x7e40fd812d025e 0x2dfe29c807516c2 0x19e4356890f086e) (w 0x1c7441882550c9e 0x8043e785390b76 0x2d7440b8ab110ee 0x22225c0c1ff10da)) (q (w 0x2e0442b8b83897a 0x2d642dd87131132 0x21b455888770a72 0x2ac610087cf03fe) (w 0x2df418780fd054d 0x95403a834d025a 0x16ec38e864f0d5a 0x7fc43687cf0a72)))))) (q (q (q (q (q (w 0x2d665ae88170402 0x2d762ac85550a19 0x71433c81f5034e 0x2d642dd88010e3a) (w 0x21b43e7853904aa 0x21da0fac20103fe 0x2ac443f81f50be6 0x42444941f58b36)) (q (w 0x2ac603a81fa8403 0x1bea5acc0830169 0x26843e746fb80b6 0x16ec38e8679040a) (w 0x7fc43682550a6e 0xe425bec1f50382 0xa141a74b8180b6 0x21dc2cd8b72850b))) (q (q (w 0x85410281e716fa 0x8420f3c1ff03ea 0x1fa20fac2b70576 0x1e7c2f241ff8b6a) (w 0x81625e810f0636 0x2462108c8991631 0x81425e8b030a36 0xebc102c10f0636)) (q (w 0xab414588010b56 0x21b40fa88170ab6 0x17cc43f855715ca 0x21ec0ff8b5d0ab2) (w 0x22220facb690bf6 0x12f457d872d0db2 0x7d62a581f483ff 0x4b210aca99069d)))) (q (q (q (w 0x29f41a743af9306 0x43c3cf88da8ab3 0x1bdc3cb459b8636 0xd3c48281fa8def) (w 0x15602a83908f2f 0x2c9a3f4c1010251 0x2d7c40b480183ea 0x208240bc1f510ee)) (q (w 0x15c42ef486d861e 0xac51f49058982 0x188435c83669307 0x1bfe30d86fe9533) (w 0x1b5a1ffc6d307fd 0x1b4e209827d022e 0x1d8a36bc1f516ad 0xc541a582dd05c2))) (q (q (w 0x13f23b1c5550ab6 0x2c9e1fd83a30786 0x13145488a6716fd 0x7d443b88310a9e) (w 0xdf430f811496af 0xd2c1cf8a670636 0xb741af8a7b069e 0x13dc23c85d90866)) (q (w 0x2124207876316ae 0x156c5c188570dae 0x17b443f85550a9e 0x1c4c44c86790d5a) (w 0x4b409780c101ae 0x234c593871d0c9e 0x14f42dd871b0d86 0x7d443b87cf00ea))))) (q (q (q (q (w 0x21ec3008863102e 0x2dd208acb631002 0xe8c27d80490056 0x4542ce83f71472) (w 0x4b409780c1164e 0x1c6c32786c311a6 0x1d429e85bb0e3a 0x17b4300887f10c6)) (q (w 0x20c42aa854f0aae 0x21ec0fa887703ce 0xc2208ac7cf1002 0x79e0fa88770a9a) (w 0x1b403286130d11 0x79c08a41f584be 0x79e18a85e0822b 0xe8a184c3d50875))) (q (q (w 0x434310454f80ea 0x120c27e45558206 0x43c022829a8aaf 0x73433d86668ab7) (w 0xc7c18a86828c3f 0x1d8e07a89a48daf 0x190a3e7c8b511b5 0x1eac2dd43d987b2)) (q (w 0x10ec1ef85de8f57 0x3b607680d487bf 0x73a3cdc2fd0f35 0x20060fb81fb046e) (w 0x205e0fb8b1f03f1 0x20c61b283751681 0x2012424c5a7054d 0x78c29748578552)))) (q (q (q (w 0x21de0118a4890c7 0x21ee011802903f5 0x21fe011802914ed 0x6a60d482e5050d) (w 0x172524c3230bc5 0xb242f14a778132 0x14fc2bc871696af 0xc4c18e867e96bb)) (q (w 0x2d8e170834a96bf 0x20c61b0837b1061 0x2da630086031021 0x1e9e28185790f4d) (w 0x2dce40882a90fc5 0x142a5bac6010fc5 0x44414c4b7d8a7e 0x1fbc3d387e48223))) (q (q (w 0x2e0e2b581be96ff 0x22f45bec50316f9 0x45410c4b858fca 0xcb608a832c8433) (w 0x257a17cc11505f1 0x454179495f822a 0xcd608a833485e7 0x4217bc11505ed)) (q (w 0x45400b4011822a 0x6e08a801a802f 0x11d24aac11512a9 0x4544164475822a) (w 0x297608a8a5c905b 0x1ea208ac11512ad 0x1ea60d087b90f4e 0x1a0a4abc0110e3d))))))) (q (q (q (q (q (q (w 0x6c3844b87862e 0x5c3874b898022 0x1cd25c5c0110036 0x1a7e34f8191031a) (w 0x1cd600d801712ad 0x6c44abc5650a19 0x4400d86ce971b 0x2e4619f8218971f)) (q (w 0x1a0a5c9c0830079 0x1d325cac2df05ca 0x3c3844b9785de 0x2343844b998032) (w 0x58c09c81370432 0x4b2046cb9902d2 0xbe4046406180c2 0x4e410c408d8f22))) (q (q (w 0x5a40b180871733 0xccc10c4b9b85f2 0x215c3f64b9d8672 0x74c051805c973f) (w 0x2e3e00b8b8e9743 0x7325c4c0171711 0x44658e8111047e 0x2cdc2aa83d5074d)) (q (w 0x12f407384fb13ae 0xd945a9423f86aa 0x374073862096a7 0x7540ed808c9747) (w 0x2e744a38218811b 0x182c300881a83b7 0x2e961de839a928f 0x45e08e8117106d)))) (q (q (q (w 0x1d92486c90d0a5d 0x8fc21d4ba781c6 0x8fe34b88d3087a 0x1faa4bdc1b112f5) (w 0x2ea62d782b30556 0xb5a5d5c57d0a59 0x2bd216bc2191276 0x13743a546298c52)) (q (w 0x2eb630088809277 0x14324f9c07713e5 0xdc25d7c5610a9a 0x6742864bb18792) (w 0xe40ce4bb38a1e 0x201201cc50f0a1a 0x99c4f9419d8b66 0x2ed61b98af493e7))) (q (q (w 0x1fb25dbc5b310cd 0xc043ec4bb98b66 0x25cc09643018e9e 0x1a6c32688a492e7) (w 0x2ef60878bbb8532 0x2efe2d78bad10c9 0x220a2f7c5ef1105 0x43c3d98bc18bda)) (q (w 0x2efe2d78881177e 0x2efa2c5c58b0bd1 0xae440c88030b66 0x2efe2d78ba9056a) (w 0x2ed2543ca870259 0x17f43f64bb59132 0x2efc3f587e30b66 0x1b041d04bc38b5e))))) (q (q (q (q (w 0x1fbc2f58bb8978b 0x1f645e1810f0f66 0x1fac5d487d70576 0x19125d4c5af177e) (w 0x140c5d742118422 0x2efe281878a9773 0x1cb25e1c4cb16a5 0x70414d46f78dee)) (q (w 0x2f264e086ea978f 0x2d7a37fc6ff0abd 0xce41534b5f8c32 0x29f653e834a9797) (w 0x2d020b0c13b02c1 0x2e1a1bfc38106fe 0xb740b443818622 0x2f362668b48970f))) (q (q (w 0x169c13d8bab0431 0xe825e7cb9d054e 0x18b42524bd187fa 0x2f56084812897a7) (w 0x2aca4e2c3fd1389 0x7044d54bd78f6e 0xd4c5a94bd986e6 0x2f6e051821896a7)) (q (w 0x143a5eec5b70fd5 0x14ba5c1c50b1706 0x161c2964bdf80ae 0x2ee60da8bb88b0f) (w 0x287a45cc4bd1171 0x43c45c4a1f897a 0x1c9639282869173 0x45610c81150b0d)))) (q (q (q (w 0x17ec30185af1031 0x15e42bd89f08b0f 0x269e13289a693e3 0x126e2e1849b0bb1) (w 0x86219bc3371721 0x167c2e28b9194d6 0x10ec0868bc297c3 0x61a21fc831087e)) (q (w 0x17ec5ee4831973a 0x2b9e29f8ae69787 0x4b25eec2350c85 0x1d4553406380c6) (w 0x2f8e0ef8bca954f 0x19122acc0750ab1 0x11cc20d4be59076 0x24ac16d80d381a6))) (q (q (w 0x19c0fc427b84f6 0x11ce01a863c80cf 0x152231ec4df1635 0x14e45b0454988aa) (w 0x33622b80cc9257 0xb5a58dc5cf1709 0xd541bf42d792be 0x2cae2be8b2a86ff)) (q (w 0x44228fc1c90a3d 0x7640464005800a 0x446514894c811b 0x2caa4a6c18b13e5) (w 0x247c322424d849a 0x2cae18d8bbc93e7 0x2eba5b0c2ad0f79 0x1c40974b85836a)))))) (q (q (q (q (q (w 0x135626a893a977b 0x2f845ce827b0431 0x140c5f18b0705ee 0x21bc29f893b84ea) (w 0x2fa652187d097cf 0x10f444480fd17cd 0x2f9e3d8841d086e 0x14ec588843f073d)) (q (w 0x24ea21fc07506f2 0x2b9c0de853f022e 0x2f9c263843f10de 0x192c3c088990d82) (w 0x1f445f48bcd0c8a 0x20d443a841d086e 0x200c4418bc30f62 0x2f0c15585fb0ac2))) (q (q (w 0x76a21fc5fb1006 0x2eea0edcb9d138e 0x2cac441493b8636 0x17b42fd843f0b0e) (w 0x271e0e288fa887f 0x82a037c06f12e5 0xd2c12b825916ae 0x299c0f94973869a)) (q (w 0x15541fc847a83e7 0x1bac09684fb09ee 0x2f9c36f88990c9e 0xc84401878100ea) (w 0x1aac39889730636 0x3a4071823f0fd6 0x21d421f85cf01ce 0x161c25e87d1106a)))) (q (q (q (w 0x17b42fd88651106 0x13ac19f858a81c7 0x15042c28ad4847f 0xde4314433f8a06) (w 0x180407144eb838a 0x15cc2ff8ac881c7 0x3a45d445858636 0x263a071c43f01c6)) (q (w 0x14e442f443f8b12 0x16bc07145878f92 0x162e0a1847681c7 0x15bc153830f0bc9) (w 0x3f429785310b4e 0x22d4490843d06e6 0x14b22ffc4bd1132 0x6840d287b90af2))) (q (q (w 0x6c008835c92e7 0x2e741534ad5802e 0xe5c1cc89949657 0xe4c27d4397897a) (w 0x193c44c86f51242 0x12f41cb812f0c8a 0x265608188a88727 0xb12347c4130d1d)) (q (w 0x2e3a5abc3490bf6 0x18525d4c497094e 0x180c40c461581de 0x2d5e2fd8b571777) (w 0x14f45e1ca1d025d 0x16c43eb4bcd80ea 0x2fa65e68b5697cf 0x2b825f5c3951241))))) (q (q (q (q (w 0x1f7a570cb5717d2 0x16c43f74b578b62 0x2fb629e85ba97d3 0x21a25f7c3551241) (w 0x5a25f8c6010bda 0x61a0b4c08301ea 0x137626e8bf3813e 0x1e025fac5b10fc5)) (q (w 0x76407e8109179e 0x25ec1b98b0f0f62 0xacc28185430fe6 0x17ec40147f395c2) (w 0x2f1432547f38fe6 0x1d7455c876892f7 0x16ea587c4790956 0x17fc3894bc58726))) (q (q (w 0x16c43f187ef178a 0x267a5e2c1d90bda 0x1fca5fbc503036e 0x2f163008ae1178a) (w 0x1a0a0adc15b0165 0x2f125fcc2e105d6 0x1fcc5f38ae10a86 0x16c449d87d88fe7)) (q (w 0x17b43f7493b821e 0x24ec5e2c5b115c3 0x1c7a49dc6030fe6 0x3bc4574be781de) (w 0x2fee45287f2915f 0x1b6c25285fd1031 0x1fcc0878bfb0c8a 0x43c47a4bfb9276)))) (q (q (q (w 0x1294468881091eb 0x229432286db1132 0x2fee3f9810f17f6 0xafa2f7c5fd0bdd) (w 0x21a215fc7f3052a 0xf0c1ce4bfd8bd6 0xfec0e684fd06f6 0x12ec33f86430cd2)) (q (w 0x8741a74bff896a 0x10f2600c2e5050e 0x19a40e6855b17fe 0x43c14a80030cfe) (w 0x19a42f6887c8cd3 0x43c14d85151802 0x2ff441783170622 0x1b0435586f5057e))) (q (q (w 0x193c47486db1132 0x191c322864b0c9a 0x2fec2f781ed114a 0x207214dc7f31276) (w 0xa6e5fd829b0bda 0x219215fc4bd11e9 0xaec4608605143e 0x24ec2e7829b0692)) (q (w 0xafc570429b8fe6 0x17f43f181290c8a 0x1fcc087829b0fd6 0xa54160429b9276) (w 0xa6e2fd87f30536 0xd5a15dc5b110c9 0xda41db80170036 0x16c442545ef86de)))))))) (q (q (q (q (q (q (q (w 0x151c0ec85fe8bfb 0xd561aa843a8bff 0xdee032837b1125 0xaea21fc43f0a5d) (w 0x163c2ec42bb8c02 0x2eac29682f90cd3 0x23923f9c5a10b4a 0x12ac417c7f308be)) (q (w 0x7642d887b10eca 0x23062a384f1086e 0x1fcc39e818b0119 0x13c422f88e515b6) (w 0x23625587910a8e 0x35c46085b11005 0x17f607185fd01c2 0x2cc4410831f0e0d))) (q (q (w 0x1c1e25e83f915e2 0xa6c15d85fd0589 0x16a45f142bb8c06 0x18e08680628bfb) (w 0x28941bdc10d06f5 0x2ae459b82f107f2 0x12f42e786eb09f6 0x17fc16247f381be)) (q (w 0x1f6c3f3829b0fe6 0x17fe15d8b750fae 0x10dc0ec8547105d 0x12ac300829b01ae) (w 0x1f7c2ff874f058a 0xaec3eb80e30f1a 0x10444b1429b8c06 0x234215dc4ab0b86)))) (q (q (q (w 0x180443245ff821e 0x1a6c34b85ff0fe7 0x43c2d88819094a 0x1a5c2ff8b74905f) (w 0xc6c08782990d36 0x180c14d882f0fb2 0x20be25e899a8537 0x7ea14dc5fb0535)) (q (w 0xc545334285850a 0xe7a460c34f0696 0x16c45e047f58fea 0x19e414248d18536) (w 0x17ec46842858d5a 0x23d6552812c91a3 0x2b8249dc4a70e69 0x24ea14dc8d10536))) (q (q (w 0xd9c1cf493b892e 0x287e0c58b9a9337 0x2cdc27d82f11445 0x2a9604c80b49447) (w 0x247a530c68514c1 0x3845a4491f838a 0x1d5e36d87569573 0x2a6a570c0710e85)) (q (w 0x25ec0974b498186 0x1c96392812e92f7 0xe825bac2e701c2 0x1d459a496d92da) (w 0x2ff60e2862897f7 0x16240f083890a65 0x2ffe06380fa8a67 0x300e41d86451669))))) (q (q (q (q (w 0x2f52602c3b706b5 0x300a5f2c31917ca 0x2ed42984c038636 0x25fc09681c10c8a) (w 0x13341004bb5821e 0x133629d84ea8403 0xba275c6c914cd 0x2d0a603c20d04ca)) (q (w 0x122c27e4b4397f2 0x95c1a64c0987f6 0x2d0e5a183171817 0x302a5b1c31516c5) (w 0x8b40174c0b863e 0x14ac5474c0d8172 0x16ec29a893706e6 0x231c377856f0e2a))) (q (q (w 0x86238ac4bd09ee 0x1e6c1804c0f84ca 0x1e6e04f81848603 0x2fae5f5882515e1) (w 0x2faa608ca070699 0xbc459b84fb1476 0x17b43ea85251827 0x193c3e687c1086e)) (q (w 0x1c4c45a88990e3a 0x52a60ac71b11a6 0x193c06f812f0042 0x1b1c24940218cb6) (w 0x304e25e8c128d8f 0x204c47285fd1735 0x117c39f869f01ae 0x10dc56d8bcd1112)))) (q (q (q (w 0x12ac3ca84f10b72 0x43c3f880fd0ea6 0x1ac2aa45fd887a 0x1cfe03588248d3f) (w 0x28ea313c06b0c4d 0x234c3898825916a 0x28a443e48e58e36 0x301e04e8c069737)) (q (w 0xf5439686d91241 0x248625e84fb1476 0x1bac44c88b507bd 0x4421efc4bd1242) (w 0x1c1c444887b04b2 0x1c7433c83df179a 0x1c6c46984fb116a 0x226425e843d0206))) (q (q (w 0xd3a088c5bb0e26 0x1efa383c2eb04b2 0x12f44e0487b8c06 0x13242fe87729243) (w 0x13dc27d8c131506 0x28bc40a84bd11ca 0x38c2e78603144e 0x226438e864f10f6)) (q (w 0x1c6c4698713116a 0x9142bb45fd8b76 0x12f451745778bbe 0x234c2fe85cf166e) (w 0x21ec29e85bb0e36 0x239630786b08bfb 0xb0a513c5b10fc9 0x69c5734c13852a)))))) (q (q (q (q (q (w 0x12d423f84f6982f 0xfe439f8af09833 0x193c2f68b9b182a 0x13ec60c88b50e3a) (w 0xd5438d88d3166e 0x306e2dd87131132 0x1cfc1d385550259 0x20f443e8c0900ea)) (q (w 0x1c7432785ed182a 0x12f438d88d31832 0x30562dd8c1b0976 0x1f2c29f81e30a61) (w 0x117c3b188890d9e 0xdcc48484f1086e 0x10f421d856f01fa 0x2a0c3b687bd1662))) (q (q (w 0x1f541ef893f0bfe 0x173c3e6874d0bda 0x22d42fe85b901c6 0x2cc623c889906aa) (w 0x38c2e783090d8d 0x1c6c4698b3709f6 0x22d45cd889906aa 0xd5a184c5bb0e26)) (q (w 0x18543b185ef0a66 0x1e1421a8a1f0a06 0x1d1c43987a90ed2 0xff4444811101ae) (w 0xd5459b84fb179a 0x1c6c46984f708f2 0x1c4c44c88b51736 0x168459141118b76)))) (q (q (q (w 0x4421aac30713ca 0x16e421b845f0992 0x13dc184846309e2 0x1c4c44c871b11a6) (w 0x305459885ed0b76 0x17f427b8713166e 0x16ec38d88d309f6 0x10dc2f685248223)) (q (w 0x286421a43098222 0x2f3409680d70872 0x16e421b845f00ea 0x1b0c38e864f09e2) (w 0x1da425585bb0e36 0x44418484bd0bda 0x122c5124111982a 0x43438a830988fe))) (q (q (w 0x2a3c06f85031156 0x1f343e08393072e 0x173c3a687d507be 0x44429e85ed0222) (w 0x117c1aa829a8727 0xe4c2dc8437151e 0xd5608884f10ac2 0xd542f6853d0a49)) (q (w 0x1792088c4370222 0x281c5fc43558656 0xe6c01283668727 0x2b5c2dd40258742) (w 0x39406d8620872f 0x13ec1ca84408873 0x36430c8c09169e 0xad45f444c98046))))) (q (q (q (q (w 0x226421e84bd103a 0x44408785bb0e26 0x226458845338bda 0x1a041dc89f08bfb) (w 0x142a386670a62 0x7041b985fd10e6 0x16c40048b1d15ea 0x12cc25d84b50576)) (q (w 0x8c264843d0ed2 0x4b443e87850ab6 0x234c08781290bfe 0x18b432788990eae) (w 0x16ec38e87130e36 0xa5400185ed0a66 0x1608881ed01c6 0x1c4a15dc429143d))) (q (q (w 0x289c21ec5bb1382 0x12f45e244c98536 0xad43f844c98992 0x132415a81108a67) (w 0x17b415588068ab7 0x14088843d097a 0x30645f5443d8992 0x226438e864f07be)) (q (w 0x234c59b84fb0e26 0x2321efc5bb0e36 0x10dc1ef875101ee 0x1ffc26481110b72) (w 0x24fc3b8843d0ffa 0x1fc42dd871b11a6 0x142f688070ab6 0x12f42f68806811b)))) (q (q (q (w 0x13241558005011a 0xaac00140058222 0x1608884c9000a 0xf7e513808d8a6e) (w 0xe6427d443d8536 0xafc32286eb025a 0x28b40878005097a 0x10f408885ed0a66)) (q (w 0x17b43d98872800b 0x13260888bb9021e 0x142648bb90ff9 0x1621e8111011a) (w 0x21ca046c5371025 0x14dc3f2443d8a6e 0x169c0fe82a68993 0x44415583de8a67))) (q (q (w 0xaac14d43df800a 0x16088800507be 0x256a088c31b0f55 0x145fa429b86f2) (w 0x156e06b8bcc87bf 0x131c086873f1681 0x2c3c5a388891632 0xeec1af855b086a)) (q (w 0x1d45888a39073e 0x226436188d308be 0x1c74389871b0c9e 0x16e421b85bb06f2) (w 0x17b43e48861104e 0x217c2c3800517e2 0x1ae22c3c601000a 0x4b41b385fd8aaa))))))) (q (q (q (q (q (q (w 0x27ac5fc45ff8e7e 0x138e20884e28d03 0x1c560ee811d054d 0xaac3fd8379136d) (w 0x14dc00285b10fc6 0x22ae15787d68f53 0x19ac30989eb1321 0x35c45246678cce)) (q (w 0x161c30087a8927f 0x14300885e8b0f 0x238429645878b0e 0x264430e47a98a56) (w 0xf2c2ec48e193d6 0x256e0028b688797 0x26461a485b91825 0x2f8c40082f71429))) (q (q (w 0x36407e810d0cce 0x14542dc8bcd025a 0x1c7433c864f0692 0x9d403a853d0b76) (w 0x2c8c28484348ccf 0x1d74255830714d2 0x9d42e985a10cce 0x2cd43bd89910ff6)) (q (w 0x16e421b845f00ea 0x1e9441385870a06 0x1c74327834907be 0x1f2429e895b0b76) (w 0x143e4855b000a 0x145dc83de800b 0x43c51a40058b0e 0xdbc28843df80ea)))) (q (q (q (w 0x1630080048b0f 0x2eea2c3c1bd0b0d 0x186c34346678bf6 0x11fc467480184be) (w 0x256e06f8555074e 0x1ef24c8c3150c85 0x21e250ac7d50636 0x28b62f58a278b6a)) (q (w 0x21e2534c2ad0fcd 0x16c43f34ad78b5a 0xab451687e6961f 0x28b456b8874945b) (w 0x21f42f687ff10fa 0x103c22a844a945b 0x2cc62bd8716963b 0x29a25a0c5410a55))) (q (q (w 0x21e456b88750b6a 0x10b2534c7ff0c02 0x2d1e2078ad78bde 0x14dc3e68bb910d5) (w 0x305c4354bbb8a7a 0xdcc0e0851d03ee 0x48403a8453054e 0xaac2b0877f0f9a)) (q (w 0x178425984c5061e 0x19e447688b51736 0x2eec2dd871d0e26 0x16bc43c8847081e) (w 0x154c15688750b5a 0x218413a85db10aa 0x28b45348b0f1737 0x17ec5134b0f8ffe))))) (q (q (q (q (w 0x2e6c58788750fce 0x289e3ff8a2d14d2 0x1f4a516c60710cd 0x9b410c4a698b6a) (w 0x113c2738390961f 0x16c0f24b9b889a 0x203a5e2c52d0a56 0xe825f1c80d000a)) (q (w 0x1b0c0968beb9546 0x2fc638e871b0c9e 0x16aa1a0c24f0681 0xa9a5fac1a3034a) (w 0x38c3f04c1380b6 0x38c3684c158fbe 0x543d08c17800a 0x20da60cc019001e))) (q (q (w 0x5c1c84c1b8b5e 0x16bc3f54c1d87c6 0x2d5e2d78b56983f 0xd5a271c49909c5) (w 0x4a2610c1230236 0x1e5a011c12d0046 0x4923cbc25905da 0x123c4e74c238636)) (q (w 0x240208045158e 0x2d24011812d153a 0x1d5c5f286450dd6 0x2202020c10f097e) (w 0x140c5a040458b6a 0x2d7402d87a6891f 0x17bc24e842c8eaf 0xb3e167830c939f)))) (q (q (q (w 0x238a54ec47d074d 0x46c06a48e381ee 0xa5a563c41704fa 0xd6c2254b41846e) (w 0x2ee43674c2586b2 0x14dc29e86e90e1e 0x16c42dd85ad0e3e 0x309e2d686e89773)) (q (w 0x1fda614c5af0da1 0x2f8a615c7f901c6 0x2db41a54c2d8b5e 0x30c61738a0c985f) (w 0x2452619c5410a1d 0x131c4444c3587fa 0x3841088128986f 0x38c00288429873))) (q (q (w 0x6840d2852e9877 0x1fbc4c0876e987b 0x137c39a49818fae 0x1460a4c3f89ca) (w 0x1d451a4c418fc2 0x310e2b08ae6946b 0x2432622c40f17e9 0x24360d281a1002a)) (q (w 0x31125d2c3c31749 0x87c53c45c18b82 0x6940cf850c988b 0x2b341bb839a988f) (w 0x67c2b085109893 0x12cc5624c4b834a 0x31361f18390958b 0x17341d9846f0199)))))) (q (q (q (q (q (w 0x6940cf88ba989f 0x22ee54886d6834b 0x1782628c5ad106d 0x4841444c538646) (w 0x238e25088e28513 0x1b4262ac12103b5 0x16cc3684c579836 0x10c262dc6e918b3)) (q (w 0x115c2184c5d88aa 0x1e7e3cf85e298bf 0x20da630c4550859 0x16cc3744c63984e) (w 0x319e2a08ab298cb 0x11e42468aab0865 0x31a61ae8c669557 0x8c428882270451))) (q (q (w 0x8a62da86e8844f 0x309a118c4a10865 0x135c4fc4c17982e 0x31b626989f898d7) (w 0x31be0968983025d 0x38c638c5b31101 0x1a9c32489f698e7 0xf241e54c75869e)) (q (w 0x36c30943cb8b3e 0x31de0da87ee8c27 0x13f233ac67503f5 0x23d263cc3fb0912) (w 0x18745a148f580ea 0x2d244c380230012 0x20ec5f286a30c8a 0x41c41e887d097e)))) (q (q (q (w 0x31ee1c28b309077 0x11ac0e285ef10e6 0x141403a85ab12fe 0x2a5420784310a0e) (w 0x41c3e1883b10ba 0xa4414587d5109e 0xab440382b7103a 0x2be437947c38fde)) (q (w 0x296c2f788b309ce 0x14142d585d308d6 0x2a5420781bd0862 0x1e6a2e9c4f110ba) (w 0xff425987470316 0x4e437a84fd09ee 0x296c2f385ef0c9e 0x1d4235812d0b9a))) (q (q (w 0x1f5428284230b56 0x2ff2211c47909e2 0x2941fa83730a76 0x158c572801710e6) (w 0x1bcc25985970b1e 0x104c20888f70a16 0x11e421184310b4a 0x2bba052c10f0faa)) (q (w 0x226458c887313e2 0xda403a812d0c8a 0x29421784350822 0x174c08787d5037a) (w 0xa4415688070b7a 0x173c4b040a58516 0x16fc3e18785014a 0x220c63b884f0fde))))) (q (q (q (q (w 0x2ca052c88311f2 0x108e0ca80bd07d2 0x152c2dec5630a15 0x173627081128b7f) (w 0xe3e1fe838f0dcd 0x174e25d83f91279 0x1940e589f30259 0x179e2078c5e8397)) (q (w 0x1e6e08c811f0de5 0x103c01d803718bd 0x220c48180a4806f 0x1f0e0db86f2814b) (w 0x14f42818b4d0fa9 0x1f5241dc535087a 0x1f0e29e883b0f86 0x76410c82d5054d))) (q (q (w 0x46c535827d0c4a 0x20ee0da8be88c4b 0x24f629e88f98faa 0x2fa24f8c0a50b76) (w 0x17ba4f9c0a50522 0x15a4227846707d6 0x31ec2f74b19881e 0x2c6406785ab08d6)) (q (w 0x103c3dc843d0f86 0x112a3e1c5050076 0x1fba5fec52b07e2 0x25740da861901b6) (w 0x1941fd84b90faa 0x8c27e84f700ea 0x1c6c32788d3025a 0x21f44f88a970e3a)))) (q (q (q (w 0x26d43e18479107a 0x1e1407e80a5085e 0x103c218803b0f36 0x221262fc84f13e6) (w 0x31f637c8c778b5a 0x31f443483d318bd 0x213c052840f13e6 0x31fe2d680a498bf)) (q (w 0x221424b8c5f0bdd 0x103c218842f18fe 0x1f5262fc84f13e6 0xe7c2ce807504e2) (w 0x12cc228837307da 0x17bc27e84f707ee 0x291c3a38479092e 0x29643064c7f86be))) (q (q (w 0xfc42284a598b3a 0x295c27a4c8187da 0x2cbc05b4a578736 0x9941288b450122) (w 0x163424c8467041a 0xfdc52c8c8114ba 0x291c3a38c7f14ae 0x27c438d86c311a6)) (q (w 0xd7c59485b909e2 0x26d43e184790a12 0xec62f8b19014a 0x27cc2078431085e) (w 0x21a23e1c7b9109e 0x213c20787c318fa 0x2a223e1c0a513e6 0x2fc30c49b580ea)))))))))) (q (q (q (q (q (w 0xe7a52bc06500da 0x103c1af8a599542 0x1d447c4a5d909e 0x27c252ec0a514ba) (w 0xa345f44a898e36 0x303a2eac5d50b56 0xfc41f2859d044a 0x17642e285c30bde)) (q (w 0x29420787b90baa 0x213c21285090a0a 0x1d1c52e8c770f86 0x115443480a5148e) (w 0x8963e1884f06be 0x89206ac5a301a9 0x27c438d86c3127a 0x158463b4225814a))) (q (q (w 0x11c0964505814a 0x93c477404780ca 0x12cc1fb84530b3a 0x1c6c46984f709fa) (w 0x95440382a713e2 0x7dc55881c1038a 0x169c23c840f034e 0x21cc41d87d500ea)) (q (w 0x24f4282850b16fa 0x11544348225146e 0x213c05289f30f86 0x18ac38c89f0844b) (w 0x30454c4225844a 0x2b7c1cf812d0056 0x1f541b98075179a 0xfec259854d08a6)))) (q (q (q (w 0x1b0c46984fd09ee 0x1c7438d864f0cf2 0x103c0d3883d13e2 0x1f0c22a8869014a) (w 0x141c51b84790a6a 0x14164f9884f044a 0x21ca284c07517e1 0x896112853f0a0a)) (q (w 0x1d4096864d1511 0x29447c822501fa 0x14165ef8ab2844b 0x168e25484990021) (w 0x2f22eac3851359 0xd120bdc0b702f6 0x104c55a4345855e 0x434030825e8e33))) (q (q (w 0x1a0c33d861d0d12 0x1861a7834b0472 0x299a33dc53d1561 0x1463b468993d6) (w 0x294427822510ba 0x8961dd8366814b 0x30ca1ddc4d30225 0x13842f747478a06)) (q (w 0x1f0e24c842e8f73 0x10ba41dc36f1725 0x242a41ec41301e2 0x2a4434148ef8a06) (w 0xecc25848f99816 0x12f4463490b8752 0xf941e38734927b 0xda447949ad88ce))))) (q (q (q (q (w 0x13e649284f891e7 0x24961fe89771779 0x15a408f81191849 0x27c600580fa92ef) (w 0x1cd24f9c5fb0fd9 0x26f2200c401080a 0x16b43f64a5d8242 0x2a6609087d69513)) (q (w 0x1bc2069c0d305b1 0x1bc44f94aa188ae 0x2ad630487ea9563 0x17823dcc4e70f71) (w 0x4ec39a49a99352 0x18f61b9863c965f 0x1cd25a2cc411511 0x31c2174b93939e))) (q (q (w 0x1c7c5c984950776 0x17543dd8b4d17ee 0x1154264853d0a06 0x16aa5c9c535081e) (w 0x31c065844d08de 0x2c6406785aa8197 0x32c217843108d6 0x2df2065c503081e)) (q (w 0x11ae2f780cf8ac6 0x1c7c0658c7b0e6a 0x140c3dd8b4d17ee 0x14d43c684c90a7a) (w 0x26041cc882a88df 0x1fbc2b784c50652 0x14ac3b787d70382 0x46408d89c316ba)))) (w 0x260628185350892 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,139102516093015),(3,1585320401323089951),(4,207993875794555023565875363844),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,1950091625946628101),(17,18790662149),(18,99143871166979902219583558),(23,515044718053547161499015979150),(27,1121514519010779269),(28,1044959372592316565),(32,2535541387120652006366866890285084),(34,138555109081141),(35,18790801415),(42,126457663250575),(48,3568500365629886830938179358595844207177515012),(49,153937466695687),(51,10920940892388331929607),(55,2398355979150169391121),(62,11275468937),(63,7564052382712339865754),(70,1035933475532513344),(82,139649050722388),(101,571994494808431418821982707844),(102,9187514498681872752846),(103,15503827140),(104,170432825581599),(105,1017931177758515355),(106,9261211365596405596307),(113,16979255381),(118,63475284052849770200481939),(136,4686017987456105152567),(137,999919528296767638),(138,631419546256495266526410383522),(139,9150409306713055330424),(146,292768064666525718),(162,127008022798471),(172,67103537305263849730130062),(173,467994533489602041545992814728),(176,66499000473372251483439244),(179,67405731857672160349945996),(180,66498779238544706290983045),(187,116558701961237),(188,62870636590030026458628232),(189,67405289081771194986889352),(205,2576128490155799620174094440783916),(206,138550679609398),(210,15570935971),(212,11363487112520941248532),(214,1315079681447600132),(217,8560239617486827618436),(221,1062977068563013765),(223,810742502202318980),(229,56628539998215),(230,10847144907794660253702),(231,10847144912193109417990),(237,4503148070054836992469201363058833),(242,819750800968704134),(243,1720444884026400827),(244,1035923583082487942),(245,1035927981531652230),(247,93702081476068455144038422),(248,1139534415213011140),(249,8194826372417464354146006098804744),(250,163422896224259110650398244873),(255,572017632728588375),(256,572004986129735688),(258,4685936918815998222391),(261,307041168527758110209454997532),(264,154488296628246),(266,3579091739246523285552),(268,102266259734690),(274,1459212464192790532),(275,68312426258419626032734356),(276,1134987379439861813),(280,8301994215351803682964),(287,1148555357825917087),(294,8818507533770757832839),(301,1441187618913361937),(317,619038331847659695132846284983),(320,4611978786491718869014),(322,1072087508490764745174706987016),(324,9408807852129016660127),(333,12101532543345400250409),(335,1121523314164293729),(349,42041298034141127466626565434261086353),(351,1860056471602651191),(359,9298023808193461977243),(360,1017928977191755954),(363,77075699505508196780597405),(364,124258908332187),(376,1585336894333083677),(377,869298643609600157),(379,1139514621721690274),(380,1139514621251829917),(383,314470321470415540720478142508),(384,1139514613868953628),(388,20605184110272661131733090320148119556),(402,1720444882952609823),(406,869299742987010207),(410,1148522920622260386),(411,1148522919883980959),(413,9298023808193663434908),(415,140204444541135),(416,9372022455321329352886),(417,1144019871287656606),(418,76773837039535257325740190),(419,1044962122310688903),(424,80273342496835),(426,14093884489946221633567),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(435,1459212463857246212),(440,116561924366468),(445,6308945927),(447,262474421489161483201370275844),(448,14905446628856175190060),(449,12027736550504854511622),(454,126458200178887),(455,3579082717203525869585),(456,126457663250566),(457,8195039304452594787686918367092765),(459,23690420328),(467,15053020595190753755202),(469,923326993851793540),(471,47833453608968),(472,932334193106534532),(474,986377388634980484),(475,119860593524899),(477,1013430327178879126),(482,990910679572709523),(485,1139535514053419196),(492,2251609936497483573855380341899308),(494,12987985065750416711748),(495,544992735355396137),(496,13209454081026391023695),(511,262472305868950137102397882384),(512,1013429776953016372),(525,981902380739747986),(528,414377899525832712),(529,62569032400989367489888392),(540,1842008535035191302),(542,1144040757646008425),(543,591805464999363113123002499206),(545,423386198426435604),(565,1040451374985887949),(567,65289927318507355338776628),(568,1396185707164459030),(569,108313439338637),(570,77075699519013497903227025),(573,123314344747336099095494722),(583,136905171460294),(589,1139540462795194525),(593,1130525566757953671),(594,1396185707835744278),(612,1035926878462746676),(614,56630687752233),(616,2555846082063747991168796903096350),(618,9150598493085333971064),(622,68009715161141307633746065),(625,1148538315798208669),(629,2150158270771006118245676664365097),(636,4685909895569302224958),(640,999919528296767623),(642,70126220951332925597876375),(644,113949449821436902342524969),(655,13208337187765825708079),(658,9371909852130196578344),(659,138552693194805),(665,8375677594009993519254),(676,1139534415213011077),(679,1477237857751433257),(682,1842020080779714564),(683,1585320400853270605),(684,292766964349476884),(685,10000212009),(687,200118431744044),(692,69823657410009289765077124),(694,8744680027829260558468),(699,115465919361872275654164543),(706,4685936917165254303791),(707,1062973771169046661),(709,75566055071195379099197599),(710,1144045712428351662),(717,572008835561562167),(721,995412629462950021),(734,127558517104836),(735,136904365940932),(736,1148557007630540963),(742,986407080079646870),(745,436896997912920086),(746,8523409190731657134287),(755,1121514519011033236),(759,119861063303365),(762,1337638912679927846),(766,1463717712080592900),(767,5679290115979549802664140252356616),(775,1751936540138848260),(776,138550545711189),(777,14499438108649581494276),(778,1139529467276009619),(779,69824827285535),(780,1787965337157812228),(781,1751958533056086060),(782,1823994134176776196),(783,262474118076930293647676858374),(784,1842008532686258180),(785,7748447747163028619411),(786,38552297673994889229011735837142171795),(787,153935184994309),(788,3837386685926659776550),(789,3481897),(790,3547447),(791,1148548761762881695),(793,3318031),(794,3350799),(796,3481873),(797,3252501),(798,1148538315932352583),(799,1148545463832068262),(800,212945636025492529259076435972),(801,262470492037476332793191841836),(804,3449113),(806,3514649),(807,3547417),(808,214020291254243630300654520572190951052600703864324100),(809,3350811),(811,3416349),(813,3547421),(814,4685896367174139985942),(815,3547423),(818,3350821),(819,16979525696),(820,1139548160719028412),(822,3350823),(823,116560446799925),(825,3449129),(826,3837138962656104988680),(828,3547433),(829,1333132013376708644),(830,14352044320389790793794),(831,1783483730447679532),(832,262463238002875734110222065670),(833,1819512527466643500),(834,1842030525603495980),(836,2150098845719447346883893393530886),(837,1176501089039917271056484411686916),(839,64381867651527906635710611),(840,3449141),(842,66499000599473590939918484),(843,3514711),(844,1400689310483095607),(846,238048428613670),(847,15089828501748629823497),(848,80273342496875),(854,3547457),(855,3187055),(857,3252549),(858,3285317),(859,3318085),(861,3252551),(863,3449161),(864,3481929),(865,3514697),(867,2515281262251981731506388558430236),(868,14942340130748496445506),(869,136901278285876),(870,3318109),(871,756685010740740136),(872,954843394345042004),(873,959367336615452819),(874,436895897662758920),(875,14905541226988472623148),(876,3449175),(877,3383607),(878,3579082725450198777904),(881,864771401797632064),(883,1441187618913329169),(884,1134987379439861884),(888,116560313163828),(889,1143994578694602878),(891,1724939137402593367),(892,9335065929974743187604),(893,972895731106242695),(895,4021867631414518071340),(897,963850593599782998),(898,62870636653085369849487502),(899,1441187617906696221),(900,819735405523927094),(903,1035908187637710950),(904,1008886589873487968),(906,7010587004609718640775),(907,130857454854342),(908,972894630655205523),(911,810728206269186100),(912,4401810305995681375456423547379846),(913,3416445),(914,270245117116448776),(916,3137857),(917,139654889193525),(919,2150175605558518084890695901233196),(922,981897982156111924),(923,869283249304879120),(927,153934379589637),(931,136904701411492),(933,1117012568181407864),(938,8707908162161353261224),(939,17114652807),(945,990910679572783237),(963,1585335794821365789),(965,140204444541154),(967,13909313428480787251208),(969,193520556802065),(971,37782769078483210838769672),(972,1720444884026400823),(973,9371914350785645805694),(974,138550679355445),(975,572008833883758614),(977,999917328870719511),(979,17114652838),(980,8781695141208057888974),(981,544992733879058492),(982,1035926876180766772),(983,1139534415213011092),(985,4685909891719199383574),(987,131406002446470),(988,1004420928699408543),(993,8080646798916378140820),(999,1860056471401144375),(1006,810733703222796349),(1012,153935319040019),(1017,139104864895072),(1018,812155164550547077631291473928),(1024,32038674262801896899411984),(1028,4686036005155297280085),(1029,1787965339640979460),(1035,732948758678933967724783665156),(1040,1720444883154198590),(1042,1860180168674123855),(1044,1585320401323122719),(1045,4685968444013859700798),(1046,76473265944715673285705885),(1047,1855552871975321687),(1048,549700692145365843807275499662),(1049,1139531116677685405),(1051,1116972980930379896),(1053,64381351133681695375556741),(1054,990910679572979859),(1055,7932901679850289528979),(1060,1022421581300023446),(1067,1135013221117165622),(1073,8560329705973257527431),(1078,1720480069539602523),(1083,10920940888539839766533),(1085,139099495727144),(1087,10921224649951181709317),(1091,1441187618913443871),(1092,188023401332823),(1093,5132068674705623946038599567777845),(1094,2892057),(1095,436900847075622920),(1096,1720444883153903647),(1097,423386198426435592),(1098,436896997308620808),(1099,1540284404713701407),(1100,3383639),(1101,2810185),(1102,2547993),(1103,34088551628820),(1104,572003885611655199),(1105,7564052382712138514580),(1106,153937466810388),(1107,1148538315999994054),(1108,51682885156884),(1109,869293695470846004),(1110,7563957791726800871560),(1111,66498779238544706425299091),(1112,1130524467246309524),(1113,968373436358566035),(1114,3383679),(1115,8523395679382683246727),(1116,572010484828979255),(1117,2576128492272046993798201755557932),(1118,130304208502836),(1119,130306355986516),(1120,122113314269300151913250857),(1121,139654889193557),(1122,1589822351347335190),(1123,572017632325910620),(1124,8560068465856640852101),(1125,972895731106570390),(1126,139103792021700),(1127,436900847076171846),(1128,1139537711398051893),(1129,3514721),(1130,2892097),(1131,176478126587984),(1132,1724931989905834064),(1133,1720444882952658999),(1134,544992733879042096),(1135,1400655222267109407),(1136,14943123743886230568966),(1137,1013428127954018461),(1138,1463706163987136516),(1139,972894631594459269),(1140,3416373),(1141,572010485298987070),(1142,3383655),(1143,1121527164670107774),(1144,139654889898110),(1145,1013428677710028948),(1146,436900846270488598),(1147,436900847076171798),(1148,435582533303409925842092692381444505698345),(1149,571992890830938150),(1150,21542125576),(1151,990910679573217485),(1152,1396185707835744294),(1153,16711139381),(1154,1720444883556900943),(1155,1017933926403367090),(1156,7859137221553789517971),(1157,1135030266232430748),(1158,127558852722851),(1159,1441221704109391903),(1160,3837359668177857445896),(1161,3837359667078345834504),(1162,3837359668177857462280),(1163,1121518367436087446),(1164,572008833883758630),(1165,1135044007576469557),(1166,972895731307806868),(1167,1860043274644168726),(1168,1860056472005386327),(1169,572010485097603134),(1170,53332488126481),(1171,572010484359217183),(1172,572010484359241759),(1173,89464975227449398050234376),(1174,1441220604597764125),(1175,127558515990565),(1176,572010482681298975),(1177,194068164886588),(1178,3579091739246523301948),(1179,572010485164728390),(1180,138551350526005),(1181,9335047913926496256052),(1182,572017632325894231),(1183,153941627822135),(1184,4686035980413466624029),(1185,292764214899236872),(1186,18791718920),(1187,15100510272),(1188,153934379532305),(1189,1017933926738911410),(1190,6383334645262242160775),(1191,18791718932),(1192,32947139699609123953328172),(1193,1071986469256175665),(1194,4482952329251437458081546318782599),(1195,127558516842660),(1196,1148542163887808659),(1197,144295842370688728500380171103282193948693),(1198,14610298737421724516418),(1199,851279847053607069),(1200,16711139452),(1201,75566055071195379098968221),(1202,139103792021668),(1203,62870636590033324993511560),(1204,138555176222784),(1205,1860056469454905382),(1206,468418346409443336),(1207,71333560125763489279221905),(1208,4685765758937125347336),(1209,127558852305022),(1210,11275468809),(1211,69823657410009289765150852),(1212,436899746758688776),(1213,468418346409426952),(1214,19931496456),(1215,279253416017051656),(1216,4685773949406990035248339730833460),(1217,207994783005536658841307095046),(1218,1585320401457291293),(1219,153935319212039),(1220,2629913),(1221,1396151622304055327),(1222,6715317457704702353462),(1223,117661570228358),(1224,21103644591356310488466182758950354988),(1225,1860056471602651206),(1226,51682885140499),(1227,999917878962200726),(1228,7674624745369370738828),(1229,812186592599899356783402090500),(1230,67102504256071074493677710),(1231,1044959372659425413),(1232,1333122667527872550),(1233,990909030103941253),(1234,990910679572709509),(1235,7674633752569565028488),(1236,4685968447862754230310),(1237,136904701427878),(1238,1004424226965717044),(1239,1013430327178879174),(1240,9150553435095270719608),(1241,1071984270166646959),(1242,10920940922625841242148),(1243,544992735355519031),(1244,75564874335441879278280861),(1245,9297978754048064987190),(1246,1013431976379195542),(1247,16913170553),(1248,227056064118871),(1249,15503769766),(1250,12101532540045590077457),(1251,4685936901222000156713),(1252,4685968442362645954608),(1253,66497856797758229383905413),(1254,9298194926832661831741),(1255,68010121106633660036661453),(1256,170428463505427),(1257,572010484829003831),(1258,13208337187766832390185),(1259,1585336894333083733),(1260,1585320401255964703),(1261,153937332396051),(1262,77078171589914098054824056),(1263,14093884489946423025695),(1264,292768064666255380),(1265,8117540287063797440669),(1266,9335025395928627847325),(1267,8117540287063797440645),(1268,9150589481488032718968),(1269,1823994134915096582),(1270,981897982156210240),(1271,62870636594536924620849285),(1272,810733704834072711),(1273,136901278269492),(1274,14647975849154721423391),(1275,18790817814),(1276,999917878962176135),(1277,3137817),(1278,154489907298366),(1279,1697914238821498888),(1280,227057674731582),(1281,9150553421901131186296),(1282,210015244132399),(1283,1720444882952527919),(1284,544758604907153010367893471240),(1285,74960485212607560323203220),(1286,572010483352567839),(1287,32038895664264827462058000),(1288,1396185707433091110),(1289,9298127387684947132540),(1290,9371765736939972976680),(1291,1612345848115683335),(1292,1477288986652753928),(1293,869298644079050780),(1294,18858582120),(1295,626464157218677831915835392145),(1296,1333122667058085924),(1297,980554901272097694702830632989),(1298,20605184100368234123130393486312914948),(1299,7181353014),(1300,210015244607582),(1301,1720444882952659003),(1302,138555176222816),(1303,8456732736),(1304,138551418142844),(1305,10551960975468025602070),(1306,66527433138198),(1307,990910129817288852),(1308,1477237857751449641),(1309,1720568580225638479),(1310,1441221708136063035),(1311,207993875794555024665588318212),(1312,108312969494662),(1313,18790817812),(1314,1441220604597854239),(1315,1477237858892283921),(1316,1720444882952609847),(1317,990910129816895557),(1318,76170185763930494244798588),(1319,19932323944),(1320,8120721449),(1321,8117535783463230546077),(1322,7932955736241568268447),(1323,218262923657225),(1324,812155769087243862340228644872),(1325,623989487689483388551901184148),(1326,8302034750498370150559),(1327,1040449725315408017),(1328,33551602663459632861003820),(1329,76471568700152851159310493),(1330,23689609224),(1331,14905446628855839596585),(1332,138549739823144),(1333,1044962122311065775),(1334,31434469665959508711882760),(1335,1148548762098712766),(1336,9150287690829337731133),(1337,210560839303228),(1338,999917329072046230),(1339,59847953106111429574983815),(1340,519972560299795235629690440237428496515116),(1341,1441221704109490207),(1342,292768064666238984),(1343,1589840494832894014),(1344,9335169515514481582200),(1345,20605184100368234344513846969725632540),(1346,227053312335894),(1347,468418346275225608),(1348,138550545686580),(1349,1400689309610598431),(1350,9372080983420290474079),(1351,126455112474729),(1352,122408425186410819356295234),(1353,119688342092277903713206338),(1354,1121517267924459668),(1355,66527432982548),(1356,7932910687049342173236),(1357,423374102791970842),(1358,1010196854899879905402200621122),(1359,1585335794821480477),(1360,9187455948036076707892),(1361,999917328869679127),(1362,62870046294216368882516103),(1363,436900846270488596),(1364,8523368657784918950023),(1365,527425932573040667241065750621),(1366,8191327264457945768071),(1367,7859209291242790887558),(1368,136903426211892),(1369,70126220951332925597876358),(1370,106114952658996),(1371,1144052860663341242),(1372,423386197285658653),(1373,66498484090639526938181777),(1374,7674633752569565028492),(1375,53198639737299335484866695),(1376,4685968444011913281567),(1377,170428664832031),(1378,972895731105652807),(1379,968374535534575763),(1380,1396172513696210991),(1381,51509735027119074660969475826635653124),(1382,1612345848116158543),(1383,7674638256168252850309),(1384,1585320400517718047),(1385,153934379515921),(1386,124809201172684),(1387,8117549295912521187534),(1388,213312571277356),(1389,193520556818449),(1390,69521204589670402033369222),(1391,10920940922624901677063),(1392,136349106503689),(1393,127558516908205),(1394,9187550532977523703905),(1395,15839584420),(1396,136905037242564),(1397,972895731307823254),(1398,7859128219301800099880),(1399,136905171460193),(1400,6936846556150277352341345514569732),(1401,563003285842878486),(1402,188022327394359),(1403,137454457340082),(1404,1121518367436087431),(1405,1720444884026662999),(1406,990910679573217413),(1407,8560307180278941778052),(1408,954875284410507429),(1409,38386973832966430800666646),(1410,18790662161),(1411,1139538264241643693),(1412,75564874335441879613825181),(1413,1396172513025007638),(1414,188022327394323),(1415,837766849148240017),(1416,188023401275411),(1417,188022797295635),(1418,68009715161149554038136982),(1419,14093884482798926438455),(1421,1139518469944688692),(1422,1013431976379195590),(1423,1315079681783144452),(1424,8191322758109539254407),(1425,9335178530960543547549),(1426,207263780880439),(1427,12987985065750416695304),(1428,972894631594926228),(1429,55314924062969931588952214),(1430,9297861653862831333392),(1431,62267206792470830632886324),(1432,127558852665542),(1433,1022438075987951764),(1434,153937466613768),(1435,193520556818509),(1436,136903425753172),(1437,10551960982613777358867),(1438,1134986279256858705),(1439,1008926177124515936),(1440,1396149973036703791),(1441,122113314174702019078856733),(1442,117659824758836),(1443,8117549295912655429838),(1444,3468280650071825096723),(1445,864795044384989340),(1446,8560329705974398263431),(1447,119687567288493311217205314),(1448,1648378493358686257),(1449,32039855016569794759639046),(1450,8117526774614708363397),(1451,14228553849),(1452,62870046285209169761992837),(1453,1071984270166999175),(1454,17114652870),(1455,2150098845719631791801134055735300),(1456,1121495824292298792),(1457,1441221704109482013),(1458,116561924366485),(1459,1071984270166999111),(1460,16979329088),(1461,423386199433322527),(1462,176480139853886),(1463,572008834085142576),(1464,15089914069593136472110),(1465,1008906928287907892),(1466,292763115253374984),(1467,3837215535395447840806),(1468,20771337592410081520240230993746149422),(1469,2535563670948496279326200072478766),(1470,15839584452),(1471,810739200848347188),(1472,126457663250599),(1473,76473118397796776538341508),(1474,139103388999849),(1475,8117288054694178029629),(1476,981897982156128310),(1477,1035947774888738918),(1478,127558516842665),(1479,981897982156013608),(1480,70126220951326328595251362),(1481,68010010412640270981865524),(1482,14905446628856040955950),(1483,6198808639032118452264),(1484,6420241645857945133211),(1485,69521204589670399349014662),(1486,860288145685758111),(1487,1135013217291386932),(1488,59848285192545700758487175),(1489,1842018981268070406),(1490,1477237858623922246),(1491,1116978477548609557),(1492,9335047913926496157736),(1493,1044962122311000230),(1494,136354542354552),(1495,139103388901540),(1496,121510263562372),(1497,1044959372592316548),(1498,71939646596699983966560264),(1499,138553498271829),(1500,1693433733233803385),(1501,1139510219648098409),(1502,18790645777),(1503,17114800359),(1504,139104864944248),(1505,66527432966152),(1506,71939646596776408078729384),(1507,170435509936150),(1508,194070715285591),(1509,6752310067929776644246),(1510,8120508436),(1511,574474000446782233771974582422),(1512,12101532540045724098568),(1513,1950128462002315286),(1514,153937466613780),(1515,591805464999363113123472277638),(1516,136904700387367),(1517,6862963503626974257287),(1518,433311053604868139712348897324),(1520,76473819401112416920371362),(1521,9335016377178527531072),(1522,391848905400377364),(1523,64381941429492603098791988),(1525,812155769087243837049850224648),(1526,25233924137),(1527,1540300898059345987),(1528,113949449821436902342524936),(1529,67103020796430335752716433),(1530,16778936483),(1531,1044962121438535813),(1532,14905446628856040898589),(1533,153937466695711),(1534,574474002033400409435856822470),(1535,810733704968315012),(1536,11807303351597028188180),(1537,4685864843627626487816),(1538,65894242622850078675615876),(1539,62871669679760696973426833),(1540,193520556679197),(1541,1441221704109383721),(1542,515044718533180521813973803150),(1543,837766849014022289),(1544,115464222261413094382616623),(1545,7342659925882862485639),(1546,1139528367697461300),(1547,657599221734514775),(1548,139102583545977),(1549,1116972980930379861),(1550,1035947775090065607),(1551,136351522136116),(1552,7932987261437885997188),(1553,571992890830938134),(1554,67103352950414751847989380),(1555,1134987379439861881),(1556,954843394345042041),(1557,1139528367697477686),(1558,1139528366354800704),(1559,572008834085142588),(1560,4685909879623765975069),(1562,3837359668177185939464),(1563,1540300898462031959),(1564,463918593931976726),(1565,1139533859148005463),(1566,127558852591779),(1567,9408843898519966613556),(1569,16980435108),(1570,4259615213975922570278424086425014244458504238),(1571,15839592611),(1572,13209345994635333984324),(1573,16980148387),(1574,126457864577158),(1575,628949711544995949054439104698),(1576,1116972980930379901),(1577,1720444884026351671),(1578,4503227301542266204636248473313425),(1579,1117009265619419268),(1580,954843394345042045),(1581,1135023664128901252),(1582,8302003224201265709204),(1584,8302025743299115630788),(1585,1135043455338201220),(1586,1134987379439861845),(1587,75264155684695099590377606),(1588,616563962335932522424542740612),(1589,8302007728900404797575),(1590,8302021240249378291847),(1591,693271811987972809492684406790),(1592,138555109081173),(1593,136347495620693),(1594,292766964349476886),(1596,193522435891277),(1597,127558852731087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca408389fd0259 0xa9c107834493fb 0x764535827d0c4a 0x1e340b589fd0fae) (w 0x35423b427d8bb6 0x10942f784e10282 0x2a2206ac40f0852 0x1dbc06a83459636)) (q (w 0x2fdc38f8c7b04fa 0x1f6213ec503169a 0x1fb446d89fd8c06 0x13ec37588b50b5a) (w 0x260429b827d0732 0x1c7c5c686250fae 0x1eec29a8b4d17ee 0x1e3426485030a7a))) (q (q (w 0x3543b784c508de 0x260463d8537068a 0x14d45a68bf70e3e 0x1324281853d0f76) (w 0x256408a427d88de 0x45413e87ee822b 0x2d345fb871f171a 0x132429e85030f76)) (q (w 0x9f629a840f0f1a 0x9f613e8b930fc5 0x352237c00d0195 0x22443b740d58232) (w 0x11543f1834501aa 0x4543f78c7b0a2a 0x16ec38988b5081e 0x2fdc38f86250fae)))) (q (q (q (w 0x140c29f8b8d169a 0xd1208ac27d0f1a 0x145408a80cb0bde 0x2d345fb871f18f6) (w 0x4563c685030a7e 0x140c3aa85ad1179 0x190a312c1150a7e 0x7ec1928755940e)) (q (w 0x1b0c46983dd164e 0x1c6c2628679116a 0x1f8c3b7871d0e26 0x1d422a80d50b76) (w 0x17bc0d3846308de 0x15942858ae706be 0x1f9c3ed86250436 0x31ec281827d0f1a))) (q (q (w 0x35608a87bb0a7e 0x1b0c0fb892f073d 0x16ec38e871b0cf2 0x2d740e0837300ea) (w 0x140c28a87ef16fe 0x14541a2446f8a7e 0x874502867e868b 0x7dc3eb8c530d76)) (q (w 0x78c2b7838303f2 0x270c29583d50382 0xe2c03a839f0a9e 0xd7c1b7871f007e) (w 0x19e445a86c3068a 0x16ec38e87130e36 0x140c28a84370fce 0x1eec23780d50a7e))))) (q (q (q (q (w 0x177a06ac27d022a 0xe4208ac8770a36 0x1f5a1a2c8a70a02 0x1e3407e8c211616) (w 0x1b0c1cf837308a2 0x16ec38e871b0c5a 0xe0e03a835f04fa 0x2dbc45e82550b39)) (q (w 0x1fbc3b783210b5a 0x30fc27383f107ca 0x48422943d58966 0xf943cc87d687cb) (w 0xfb42ef84c50ede 0x9c4201859d0ade 0x1b0c3f78a470e76 0x1c4c38d85ed116a))) (q (q (w 0x103c30087e30b76 0xda42a683d506be 0x19430c43d584fa 0x2fc4237c06d07e3) (w 0x18961cb84fc8a03 0x1c5c26446bb88f2 0x18943f147178a6a 0xf8c38b8b57093e)) (q (w 0xf9e23c83f707ce 0xf9e1f3893b16ad 0x127e5ae8757131d 0x1bc21f3c3e71511) (w 0x1fac3f189f3092a 0x10063f1840107ce 0x13e6262832109f1 0x1a40568027025d)))) (q (q (q (w 0x115c207844a804f 0xfa40ac890a815b 0x624058818282b3 0x56439a840d08da) (w 0x1fbc25e85e3061e 0x2cd407e876f0be6 0xf1c4d6807513ee 0x1bd432784f10b9e)) (q (w 0x11e427e86eb116a 0x1fac4f9840107ee 0xacc3dd40b187ce 0xf9c3f580b102b3) (w 0x236458b40b18fae 0xfdc2f987ef097a 0x1f643f5840108f2 0x2c605883e7156a))) (q (q (w 0xecc1f180ad095d 0x2a643b743e9878e 0x3f427c8c23081b 0x11e424c89170fba) (w 0x17cc3f786f113e6 0x1cd41fb8ab50fb2 0x173c20084f107d2 0x1fac1e389ad13e6)) (q (w 0x2c605887e107ce 0x17921e3c6b30049 0x1cd21f3c4c50642 0x1c7a1f4c4e109ce) (w 0x131427d44018232 0x11b629f8c7a8897 0x3152257c5770bc5 0xfe427a44f98316)))))) (q (q (q (q (q (w 0x1e44f744f58982 0x14f40a287ba8aef 0xf544fe44c98992 0x186451143d5917a) (w 0xc9441087548de3 0x1eac389821f116a 0x13141908b6f0b76 0x1d5630187ec8e2f)) (q (w 0x1c5c3ec88918b5a 0x13243ed87e707f2 0x132622584c5166e 0x24523aac48d0ea9) (w 0x113c22683730966 0x12e625c8642889f 0x2f9a453c40f11cd 0x31c1ac48bd81ea))) (q (q (w 0x23660568af9122e 0x236c03a81590fad 0x1bac32788b5025e 0x2ad43ec84f70dea) (w 0x22f448548db8b72 0x236c2598af9019a 0x1f8c4f985cf01ae 0x23aa473c4790c0e)) (q (w 0x256618d892f898a 0x308408c87d70ede 0x2b457c891706b2 0x16e455a87d90f1a) (w 0x1bac1908a00815b 0x12cc1f484f70ede 0x2ca4218836f015a 0x1f64207847911ce)))) (q (q (q (w 0x181c3f185b9156a 0x3fc036865091cf 0x29ec094812f043e 0x193c32f8a3d121e) (w 0x22f4399803f0d5a 0x11f4190874f0bc6 0xfa446d876f091a 0x236406b83690966)) (q (w 0x239c57e8a95085a 0x103c3c687e70fb6 0x1f6430387e313e6 0x26aa328c5b9156a) (w 0x1bee207838b0df6 0x22f43a7848d11b5 0x181c3f189f30df6 0x1bee25980d70ca2))) (q (q (w 0x278461183210819 0x245c45e80fd0fba 0x27cc06b86fb15f2 0x10362dc8ab50fb2) (w 0x2b623c836f0159 0x70415289310fad 0x232c1f5857b0a62 0xfa4233876f0e6a)) (q (w 0x2ca4218842f015a 0x1f8c3288545081a 0x1faa056c40f0c0e 0xe5c27b440d81aa) (w 0x12cc05687eb04fa 0x127439a465188f2 0x119c32887e309ae 0x100608f84008ca3))))) (q (q (q (q (w 0x10ba09fc13f107d 0x24ea328c40f0ca2 0x1eec2d687ed07aa 0x3541b787e50706) (w 0x10bc32880ad0fd6 0x131427b4383881e 0x103c1c1843087ab 0x1fac2538a888707)) (q (w 0x103c47f4651815a 0x12644b146518ca2 0x128c1c387350df7 0x1dbc1f4811f08a2) (w 0xe0c20788bd0992 0x16ec38d88d30ca2 0x128e05687eb04fa 0x25723eec01313e1))) (q (q (w 0x3f44cb48db9016 0x1fac06b827d152e 0x1bc2473c383015a 0xfa43b780ff00da) (w 0x4bc02188e70966 0x234c251874f152e 0x16ec38e871b0c9e 0x1fac13e87e70fb6)) (q (w 0x19441c180d7015a 0x134c26b87348947 0x23fe07e89bc91cf 0x35c3f5827d152e) (w 0x1f8c4738383015a 0x602056c6510946 0x2644a68ba11732 0x61a1c1c18b023e)))) (q (q (q (w 0x1f64179809d0662 0x28dc39082dd0222 0x115c3f5827d0f1a 0x103c1f287d7015a) (w 0x193c4a788bd0316 0x9f4251c5bb0e3a 0xe0c05684570fd6 0x1dbc35d83838f1a)) (q (w 0x291c39d88d30896 0xe6c1b983a300be 0x1c6c361854f0f76 0x9f422a87e30b76) (w 0x194605684570fd6 0x2a5c60483dd11b5 0x1f5c328874f05e2 0xe6c036837307ca))) (q (q (w 0x103c3f387db0746 0x234c225876f0d86 0x1fac13e85bb0e36 0x2b422a87e308ae) (w 0x151c0ec82068ca3 0x1b435983668d77 0x302409784fb1526 0x193c20e87e70fb6)) (q (w 0x16ec38d88d30e3a 0x1f8c22b87eb04fa 0x1c8632880ad08aa 0x22f438f81af0079) (w 0x484484894d010e 0x58201ec78d09f2 0xf8c1c141618932 0x1cd404f80b50162))))))) (q (q (q (q (q (q (w 0x1cec0c5805f02c2 0x234c225876f00e2 0x1fac13e85bb0e36 0x2b422a87e308ae) (w 0xe0a058c7210e9e 0x4dc0ae871f070e 0x62c02f809f0302 0x1c439d80830802)) (q (w 0x1cd424c8a3682bb 0x112c3b780b102ba 0x9f42dd871b11a6 0x11543f184570fd6) (w 0x1d3c328835f015a 0x2cbc0c040b18e42 0xe0c08f8099070e 0x62c0588427117a))) (q (q (w 0x1dbc02f80710e76 0x16ec38d88d30896 0x1f8c22b87eb04fa 0x1c843a780ad08aa) (w 0x2c45f5812a8163 0x1b0c38e864f081e 0x1fac13e85bb0e36 0x4aa058c0ad08ae)) (q (w 0x1eec03a8a391546 0x1c74327840f0162 0x9f42dd871b0d86 0x2c605684570fd6) (w 0x4ac041805f0169 0x4ae0c580fd0802 0x2b3c0aecabd161d 0x4e41c3871f0106)))) (q (q (q (w 0x4ac0c08453026e 0x193c207878d013e 0x1fac13e85bb0e3a 0x6be0c580ad08ae) (w 0x4ae0c5812b0301 0x22f410c808702c1 0x172c0958099013a 0x6bc39a813b0df6)) (q (w 0x193c207878d0316 0x1fac13e85bb0e3a 0xff439d83f708ae 0x2b422a87e30162) (w 0xe4401986ba8257 0x2ec04c809f0e3e 0x2f3a019c271017a 0xe440ec85471192))) (q (q (w 0x1e3404c809f0e3e 0x2fe436b8c10835f 0x5340a584f305d6 0x1f640d780b70102) (w 0x1f5c1f280330322 0x186440580bf018a 0x10c02f806d04e2 0x257436487bb01fa)) (q (w 0xbc45e68a97025e 0x1f9c3ed812b0e9e 0x196c32786ad081e 0x234c38988b50e3a) (w 0x1fac13e85bb0e36 0xfe41fd83f708ae 0x1f8c05883fd0e76 0x22aa019c0ad08aa))))) (q (q (q (q (w 0x2a5c3ec87bb020e 0xcc3b78717179a 0x1f6c05883fb07f2 0x11543f1827d0fce) (w 0xce05684570fd6 0x1f6415784710fad 0x27dc1fc87170f76 0x1f6c262844b166e)) (q (w 0x1c74327862d0fce 0x3f42dd871b11a6 0x4b41f8895c8163 0x15dc3a780d905e2) (w 0x1f6c1fb83fb07f2 0x2a4a095c01f0fce 0x36460484fb0a02 0x1cd20a5c71b11a6))) (q (q (w 0x1d3c04181610846 0x9bc0c8812b0296 0x35c20787e70fb6 0x1c6c469871d0c9e) (w 0x100403c80fd0b76 0x9f401980b10ede 0x115c3f584550fc6 0x87c1a64079815a)) (q (w 0x16ec5e9871c8257 0x1cec03c82c08297 0x1f5c0a587d9160a 0x1124058876f07ca) (w 0x1c74327840f01fa 0x9f422a87e30b76 0x1e605684570fd6 0x61c0c1809f165d)))) (q (q (q (w 0x21c5c387aa829b 0xf427c87d9084a 0xc3c4e887d7065e 0x1eec316878d029a) (w 0x243a7805f13ee 0x4b4032841d0fb6 0x1e4582873b0046 0x16ec38e864f01ae)) (q (w 0x2b422b87eb04fa 0x24c5ac403d8066 0x112c0b7871f07ee 0xf43b784c50992) (w 0x17c38d88d30cbe 0x2406180bf0e9e 0x4b4032841d0fb6 0x193c582873b0046))) (q (q (w 0x11543f185bb0e3a 0x2b422b87eb04fa 0xc8459d403d8066 0x6543b787d9098a) (w 0x1d3c004803d0316 0x8c32f841d0fb6 0x2c1439d812d00ca 0xcc2dd871d0c9e)) (q (w 0x1fac13e84550fc6 0x288a01ec0ad08ae 0x302430c80939526 0x4b4032803d01b2) (w 0x193c3f387db0046 0x16ec38d88d30e3a 0x9f422a87e30066 0xf605684570fd6)))))) (q (q (q (q (q (w 0xe7a0a0c141107d 0x1240d7c3a1044a 0x1f6c54986b30c32 0x2c9c060841d0fce) (w 0x1b0c469803d024e 0x1f8c01985bb0e36 0x115c3f5827d08aa 0x286451b4225815a)) (q (w 0x288c23c86190092 0x9f43f387db09ee 0x115c3f584550fc6 0x35c06f8225015a) (w 0x234c01e81270182 0xcc2dd871b0d86 0x2b422b87eb04fa 0xe840248c6e844b))) (q (q (w 0x2572137c3fd148e 0x5341fc830f1042 0x1dbc1d0863b0316 0x4082804901d6) (w 0x30409387e70fb6 0x31bc52c414d8e9e 0x894137873b029a 0x1e401e8127164e)) (q (w 0x193c45a86c311a6 0x16ec38e87130e36 0x103c20e87db0066 0x1fac22a87e304fa) (w 0x28da019c0ad08ae 0x1d3c25480d706d2 0x1244cd403d8066 0x1acc30c8065025a)))) (q (q (q (w 0xf406c80df0126 0x1c6c32786c311a6 0x1f9c3ed85bb0e3a 0x11543f1827d083a) (w 0xee405684570fd6 0x9f45e1403d8066 0x1e605684570fd6 0x1f9c3ed8a9308de)) (q (w 0xee405684550fc6 0x9f41cb414d8066 0x89605684570fd6 0x3fc469846f0125) (w 0x1dbc2dd8a970e36 0x1fac13e87e70fb6 0x1e401983b908ae 0xf405684550fc6))) (q (q (w 0x11bc1128a2284df 0x1e43f387db029a 0xf405684550fc6 0xe443ee8a36829b) (w 0x115c3f580d506d2 0x1fac54484a70752 0xf940a480ad08ae 0x53454b81010fae)) (q (w 0x1fac13e840f04de 0xf401980ad08ae 0x2b422b840c81ab 0x1dbc1cb84c8829b) (w 0x1fac22a87e304fa 0x2a92137c0ad08ae 0x144137818b0812 0x2241d4814d0722))))) (q (q (q (q (w 0x53601980d50e9e 0x4e4204815d0171 0x1e3408f80990302 0x9f4251818b0112) (w 0xf405684570fd6 0xcc06a874f0952 0x2c42294033829a 0x1f8c13e840f0ede)) (q (w 0x2b422b87eb08aa 0x291a019c033029a 0x1c6c23c86c31496 0x1e406b85bb0c4a) (w 0xcc39d807107fa 0x1fac22a87e304fa 0x27f2019c0ad08ae 0xfe43ed87e70e2e))) (q (q (w 0x894544844b166e 0x1fac13e80330966 0x2b422b84550fc6 0x59c55e82f2807b) (w 0x6443c688bd0112 0x1e404c80b880f3 0x6443aa874f0112 0x311203cc47904e6)) (q (w 0xd3441085e50482 0x1f6418d811112d6 0x1f9c3ed87d700f2 0x22d438e86ad0966) (w 0xee43f585bb0e26 0x2a0c364839280f3 0x20845b785ad0f56 0x2c62dd8713116a)))) (q (q (q (w 0x1b241768bf91505 0x144c299850a81ab 0x1fb42b3854d0bde 0xd3c53387bb0b5a) (w 0x1ab43648a7901aa 0x1e427384e10e3a 0x28ac56d873b07ee 0xc3c2dd8713116a)) (q (w 0xee41fc80b1063e 0x89401e876f07d2 0x9f401984b3088e 0x115c3f584550fc6) (w 0x1f6c3f3841d015a 0xaec1e840798fb2 0x62c0448567157a 0xbc423e874f0fda))) (q (q (w 0x1e2058c4790f1a 0x2b6c39d80b11122 0x115c3f584b3044a 0xcc01e876f07d2) (w 0x2b422a87e307ee 0x2b422a87e309ee 0x13ec01982250966 0x1f8c01984b3044a)) (q (w 0x28da019c0ad08aa 0xc745bc403d86de 0x1e6522834d069e 0x2a52056c5ed0fd9) (w 0x103c22b8afd11b2 0x3561fc8ad08163 0x5363f580330d95 0xdc20aec31b0699)))))))) (q (q (q (q (q (q (q (w 0x184a01ac035079a 0x2141e8418181ca 0x4145af408586d6 0xd3c096825901fe) (w 0x1eac38e86ad0c9e 0x1862112c53d17da 0x2202120c0ff020a 0x1064483426f8b5e)) (q (w 0xa96152862284fb 0xaee28181b91765 0x77c4d9824f054d 0x140c3db852e8583) (w 0x2eca197c4170026 0x34281827b051e 0x9ee20b84130b42 0x9ec150832f0a59))) (q (q (w 0x46c4c7427b8a06 0x14b415383ed0543 0x16ac16a80130a5e 0xcbe281827504f6) (w 0xa9407882910071 0x140c13d82d9065e 0x2034177875884f7 0xa4c07882ba854b)) (q (w 0x8640dc850d045e 0x3413a850303be 0x255a006c27b0032 0x31c16082190522) (w 0x140c13d801904ea 0x143411782928577 0x16cc425422f8372 0xb021b5c5ad065f)))) (q (q (q (w 0xaec11782190542 0x34297852d07da 0x140c009801904f6 0x106c168400d84ea) (w 0x15941d982930432 0x6f4286898f0072 0x2ec428540138016 0xbdc2b08be10cd2)) (q (w 0x14bc29680590582 0x140c583827503c6 0x1b44071870284f7 0x310a13dc00d04f6) (w 0x26ca150c7b5033e 0xa4c17b81df087e 0x9ec00581bd0072 0xd62005c2750a06))) (q (q (w 0x26cc0d081e30026 0x9d4281852d0a56 0xe41174013801a 0xe613a85030372) (w 0xeb41b8858f0a15 0xa9c16a85ab0836 0x140c0f1852f00b2 0x316c009800d04ea)) (q (w 0xe410c800b001a 0x6862c7850c8017 0x4c281800b037a 0x14bc02c898e8017) (w 0x2c0ef85890582 0x2e00982750a06 0xa8415685ad0f61 0x16f400b400b8016))))) (q (q (q (q (w 0xb542d584110bde 0x14a44c78059054e 0x29ac571821904ea 0x15ec005890d0a06) (w 0x78c0de8c628027 0x143c4cf8356845f 0x1584156822e84f7 0x4c29781e304f6)) (q (w 0x2c4868503001a 0x78c13d8a410a16 0x3428180130a5e 0x9ea009c00b121a) (w 0x14ac0f18359037a 0x243400685030a5a 0x2ee2005c0130016 0xab441b853d0f1e))) (q (q (w 0xd644e181c100ea 0x69c0da81bd0d9e 0x4e281800d04f6 0x1d429e89ff17d9) (w 0x8bc15586ce845f 0xdcc1af82ad0f62 0x3c0cf8c3d0a1e 0x4e281800d0026)) (q (w 0x4213dc38b10c5 0xaee1ab836d0af6 0x6f4368856118c9 0x252c15d850f0a16) (w 0x30f40ef80390432 0x3413a852f0a56 0x140c005827b0026 0x444a58b9083bf)))) (q (q (q (w 0xd640de850f06da 0x4c00682750072 0x77c1c2850304f6 0x69457f400d8016) (w 0x4c006800f033e 0x2e281800b04f6 0x1f4a006c5ad1099 0xc1414940138b5a)) (q (w 0x16bc3e240398372 0xaee47e890e83bf 0x142a005c53f0015 0x16d442d42c18bde) (w 0x212c071885885a3 0xe0e638884a860b 0x1d1a1c9c5b71095 0x140c2f782c10ada))) (q (q (w 0x9d416243978a82 0x12745c742c5854e 0x97449643cd892a 0x1cfc031861887d3) (w 0x10062a088ee87e3 0x13dc27d847d0e5d 0x9142ef440d966e 0x12743a542458bc6)) (q (w 0x4e40c24419892a 0x106e2d78c72830b 0x2972211c54317ed 0x9fc09f442789b6) (w 0x9fe0c984dc827f 0x31b221fc53f1661 0x103c62e444b882a 0x125607a883a88e3)))))) (q (q (q (q (q (w 0xa6a251c38517f9 0x154c530429b8a76 0x76e0c581da8993 0x26d226ec3750ba5) (w 0x97403745018a76 0xef61de8a8280df 0x72a294c3271681 0x1d411241cb8216)) (q (w 0x14be1a985fe844b 0x1ff2299c53710e1 0xbb412d45478a6e 0x15b629b875e84b7) (w 0x12ba2bbc53d0fa5 0x162638683a7098e 0x2e8a19dc20d0675 0x16f6097812d0216))) (q (q (w 0x130454983a708de 0x155e1fd85568ba7 0x178e4058a250251 0x1943108ba30fd1) (w 0x21c22dec5bd00da 0x133442f45ff8b6a 0x3e42f3874710a2 0x10fa309c1bd06de)) (q (w 0x140c2df80170712 0xbcc0438164887f 0x27e20b2c331065a 0x29cc3cc42f389b2) (w 0x3bc1e243318636 0x38c0028844878b 0xc845b68a7a8c47 0x1f4c00287c48ca3)))) (q (q (q (w 0x1aee2788a2c8d67 0x1bee40282ad13e5 0x11c2386c8e5035d 0x1694633447186de) (w 0x193c37a88248e2f 0x1aec13747218c8a 0x1aee4c78ab284df 0x206c4e98bbf1109)) (q (w 0x18441378867056e 0x1f4a137c41b10e2 0x106c37d826f099a 0xae44f9426f8b6e) (w 0x9be20d826f0b6e 0x296a18cc3190f55 0x40454b46118b9a 0x1ab45a1861d13d6))) (q (q (w 0x16ec38e864f0e7e 0x2f0c034825e8e5f 0x186c30e89eb0d0e 0x18b40ae852917f2) (w 0xbac08581010d5a 0x4440a5871d05c2 0x52c085872f0b76 0x52e14a800300d3)) (q (w 0x223a12fc4ab14a5 0x16cc137452980ea 0x1f843ef8c150d0f 0x4a434f812e8e5f) (w 0x91625e82448d3f 0x26a2397c41d0e5d 0xb8c0924735838a 0x1d561368c0e8e77))))) (q (q (q (q (w 0x24ba0a6c14d1561 0x16e40a6476f8642 0x1f8449b86ca829b 0x1e3630387e3029a) (w 0x1eb4577858f15d1 0x5343f0835f0f1a 0x1eb23c6c6070fc6 0xfc45a7478f8a82)) (q (w 0x27dc51f895b0206 0x1f6c3f38063025e 0x1ede03a86070fc6 0x13cc44485450fc9) (w 0x1b0432288990742 0x1f8403a812f0c96 0x14d430387e3029a 0x11e421a80d70f1e))) (q (q (w 0x1cbc3ef835f0f1a 0x3d40d9814d0fc2 0x123421684350e9e 0x7b41af878d08f2) (w 0x27cc0a6872f0fbe 0x1b2a0d9c6070fc6 0x2ad43ec87d713a6 0x1f8430387e30b72)) (q (w 0x1eec365c2b3029a 0x1ca412241b38366 0x234c41242459816 0x1e5a394c6a30d56) (w 0x264c3f0478d8356 0x1f8c0a685f30fde 0x15bc57787ad0c0e 0x1fbc25e88b50bbe)))) (q (q (q (w 0x1f8430387e30be6 0x15ec577478f829a 0x104400b829b0fca 0xf1421783690e3e) (w 0x11e43a78435003e 0x13dc54f80d7147e 0x1bac031812d025e 0x1f6c3c786450d7a)) (q (w 0x17cc3f784bd0366 0x1b2c3dd872f0fbe 0x1f8430387e313e6 0x1b2c3dd8075029a) (w 0xbbc24686dc8367 0x12fc46280068d97 0x1b7618d834a800f 0x7ca19fc33f093d))) (q (q (w 0x91451e8029039e 0x433689d30d3e 0x2bc423781590003 0xfe41d386c912ba) (w 0x1b644698b1309f6 0x1224356864f0cf2 0x1ccc396873108fa 0x2b942b78afb118e)) (q (w 0x274c25e87d70a8a 0x1f9c3f0878b0fde 0x181c3f189f30fb6 0x14542dc8ab50fb2) (w 0xdd448a414d829a 0x140c0a6415987f2 0x73e25a88ce829b 0x1edc097802b0535))))))) (q (q (q (q (q (q (w 0x270403a86450d7a 0x14ec48a83fb07f2 0x1f8c25e87bb00ea 0x8143eb82b30c0e) (w 0x117420e85f30fde 0x1f8c0d984370f5a 0x16e455a87d90c0e 0x1f820a6c14d0fca)) (q (w 0x6cc4f9814d1542 0x6ce29e8a38829b 0x1faa0f9c0871331 0x307a122c14d168a) (w 0x4145d14375829a 0x2574237812f025a 0x13ea336c9db074e 0x35433646bd87f2))) (q (q (w 0x2b7a336c9d90aae 0xcc12241ad835a 0xe6a019c3750fbe 0x16b4056424589e6) (w 0x5343f580330fde 0x8dc11e85228067 0x254061816e815b 0x1104011837e8187)) (q (w 0xdd618b861a829b 0x2f121bfc9d10ba5 0x152220c4c9046a 0x172c16d405587de) (w 0x148e2d7884085b7 0x2cdc27d821f07b1 0xf9c5038821064a 0x1ab445a88d314f6)))) (q (q (q (w 0x2dbc38e87130e36 0xad4019421f8642 0xbf617e8032856b 0x1cd21ecc5b50065) (w 0x3c452643e78636 0x1c7e52785008c37 0x1cbe2258c6b002d 0x1b0c4698b270125)) (q (w 0x252239ac5bb0e36 0x1d14083874f943a 0x1e3e0c681950f06 0xe2c33c887f1385) (w 0x1c7c4e288710d8a 0x7c014802b0dd2 0x1e0c4598bcd147e 0x43c085810710b6))) (q (q (w 0x1d9c41c8283083a 0xa63a2874f10ce 0x14c02785930175 0x140c4e18ab30a56) (w 0xac5e6452b8a7e 0x15dc2958373073e 0x283a3a7c7d300d6 0x24ac0d587ad940e)) (q (w 0x1ac3a788710e3e 0x19e4054829510f2 0x292438d86c30e3a 0x15dc2dd8713116a) (w 0x1eb2035c7d3145e 0x21e438f892b043a 0x12ba0d5c0751492 0x6cc35883f90d5e))))) (q (q (q (q (w 0x21c42958373035e 0x107403580750356 0x19e451780a9052a 0x1b0c38988b50e3a) (w 0x1f4c2bb85bb0e36 0x1ba40de899e80d7 0x140c29f852b0716 0x6ce5088a0e8357)) (q (w 0x1c7c495821d0a3e 0x1d40d58871038a 0x12f4546885b1166 0x18b433c88ed00d6) (w 0x28bc2dd871d0e26 0xa405482730bf2 0x1e3c14a88790692 0x215c2bb876710ce))) (q (q (w 0x14fc57140298fa6 0xd244a3406b8a06 0x41c51a40298052 0x1f4c42b85770f06) (w 0x15dc1ef87d28357 0x27da1efc85710b6 0x1c7406f864f1016 0x1d439a8bed179a)) (q (w 0x21e44338a31095f 0x136c4de452b9072 0x1ba430d847089b7 0x14ac26d8119023e) (w 0x15dc3e981ab07be 0x2202014c02910ae 0x1a52014c029056e 0x159c1e841ab8932)))) (q (q (q (w 0x13944ee43df8812 0x136e005803288e3 0x2132295c0e30d0d 0xca2bbc85b04de) (w 0x16dc421461b856e 0x1a5654580d08d0f 0x1fda357c5b31085 0x137c089471f8b66)) (q (w 0x1d3e15480328e6b 0xf923c7c5b10065 0xaa43c747ad89ce 0x60c1f9817e8553) (w 0x77404d825287e7 0x121424687588137 0x1eee2d788428f6f 0x214a3ebc5ad10cd))) (q (q (w 0x1e7401946238c46 0x1f6e15c83d88fb3 0x1f7e01985fb0f39 0x6743fb47e18572) (w 0x10bc20882c08fc7 0x143423c87f70522 0x163c2bd88c71012 0x1fec25e8ae50ade)) (q (w 0x1f642f98607100e 0x20142a085030ff2 0xe2c2828aa88fb3 0x17bc38c83968fcb) (w 0x1e4438480cb1712 0x1f8420787e50946 0x267a1cbc5030a82 0x15042818397006e)))))) (q (q (q (q (q (w 0xde2fd87d90fc6 0x116c3fb85fb0339 0x1c7a0cec0370ff6 0x17ec402803708ae) (w 0x1e2c49e8806872f 0x140c0ce8ae50ade 0xe5e1cb87f90a82 0x243648001074d)) (q (w 0x1fc427d812f07f2 0x15ec35d803f056e 0x19e436c88d31626 0x1cb439886ad0c9e) (w 0x201c57d84bd0e66 0x115c3fc8075177e 0x123423e84890fee 0xc28a8397090a))) (q (q (w 0x17ec40280370ffe 0x140c0ce8ae50ade 0xa0c3f087bd0a82 0x302c34240018fbe) (w 0x1aac2c481a903ce 0x1c841fd88e9116a 0x2a9c32386450c9a 0xde25e8075025e)) (q (w 0x6766058b951181 0x22d44698b370b11 0x67435186ab0e52 0x39406d861d0c42) (w 0x216c25e837b006e 0x20e42db884d08ae 0x9ec42d41a990f2 0xf1406b8a41006e)))) (q (q (q (w 0xb042088499085e 0x2dd42db8767109a 0x15bc28a80750352 0x221443c88390af6) (w 0x142c28681a70f16 0x15042818ae50b1e 0xacc3e9800b0066 0x6a600583d8806f)) (q (w 0xda0f3c27d0035 0xde00085fb0352 0xcc0d4c5fb1271 0x415880370016) (w 0x9ee1b68010806f 0x203213ec5b30f89 0x11a457b42b18b66 0x16d4516436d8b96))) (q (q (w 0xcc1e2c5fb072f 0x601b80010016 0x1b1201bcb1307e1 0x1ce03989c5050a) (w 0x25b2142c2ed0d09 0x113c07e88f5158a 0x235c487444f80ea 0xe142984469898a)) (q (w 0x228c58044a38af6 0x257c285850d01a6 0x2b8c2be858f0432 0x17ec46140d38a06) (w 0x1aee15c80328b13 0x1c6613c80f10525 0x29428181a10801 0x10b2200c5450b12))))) (q (q (q (q (w 0x1002216c40f08ae 0x88c1a745898be6 0x193439186ab0ba2 0x1cea176c2ed0c8e) (w 0x22d43cc473b8622 0x14542b784408f23 0x131419488ea8883 0x1f6614182bc8a2b)) (q (w 0x5423e1c4110f85 0xa342ec41518262 0x170c24b841115ee 0x1f7e4e982b0851b) (w 0x30123f0c2ef0661 0x43c58147e38022 0x1b8c388870312e6 0x1f4a3f2c37306b2))) (q (q (w 0xafc41747e7972e 0x14b42c78c468fd3 0xd741ac829f0a8a 0x3e44d2429f8e22) (w 0x279a14fc83d053e 0xae400082950e2e 0xa5414f8c69053e 0xa7e41e82b90002)) (q (w 0x140c21782910341 0x15ec2f7843e8343 0x10d414887468e2f 0x68420887168fd7) (w 0x123e14f8541091e 0xe2420885ef0fd5 0x14b23f5c29f091e 0x1fac28185410342)))) (q (q (q (w 0x68614f848f00b6 0xa7e3ad87e1101d 0x1efa0d0c6070341 0x684019448f8fce) (w 0x864145836c8343 0x163c6238ae70582 0x1ac28185450afa 0x28b40e0894086db)) (q (w 0x2bbc296875d1022 0x1514000850306da 0x17ec2f984011216 0xcc0d082b70c0e) (w 0x104c55b8af68a83 0x2f14388821304f2 0x184c59f857b16b6 0x151400082950f92))) (q (q (w 0x15ec1b646138a06 0xae42f9861315de 0x12ac24c84a90c0e 0x68601981a10a82) (w 0x9ee0de827b0e8d 0x174c1d383f91055 0x248c14a80030b7a 0xd3412c88f886db)) (q (w 0x22d43558c530bca 0xa5400186450c9a 0x4041b645418636 0xdb618d854113ee) (w 0x1dcc3b687770efe 0xdc44bb83b90a83 0x2ba4573819f037a 0x2bbc262856f0b1e))))))))) (q (q (q (q (q (q (q (q (w 0x100400082b9056e 0x1d022e9c4b30be6 0xc407e817900de 0x44c2cb8599006a) (w 0x6f413d850d0e8e 0x12cc236850312ee 0x204418d87c90f4a 0x151415b86070ba6)) (q (w 0x17cc20080010572 0x191422087908063 0xaec096873b04b2 0xc43bd8107099e) (w 0x28b43e4881100ea 0xadc2fd86070ba6 0x100414a82b90a8a 0xc628180010be6))) (q (q (w 0x17ec30386af1459 0x2cb41a3817a8227 0x13bc09f816706ae 0x15a407e81ee827f) (w 0x193c46984f7027e 0x1ccc398825d0c5a 0x4fe18d85e51392 0x4fc40688091035)) (q (w 0xd61b883c9006a 0xd43e288090fa5 0xa2c14782191296 0x2b9c0cf81bd0522) (w 0x15f42c9858f15d2 0x44c577856f0b2a 0x17ec303846d0062 0x100415c8545056e)))) (q (q (q (w 0x1ac28180010be6 0x2b9c14880d28063 0x2bbc2b7858f053e 0x100400082b70fbe) (w 0x15dc2a2890d0be6 0x17ec0d080330062 0x17ec01885770d5e 0xc601981a10c0e)) (q (w 0x1b6414e8bd915e9 0x1e64399872d0c5a 0xd6000810f0636 0x34e018860708b9) (w 0x28b401884590d5d 0x25fa069c0d30bf6 0x15bc5da41138f46 0x17cc200831b006a))) (q (q (w 0x214440887c900ea 0x116c2a2800108ae 0xcc15c803101a6 0x162201ac033056e) (w 0x19144fb87bf13a6 0x4087861b006a 0x17cc15f840081a7 0x34e01a800101a6)) (q (w 0xb6416d413f8d76 0x257c10c841104ee 0x2bbc5eb857d0e2e 0x115c3d0850300d6) (w 0xc40198001052a 0x177a0b3c545006a 0x62c4ba812f13f6 0x228c25984ef01ae))))) (q (q (q (q (w 0x176c16c845300fe 0x5c21f895f0ade 0x86413b894b08da 0x2bbc2be803300d6) (w 0xc422e838b0a0a 0x414a803509e2 0x15020bcc5030a8a 0x5e42d089b91262)) (q (w 0x5c4d583b90382 0x11b4000861b0716 0x9dc4a5895f0ade 0xc409f816708ba) (w 0xcc035821909e2 0x140c01a8aef0afa 0xd6416c80ec82f3 0x5e455984450892))) (q (q (w 0x86413b894b04f6 0x140c2a28001052a 0x1174236803300d6 0x13c4018813f02ce) (w 0x3b601a8aef0afa 0x67c0d283710e8d 0x59c2a280ed001e 0x115c13e40ed827e)) (q (w 0x1aec0768588827f 0x193c1dc837e81db 0x252c39989ed0c5a 0x248c40485e104ee) (w 0x2bbc406856f0682 0x206c22b846d0a06 0xc40a85fb101e 0xc3c01a80310066)))) (q (q (q (w 0x2efc0008401052a 0x16fa0b3c61b01da 0x105422e41799146 0x5c3f1419f8822) (w 0x4ba0d2c1e70343 0x1fc06b818b12ea 0x67c0d285bf02f2 0x13c4018850315ee)) (q (w 0x414a8343006a 0x9dc30d86bb177e 0xb4c16a82cd0066 0x1e64399864f01da) (w 0xa542b7857b0682 0x59c30d80ed0002 0xd45778bbf0802 0xc3c5df84011172))) (q (q (w 0x1fe01a800101da 0x3b625a847f11ed 0x17ec200829f10b5 0x34c577856f067e) (w 0x1fc30d80350002 0xfec3b0836c81a7 0xd2c27e82ef054a 0x1ccc39886ad11a6)) (q (w 0x59e18d87b70f32 0x213436a836106d9 0x1d40b3876710f2 0x186c03f80010b12) (w 0x17ec01a8aef0ade 0x59e069803108ae 0x27b410c82771295 0x6e42bd857d019e)))))) (q (q (q (q (q (w 0x203436a835f0e8e 0x2bbc0b387950ea6 0x1fc01980750a06 0x34c22b80350c36) (w 0xcc420040318062 0x17ec3c5856f091e 0x1efc000850315de 0xc401a807f0c36)) (q (w 0x29fc27b40318d76 0x1fe2ba882a806b 0x33e399862d01a1 0xc2068c5b70061) (w 0x32c16040d3878a 0x11b40a286e90b1e 0x1ed4281842315de 0xa5430482bd0bf6))) (q (q (w 0x151401882830002 0x34442640cb88ae 0xc42da85fb0196 0x3460e0863e8197) (w 0x17ec16880cb01a5 0x1ecc4b440cb8062 0x17ec51685f30802 0x16d400080cb021e)) (q (w 0x46422640018062 0xc6c1404031882e 0x46408f86e28197 0x516188837481a7) (w 0x2f420b3c755159d 0x162a0bcc73912ea 0xca0cfc41509c2 0x16cc3e941a585f6)))) (q (q (q (w 0x7be1e68ad683cf 0x4a067c0cf13bd 0x16b43e8427b8be2 0x9ec3e842818c12) (w 0x16b4359427b8c12 0x9ec3ea428b8f8e 0xa3e07a803c84f7 0x1aca14fcaab0065)) (q (w 0xade2d682a58b5e 0x168421842b98f8e 0xb360ef87d08577 0x59a169c46d151d) (w 0x62c27c86cf041e 0x2fe2107c7890da6 0x2b61a5834d015a 0x84c0d78a57028d))) (q (q (w 0x2fe40f481310042 0xc3c18f82c50312 0x1b244ae86b1015a 0x1efc60482f10cfa) (w 0xecc2dc87cd0f82 0x23b438e86ad07a6 0x1c6c46986c30e26 0x51e3a687cb0b76)) (q (w 0x83c0a381911339 0xe1c1f183ef02f2 0x4841f28373070a 0x139c2dd871b0d86) (w 0x1ea0a3c40f083a 0x1f4a0c8c0bb159e 0x144626420f8c06 0x15404387050166))))) (q (q (q (q (w 0x84e140820e8167 0x5a60b488af0d9d 0x30a10fc4c5043d 0x11bc12081291466) (w 0x1f4a061c06d00ca 0x9216ac47d0bda 0x1c6c3618ba509e6 0xac12042d9883a)) (q (w 0x30c1cf812f025a 0x1e431a86b105b2 0x1b1c1d3867d12ba 0x1c7432f864f0d5a) (w 0x107438d86c3174a 0x87c3ea82d50292 0x234c3e687c101aa 0x1c6c36181790152))) (q (q (w 0xdcc10987bf0b76 0x27417c80128187 0x1e2427d83f70322 0x27612a876d0316) (w 0xe6c1af8a530f1d 0xb7446e809d09e6 0x30c3b6818b02d2 0xdcc23c817911a6)) (q (w 0x1efc2dd871b0d86 0xe2c00087d10426 0x30e557878e813b 0x188405f803d0d9d) (w 0xf740368065074e 0x30c51b835f073e 0x234c3c487cd0f82 0x1b0c1b98ba508f2)))) (q (q (q (w 0x43e885bb0e36 0x2743a6847f0716 0x27600087d103be 0x10d41af82450875) (w 0x1d342d8803301ee 0x16bc35987c5091a 0x11e404e87c708be 0x1b0c389889909e2)) (q (w 0x43e885bb0e36 0xac075409d86e6 0x18ec237839f025e 0xf2075cb0d169e) (w 0x22cc36781698b46 0x3ac3e383850716 0x1f343e087c501ee 0x1c4c44c871d0c9e))) (q (q (w 0x27427e83fb09ee 0x1c6c361814911a6 0xdcc00087d10b76 0x43e885af0066) (w 0x3ae00087d10b62 0x1f4c2f6800b1429 0x290452b839e8017 0x1f5451b8a9306be)) (q (w 0x1f9c50585ed1752 0xdcc3e687c105ba 0xe141fd84f70d86 0x3ac2d787c50716) (w 0x1c6c469809d09fa 0x1efc00087d10b76 0x16b400540eb8426 0xcc06180eb0f56))))))) (q (q (q (q (q (q (w 0x1f143c4838b0b62 0x43e8876d0b5e 0x16bc14582130f7e 0x4a005c0010fa2) (w 0x3ae3ea80c38bda 0x234c04e800b07aa 0x43e885bb0e36 0x16ec10f80ea8017)) (q (w 0x1f043e682130f7e 0x13442ee80ac813b 0x76a075cc090d92 0x112450f82c3041a) (w 0x1d3425589e501ee 0x1acc3e3840f01d6 0x14741f080330f8a 0x1f343e085b10b5e))) (q (q (w 0x1ab42dc83730f12 0x234c38988ed0e3a 0x1db43df85bb0e36 0x1f5425b84b30fa6) (w 0x5e400587cb0bda 0x84c2dd871b0d86 0x3ae3e9809d06e6 0x3f416281471701)) (q (w 0x2a5c3ea830f142a 0x1b2451285ed015a 0x1f044c2847f0f8a 0x1f2c2dc83730f9a) (w 0x23b438e86ad0016 0x1f4c04e876d0e26 0x13dc59b82a50f8e 0x234c07584fb07f2)))) (q (q (q (w 0x84c3df85bb0e36 0x6120c8c06500da 0xd345c7830f07d6 0x2d412a87550112) (w 0x1d340c588330176 0x1543c4805f0322 0x5e438e86ad0016 0x2743b683730d86)) (q (w 0xfdc15287c70fa6 0x1c6c46980eb09f6 0x2e10987bf0b76 0x35c20f8a370f89) (w 0x2c1cf812f06be 0x1f1c07584f708f2 0x1c743278373054a 0x16ec38d88d30d86))) (q (q (w 0x1be4009400b8b5a 0x2761b786ce8027 0xcc07b848f13c1 0x35c2e781070196) (w 0x2d63e283490652 0x1efa075c8e30065 0x2d62d980b50502 0xaf407b848f110d)) (q (w 0x41c094864d0d56 0x1efc06b85cf052a 0x16cc3e280b504f6 0x5e607b8032816b) (w 0x1efc2e7848f05d2 0x1cd44658b8e830b 0x15842f78b7c8323 0x23ac1568a1483bf))))) (q (q (q (q (w 0x12cc07b874d091a 0x9f420780cd1652 0x17cc3ea80010752 0x4fc30487bf0066) (w 0x1f4a066c7d314d2 0x22945b0421384fa 0x9163e386a70c92 0x190c37a84bb153d)) (q (w 0x24fc076864f05da 0xab43de810f0622 0x9141a5834f0472 0x61407b874d091a) (w 0x1efc3e687c101ae 0x3b601987c70c12 0x224c02f847512cd 0x81402087d50eda))) (q (q (w 0x1f2c3c487c1021e 0x18243df80330002 0x1ce40448b610e9a 0x1d341fb837915b6) (w 0x43e58a9f09f6 0x2d82020c7c70066 0x2c4c0a64239821e 0x1bd4375864f1132)) (q (w 0x8e457987cd0082 0x43e580330772 0x17cc29240418f8e 0x10606687d30082) (w 0x10d2066c47d039d 0x1020a6c4a906d2 0x1f1a020c7d30b6a 0x19443b641cf8a56)))) (q (q (q (w 0x232c2598b8f09c2 0x103c30487bf122e 0x1ef406580328473 0x1db408f812115da) (w 0x1efc11c80fd141a 0xf62065c609030a 0x13a457c823995da 0x1ef40918238848b)) (q (w 0x1f54122876d016a 0x79c3e280410196 0x32c3ea81910fa6 0x1f4c0f387c5081e) (w 0xab401940b58082 0x6240aa81868197 0x13f41e080ec82ab 0x61424685b502a6))) (q (q (w 0x182406b81cf0f8a 0x193c37a86470cae 0x16d401980f70e9a 0x32a076c1cf0f8a) (w 0x4a408787bd0b6a 0x3b606b87c701da 0x1f4c076813f0169 0xecc26f8344816b)) (q (w 0x3de2738b8e81db 0x46404e413f88ce 0x1db409f891715f2 0x10430487bf0ede) (w 0x84c54a84790bce 0x1062f987d5016a 0x2d8204ec2790065 0x1efc3ea85250b36)))))) (q (q (q (q (q (w 0xcc2f987c70c12 0x1063e980410b6a 0x2d643c8005108d 0x4661bc8537136d) (w 0x59209fc0e11801 0xcb4135870502fa 0x5f6181803282cb 0x3ea0c2c2930065)) (q (w 0x3cc01940fb8506 0x3c6078803281e7 0xca07cc0f90065 0xaac01941918522) (w 0x84e13a8032839f 0xca11cc2830615 0xbd4019424584ee 0x6d60da803284d7))) (q (q (w 0xca0dcc1b90065 0xa0c0df41bd837a 0x9d61838032837f 0xca13bc95f0065) (w 0x2794019427985ee 0x9f6459803284f7 0xca140ca0b0065 0x2abc019428b9436)) (q (w 0xa4e5aa80328523 0xca152c2831695 0xa0c5c142ab85ae 0xaf65c28032855b) (w 0xca162c28311a1 0x2eec01942d58b0e 0xb661418bfe85af 0x1f7201cc0390065)))) (q (q (q (w 0x97c01942838506 0xb6e38c803284bf 0xca014c0290065 0xa34019406b80d6) (w 0xce4f18032851b 0xbd642580011089 0xbde00280e30eed 0xbee2e482450b55)) (q (w 0x9ae122826b0309 0x2752181c455168d 0xb8c142430791da 0x22643248036850b) (w 0x1b5a01bc6a30d4e 0x257401b834b0e0e 0x122c23f84bd0d92 0x18644f589948617))) (q (q (w 0xc5436b867f00c6 0xd2c3838c0b0e7e 0x12f418587290e42 0xbc459b8a788617) (w 0x193c39088b50dea 0xcc660587070c8a 0x220219fc0d91329 0x220c54f83418bda)) (q (w 0xfc432783310dea 0xcfc41a8875006e 0xcc629b85ba806f 0x2f8a1a1cb3712b9) (w 0xd1621b8c3b0c0a 0x1e0c42d84271009 0x2f8a1a3c84d10ce 0x18144068773084e))))) (q (q (q (q (w 0xd8430287f086c3 0x204415487fa86c3 0xa2154c34706c2 0xd1440d884d0b62) (w 0x201440d82af0552 0x9ba014c2a9068a 0x16bc01440e381c6 0xa618f832b064e)) (q (w 0xd2c60587071321 0xa4e1b7829284df 0x12ba154c09d0d1d 0x158416042af8a7a) (w 0x12ac24b84b115aa 0x104c20881a0864f 0x16602c8c128343 0xcae2b281b90a25))) (q (q (w 0x17a20f0c1e11755 0x1d3c40c43458b1e 0xfc406c869e86c3 0xdc648f864486db) (w 0x2e3a1bac4db0f95 0xdfe54782d308d6 0x2bf421780c71849 0xf341dd844b09a6)) (q (w 0x103c3c482d306fe 0x35c00940c788aa 0x1c7432780fd0252 0x115420780c70b76) (w 0x134c0f74013937a 0x1154207801309ae 0x6e40c240138572 0x7be565861e818f)))) (q (q (q (w 0xc9207bc4e101ed 0x12a455d42b9898a 0xadc1bf87c685a7 0xdfe27285ee864b) (w 0x16b43e984ab051d 0x20b21c5c2b70f8e 0x2e455e856704da 0x3dc27d808907ee)) (q (w 0x26400583e50966 0x20cc0c586cf064a 0x87c469876d0da6 0x1f043c487cd0e36) (w 0x30c3ea84ab081e 0x1f1c2d687d30716 0xe2e00987c9056e 0xdd619885b106e9))) (q (q (w 0x16e4161438b8716 0x12cc1928bf08767 0x234c3b68adb1066 0x1f043e6871b043e) (w 0x25d406187d5081e 0xadc3e385ad0fa6 0xecc1c5873907fa 0xdd400987c90692)) (q (w 0x1f4a1bac3490766 0xdd61ba85ad10f6 0x288a107c5ad041d 0x4b41f2846f0966) (w 0x1ef432788d30eda 0x2c38e871b043e 0x1f043e685bb0296 0xa361468c428717)))))))) (q (q (q (q (q (w 0x1f4c54783250ac2 0x1fd2192c5b10b5a 0xe2c09386410092 0x1b0c06b80df01b2) (w 0x1ef40a38ba90e36 0x103c1ba874d0296 0x87c3b682b70f8e 0x83c3df83250b76)) (q (w 0x1f243e680c30faa 0x16b43e987c10026 0x171410d82188717 0x9e405685d90dae) (w 0x29dc0f181dd0f96 0xe5404286c90d9e 0x10242b380bf07f2 0x12cc07b864109f6))) (q (q (w 0x17c036897500ca 0x30241f28121152e 0xbc45d4838b025e 0x23b4469876d028e) (w 0x87c3de86ad0c9e 0x2c38e87130e36 0x1f5419285bb0296 0x83c3df85b10186)) (q (w 0x103c3e087890f9a 0x16b43e982b70f8e 0xdd43a680130f92 0x2c2fd87d08017) (w 0x10430387c88027 0x2e00587d10026 0x2c3e285fb03cd 0x4c00582cc8027)))) (q (q (q (w 0x4e09587aa8017 0x2e2a020c53d00cd 0x1d2a033c74b0002 0xad400540ad89a6) (w 0xbc05082188187 0x1f3c351402f8752 0x41c194889e81ef 0x189c30e819c8257)) (q (w 0x5a607a8168828f 0x6764ae83ff078d 0x78e09181dd1795 0x12e20f3c1cf0015) (w 0x183a107c40d01aa 0x1fda15ac1010216 0x16bc3fb42b7931a 0xc96006884a859b))) (q (q (w 0x51a024c0490c81 0x1ab4327867915be 0x1d44be85008653 0x1b4405809286eb) (w 0x234c09781291812 0x6d400540938c9a 0xe2e2918858836b 0x14521d9c05115d5)) (q (w 0x200c3c08765091a 0xf1e35d800a8783 0x14b2033c9cf00cd 0x3421e4c10f178e) (w 0xc3c592829d06e6 0x15e408783c914de 0x1a12068c71d0c5a 0xd2c1a7831504b2))))) (q (q (q (q (w 0x1dda14ecc0b16e2 0x2640bf43c98b5e 0x14e426d877c82ff 0x12ac1e443cd8016) (w 0x37432089f68793 0x20b206ec77501ce 0xfdc12a859d0b06 0x17bc283854f0cf6)) (q (w 0x3743bb825f06be 0xa040d38adf0792 0x2c3b582750936 0x19e4327856101ae) (w 0x16ec38d86c30e3a 0x3763c082f70ef2 0x3644fb8a170c81 0x23b406e87490e7e))) (q (q (w 0x1df438e87130c9e 0x35c26d80390b76 0x1dd41a48213052a 0x1e041e6800b05ee) (w 0x1e040058bcd0196 0x3760e787830196 0x39e5e680df0449 0x73e3fc80051855)) (q (w 0xeda112c54d1199 0x3142140c4d309ae 0xd744b286e90c0e 0xdcc58e42f79482) (w 0xd7c1b48281045e 0xd5c17b854d0016 0x20dc6148607106e 0x181c3d842818c0e)))) (q (q (q (w 0xd5c1408703182e 0x29044b28c268503 0x2a17bc53506ba 0x4387853b0fb6) (w 0x1ba41ab82f70f62 0xd74520853512ca 0x152c4b2822885ef 0x313a114c35d1482)) (q (w 0x85c2078bf50be6 0x71400542178002 0x32c35d87090c52 0x85c381837905ee) (w 0x152c1ae8a4112ca 0x8a41ab80010e1e 0x152c4b286e918b2 0x315c10bca4106ba))) (q (q (w 0x1e54178826e8453 0xb7413a82fd003a 0x1b0c4698185164e 0x1c6c1bb80d70d5a) (w 0x2fb41178bcd0e3a 0x2c2e080750de6 0xa845d78c190e1e 0x8a42d685b10f6a)) (q (w 0x1c4417b8217106e 0x29041ab81a30502 0xd441ae86a106be 0x85e3748c4b0347) (w 0x1d2a114c6030dd1 0xec41da80050bf6 0xa0637482170756 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,1491011),(2,139102516093015),(3,3579082729298824781846),(4,207993875794555023565875363844),(5,1376296),(6,138552693170260),(8,119860593524869),(9,11806461199907992092717),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,1950091625946628101),(17,18790662149),(18,99143871166979902219583558),(19,10331401704357599756293),(20,4686031507602916499503),(23,4219253760957356236317245979197585),(24,999917878961758355),(25,8117540287063797243956),(26,4685968444013859799102),(27,8052730667180552387098781711409181),(28,1139508573870653492),(30,990910129816895621),(32,10921017453581997228039),(34,138555109081141),(35,18790801415),(36,212947147625596995554257289220),(42,15436669071),(44,896320791733747847),(48,3568500365629886830938179358595844207177515012),(49,153937466695687),(51,557138912105542943020329926758),(52,314473343895708086632830132253),(53,15503564852),(55,292768063391186961),(57,2109610779701532336759294056898577),(60,53171655395067583412431608611286155295),(62,11275468937),(63,38386973864497126689980463),(66,71334740884036637108084869),(70,1035933475532513344),(73,1062190941012775669417600327700),(77,71938096854073946101915783),(78,12013690932),(82,139649050722388),(86,74961702855361106359713912),(88,9187478468785342161058),(89,69520577224711166858862737),(90,558512881428783188),(97,12952436776),(99,846774598091571252),(101,16711606324),(102,563003285842878534),(103,572017632325591071),(104,113950667383118513629225015),(105,7932964730244871258176),(106,193520556695583),(110,6752219967892903854110),(113,8322211925),(115,299613528476544798892258222109),(117,1013428127953821748),(118,1148544363515281623),(120,117107988783156),(121,86321663090740),(123,1445725305683058743),(124,117107988668468),(125,702643465285042229),(136,4686017987456105152567),(137,549710364954037386146134409224),(138,63476640706440619675851502282241908741),(139,9150409306713055330424),(140,66527366406199),(146,292768064666525718),(149,69822679605268),(159,11807303351597028188189),(160,8080642276071874658451),(162,14352044306644888641580),(163,53174799220554466331840345984330776582),(165,38387859362269053476855837),(166,972894631258988692),(168,10478448742390829391884),(170,67102393467518591308046478),(172,3837359668178327298056),(173,467994533489602041545992814728),(174,1441221704109449264),(176,66196547657539709675143308),(178,4462645154197428393775879282729105),(179,62871005538427247334113413),(180,968391031698727045),(187,116558701961237),(188,117108525670452),(189,67405289081771194986889352),(190,103915459944500),(191,57429880105955486069825671),(192,1769950940997263366),(194,846774597487591476),(200,11074183220),(205,2576128490155799620174094440783916),(206,446468079780823724670510323153420084068368),(207,9224362949183750496415),(208,117112150016204),(209,108311694327940),(210,106115556941876),(212,136902083084341),(213,66196547783641049131622548),(214,6004316231099708681039842809798660),(215,99143871166979901547937796),(217,51510160965147787008143367013698682896),(218,11073388584),(220,11611185204),(221,1062977068563013765),(222,11074052148),(223,774711505958502453),(229,6912663559),(230,10847144907794660253702),(231,1139528365683712054),(237,549700692145365843257385468049),(239,1139537713949221070),(240,1044962122311000199),(241,7932924208295196221575),(242,819750800968704134),(243,12281348136),(244,1035923583082487942),(245,1035927981531652230),(247,3456759796463128546016421143246086678668951556),(248,1139534415213011140),(249,7674624745370176069774),(250,163422896224259110650398244873),(255,572017632728588375),(256,572004986129735688),(258,4685936918815998222391),(261,307041168527758110209454997532),(263,58488567378209362450399145763029745695),(264,154488296628246),(265,12282388532),(266,3579091739246523285552),(267,734167012603887740),(268,102266259734690),(271,113945944449108413187104799),(274,139103389122729),(275,68312426258419626032734356),(276,869275001425002620),(279,66525151658025),(280,8301994215351803682964),(284,7084401006900166230069),(287,1148555357825917087),(288,1787965338030366724),(290,12550823988),(294,8818507533770757832839),(301,1441220604597739537),(303,9335020892328060756020),(309,842263300809064500),(311,435582533303392589543607963695422059651101),(314,139100905775156),(315,851275997957562420),(316,1139514621251829812),(317,9335025395928627650612),(318,968361341596360756),(319,8301967182756440096913),(320,7858970574622003527767),(321,85771907293237),(322,15089999660526313381934),(324,9408807852129016660127),(325,869298640253255708),(326,9335115477817384149044),(327,990910129816969349),(328,7859209280796557885492),(329,990909030103818292),(333,1477237308465381417),(334,123624471543818438381576233),(335,527425932572828993108897931316),(338,864795044049289269),(340,64381166666242057993084980),(341,77075441242078467832651828),(342,76473118397796775732740149),(343,314473343895676561434767335453),(344,116561118470208),(346,1751936542622015492),(347,7822239228153448603702),(348,1720444883153936415),(349,1130522268021588116),(350,139103388901428),(351,1860056471602651191),(352,8707908162163903733966),(354,139103723774005),(358,116560447348790),(359,9298023808193461977243),(360,138552827101237),(361,64382863906313925882445969),(362,1062973771168653364),(363,1139477233359724596),(364,702644564997996597),(365,959370085729984564),(374,1265580220942393389),(376,1585336894333083677),(377,9408852906269715611783),(378,116556286443604),(380,1139514621251829917),(381,1148542163887808564),(382,139101174472756),(383,314470321470415540720478142508),(384,1139514613868953628),(385,8302025744948517314766),(386,1139547059529613432),(387,15237479035874883067945),(388,20605184110272661131733090320148119556),(389,21103644608692004916113431088352010269),(396,4464580475937112907807),(402,138555109834836),(403,76473118388803323393851596),(404,589390163151691444905570710102038645342226),(405,127556503576628),(406,869299742987010207),(407,136353669947512),(408,25233924199),(410,1148522920622260386),(411,1148522919883980959),(413,1135012671898640540),(415,51682885214227),(416,140204376555640),(417,980554900497293909560847351874),(418,1148555359839568062),(419,76166901860644766840438814),(424,80273342496835),(426,14093884489946221633567),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(432,1116993320955412532),(435,1459212463857246212),(437,16644735101),(438,123627313031446087346757661),(440,1265568123831263254),(442,463901000940683284),(445,6308945927),(447,9408843900169972523205),(448,14905446628856175190060),(449,138555109834872),(453,136353804877910),(454,126458200178887),(455,3579082717203525869585),(456,126457663250566),(457,136353669906485),(459,138555175993397),(467,15053020595190753755202),(469,923326993851793540),(471,47833453608968),(472,932334193106534532),(473,7969961830870466764935),(477,1013430327178879126),(478,2515281262251981731508037960089628),(480,614073271440214840638880809057),(482,16710893621),(483,16710533160),(485,1139535514053419196),(490,1585336894333091871),(495,9335043405928150999180),(496,13209454081026391023695),(498,8191322758108935544991),(499,38387453524891682856165417),(500,11806479192864413949969),(505,7637807818416556556438),(511,262472305868950137102397882384),(518,7139717697535322645810782765695020),(524,9150598491986426708088),(525,16643711061),(528,414377899525832712),(534,1121517267924459716),(540,1842008535035191302),(542,1144040757646008425),(545,423386198426435604),(549,1013430327178879111),(551,65289927304954773403992105),(564,4685909887870908629023),(565,1040451374985887949),(566,15503909071),(567,218257487446025),(568,9408956492909435781240),(569,108313439338637),(573,123314344747336099095494722),(586,7859051652060552429701),(589,1139540462795194525),(591,140203236442318),(593,1044962121573064870),(594,1396185707835744278),(612,4095636594410358423596),(614,56630687752233),(616,2555846082063747991168796903096350),(618,9150598493085333971064),(621,15503646772),(622,53332153065494),(625,1148538315798208669),(629,2150158270771006118245676664365097),(634,1585336894333091919),(636,549710363957796167558068674705),(640,1333122118241820708),(644,113949449821436902342524969),(655,13208337187765825708079),(659,138552693194805),(660,436900847075794964),(663,693272719235784888018847113224),(665,1135033558257049705),(675,1035927977974374454),(676,1139534415213011077),(679,1477237857751433257),(682,1842020080779714564),(683,193520556744781),(684,292766964349476884),(685,10000212009),(687,200118431744044),(694,1035913684323213340),(706,4685936917165254303791),(710,1144045712428351662),(734,1842126184927215671),(742,986407080079646870),(746,8523409190731657134287),(753,4427079058764464245042153179811416827928559620),(755,1121514519011033236),(759,119861063303365),(762,1337638912679927846),(766,1463717712080592900),(767,138553900974133),(775,1751936540138848260),(776,41875225661831152563992270401342455956),(778,1139529467276009619),(779,69824827285535),(781,16711688244),(782,1823994134176776196),(784,1842008532686258180),(785,1139537163924217958),(786,544992736026787920),(787,153935184994309),(788,3837386685926659776550),(789,3481897),(790,3547447),(791,1148548761762881695),(793,3318031),(796,3481873),(798,1148538315932352583),(800,212945636025492529259076435972),(801,262470492037476332793191841836),(804,3449113),(806,3514649),(807,3547417),(809,3350811),(811,3416349),(813,3547421),(814,4685896367174139985942),(815,3547423),(818,3350821),(819,16979525696),(820,1139548160719028412),(822,106395802780203537243062303),(823,116560446799925),(825,3449129),(826,3837138962656104988680),(828,3547433),(829,1333132013376708644),(830,14352044320389790793794),(831,1783483730447679532),(832,262463238002875734110222065670),(833,1819512527466643500),(835,123159530176565),(836,2150098845719447346883893393530886),(837,1176501089039917271056484411686916),(840,3449141),(842,69825498374175),(843,3514711),(844,1400689310483095607),(846,238048428613670),(848,80273342496875),(854,3547457),(858,3285317),(859,3318085),(862,193520556818511),(863,3449161),(864,3481929),(865,3514697),(867,2515281262251981731506388558430236),(868,14942340130748496445506),(869,4612122911576070422557),(870,3318109),(872,954843394345042004),(873,959367336615452819),(874,436895897662758920),(875,14905541226988472623148),(876,3449175),(877,3383607),(878,1441221704109490231),(881,864771401797632064),(883,1441187618913329169),(884,1134987379439861884),(888,58488607943028570417822764366278213636),(889,1143994578694602878),(891,1724939137402593367),(893,1135044003616964660),(895,4021867631414518071340),(897,963850593599782998),(899,1441187617906696221),(900,819735405523927094),(902,6652887866915944311476880993730564),(903,1035908187637710950),(904,1008886589873487968),(906,7010587004609718640775),(911,116560447381558),(913,3416445),(914,270245117116448776),(917,139654889193525),(919,8302007728900404772999),(923,869283249304879120),(925,562985691509088278),(927,153934379589637),(933,1117012568181407864),(935,12953509940),(938,102266460979345),(939,17114652807),(945,990910679572783237),(951,572010485164548127),(963,1585335794821365789),(966,37782769078483210838540293),(968,1860056472474886199),(969,193520556802065),(971,37782769078483210838769672),(972,1720444884026400823),(973,9371914350785645805694),(974,138550679355445),(975,572008833883758614),(977,999917328870719511),(979,17114652838),(980,8781695141208057888974),(981,544992733879058492),(982,7933045821429597528223),(983,1139534415213011092),(988,1004420928699408543),(989,123159530381408),(993,986407079945412756),(1003,138553498476640),(1004,105565331456053),(1010,38552297669042826323946995117030670391),(1012,572010485164728375),(1017,139104864895072),(1024,32038674262801896899411984),(1029,1787965339640979460),(1035,732948758678933967724783665156),(1040,1720444883154198590),(1044,1585320401323122719),(1045,4685968444013859700798),(1046,76473265944715673285705885),(1048,549700692145365843807275499662),(1049,1139531116677685405),(1051,1116972980930379896),(1060,1022421581300023446),(1078,1720480069539602523),(1083,10920940888539839766533),(1091,1441187618913443871),(1092,188023401332823),(1093,5132068674705623946038599567777845),(1094,2892057),(1097,423386198426435592),(1098,436896997308620808),(1099,1540284404713701407),(1100,3383639),(1101,2810185),(1102,2547993),(1103,34088551628820),(1104,572003885611655199),(1107,972895731307413637),(1108,51682885156884),(1110,7563957791726800871560),(1112,1130524467246309524),(1114,3383679),(1115,8523395679382683246727),(1116,572010484828979255),(1117,2576128492272046993798201755557932),(1119,130306355986516),(1125,972895731106570390),(1129,3514721),(1130,2892097),(1135,1400655222267109407),(1136,14943123743886230568966),(1140,3416373),(1142,3383655),(1144,139654889898110),(1145,1013428677710028948),(1149,571992890830938150),(1151,1013431976379195415),(1152,1396185707835744294),(1153,16711139381),(1154,1720444883556900943),(1157,1135030266232430748),(1159,1441221704109391903),(1160,3837359668177857445896),(1161,3837359667078345834504),(1162,3837359668177857462280),(1163,1121518367436087446),(1164,572008833883758630),(1165,1135044007576469557),(1166,972895731307806868),(1168,1860056472005386327),(1169,572010485097603134),(1170,53332488126481),(1171,572010484359217183),(1172,572010484359241759),(1173,89464975227449398050234376),(1174,1441220604597764125),(1176,572010482681298975),(1177,194068164886588),(1178,3579091739246523301948),(1185,292764214899236872),(1186,18791718920),(1187,15100510272),(1188,153934379532305),(1189,1017933926738911410),(1192,32947139699609123953328172),(1193,1071986469256175665),(1194,4482952329251437458081546318782599),(1196,4685909894467978453023),(1198,14610298737421724516418),(1200,16711139452),(1202,139103792021668),(1204,138555176222784),(1206,468418346409443336),(1207,71333560125763489279221905),(1208,4685765758937125347336),(1212,436899746758688776),(1213,468418346409426952),(1215,279253416017051656),(1217,207994783005536658841307095046),(1219,153935319212039),(1220,2629913),(1221,1396151622304055327),(1231,1044959372659425413),(1232,1333122667527872550),(1233,990909030103941253),(1235,7674633752569565028488),(1239,1013430327178879174),(1240,9150553435095270719608),(1245,9297978754048064987190),(1246,1013431976379195542),(1247,16913170553),(1248,227056064118871),(1249,15503769766),(1250,12101532540045590077457),(1251,4685936901222000156713),(1252,4685968442362645954608),(1253,66497856797758229383905413),(1254,9298194926832661831741),(1256,170428463505427),(1257,572010484829003831),(1259,1585336894333083733),(1268,9150589481488032718968),(1274,14647975849154721423391),(1275,18790817814),(1276,999917878962176135),(1281,9150553421901131186296),(1282,210015244132399),(1284,544758604907153010367893471240),(1286,572010483352567839),(1289,9298127387684947132540),(1292,1477288986652753928),(1295,626464157218677831915835392145),(1296,1333122667058085924),(1297,980554901272097694702830632989),(1299,7181353014),(1300,210015244607582),(1302,138555176222816),(1307,990910129817288852),(1309,1720568580225638479),(1311,207993875794555024665588318212),(1313,18790817812),(1314,1441220604597854239),(1315,1477237858892283921),(1317,990910129816895557),(1320,8120721449),(1322,7932955736241568268447),(1327,1040449725315408017),(1329,76471568700152851159310493),(1330,23689609224),(1331,14905446628855839596585),(1334,31434469665959508711882760),(1335,1148548762098712766),(1336,9150287690829337731133),(1338,999917329072046230),(1341,1441221704109490207),(1342,292768064666238984),(1344,9335169515514481582200),(1346,227053312335894),(1347,468418346275225608),(1352,122408425186410819356295234),(1353,119688342092277903713206338),(1354,1121517267924459668),(1357,423374102791970842),(1358,1010196854899879905402200621122),(1359,1585335794821480477),(1363,436900846270488596),(1366,8191327264457945768071),(1372,423386197285658653),(1374,7674633752569565028492),(1375,53198639737299335484866695),(1376,4685968444011913281567),(1377,170428664832031),(1379,968374535534575763),(1380,1396172513696210991),(1382,1612345848116158543),(1383,7674638256168252850309),(1385,153934379515921),(1388,213312571277356),(1389,193520556818449),(1390,69521204589670402033369222),(1391,10920940922624901677063),(1392,136349106503689),(1395,15839584420),(1397,972895731307823254),(1401,563003285842878486),(1402,188022327394359),(1406,990910679573217413),(1410,18790662161),(1412,75564874335441879613825181),(1416,188023401275411),(1418,68009715161149554038136982),(1422,1013431976379195590),(1423,1315079681783144452),(1424,8191322758109539254407),(1425,9335178530960543547549),(1427,12987985065750416695304),(1428,972894631594926228),(1429,55314924062969931588952214),(1433,1022438075987951764),(1435,193520556818509),(1436,136903425753172),(1438,1134986279256858705),(1441,122113314174702019078856733),(1444,3468280650071825096723),(1448,1648378493358686257),(1449,32039855016569794759639046),(1453,1071984270166999175),(1454,17114652870),(1457,1441221704109482013),(1458,116561924366485),(1459,1071984270166999111),(1460,16979329088),(1461,423386199433322527),(1464,15089914069593136472110),(1465,1008906928287907892),(1467,3837215535395447840806),(1468,20771337592410081520240230993746149422),(1469,2535563670948496279326200072478766),(1470,15839584452),(1472,126457663250599),(1482,14905446628856040955950),(1485,69521204589670399349014662),(1486,860288145685758111),(1487,1135013217291386932),(1489,1842018981268070406),(1491,1116978477548609557),(1493,1044962122311000230),(1494,136354542354552),(1498,71939646596699983966560264),(1499,138553498271829),(1502,18790645777),(1504,139104864944248),(1508,194070715285591),(1510,8120508436),(1511,574474000446782233771974582422),(1514,153937466613780),(1517,6862963503626974257287),(1518,433311053604868139712348897324),(1521,9335016377178527531072),(1522,391848905400377364),(1526,25233924137),(1527,1540300898059345987),(1528,113949449821436902342524936),(1529,67103020796430335752716433),(1532,14905446628856040898589),(1533,153937466695711),(1537,4685864843627626487816),(1539,62871669679760696973426833),(1540,193520556679197),(1541,1441221704109383721),(1542,515044718533180521813973803150),(1549,1116972980930379861),(1550,1035947775090065607),(1553,571992890830938134),(1558,1139528366354800704),(1559,572008834085142588),(1560,4685909879623765975069),(1562,3837359668177185939464),(1563,1540300898462031959),(1564,463918593931976726),(1569,16980435108),(1572,13209345994635333984324),(1574,126457864577158),(1576,1116972980930379901),(1577,1720444884026351671),(1584,8302025743299115630788),(1592,138555109081173),(1594,292766964349476886),(1596,193522435891277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa865e682bd0015 0xaf61ad835908a5 0x17ec41b835d0541 0x17b437942a18dd2) (w 0x3f4096846f1526 0x234c27b84b3057a 0x1c7438d83fb0c9e 0xd4435085bb0c4a)) (q (w 0x7c438885fb106e 0x1c0c12f801d01b2 0x35c21984790502 0x85c1ad86e90542) (w 0x14d4193401d8346 0xa8406b8433003a 0x1c0c0f883ab0762 0x1ba410b835b0502))) (q (q (w 0xca4379401d8346 0x1c3c2f680db0e3a 0x69c29a8bcd17da 0x1444156800b16fa) (w 0xd7435082250ac2 0x17ec41b81a306a2 0x1ba400e82290dc6 0x85e2c28b94803b)) (q (w 0x67a05ac0e30169 0x139c556419f8b96 0x8a61d4846a844b 0x1bfa0b3c00f02cd) (w 0x15444a842818aa2 0x56625d81588543 0x2a039c25d00e5 0x9a4005426784ce)))) (q (q (q (w 0xab62a6800a84d3 0x2a15ec5430015 0x9c400542b38566 0x98e131800a84e3) (w 0x2a03bc0770015 0x74c00541d183a2 0x7560ea800a83a7 0x2a0ecc1d90015)) (q (w 0x6dc00541b18362 0x7f60fe800a836f 0x2a101c2030015 0x81c00541d783ae) (w 0x7960f681e48017 0x6fa0f4c1ed03d1 0x7b403e41bf83da 0x81e0f682c280fb))) (q (q (w 0x1f6203dc1ed00f5 0x152c60d41ed83da 0x68c1ae85610a16 0x76374801d0da2) (w 0x11f441442c38b5a 0xc9e2748a7485ef 0xca600e854b18a1 0x721a8c1b50a1d)) (q (w 0x16cc00e43578b6a 0xd741ab8350803b 0x179a1acc3290346 0x6fc00e86d10322) (w 0x142c287822b06b2 0x68c1ae82c3106e 0x79200ec7030652 0xab41a841918492))))) (q (q (q (q (w 0x1c3c26683588347 0x32c384422b8002 0x741ab88370456 0x2002115c2c3003b) (w 0x260c0964249940a 0x1d42978063179a 0x8c6209823080c7 0xb0e13481b10015)) (q (w 0x21aa194c2ad0b39 0x8621abc8750002 0x2b21acc26904c6 0xda428940ad89ae) (w 0x103c630435d8ac6 0xd742d881b48757 0x8a21dac53d0a6a 0x93c0c443b7875a))) (q (q (w 0x163406484ff04a2 0x17dc07d82d90b3a 0x1e043a1808904e2 0x1a4c3268bd5177a) (w 0xea440c82e9050e 0x182c064c0d7080a 0xb0459986011102 0xf440d381b7036a)) (q (w 0x14ec202835d0ac6 0xed442c83b710de 0xeac1d683a90a6a 0x3ee22d849d06d2) (w 0xe842408acd0339 0x23b436082ef02a6 0x191432588810cae 0x35c09786010c8e)))) (q (q (q (w 0x20d443a84f10772 0x672127c07506f2 0x22241d0848107ae 0x195c44c86c102a6) (w 0x4bc32386450c96 0x704595415386f2 0x4b40fb878101fa 0x1b14327867917f6)) (q (w 0x36431086b9035e 0xfc177815301be 0x1804209835b1102 0x6fc109824f0866) (w 0x107427883b9034e 0x20d43d8887501f6 0x1d4305881906f2 0x216443784cd1006))) (q (q (w 0x116c24e83690756 0x22041778152837f 0x1444599860101ae 0x2240458765037e) (w 0xee404283d10102 0x21d407d841d09e2 0xeac42c886f106a 0x182c40c849d06d2)) (q (w 0x101c054845b00ea 0x71c016870c810b 0x19cc58889a103f6 0xa6c03a83790db2) (w 0x158c042402d8d7e 0x19d40848096810b 0x61400e81a7007e 0x5e404786330462)))))) (q (q (q (q (q (w 0xba43b286830426 0x180444083e904b6 0xd3416e82c90486 0xf6c12e88750dce) (w 0xf4404080ab015e 0x1a9c31b84050ac6 0x2143a1825d005a 0x107403a84cd1006)) (q (w 0x2164437883501f6 0x206424e83690756 0x2202040c45b0c16 0x6dc0da86010192) (w 0xb042898b33034e 0x10142b182ad07a2 0xeac42c83ad0752 0x182c22d849d06d2))) (q (q (w 0x79c40140818102 0x22e1628044810b 0x12e05e804b0171 0x2baa040c3b70101) (w 0x6dc4cf408f95ba 0x23a04bc2bd0a06 0xecc5cd408f881e 0x72055c001081e)) (q (w 0x61c09b813917b6 0xe0414b40af8306 0x1dc55f40b984b2 0xc7c2b985e08193) (w 0x4de29b885e81f7 0xe4453a846108a1 0x17bc2548a3682a7 0xaf40ea8baa837f)))) (q (q (q (w 0x5c00d822a83f7 0x6d428940118022 0x17bc2b18017855a 0x21c426688048037) (w 0x6c42b28ae68463 0x21c1338232849f 0x6c428642338362 0x16c40f342518ad6)) (q (w 0x99e5b883a684b7 0xcac2cf83370689 0xab42748351002e 0xb262f689be850f) (w 0x8aa18fc09f0021 0x3e00c800f002a 0x10200ac56b0465 0x92c0f44019838e))) (q (q (w 0x71e17d82188083 0x3ce07989cb0309 0x252a063c17d018d 0x15ac4b7417d848a) (w 0x83a119c2750372 0x198440b420f98f2 0x91643b82b5024e 0x642020c0530081)) (q (w 0x219a029c7a70eae 0x27d433f41918bda 0x47e08f8b20856b 0x29d217dc5e312b9) (w 0xcae1b98395128a 0x920fac07103e9 0x147c5fc402586ee 0x5560aa8282868b))))) (q (q (q (q (w 0x3221a8c4970021 0x5a4008822b0112 0x5a61b782ba8193 0xbea15dc36f050d) (w 0x4c427b8bf90042 0x302423b84d10d92 0x138c0768767084a 0x10dc2ed84630b8e)) (q (w 0x1e0c3278879081e 0xb6c13e830c81db 0x18bc194822b0aca 0x442bf811f0806) (w 0x291c3a2827101da 0xa1c1b7835d06be 0x72c1f081b5055a 0x234c56187831592))) (q (q (w 0x1c6c31688ed0d86 0x20142dd871d0e26 0xb24207853310e2 0x3b62f685b10006) (w 0x4c65c0805708a5 0x2e0da82ad0015 0xe1c2298057009a 0x15e0c580c8809b)) (q (w 0x1f5a064c5ad01d9 0x32606480ed8bda 0x206a0dbc1b70929 0x16b400785ed0192) (w 0x71a064c5b10186 0x1e9c281806b03aa 0x3242d881c7801e 0x17dc12d82c9081e)))) (q (q (q (w 0x2ce05983e48193 0x7562dc82070191 0x2b7a12dc5b9040d 0x183c3328019163e) (w 0xac1b386b10d72 0x4b419580c1045e 0x1c741fd864f0cf2 0x2fb44388bcd0a12)) (q (w 0x17b441c807509b6 0xb24207841d0a7a 0x17e42d881d50192 0x8ba00cc0ed0b5a) (w 0x16c4148891d06be 0x115420782f30192 0xb2400c8b1d06e6 0x17bc51b4019801e))) (q (q (w 0x4400d82c88193 0x16c400c84e509be 0x35c23c80c88037 0x12cc1648bcd09ee) (w 0x234c00c84df09ca 0x6c29e85bb0e36 0x6fe0df801081db 0xbbc07341d581ae)) (q (w 0x20440c881d50eba 0x4b408387fb0e9e 0x137c27282c9179a 0x13a43bd882710c2) (w 0x16ec38e864f00ea 0x1364076801b0a7a 0x4ca00cc5b10032 0x6e0ba8173018a))))))) (q (q (q (q (q (q (w 0x62c456831f0175 0x2ec20180108177 0x289a076c271115a 0x20c2099c5530f32) (w 0x100c04f81f309ce 0x5ce007818b0242 0x12dc1fd829d074d 0xbfc1aa864282eb)) (q (w 0x75609c83f28323 0x1aac32488d30cd9 0x62c076429d8d4e 0x1a7217dc05f05e7) (w 0x17944e48733046e 0xbfe18d84c10aea 0x2ef409782fb0e85 0x8ec32f801a85f7))) (q (q (w 0x15cc0c889c90e66 0x15c4415401b8412 0x20b20c8c4c107f2 0x560078561002a) (w 0x82637a86fd07c1 0x1764416859f04a1 0x8ee00782f90ac2 0xb7c128c0e50d15)) (q (w 0xd3456d82fb05ca 0x193c46987810696 0x1cc454d81010d5a 0x11942c2879f0e66) (w 0xc6c23184b71042 0x2d240fa431f8396 0x4ac234891105ca 0x2a1a195c4c5141a)))) (q (q (q (w 0x30741aacae10f46 0x1d2c2c183290806 0xcac3c0883313d2 0x158411d823504c6) (w 0xef41dc83c3055a 0x21bc0c8831f0d8e 0x20d443a81490b9e 0x17b4441831b081e)) (q (w 0xc7e23c85b71096 0x1b9427d8b711265 0x124c26083f905fe 0x94217fc31b0d8e) (w 0x2b6c17282df046e 0x1e041a5834d05f6 0x42c356864f11a6 0x1ccc3988a9b0202))) (q (q (w 0x2084232879f1232 0x94618d8463096e 0x1d2c52f838506a9 0xcaa1aac83313d2) (w 0x1e040678469047a 0xee41e183fb06aa 0x173c18f825105fe 0x103c41a88750292)) (q (w 0x16dc42585ed1106 0x48410d8bce819f 0x28341a587810dae 0x1fa18fc00f10ea) (w 0xc7c1728b710dae 0x21bc15e807f83b2 0x1bbc35686bf004a 0x1b3427d86b50dea))))) (q (q (q (q (w 0x13041fc86e10dca 0x20d443a86c70926 0xb9416f8800804b 0x234c1a5834d15b6) (w 0x208439987310d5a 0x5cc02b431f896e 0x282202bc6d304e2 0xcae3a18ae107fa)) (q (w 0x21d418f82350029 0x1e041908a0d05ba 0x118c25b832b00ae 0x5642585ed1106) (w 0xb7c05485731001 0x11a4195882b05ca 0x2a643a84c5141a 0x1d2c08f828f0039))) (q (q (w 0x103c41986d313d2 0xc84054428f9096 0x17b4441828f0f02 0x8f426440a99096) (w 0x20ac17282df051f 0x13141908a0d08d2 0x2a443783550f02 0xe941dc83c307f6)) (q (w 0x33c4018015004a 0x220c20781490b9e 0x11e42db884b0bda 0x1bac45a8904802b) (w 0x961fc84c109f6 0x1ab4012807f10dd 0x1b9436684fb0dea 0x124c40184c107f2)))) (q (q (q (w 0x20d443a82ff0d8e 0x1a9c35f839c80ff 0xc6c47d834b0a32 0x142c01d8a028153) (w 0x222c2cf845312ca 0x100c60e8ae10152 0x158413185830b3a 0x220c207886f0476)) (q (w 0x1d2c4f485350bda 0x704089403b9066 0x297c1c284a315c2 0x20cc4f4874b0076) (w 0x103c18d89270f02 0xee29a85ed1106 0x114c2c183e30b39 0x20cc09089e90e96))) (q (q (w 0x158413189290f02 0x17b4441840f0476 0xec40180a98a6a 0x541dc83c307f6) (w 0xee23c85b71096 0xff416083a90151 0x15c52a87430b4e 0xc7c18783210f02)) (q (w 0x8ec2b0823503a2 0x14d42f6888310ea 0x8a43a540a988c6 0x9440548802819f) (w 0x5429a803b00fe 0x173c23c85ed1106 0x17ec2db884b0292 0x1b7404986aa802b)))))) (q (q (q (q (q (w 0x163415286688077 0xab416083290b3e 0x102413882290692 0x1384273832b0ace) (w 0x30c43c084b313d2 0x1fe3b285ed1106 0x9c413481991061 0x158419440a9801e)) (q (w 0xe4462683ed0227 0x30c43c0880307ca 0x8e42ec42298eca 0x32416185c3033e) (w 0x75c02882ad0ac2 0x2a41148283023e 0xf9409084f100aa 0xd24070803b1006))) (q (q (w 0x103c43a883505ce 0x17b44418c310f02 0x93c5e740a98eca 0x2a415e819f83b2) (w 0xec401807f0242 0xb9c41a887501c2 0x17b44418c310f02 0x1fe425800f0eca)) (q (w 0x169c5ce81fd14a9 0x159c1ae82c10362 0x14d44f484e109ce 0x67c05441b1801e) (w 0xec40181210362 0xb9c41a887501c2 0x220c61887810a6a 0x1fc00787650bda)))) (q (q (q (w 0x11e43b284871096 0xec427407f802a 0x211c17381770bd6 0xc15b85b70eb2) (w 0x2a603f80150566 0x23e16c8283011d 0x3de17380f70db9 0x115c54a8afd011d)) (q (w 0x4054808f881e 0x5623c801500fe 0x16d4293407f808a 0x13841dc80108153) (w 0x1e0c18f86c709ce 0xc6c09585850322 0x35c159880501ee 0x10740588a950966))) (q (q (w 0x21c443c883908f2 0x2584293800f0002 0x5600a807f0b6a 0x7203fc46d019d) (w 0x36c320803f007a 0x189c4fb812f01ae 0x1d441a84370c92 0x1b345338468803b)) (q (w 0x33e363849307f2 0xfec415828f08d1 0x1bba07bc321074a 0xfe436984fb003a) (w 0x21d417f86c71006 0x220c3b2841d106a 0x542da88810bda 0x1fa095c78108f2))))) (q (q (q (q (w 0xd020bbc7811066 0x118c03f419f8b6a 0xb9416f80f7019e 0x67c44184c5141a) (w 0x107441a88750b6a 0x21bc0bb801510de 0x3de3b285b51102 0x33c1de83c31221)) (q (w 0x1ab43278146819f 0x1ccc08280ff02ef 0x33c23288210cba 0x283419082df0322) (w 0xf7a067c53b00ea 0x1e044f480890f72 0x17b4441832b019e 0x20d443a84790966))) (q (q (w 0x1d942da8881083a 0x6c607b80150a76 0x1ea067c4c5019d 0x160c05d83f500a2) (w 0xf413280a70806 0x3c4198a1f0192 0x55445a886c80a3 0x280c11586450132)) (q (w 0x35c07a80ef025e 0x2a9c1fd812a814f 0xcac02880d7014e 0x1d43b2888108f2) (w 0x220c06787810a76 0x107407b81b1033e 0x542da8875106a 0x1cc0288742814f)))) (q (q (q (w 0x1b14327812f01ae 0x130436383c30a9e 0x1e0405384b709e6 0x6c40cf8883019e) (w 0x5423c80750a76 0x16d4440883510ea 0x14607b8765083a 0x1d439281a71885)) (q (w 0x9ba039c0e105ce 0x17b435588830412 0x14ec097864d0c9e 0x21bc41a887500ea) (w 0x11fc17380e100e6 0x220400a80510916 0x21c2028c3930b6a 0x14400085b50bf6))) (q (q (w 0x1ee4067878280e7 0x21e442680b1085a 0x17ec00784791072 0x14403989610292) (w 0x213200ac0150b6a 0x5400085fb011e 0x16dc02885b508f2 0x1b9a028c3c5002b)) (q (w 0x13e2039cad31312 0x62c20a84e10166 0x543f9408f801e 0x56028804500a2) (w 0x1461a689891485 0x1fc434a87b90ee5 0x10b448d86091022 0x182440640a788f2)))))))) (q (q (q (q (q (q (q (w 0x29e2fd8015014e 0x2ce40884851035 0x542fd80a70c12 0x33e00a8666814f) (w 0x2a2059c0b31019 0x11e405380b1019e 0x137c1bf40a7801e 0x207405980b1085a)) (q (w 0x17ec304800f08f2 0x11200ac0a7002a 0x5600a80a7819e 0x2a6237880b0259) (w 0x2c63a18ae11869 0x2ce26984d70605 0x5600a8607014d 0x1b52053c3490ccd))) (q (q (w 0x112067c36500da 0x126400840ef814e 0xff44bc40f58952 0x220a07bc74315c2) (w 0x21d401d812b833e 0x38440c82e7106a 0x302445d41558eca 0x1bd409f834b09ee)) (q (w 0x193432788e90d56 0x9220d8c2e70c8e 0x4fc1a5834f062a 0x195c45a86910d4a) (w 0x3140a786550cb2 0x4bc021806d0c82 0xb9c61881b10252 0x10dc09580e1124a)))) (q (q (q (w 0x206441a8875002a 0x2194077876502aa 0x8dc1fd82668087 0xd2c0ae84fd09ea) (w 0x1aac37a89011042 0x193432786db116a 0x13f2062c31b0c8a 0x1aac54988d307f6)) (q (w 0x4941a589351016 0x2f7450f413f8636 0x13d43a184b707f6 0x21d43c984f709fa) (w 0x7ba0a7c00f106a 0x12944808a050216 0x1ab431688b502ba 0xb7c0a786f50dd6))) (q (q (w 0x39406d813f05ca 0x12ac41982fb01ae 0x1e0406285b51102 0x20d443a801512b2) (w 0x55643288190256 0x3143c0883305f5 0x20d443a80151142 0x2f042d9888101d2)) (q (w 0x55442585b31102 0x15a0aac8651032 0x3fc0fa40579066 0xd34094812f047a) (w 0xd437a86ad0c9e 0xc8426283d505ca 0x15c02240ff941a 0x5407b80ff0f02))))) (q (q (q (q (w 0x1241ce41d7906a 0x1bbc32786bf160a 0x2b843c983fd0dea 0x10dc0b580570e86) (w 0x4b202bc803106a 0x8f40fa867f0482 0x1bd4356864f121e 0xf5417282df006a)) (q (w 0x7665068321098a 0x1142558a4b00ad 0x39406d81d90f02 0x21d400a81d701ae) (w 0x200c4328819106a 0xf7a02bc12b02aa 0x17c044842106be 0x5cc0768a810e96))) (q (q (w 0x1e0409085cd0316 0x22042f6888301fe 0x118407485b301ee 0x20d400a80571096) (w 0x55440188651032 0x199a021c0ef0086 0x16d444188810362 0x5403a812f033e)) (q (w 0x2194021883510ea 0xa8202bc76501c2 0x3bc40c40ed98f2 0xfe40ba888281df) (w 0x1bd444084fd0bda 0x193432785b50d56 0x5403a8529025e 0x2194077883510ea)))) (q (q (q (w 0x29941ea40f78086 0x1aac469814e81ff 0x261c0a382e505be 0x20d443a80c5027e) (w 0x13f427a8174828f 0x7435386ef09ee 0x220c0a388030da6 0x21d400a85ed0956)) (q (w 0x76022816b106a 0x3fc37a810502ed 0x1e04095814787aa 0x21d400a8075003a) (w 0x39406d80ef106a 0x219402b80f701ae 0x1734008401d8086 0xe4a02bc1730087))) (q (q (w 0x104153401d803a 0x10602a83e50b52 0xcb207bc00f0431 0x3c17c412b801e) (w 0x5560078276829f 0x9e20cfc00f0669 0x3c1d841b1801e 0x766007882c83af)) (q (w 0x2e720f7c00f0521 0x3c15541fd801e 0x76e00781da8433 0x1d52114c00f066d) (w 0x3c0b24237801e 0xbe007802e82cb 0xd62057c00f015d 0x3c1434239801e)))))) (q (q (q (q (q (w 0x3e00782ba847b 0x7602286010039 0x61e0908041030d 0x70e0e18a0503f1) (w 0x75a0bac98902e9 0x1ee401881d7844a 0x2cc24e80108063 0xacc33740b389ae)) (q (w 0x906304801c844b 0x72124c6070d0d 0x85a0d4c2410352 0x245c09f861d0966) (w 0x4bc07e810100da 0x21e418d80c5113e 0x3162da81cb110a 0x1f0c3c180310bdd))) (q (q (w 0x229c442876712b2 0x35c07085e70b6a 0xc3ce8457018a 0xacc1cb80010bfe) (w 0x1b453e40318bf6 0x211c427831b027e 0x3162db82950006 0x394423813f109d)) (q (w 0xa5400180c501d2 0x17ec1748526818b 0xc411280c5818a 0xc630380310d0e) (w 0x1d42948175025d 0x15c3c140e587f2 0x2ca43b381471426 0x35c07080db114e)))) (q (q (q (w 0x20e44428b3d01ca 0x10dc14a8a27081e 0x14ec22785b500ea 0x17ec20780010bfe) (w 0xd2401881ed08ae 0x25e206dc5fb072e 0x3a4072c07501ca 0x23c42da8839109a)) (q (w 0x10dc0628a270bf6 0x36c12480db0062 0x23c13681da8063 0x54018408f89c2) (w 0x742f981a9003a 0x7609c80f6802b 0xc603380810e95 0x22a2033c08111e5))) (q (q (w 0xdec26e83a70872 0xfcc04d801c8103 0x7cc5678117106e 0x2b6a00ec403013e) (w 0x1912062cb05111a 0x2f2451140db9382 0x12f406d812f08de 0x2f0461c810301c2)) (q (w 0x5442c8875106a 0x21244b24045808a 0x28c129824d0406 0x45c115833903a2) (w 0x185415687630476 0x36e40183050956 0x53c2e283331611 0x200c06d82630472))))) (q (q (q (q (w 0x22045e08859040a 0x17c1798ae081b7 0x1d942da80da81d3 0x3bc432845f008a) (w 0x25206dc01510de 0x11940b781710486 0x13740038b370d8e 0x1e25f8875106a)) (q (w 0x1c5798b370101 0x60432f86eb0c62 0x110c36f889900e2 0x225c44a837b16d6) (w 0x1e0408484bf1572 0x20d4437837901b6 0x219400a885910ea 0x1e00a88590116))) (q (q (w 0xef41d384390a51 0x5dc36f408187f6 0x24540818081186e 0x38c25e837b1126) (w 0x1d429d815906f2 0x21bc0228bc10103 0x21d441a8881058a 0x219400a80ef10b2)) (q (w 0x220430085b5000e 0xce458a40078b6a 0x1b9c4c48948808b 0x25609580ae8117) (w 0x36e56d88d50dcd 0x3be1fe825d08d1 0x1c00a85fb05a1 0x4262fd885a802b)))) (q (q (q (w 0x45e24483fb1225 0x1a9a095c4cd10e5 0x17ec4b4402d805a 0x28b20a3c5b5000e) (w 0x17ec2da880513a6 0x240c0038015028e 0x53e00382b3000e 0x3920b7c5fb000d)) (q (w 0x38607082e70616 0x1c000816f0bfd 0x5c6303885e81cb 0xa6a040c0e10101) (w 0x3861a98bef1136 0x5d62a986f71451 0x3840ba85b50101 0xe5a040c53b097a))) (q (q (w 0x51c040800702de 0x5600a814f01ca 0x1caa040c5fb1035 0x1a00ac01502de) (w 0x24a003c0150be6 0x1a00ac2950006 0x12cc5f840078b62 0x188c43840e195b6)) (q (w 0x1e64302881481cb 0x154c513887d10f2 0x53e1be81ae828f 0x49e09385fd035d) (w 0x201a070c3fd01c1 0xe7a0b7c7f90032 0x216a024c12d0092 0x270a0bac8850032))))))) (q (q (q (q (q (q (w 0x7dc11781c106e6 0x310c5be81a706be 0x19e403a853d0ac2 0x1e120bbcbed0e3a) (w 0x203a0c0c7790032 0x3820d4c81d0032 0x1c638d88d300e2 0x53a070c56f0225)) (q (w 0x19fc35b861d08de 0x1c6c36185370d06 0x73c40241138662 0x5cc04781be829f) (w 0x2a4435e86c8811f 0x77a0b9cc0905e2 0x129c1a841bf88da 0x73e0fe8a548397))) (q (q (w 0xad20e8c4e717e5 0x2d451341df9816 0x1ee408f822a83db 0x80e20785ef007a) (w 0x218205ac0b510a9 0xa42f04147828e 0x643ad40298ae6 0x122454e42178ed2)) (q (w 0x8ee28b8798844b 0x3da059c3bb0165 0x100c0f981fd03aa 0xb4c00841d5813e) (w 0x5fc11542418356 0x584043808303fa 0x89a041c6d30276 0x13b42f781db1666)))) (q (q (q (w 0x21ca041c08301ea 0x2fe4137408795ce 0x9d4591413b82e6 0x146c50c4161800e) (w 0x24040d181f518a6 0x27442d38a050416 0x1b0c0c2815d0026 0xb74356862d116a)) (q (w 0x1eac38e87130e36 0x20e429b83310296 0x6d40ba831b10f2 0x1c0be417f800e) (w 0x68c2f780f702fb 0x140c035846d03f6 0x5e43b341a3800e 0x14cc438814b02fe))) (q (q (w 0x5d442d88790346 0x16e414a8207000e 0x136c047414b8692 0x6b2047c0070242) (w 0x1c1c0b986410cc6 0x30404787670e7e 0x234c06e8745025a 0x35c356864f0cf2)) (q (w 0x1c7438d821f00e2 0x79c2dd8075179a 0x201426d853310e2 0x5d443c88390296) (w 0x52e003885b081e 0x39419889210e25 0x274c0a784db086e 0x5fe003814b086e))))) (q (q (q (q (w 0x25c0e384130fc9 0x1c3ab8b5d055a 0x14fc0688bec812f 0x127c5ae83eb012e) (w 0x13c41a4811901ca 0x5fc442814b086e 0x8bc593806281a3 0x1b0c46981e700ea)) (q (w 0xcc438e871b0c9e 0x136c072853306f2 0x20e420e80d1029e 0x18e003814b086e) (w 0x346299853d0345 0x1cfc5e680d90225 0x21c40f38a0505c2 0xc844878a7b0026))) (q (q (w 0x1ab432788b509b6 0x1c743898805068e 0x1d9c06885bb00d2 0x107442d817501d6) (w 0x18c43388791072 0x2d9c57a4013800e 0x1a6c34c86970ade 0x46407285030532)) (q (w 0x43c18d8437055a 0x17dc43340698026 0x81c034888500c6 0x18e1a485b9052a) (w 0x18c034c1e7029d 0x4660038013086e 0xde4096802b024d 0x193c03a829b179a)))) (q (q (q (w 0x16ec38d86c30e3a 0x3942998119024f 0x10dc031814f09b6 0x1c41c841d0026) (w 0x18e00380c28027 0x1c00980c31035 0x21e403881b28233 0x70c0e2862d081e)) (q (w 0x140410e8713116a 0x1c7433c80751256 0x251c433414b97da 0x9020a5c14b02ff) (w 0xa2c3a2873702f2 0xabc03887830ece 0x103c43c88390d2a 0x11b40bf800717da))) (q (q (w 0x206c068814b10e2 0x4640ba885b0026 0x1c009881b173e 0x221415f817e81a3) (w 0x30c5f685f90e26 0x4c40d874f100a 0xd32009c00701a2 0xc6c0b986dd068a)) (q (w 0x466215818481a3 0x1b6c45a823b052d 0x17620a5c6dd0d46 0x73208cc0070232) (w 0x5cc14b866b008e 0xb5c36d864911a6 0x1aac2b681370a6e 0xd2c3d586a30d4e)))))) (q (q (q (q (q (w 0x1c14a80030636 0x1ac423781ae808f 0x114c33e895d06e6 0xbc460480df01b2) (w 0x543dc80d31892 0x1dcc47686c311a6 0x16ec34a87130e36 0x205404688131022)) (q (w 0x103c20e80470602 0x68c30082950006 0xb740b0836f06be 0x46417e81b1046a) (w 0xab44b2859f0b4e 0x1c0da8561002e 0x14741fb80e0802b 0x1b0c22983730736))) (q (q (w 0x1c6c3dc879b11da 0xc6419881810e26 0x540d48087087a 0xb740d8826305fa) (w 0x169c1af836f0232 0x68c4b280170b3e 0x6d40028561055a 0x4c0038019081e)) (q (w 0x11e00381e6802b 0x98c0e980770015 0x840244077800e 0x2574329846f026a) (w 0xc5460482f1074e 0x1c74327821f0f56 0x1fc438d88d30d86 0x312403b822b017e)))) (q (q (q (w 0x1c6c39e88ed0d86 0x151c19880710e26 0x1ff40b787510ff6 0xbf40d880470006) (w 0xdbc0b0811905ba 0x5c2cf85a706be 0x158415681a312ca 0x103c0da80050c02)) (q (w 0x4c00a81ed000e 0x862f6885c802b 0x23b44698c2d01a2 0x1c4c38d82fd0d5a) (w 0xcc408c875b0e3a 0x169c2d2827b0a6e 0x117c00b80e50b3e 0xab4621896510a2))) (q (q (w 0x2d40da86010ac2 0x142dc80151046 0x5403480070026 0xa340df4015800e) (w 0x81a024c0070ac2 0xa542dc80698692 0x11cc05b819880e3 0x1ec0f4827d048e)) (q (w 0x10402c8c4d0456 0xdbc3dc83e5030e 0x73c0fe8121081e 0x148203bc0070426) (w 0x28dc0e587ad06e6 0xe40e781c100ee 0x1c4c4768213081e 0x21e003853d0b76))))) (q (q (q (q (w 0x103c21487b913f1 0x1c07880f90456 0x180c14a825a811b 0x13c404380dc81a3) (w 0x35c1a4801302ee 0x34e0038015179a 0x1c1c5fc86d70f55 0x1c6c4698a5102e6)) (q (w 0x16ec38e86ad1816 0x1dc12f40e18a7a 0x37406980390ebe 0x35c07082070426) (w 0x16e41a4821f179a 0x13c429e85bb14a2 0x540bb80d103da 0x2206ec0070026))) (q (q (w 0x3960038149022a 0x3943a9873f0de1 0x41451b835f045e 0x27dc23c80d70182) (w 0x107426283d5179a 0x1c7433c864f14a2 0x1c6c4698713116a 0x21a072c53d0b76)) (q (w 0x3943b98bcd01ae 0x34427887f11026 0x180c0f680dd02ee 0x21e009801501a2) (w 0xb7413a80e7042d 0x34c5e680d7030a 0x201c43981a90426 0x7b43018087014a)))) (q (q (q (w 0x1420e817701a2 0x5452880190026 0x1c45b44087800e 0x153c4a9867a80e3) (w 0x17bc2c181a70a0e 0x126c0ec818506be 0x14f4255827504be 0x34e00380390ac2)) (q (w 0x1cfc3838b630225 0x35c06080d30eba 0x1d420e8bcd025a 0x19e432786ad14a2) (w 0x16ec38d86c30e3a 0x217c00c88690a7a 0x1c109860102ee 0xa403887fb16e6))) (q (q (w 0x18040bb886910be 0x1c4c45a8087028e 0x6400a853d0b76 0x660038013000a) (w 0xa625588b102c1 0x3845e6875b01ae 0x1d3c5f14071800a 0x54068814f00e2)) (q (w 0x4c20e8561016a 0x13c42dc801908be 0x1400c8021000e 0xa5410340158026) (w 0x5430088508043 0x1600980050032 0x10b2009c007078d 0x1ee40bd8011079e))))))))) (q (q (q (q (q (q (q (q (w 0x173448b80ab1196 0x2cf412a878301fa 0x2ddc4b8897f07ee 0x103c03a853b089e) (w 0x21c422b8013038a 0x144408a2d0002 0x221200ac81b0636 0x1444080150be6)) (q (w 0x1430d8880802b 0x5437d4019800e 0x1c00288810032 0x3024054895c802b) (w 0x22d432488d31042 0x1a9c35580d901be 0xb741a5803b0d46 0x6440b081190eca))) (q (q (w 0x2594437859f0b4e 0x158415681a3002e 0x6d443a88190636 0x220c00380470006) (w 0x11c00988030bda 0x1c607c88a68033 0x30c00280190029 0xda43974019800e)) (q (w 0x11540f880f1106e 0x21e43287af0a92 0x103c00280130032 0x8400cc007002a) (w 0xfdc11b859c8043 0x1e0426289290656 0x1d2c03b81d90b06 0x6141b485070b8a)))) (q (q (q (w 0x97c0b0849b018e 0x13c4255817904ea 0x17b444185611032 0x54024886f0a76) (w 0x8440182130032 0xba054c007000a 0x24a43a5823707ee 0x28dc2e185c506d2)) (q (w 0x17b444185610bb2 0x15cc0828680805f 0xd449a80ff0a52 0x3bc3a1802f08f2) (w 0x1e040cb84c50642 0x6403a883510ea 0x17b4441881909e2 0x2a43b2804910de))) (q (q (w 0x8440182130072 0xbe0038015000a 0x7a40cc8265016d 0x61c0208c4d00f6) (w 0x27a404887ad023e 0x7f421984a70396 0x26c40178077039e 0x103c0c28039037a)) (q (w 0x5402484f10032 0x1401088030426 0x4ea017c0070152 0x8240e182f11812) (w 0x22d431586ab0dea 0x1914325864d0c9e 0x64418440358a76 0x13141908105126a))))) (q (q (q (q (w 0x1dc2eb84328083 0xbc16e80410f02 0x4bc4fb80d70072 0x2a43b280350e7e) (w 0x21bc01088030426 0x103c2f680491106 0x1d441a8875002a 0x1440c84f10032)) (q (w 0x103c0028087000e 0x542fd8007002a 0x86003874e8033 0x6400a8005014d) (w 0x1c1028084802b 0x64621886e8033 0x21643f98007036a 0x660028881002a))) (q (q (w 0x64017c3411105 0xa200cc0051032 0x30ba014c00702f2 0x4bc47086810dae) (w 0x1ab432787071816 0xdc19f8a230dea 0x20d443a84bd06f6 0x1d945e0803780ea)) (q (w 0x13c422f85610052 0x2064440801510b2 0x22043f98019000a 0x1444080a7000a) (w 0x6600383c7000b 0x42400080cb0461 0x1c00c8015000a 0x542fd8004802b)))) (q (q (q (w 0x56003861a800b 0x1200cc2ef138d 0x1c15440298b5a 0x12604e81408083) (w 0x21e00381a50481 0x24600381bd133d 0x2dea038c00700e1 0x3ec410834b18f2)) (q (w 0x193c45a86ab0dea 0x27601286450c9a 0x1832053c0df027d 0x2a62ed85cf0692) (w 0x30c40c40ab800a 0x1c01480ab016b 0x138c21282028157 0x11343c0827d047a))) (q (q (w 0x11c420780fd020e 0x5e40da82ad06ba 0x13409840b7800e 0x6dc00580bf106e) (w 0x17c0328ae10012 0x107409681290046 0x68c20782950006 0x1d940bc826b0472)) (q (w 0x19600381b50052 0xbdc06a81c916f1 0xa54001898b110e 0x1343a540bf98f2) (w 0x9f400784e3106e 0x1aac37a80bf0f02 0x1914326864f0db6 0x8e405b873b00ca)))))) (q (q (q (q (q (w 0x21d43b2817904d6 0x11c40d1886f081e 0xa40da82ad06ba 0x542026c007000a) (w 0xc3c1c081890442 0x1ab432d834b125a 0x622032c2ef091a 0x169c1148185059e)) (q (w 0x15742af850d0436 0x1bd43938c790ba2 0x8f4380808d00ca 0x114c3c088e100aa) (w 0x3f408081070216 0x21d414a80030b9e 0xd7423881a3081e 0x5241a481b5055a))) (q (q (w 0xa402682ef091a 0x262a032c007000a 0xcec16d408d91be 0x114c02d883703d6) (w 0x2343c0800f1406 0x103c14a85cf0382 0xab41ae84710346 0x5241a48029036a)) (q (w 0x3e003800505de 0x17c57082710015 0x194096400b800e 0xa4026800f0016) (w 0xc4418b8280801f 0x1bd42e8834b18f2 0x193c17687230d56 0xbbc00786470c9a)))) (q (q (q (w 0x2d4002804d091a 0xa443280ab1106 0x23fc611400f800e 0x6d4156835d015a) (w 0x14031881905de 0x216400780eb0eca 0x220a026c0070052 0x3c026805b8bee)) (q (w 0x22007c02910b2 0x2f945a4837b00da 0xa5400184bf112a 0x3a41d74009800e) (w 0x5e43e180090f02 0x10dc22f841d0eca 0x260038865021e 0x4b408b82ed0c85))) (q (q (w 0x18a40e081c90016 0x1cec43a82950006 0xde408784dd15e6 0x18411185d08017) (w 0x1bd437686ad0e46 0xe6406c87870d96 0xc09680230252 0x1234087873b052a)) (q (w 0x3b42e8402385de 0x193c17687230dea 0xbbc00580230c8e 0x21bc1bc8009091a) (w 0x21d414a8003012e 0x274c4418349086e 0x43c00284dd15e6 0x2d40148865001e))))) (q (q (q (q (w 0x3a2004c0070052 0xd2c09682dd0356 0x2a140c786a30c8a 0x43c30b831b0f02) (w 0x2e02d800702f2 0x492011c31b00b5 0x14087800b14e2 0xa40048023001e)) (q (w 0x260038029016a 0x4f407b81e10455 0x3d4064816302fa 0x2440358179034a) (w 0x1c23685030a7e 0x115405989bc8017 0x4bc2fa8244801f 0x71429d809d12fe))) (q (q (w 0xc6c03a82950006 0xa540344023800e 0x5940e8404d8012 0x9cc169808712aa) (w 0x27141d1874307ee 0x7c01586c30456 0x10741228a3f0cee 0x219403a82950006)) (q (w 0x9f429d81c501d6 0x6940c681790356 0x1c08580fd0eca 0x66c25b840c803f) (w 0x31e414b821d0646 0x18ac37a81c303f2 0x192c32786db116a 0x941ba812f0c8a)))) (q (q (q (w 0x71403a82950006 0x1e0443a801f0a76 0x3ac43281c51262 0x25200fc0070eca) (w 0x100c0f98acf1406 0xb4c04389e9013e 0xdc4582874304e6 0x24c43c0818d003e)) (q (w 0x694075886502f2 0x7e00381c50eca 0x7c015c5f91105 0x41c26280c4803f) (w 0x17e43c087431106 0x21bc005818d032a 0x140268819003e 0x1d9407588650012))) (q (q (w 0x2d0a005c0070052 0xc351864511c2 0xc1c0858101052a 0x14ec07e832706e6) (w 0x174463c8ad8803f 0xbb439186f5028a 0x4b44bf86470c9e 0x250c4418781003e)) (q (w 0x1d443a82ef0032 0x2a7a00fc1c5091a 0x19dc4698c791526 0x4bc39f82451016) (w 0x71403a82950006 0x982026c0070a76 0x5cc10e83fd0d1a 0x70c28081f909fa))))))) (q (q (q (q (q (q (w 0x193c45a862b0dea 0xa5400186450c96 0x17e29d81c500ea 0x1d402f804d0259) (w 0x2064015804d891a 0x2c43a8005003e 0x17a200fc0090052 0x15e402985c709be)) (q (w 0x124115402b80fe 0x280c45b845303de 0x14fc03f809109c2 0xf040038503081e) (w 0x2c0028149052a 0xa442c801f10de 0x12401588828093 0x2414a801f10de))) (q (q (w 0x206200fc02910b2 0x16c00c802b8c16 0x21940058009000a 0x2e0148859003e) (w 0x10bc22581ef135d 0x21bc2ea84190062 0x7c43284550016 0x1c0148859081e)) (q (w 0x13c1c485308017 0x100c05d401f80f6 0x1e04062874304e6 0x274c30b84bd1032) (w 0x17e41034031821e 0x7c01880499106 0xa5429f857b0122 0x24266886f0a06)))) (q (q (q (w 0x117c0a687c30022 0xa4005843709e2 0x1e42008c00702f2 0x4b45da86450ade) (w 0x792018c31b021e 0x2d6c00f852d134e 0x554120401f8f52 0x102c00f857d0af6)) (q (w 0x1e04037818f0e86 0x1d414a8c030636 0x14fc0488179021e 0x10dc2fb88830a06) (w 0x1334437801110ca 0x1c01480090016 0xa400888650056 0x7e24687e88023))) (q (q (w 0x206400f860b10c9 0x443b2853f0062 0x1d400584cd10de 0x12401480050012) (w 0x260148009052a 0x1c408d81230455 0x1c52005c455001e 0x172007c0070426)) (q (w 0x28c1c6824100fa 0x4e407b804503ba 0x63c250817902c6 0x212008c007023a) (w 0x7e00380290012 0xb8c329801b0509 0x2834244847d044a 0x6e26283210ede))))) (q (q (q (q (w 0x200c42c800b0151 0xae00280290012 0x192431c80270c41 0x894060810502da) (w 0x1cc35386a90986 0x1b9c06d838f0116 0x2840b3402787fa 0xf407a815f0806)) (q (w 0x56a018c00702f2 0xa9c563824b02ae 0xc44d8883700f6 0x9c3a182370136) (w 0x61407b82dd0b02 0x20d443a800504d6 0x67c0058865003e 0x200c0bc8213018e))) (q (q (w 0x9e00380090052 0x35452284eb00f1 0x234c3548b2705ee 0x7dc33b862b0d86) (w 0x6f44d882a70382 0x20d443a8027034e 0x21bc00f853b00ea 0x14005886509b6)) (q (w 0x5e410980c7033e 0x1c00480291006 0xa7c1fe8912804f 0x1dc3a1837300b2) (w 0x1e04090808f064e 0x5e4063819f004e 0x7c29d80750426 0xd2420784db10de)))) (q (q (q (w 0x24401800b10ca 0x9e00380050052 0x12cc29486890429 0xc3402c82c714ea) (w 0xfc1a48213033e 0x1d2a018c0070246 0x100c20489130c7a 0x9b4116804b07ee)) (q (w 0x20d443a81230062 0xe3c3a1876500ea 0xf637a820e8063 0x31d432782ed04ae) (w 0xa9c16380fd13ee 0x84c2e7819f061a 0x303201fc0070692 0x54c02a8c4d0752))) (q (q (w 0xc3c49a84b308a6 0x1160038213054e 0xb54223859114dd 0xa8c038836f0376) (w 0x159413680451362 0xcec01881e9007e 0x14ec41a88750b9e 0x1d0c20784db10de)) (q (w 0x1d94177848d071e 0x65c432801f000a 0x200c005802702d6 0x1c1a480090052) (w 0xc74189803c8063 0x4bc53e864f05da 0x61201ec48d05de 0xf406b82130062)))))) (q (q (q (q (q (w 0x2c43280270eca 0x7c03a80091006 0x140148875106a 0x3541504031800e) (w 0x234c2e88b2705ee 0x19c433b87230d86 0x26c415381c103ee 0x6e40de8797033e)) (q (w 0x84c41a8031034e 0x21bc00f853b00ea 0x1d9424682ef09b6 0x2c4328005004e) (w 0x1c01480091006 0x83403b8a368063 0xe440f781e91216 0xcf4144832700b2))) (q (q (w 0x136c00285cf0242 0xa4401800b0426 0x1e02005c0070012 0x220c013800b0062) (w 0xd2442c801f0056 0xa440183610052 0x72005c0070012 0x20c0fe81d504ca)) (q (w 0x62c0bc80c70082 0x2c42b7876501fa 0x12f40ff80371126 0x10dc29d82130bb6) (w 0xde444a878109e2 0x2440184db10de 0xa400f80750016 0x5a441b401d800e)))) (q (q (q (w 0x8643a5800f047e 0x31c0a687c30da6 0x200c19e821302f2 0x3e00380090052) (w 0xbb439182a10ba1 0xbbc246836d0c8e 0x74441800f0eca 0x1e0421b84f108be)) (q (w 0x3341d3895d112a 0x21d441a8379022e 0x21bc29d800502b2 0x2c00f807509b6) (w 0x1c00480291006 0x440798836801f 0x63c36984a10426 0x6841494011800e))) (q (q (w 0x63c2508b15015e 0x76003817900ce 0x7407e82110259 0x7f426a801102aa) (w 0x84c0bc80c700ce 0x7c03a84db10de 0x24401800b086e 0x1c014800f10ca)) (q (w 0x760a1874a8023 0x14ec12e802d07d1 0x60c13f801c804f 0x174200ec4d50326) (w 0xffc3918491077e 0x25b432384cb098e 0x3da015c12d1126 0x1ea00ec1fd003a))))) (q (q (q (q (w 0x2f420c81a11346 0x30341168099013e 0x740dc826d030a 0x200c1098067180e) (w 0x64c20580090052 0xd8c14d401d800e 0x187461b8acd033a 0x299c44c88ed0d82)) (q (w 0x25ec322864b062a 0x35c0978a7d0ab2 0x3f4081810d003a 0xbbc01387430056) (w 0x8043c080110eca 0x20d443a8005083a 0xde400f853b00ea 0x200c26d886f0016))) (q (q (w 0xa400788650012 0x3c432805b000e 0x2440183610052 0x3d2004c0070052) (w 0x103c019827d03ae 0x154c1f3400b800e 0x1df2007c53b0046 0xcc00584790ede)) (q (w 0x29a008c007081e 0x1d7c4e6803b091a 0x173c00783570022 0x1d74005877a8023) (w 0x217c0e2801912e2 0x1dc2008c0750022 0xc0a4800b0036 0x35c30840198ffe)))) (q (q (q (w 0x1dc44fb812f01fa 0x26ec3a88a0d006a 0x1fec01280750032 0x173c00887ff0ffa) (w 0x103c00185b90002 0x2422b80710026 0x460048607000a 0x1e143cd88cb0085)) (q (w 0x1d40e2835d1286 0x17cc4038873014a 0x103c000841d0a96 0x2422b80710026) (w 0x4c00440118022 0x3c30388508033 0x214c00285f310ba 0x1fe400c80090002))) (q (q (w 0x17cc00440118022 0x1d4c00587728037 0x204c0e2804d1262 0x204440e87f1102a) (w 0x181c2f980710c12 0x24000800508ae 0x203a005c0110032 0x44004800b0c36)) (q (w 0x186c409400b800e 0x7630d87f08023 0x22e400084cd02e1 0xc6c00580090032) (w 0x2c2668018803f 0x400d812a8047 0x2c00f80190012 0x30bc3c686d68037)))))))) (q (q (q (q (w 0x1b241d38555050a 0x33408b88930ae6 0x1d425e81ff004a 0x1fea00fc53b06f2) (w 0x1ffc001801f0c0e 0x201a00fc0010ffa 0x2c002801f0be6 0x16004801b0032)) (q (w 0x2400080230021 0x1400e8007000a 0x2406580070012 0x261b58005800e) (w 0xcba005c005137d 0x52c0884011800a 0xb24427831b05ba 0x6141e58b648033))) (q (q (w 0x21142d380190037 0x22fc6218965002e 0x6d400285ad109a 0xb342d78007055a) (w 0x661a48207000a 0x314c0e28a3b16a1 0x4cc0ae8a670172 0x180c006401d8e16)) (q (w 0x16bc002880d000a 0x16f41d3400d8032 0x169c00d401993ae 0x158413a8965002e) (w 0x6d415680111102 0x72008c007000a 0x193436d88b50d56 0x155c00c8a910c8a)))) (q (q (q (w 0x4200bc4f709ea 0xe0a008c00d00d2 0x2064301800d000a 0x1292008c00d0022) (w 0x574502867f1016 0x1a6c39882eb05c2 0x33c049803b0d56 0x66002884b10ea)) (q (w 0x6444185b30681 0x31c200cc0051096 0x2e9c00c88190c06 0x443b280051096) (w 0x3600680031006 0x2e2008c0051671 0x11ec36485bd113a 0x19e412240198906))) (q (w 0x6400b84210dea 0x2ddc080810b16a6 0x71429d819112fe 0x1d4071887110f2) (w 0x17ec003831b1246 0x4c00889610002 0x6003861b0102 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1121464483446276151),(1,1491011),(2,213),(3,53),(4,2031741),(5,2064505),(6,16644489313),(7,38388006922706995980460073),(9,2039848),(10,2040001),(16,1581239),(23,136347898577016),(26,46691709480439255545211382885062516744),(28,1139508573870653492),(35,1499176),(40,292768063861104660),(43,534855084261184393301579710609),(101,16711606324),(112,38387859362265205186043933),(123,12483674284),(132,136903559970902),(147,36573843430028460134252585),(194,846774597487591476),(200,572013784035090494),(220,11611185204),(222,11074052148),(231,7932924208294994952351),(236,9335115471767049961629),(239,435607955214782193932870705013816843116575),(241,7932924208295196221575),(261,307041168527758110209454997532),(265,12282388532),(271,113945944449108413187104799),(277,9798992004),(281,9334845229949743407156),(314,139100905775156),(318,968361341596360756),(334,11843287130214052151327),(344,116561118470208),(348,1720444883153936415),(378,116556286443604),(402,138555109834836),(417,980554900497293909560847351874),(453,136353804877910),(525,16643711061),(573,123314344747336099095494722),(621,15503646772),(685,10000212009),(804,3449113),(806,3514649),(807,3547417),(814,4685896367174139985942),(828,3547433),(911,116560447381558),(951,572010485164548127),(989,123159530381408),(1129,3514721),(1159,1441221704109391903),(1169,572010485097603134),(1232,1333122667527872550),(1274,14647975849154721423391),(1296,1333122667058085924),(1299,7181353014),(1313,18790817812),(1322,7932955736241568268447),(1329,76471568700152851159310493),(1334,31434469665959508711882760),(1374,7674633752569565028492),(1376,4685968444011913281567),(1489,1842018981268070406),(1491,1116978477548609557),(1494,136354542354552),(1499,138553498271829),(1541,1441221704109383721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0xc00085fb1009 0x17cc4274001801a 0x16e417a8013001e 0xac2001c5b3000a) (w 0xc002800d002a 0x1c7a001c00d0002 0x60008003000a 0x612001c5b30211)) (q (w 0x1c109400d800e 0x4600381b8801f 0x9d2009c0070379 0x1c0654015800e) (w 0x66003827c802f 0xe200dc0070415 0x1c26d401d800e 0x1e0038232803f))) (q (q (w 0x8e00080050f75 0x442185fb176d 0x40118865000a 0x180400588808003) (w 0x22005c0010c0e 0x600580010c0e 0x2004c0050715 0x156c006400b808e)) (q (w 0x8e000800b001e 0x440e781c11441 0x2c29c800f034e 0x400f8005108a) (w 0x5407087588023 0x19e43bb80110046 0x210c2dd871d043e 0x207c14a8437144e)))) (q (q (q (w 0x2c29c85ed109e 0x400f8005108a 0x46002884d0c02 0x400880171095) (w 0x141924011800a 0x400b80110b9e 0xd0a011c5af0023 0x15c432488d313ea)) (q (w 0x243c56086a70d56 0x961908923098a 0x8ac0f18a6301ed 0x290a00cc00f0032) (w 0x11ec32781051746 0xb2c3b787330cba 0xa741a584c50572 0x6a013c321106a))) (q (q (w 0x96401381df006a 0x940c88c0b0696 0x1d441a8321053a 0x22455e81d88037) (w 0x62c0038409095a 0x4090856100ae 0x1d9401a8a42800f 0x9603a8835174e)) (q (w 0x95412e80070e85 0x740e740078016 0x29b402881c101ae 0x21bc29d8075001e) (w 0x9e0058001003e 0x7400680130031 0x19dc3268a4301ae 0xc3c52a81c11342))))) (q (q (q (w 0x9400a8007004e 0x118429d801b0f02 0x289c005800f000a 0x7c4378295086e) (w 0x4444088650002 0x8c01740078046 0x8c5d64007800e 0x5c00885b3000e)) (q (w 0xc00480078002 0xe00380051082 0x211429c881f024d 0xc002884b003e) (w 0xc20d800b0002 0x2032001c001002e 0xc00080050042 0x16bc0108818800b))) (q (w 0x5c00280030002 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h36 h44 h58 h59 h64 h92 h100 h114 h120 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1026 92),(R u120 Z2045 120),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z247,Z4165,Z247,Z247⟩,Z1282,Z2339,Z3522⟩,⟨(R u12 Z515 12),Z1542,Z2474,Z3816⟩,⟨Z772,Z1785,(R u120 Z2841 120),Z3978⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4082,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1079 21),(R (R Z2139 u41 41) u44 44),Z3327⟩,⟨Z336,(R u92 Z1372 92),Z2368,Z3613⟩,⟨Z557,Z1563,(R (R Z2618 u49 49) u59 59),Z3868⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u36 Z1843 36) u44 44),(R u121 Z2940 121),Z3998⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4114,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1142 21),(R (R Z2195 u44 44) u59 59),Z3427⟩,⟨(R u1 Z408 1),(R u92 (R Z1444 u76 76) 92),Z2390,Z3656⟩,⟨Z657,Z1601,(R u114 Z2675 114),Z3909⟩,⟨Z936,(R u37 Z1909 37),(R u121 Z3132 121),Z4020⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4135,(R u12 Z146 12),(R u12 Z146 12)⟩,(R Z1206 u56 56),(R (R Z2275 u76 76) u100 100),Z3488⟩,⟨(R u12 Z471 12),Z1503,Z2421,Z3746⟩,⟨Z719,(R u36 Z1723 36),(R u120 (R u114 Z2790 114) 120),Z3955⟩,⟨Z981,(R u37 Z1972 37),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4065,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1044 21),(R u120 Z2053 120),(R u128 (R u120 Z3308 120) 128)⟩,⟨Z288,(R u92 Z1315 92),Z2343,Z3546⟩,⟨(R u12 Z519 12),Z1546,(R u114 Z2586 114),Z3823⟩,⟨Z776,Z1810,Z2851,Z3982⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4086,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),Z2158,Z3335⟩,⟨Z353,(R u92 Z1421 92),Z2373,Z3617⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1572,Z2639,Z3880⟩,⟨Z894,(R u101 Z1889 101),(R u121 Z2944 121),Z4004⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4119,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),Z2205,Z3434⟩,⟨(R u65 Z437 65),(R u21 Z1449 21),Z2395,Z3663⟩,⟨Z671,Z1606,Z2682,Z3940⟩,⟨Z954,(R u101 Z1936 101),(R u121 Z3144 121),Z4025⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4140,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u120 Z1221 120),(R u101 Z2307 101),Z3501⟩,⟨(R u12 Z475 12),Z1513,Z2427,Z3756⟩,⟨Z723,(R u114 Z1755 114),(R u114 Z2796 114),Z3960⟩,⟨Z985,(R u101 Z1988 101),(R Z3263 u123 123),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1064 85),(R u121 Z2096 121),Z3318⟩,⟨(R Z298 u69 69),(R u92 Z1328 92),Z2349,Z3566⟩,⟨Z528,Z1554,(R (R u114 Z2592 114) u122 122),Z3854⟩,⟨Z811,(R Z1814 u100 100),(R u128 (R u120 Z2890 120) 128),Z3986⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),(R Z2167 u122 122),Z3384⟩,⟨Z388,(R u92 Z1427 92),Z2379,Z3632⟩,⟨Z618,Z1587,(R Z2645 u123 123),Z3885⟩,⟨(R u114 Z922 114),(R u101 Z1894 101),(R u58 (R u57 Z2950 57) 58),Z4012⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),(R Z2221 u123 123),Z3445⟩,⟨(R u65 Z449 65),(R u85 Z1482 85),Z2408,Z3670⟩,⟨(R Z695 u16 16),Z1659,(R u37 (R u21 Z2710 21) 37),Z3945⟩,⟨Z967,Z1957,(R (R Z3182 u61 61) u64 64),Z4031⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4152,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u120 Z1227 120),(R u101 Z2317 101),Z3509⟩,⟨Z495,Z1525,Z2435,Z3762⟩,⟨(R Z747 u16 16),(R Z1760 u100 100),Z2823,Z3965⟩,⟨Z1008,(R u101 Z1998 101),(R u128 Z3294 128),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2109 121),Z3322⟩,⟨Z331,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2362,Z3577⟩,⟨Z551,Z1559,Z2604,Z3862⟩,⟨(R Z829 u76 76),(R u36 Z1837 36),(R u128 (R u120 Z2900 120) 128),Z3991⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),Z2188,Z3395⟩,⟨Z403,(R u92 Z1435 92),Z2386,Z3641⟩,⟨Z647,Z1596,Z2656,Z3900⟩,⟨(R u114 Z927 114),Z1905,Z3052,Z4016⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1193,Z2255,Z3454⟩,⟨(R u12 Z460 12),(R u85 Z1493 85),Z2414,Z3719⟩,⟨Z701,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z3950⟩,⟨Z971,(R u37 Z1961 37),(R Z3209 u122 122),Z4035⟩⟩,⟨⟨⟨Z179,Z4158,Z179,Z179⟩,(R u121 Z1271 121),Z2329,Z3515⟩,⟨Z505,Z1536,(R (R Z2459 u16 16) u64 64),Z3787⟩,⟨Z755,(R u36 Z1773 36),(R u120 Z2837 120),Z3971⟩,⟨(R Z1014 u28 28),(R u36 Z2016 36),(R u128 (R u120 Z3299 120) 128),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4062,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u92 Z1029 92),(R u120 Z2047 120),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z284,Z4166,Z284,Z284⟩,Z1288,Z2340,Z3524⟩,⟨(R u12 Z516 12),Z1543,(R u121 (R u114 Z2516 114) 121),Z3818⟩,⟨Z773,Z1791,(R u120 Z2842 120),Z3979⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),Z2148,Z3328⟩,⟨Z343,(R u92 Z1373 92),Z2369,Z3614⟩,⟨Z558,Z1566,(R Z2619 u59 59),Z3874⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u36 Z1844 36) u44 44),(R u121 Z2941 121),Z3999⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4115,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1143 21),(R (R Z2196 u41 41) u59 59),Z3428⟩,⟨(R u1 Z411 1),(R u92 (R Z1445 u76 76) 92),Z2391,Z3658⟩,⟨Z660,Z1602,(R u114 Z2677 114),Z3915⟩,⟨Z943,(R u37 Z1910 37),(R u121 Z3137 121),Z4021⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4136,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1215 120),Z2276,Z3495⟩,⟨(R u12 Z472 12),Z1504,Z2424,Z3747⟩,⟨Z720,(R u36 Z1725 36),(R u120 (R u114 Z2791 114) 120),Z3956⟩,⟨Z982,(R u101 Z1985 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4066,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u120 Z2057 120),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z289,(R u92 Z1316 92),Z2344,Z3547⟩,⟨(R u12 Z520 12),Z1547,(R (R u114 Z2588 114) u122 122),Z3824⟩,⟨Z805,Z1811,Z2852,Z3983⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4089,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),Z2161,Z3337⟩,⟨(R Z374 u16 16),(R u92 Z1422 92),Z2374,Z3618⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1573,(R Z2641 u123 123),Z3881⟩,⟨Z895,(R u101 Z1890 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4007⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4121,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1167 85),(R Z2217 u123 123),Z3436⟩,⟨(R u65 Z440 65),(R u21 Z1455 21),Z2399,Z3665⟩,⟨(R Z692 u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u120 (R u114 Z2684 114) 120),Z3942⟩,⟨Z956,(R u101 Z1937 101),(R u121 Z3150 121),Z4027⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4148,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1222,(R u101 Z2310 101),Z3505⟩,⟨Z484,Z1514,Z2428,Z3758⟩,⟨Z724,Z1756,(R u114 Z2797 114),Z3962⟩,⟨Z988,(R u101 Z1995 101),(R u128 Z3291 128),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R u121 Z2100 121),Z3319⟩,⟨Z300,(R Z1339 u122 122),Z2354,Z3569⟩,⟨Z531,Z1556,(R (R u114 Z2593 114) u122 122),Z3858⟩,⟨Z812,(R u36 Z1824 36),(R u128 (R u120 Z2893 120) 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4093,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,(R Z2168 u122 122),Z3388⟩,⟨Z400,(R u92 Z1429 92),Z2382,Z3635⟩,⟨(R Z643 u5 5),Z1591,(R Z2646 u123 123),Z3886⟩,⟨Z923,(R u101 Z1895 101),(R u58 (R u57 Z2952 57) 58),Z4013⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,(R Z2222 u123 123),Z3449⟩,⟨(R u65 Z450 65),(R u85 Z1487 85),Z2409,Z3689⟩,⟨(R Z697 u16 16),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3946⟩,⟨Z968,Z1958,(R u128 Z3187 128),Z4032⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4153,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u120 Z1228 120),(R u101 Z2320 101),Z3510⟩,⟨Z502,Z1529,Z2437,Z3763⟩,⟨(R Z748 u16 16),Z1765,Z2824,Z3966⟩,⟨(R Z1010 u28 28),(R u101 Z1999 101),(R u128 (R u120 Z3295 120) 128),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4077,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,Z2112,Z3323⟩,⟨Z332,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2365,Z3578⟩,⟨Z554,Z1560,Z2613,Z3863⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u36 Z1839 36) u44 44),(R u128 (R u120 Z2903 120) 128),Z3992⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1132 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3415⟩,⟨Z404,(R u92 Z1438 92),Z2387,Z3645⟩,⟨Z648,Z1597,(R u36 Z2657 36),Z3901⟩,⟨(R u114 Z928 114),(R u37 Z1906 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,Z2261,Z3458⟩,⟨(R u12 Z462 12),Z1496,Z2415,Z3721⟩,⟨Z705,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z3951⟩,⟨Z972,(R u37 Z1962 37),Z3211,Z4036⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4159,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1274 121),Z2330,Z3517⟩,⟨(R Z506 u76 76),Z1538,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3789⟩,⟨Z759,(R u36 Z1774 36),(R u120 Z2838 120),Z3972⟩,⟨(R Z1015 u28 28),(R u36 Z2022 36),(R u128 (R u120 Z3301 120) 128),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4063,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1033 92),(R u120 Z2051 120),(R u128 Z3306 128)⟩,⟨⟨Z286,Z4167,Z286,Z286⟩,Z1305,Z2341,Z3525⟩,⟨(R u12 Z517 12),Z1544,(R u114 Z2577 114),Z3820⟩,⟨Z774,Z1808,Z2849,Z3980⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),Z2154,Z3331⟩,⟨Z344,(R u92 Z1375 92),Z2371,Z3615⟩,⟨(R Z559 u76 76),Z1569,Z2630,Z3875⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1873 37),(R u121 Z2942 121),Z4000⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4117,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1144 21),Z2198,Z3432⟩,⟨(R u1 Z417 1),(R u92 (R Z1446 u76 76) 92),Z2392,Z3660⟩,⟨(R Z666 u69 69),Z1603,(R u120 Z2678 120),Z3916⟩,⟨Z945,(R u101 Z1932 101),(R u121 Z3138 121),Z4023⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4138,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u120 Z1218 120),(R u37 Z2285 37),Z3496⟩,⟨(R u12 Z473 12),Z1511,Z2425,Z3749⟩,⟨Z721,(R u36 Z1727 36),(R u120 (R u114 Z2792 114) 120),Z3958⟩,⟨Z983,(R u101 Z1986 101),(R (R Z3236 u59 59) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4068,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R Z2059 u100 100),(R u128 Z3313 128)⟩,⟨Z290,Z1319,Z2345,Z3550⟩,⟨(R u12 Z521 12),Z1550,(R (R u114 Z2589 114) u122 122),Z3825⟩,⟨Z806,(R Z1812 u100 100),Z2858,Z3984⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4090,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1110 85),(R Z2164 u122 122),Z3339⟩,⟨(R Z375 u16 16),(R u92 Z1424 92),Z2375,Z3619⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1582,(R Z2642 u123 123),Z3883⟩,⟨(R Z908 u50 50),(R u101 Z1891 101),(R u58 (R u57 Z2947 57) 58),Z4008⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4122,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R Z2219 u123 123),Z3437⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),Z2401,Z3666⟩,⟨(R Z693 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u120 (R u114 Z2686 114) 120),Z3943⟩,⟨Z959,(R u101 Z1938 101),Z3155,Z4028⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4149,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u120 Z1224 120),(R u101 Z2311 101),Z3506⟩,⟨Z491,Z1515,Z2429,Z3759⟩,⟨Z742,(R u114 Z1757 114),(R u114 Z2798 114),Z3963⟩,⟨Z989,(R u101 Z1996 101),(R u128 (R u120 Z3292 120) 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4073,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1068 85),(R u121 Z2102 121),Z3320⟩,⟨(R Z323 u5 5),Z1341,Z2356,Z3572⟩,⟨Z538,Z1557,Z2594,Z3860⟩,⟨Z817,(R u36 Z1825 36),(R u128 (R u120 Z2894 120) 128),Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4097,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R Z2169 u122 122),Z3390⟩,⟨Z401,(R u92 Z1431 92),Z2383,Z3637⟩,⟨(R Z644 u5 5),Z1592,Z2647,Z3896⟩,⟨(R u114 Z924 114),(R u101 Z1898 101),(R u58 (R u57 Z2953 57) 58),Z4014⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2250,Z3451⟩,⟨Z455,(R u85 Z1488 85),Z2412,Z3708⟩,⟨Z698,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z3947⟩,⟨Z969,(R u37 Z1959 37),(R u128 Z3188 128),Z4033⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4156,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u121 Z1265 121),(R u101 Z2322 101),Z3512⟩,⟨Z503,Z1532,(R (R Z2456 u44 44) u64 64),Z3764⟩,⟨(R Z749 u16 16),(R u36 Z1770 36),Z2826,Z3967⟩,⟨(R Z1011 u28 28),Z2009,(R u128 Z3297 128),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4078,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),Z2117,Z3325⟩,⟨Z334,(R (R Z1366 u28 28) u59 59),Z2366,Z3579⟩,⟨Z555,Z1561,(R (R Z2615 u49 49) u59 59),Z3864⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1840 36) u44 44),(R u120 Z2908 120),Z3995⟩⟩,⟨⟨⟨Z87,Z4101,Z87,Z87⟩,(R u21 Z1133 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3417⟩,⟨Z405,(R u92 (R Z1441 u76 76) 92),Z2388,Z3652⟩,⟨Z651,Z1598,(R u36 Z2667 36),Z3902⟩,⟨(R u114 Z929 114),(R u37 Z1907 37),(R u128 (R u92 Z3096 92) 128),Z4018⟩⟩,⟨⟨⟨Z139,Z4132,Z139,Z139⟩,Z1199,(R (R Z2271 u76 76) u100 100),Z3465⟩,⟨(R u12 Z463 12),Z1500,Z2417,Z3722⟩,⟨Z706,(R u101 (R u65 Z1704 65) 101),Z2753,Z3952⟩,⟨Z979,(R u37 Z1969 37),Z3231,Z4037⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4160,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u121 Z1277 121),Z2332,Z3519⟩,⟨Z512,Z1539,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3792⟩,⟨Z764,(R u36 Z1775 36),(R u120 Z2839 120),Z3974⟩,⟨(R u92 Z1017 92),(R u36 Z2029 36),(R u128 Z3302 128),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4064,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1038,Z2052,(R u128 (R u120 Z3307 120) 128)⟩,⟨Z287,(R (R Z1309 u25 25) u28 28),Z2342,Z3545⟩,⟨(R u12 Z518 12),Z1545,(R u114 Z2583 114),Z3821⟩,⟨Z775,Z1809,Z2850,Z3981⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4085,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1107 85),Z2156,Z3333⟩,⟨Z346,(R Z1393 u123 123),Z2372,Z3616⟩,⟨(R u12 Z567 12),Z1571,Z2636,Z3879⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z4003⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),Z2203,Z3433⟩,⟨(R u65 Z434 65),Z1447,Z2394,Z3661⟩,⟨(R Z669 u69 69),Z1604,(R u120 Z2680 120),Z3917⟩,⟨Z946,(R u101 Z1933 101),(R u121 Z3143 121),Z4024⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4139,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1220,(R u101 Z2304 101),Z3500⟩,⟨(R u12 Z474 12),Z1512,Z2426,Z3752⟩,⟨Z722,(R Z1737 u50 50),(R u120 Z2793 120),Z3959⟩,⟨Z984,(R u101 Z1987 101),(R u128 Z3241 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4069,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1062 85),(R u121 Z2093 121),Z3317⟩,⟨Z291,(R u92 Z1325 92),Z2348,Z3564⟩,⟨(R u12 Z522 12),Z1553,(R (R u114 Z2591 114) u122 122),Z3830⟩,⟨Z807,(R Z1813 u100 100),(R u128 (R u120 Z2887 120) 128),Z3985⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4091,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R Z2166 u122 122),Z3341⟩,⟨(R Z379 u16 16),(R u92 Z1425 92),Z2376,Z3620⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1585,(R Z2644 u123 123),Z3884⟩,⟨Z921,(R u101 Z1892 101),(R u58 (R u57 Z2949 57) 58),Z4011⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),(R Z2220 u123 123),Z3439⟩,⟨(R u65 Z446 65),(R u85 Z1481 85),Z2402,Z3668⟩,⟨(R Z694 u16 16),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2700,Z3944⟩,⟨Z962,(R u101 Z1940 101),Z3158,Z4029⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4151,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1225,(R u101 Z2316 101),Z3508⟩,⟨Z492,Z1516,Z2432,Z3760⟩,⟨(R Z746 u16 16),(R u114 Z1758 114),Z2806,Z3964⟩,⟨Z995,(R u101 Z1997 101),(R u128 Z3293 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4074,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1069 85),(R u121 Z2106 121),Z3321⟩,⟨(R Z326 u5 5),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2361,Z3575⟩,⟨Z550,Z1558,Z2601,Z3861⟩,⟨(R Z826 u76 76),(R u36 Z1828 36),(R u128 (R u120 Z2899 120) 128),Z3989⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4098,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),Z2170,Z3394⟩,⟨Z402,(R u92 Z1433 92),Z2385,Z3639⟩,⟨Z645,Z1595,(R u36 Z2655 36),Z3897⟩,⟨(R u114 Z925 114),(R u101 (R Z1904 u69 69) 101),(R u58 (R u57 Z2956 57) 58),Z4015⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,Z2252,Z3452⟩,⟨Z459,(R u85 Z1490 85),Z2413,Z3716⟩,⟨Z700,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3948⟩,⟨Z970,(R u37 Z1960 37),(R u128 Z3200 128),Z4034⟩⟩,⟨⟨⟨Z173,Z4157,Z173,Z173⟩,(R u121 Z1268 121),Z2325,Z3514⟩,⟨Z504,Z1533,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3784⟩,⟨Z754,(R u36 Z1771 36),(R Z2829 u56 56),Z3970⟩,⟨(R Z1013 u28 28),Z2011,(R u128 (R u120 Z3298 120) 128),Z4054⟩⟩⟩,⟨⟨⟨⟨Z35,Z4081,Z35,Z35⟩,(R u21 Z1078 21),Z2135,Z3326⟩,⟨Z335,(R u92 Z1369 92),Z2367,Z3602⟩,⟨Z556,Z1562,(R (R Z2616 u49 49) u59 59),Z3866⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u36 Z1842 36) u44 44),(R u121 Z2939 121),Z3996⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,(R u21 Z1140 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3418⟩,⟨Z406,(R u92 (R Z1443 u76 76) 92),Z2389,Z3654⟩,⟨Z656,Z1599,(R u120 (R u114 Z2674 114) 120),Z3903⟩,⟨Z930,(R u37 Z1908 37),(R u128 (R u92 Z3097 92) 128),Z4019⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,(R Z1205 u56 56),(R (R Z2274 u76 76) u100 100),Z3467⟩,⟨(R u12 Z470 12),Z1501,Z2420,Z3724⟩,⟨Z713,Z1712,(R (R Z2776 u50 50) u56 56),Z3954⟩,⟨Z980,(R u37 Z1970 37),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4039⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4161,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u121 Z1280 121),Z2333,Z3521⟩,⟨(R u12 Z513 12),Z1540,(R u128 Z2467 128),Z3810⟩,⟨Z771,Z1782,(R u120 Z2840 120),Z3975⟩,⟨(R u92 Z1020 92),(R Z2035 u56 56),(R u128 Z3303 128),Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
