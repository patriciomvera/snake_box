import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2514247 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117658348077086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 5839151123) (lf 1126034062429536434)) (node (node (lf 9887797121270329483268) (lf 136352864600136) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228358203) (lf 14832853147) (lf 17249050849)) (node (lf 117108525670533) (lf 46734143692805) (lf 1843297) (lf 3375433)) (node (lf 18144022470673) (lf 1679437) (lf 16712016041) (lf 3391869))) (node (node (node (lf 13221568645) (lf 16643981347) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 8117540287063797563540) (lf 2007221)) (node (node (lf 113810124955783) (lf 15033262176) (lf 113810124955783) (lf 113810124955783)) (lf 11658617006051033448476) (lf 53332555702301) (lf 3514795)) (node (lf 2214797335) (lf 56630687948871) (lf 1153045214564942032) (lf 3539285)) (node (lf 95119098552453) (lf 1695823) (lf 1941677) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 109963242962996) (lf 11208351879) (lf 11208351879)) (lf 11879686289) (lf 122060220809414) (lf 1024123)) (node (lf 936845489248256136) (lf 9298010295745849426076) (lf 139103053717661) (lf 3440927)) (node (lf 120407060603027) (lf 44535120453701) (lf 61029808136231) (lf 3490145)) (node (lf 15503581351) (lf 16040714439) (lf 17248919761) (lf 13087473688))) (node (node (node (lf 92918464454789) (lf 15033983072) (lf 92918464454789) (lf 92918464454789)) (lf 93091568025196665124454420) (lf 136903762026649) (lf 9445872513900345131196)) (node (lf 46732801155093) (lf 140750240579760) (lf 6376087639) (lf 3309875)) (node (lf 1302559) (lf 8560262142083443769540) (lf 57731273269289) (lf 3342703)) (node (lf 1044928033423917192) (lf 15101206735) (lf 974931) (lf 109961632350236)))) (node (node (node (node (lf 1204359) (lf 15771877406) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 14698602707) (lf 8121131061)) (node (node (lf 112710479126669) (lf 126458065109076) (lf 112710479126669) (lf 112710479126669)) (lf 12819341499) (lf 16846119067) (lf 3162371)) (node (lf 7822230218758660702340) (lf 112713432342661) (lf 1585320401457348688) (lf 3195211)) (node (lf 18143888220177) (lf 5436448781) (lf 893035) (lf 3539325))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 9003002018649834291348) (lf 8121147479)) (node (node (lf 82208726765350394861289480) (lf 15435915366) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 139100906021045) (lf 68725718556701) (lf 3440913)) (node (lf 118757524668552) (lf 127007486189767) (lf 1892579) (lf 3473751)) (node (lf 11342749829) (lf 5436465167) (lf 16980484269) (lf 117657408552976))) (node (node (node (lf 40133315338247) (lf 126455917625396) (lf 40133315338247) (lf 40133315338247)) (lf 1450129) (lf 119311441764505) (lf 1007675)) (node (lf 10403094675) (lf 1432179320012783646) (lf 9298167940976811344028) (lf 3227943)) (node (lf 1286173) (lf 99135754491495030974873608) (lf 108203214755541699262988326) (lf 3309923)) (node (lf 3288670245) (lf 16040714383) (lf 1153052362330144976) (lf 123155503644696))) (node (node (node (lf 110512261111941) (lf 1597547) (lf 110512261111941) (lf 110512261111941)) (lf 1098981675319574676) (lf 136903761928345) (lf 9445872510601273245884)) (node (lf 83417800140907063963435012) (lf 17181409456) (lf 6376054815) (lf 3522869)) (node (lf 34636696870935) (lf 8560262142083443753096) (lf 15638257865) (lf 3506547)) (node (lf 10994736881380318609442) (lf 15101206733) (lf 811091) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 1744981) (lf 16980582645)) (node (node (lf 918828892453707908) (lf 138552693194836) (lf 918828892453707908) (lf 918828892453707908)) (lf 12550824091) (lf 68725987057755) (lf 3252619)) (node (lf 47830433718279) (lf 14295867589) (lf 1585320401457250336) (lf 3342667)) (node (lf 10625473221738958618640) (lf 14027432133) (lf 1941739) (lf 3441023))) (node (node (node (lf 1543577607) (lf 123156577386536) (lf 1543577607) (lf 1543577607)) (lf 1369121227842879528) (lf 12618104422856248672278) (lf 2039929)) (node (node (lf 82209907429036952849072136) (lf 16643981419) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16980091061) (lf 139103053766869) (lf 3227927)) (node (lf 118757524668552) (lf 127007083520135) (lf 1099008067021586596) (lf 3391835)) (node (lf 810742502202318980) (lf 7449862223) (lf 13503516619794991923246) (lf 136349106503696))) (node (node (node (lf 40133852274697) (lf 138550545711156) (lf 40133852274697) (lf 40133852274697)) (lf 1482931) (lf 136903762043081) (lf 2072701)) (node (lf 1220629) (lf 1564831) (lf 1826911) (lf 3522857)) (node (lf 85837127663781805736280084) (lf 119310502125765) (lf 1071984270166999238) (lf 3424615)) (node (lf 128104447402149) (lf 53331750412305) (lf 1153052362061512880) (lf 136349643374616))) (node (node (node (lf 110512261243017) (lf 16912449603) (lf 110512261243017) (lf 110512261243017)) (lf 1556658) (lf 9150562459341049888920) (lf 1720442135247568958)) (node (lf 117108525670547) (lf 680003) (lf 123710025162911) (lf 3211583)) (node (lf 86441664369572614550798350) (lf 1794253) (lf 15638257833) (lf 3424633)) (node (lf 1532079) (lf 14027399313) (lf 2007267) (lf 138548935098396)))) (node (node (node (node (lf 4630683653) (lf 14362001443) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 12544308434414017740820) (lf 2072821)) (node (node (lf 87420906365063) (lf 15772336214) (lf 87420906365063) (lf 87420906365063)) (lf 33539064504349) (lf 53332555767885) (lf 3326211)) (node (lf 1253401) (lf 47834058006599) (lf 141302345474265) (lf 3375445)) (node (lf 811043) (lf 15906480325) (lf 1941613) (lf 85771570872336))) (node (node (node (lf 4764917767) (lf 136350717116456) (lf 4764917767) (lf 4764917767)) (lf 1450159) (lf 999917878962176198) (lf 140754200461528)) (node (node (lf 114908697059465) (lf 138555109113976) (lf 114908697059465) (lf 114908697059465)) (lf 103915996946589) (lf 123709890928797) (lf 3375385)) (node (lf 50029859676187) (lf 7896134315035445444742) (lf 1099008067021340836) (lf 3318163)) (node (lf 11342766215) (lf 14966989007) (lf 1076488969238724782) (lf 10200834072))) (node (node (node (lf 92919001325703) (lf 14228676692) (lf 92919001325703) (lf 92919001325703)) (lf 1466515) (lf 136904298930389) (lf 114852565098911132447113276)) (node (lf 29139004497941) (lf 17248542909) (lf 6510338135) (lf 3309867)) (node (lf 990878240020267148) (lf 128106595147913) (lf 1071983720075411622) (lf 3211631)) (node (lf 97318121808009) (lf 12396576851988690042896) (lf 958563) (lf 92369446043676))) (node (node (node (lf 1155085) (lf 123158724870216) (lf 1155085) (lf 1155085)) (lf 3557105689) (lf 104576584825608357357961242) (lf 141304224751841)) (node (lf 117108525703317) (lf 1728707) (lf 1008928926708973726) (lf 3547567)) (node (lf 122056462254222) (lf 1925327) (lf 16712016073) (lf 3539321)) (node (lf 1417261) (lf 5839167571) (lf 2056371) (lf 10603749406))))) (node (node (node (node (node (lf 1106053) (lf 123155906297886) (lf 1106053) (lf 1106053)) (lf 11879686285) (lf 14430150867) (lf 2007157)) (node (node (lf 86321394720901) (lf 138551887888456) (lf 86321394720901) (lf 86321394720901)) (lf 4228341811) (lf 14967070931) (lf 2105593)) (node (lf 117110136348821) (lf 11953832472922519257092) (lf 53332690051153) (lf 3424585)) (node (lf 53328528793629) (lf 5436448837) (lf 15638012073) (lf 3416479))) (node (node (node (lf 10000375941) (lf 16912449571) (lf 10000375941) (lf 10000375941)) (lf 11745419407) (lf 9003002018649834406036) (lf 16443416757)) (node (node (lf 927837190414786694) (lf 15772418144) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685107381) (lf 68725987057693) (lf 3547567)) (node (lf 10330320810210796666888) (lf 56630687883271) (lf 1153045214564909264) (lf 3359063)) (node (lf 11611218085) (lf 5436465223) (lf 16980484301) (lf 13087408144))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (lf 1450157) (lf 123709622509781) (lf 8389615707)) (node (lf 936845489248239752) (lf 1564735) (lf 139103053652125) (lf 3522847)) (node (lf 102815008776339) (lf 57729796874311) (lf 108203214782563847118798918) (lf 3514795)) (node (lf 15503515783) (lf 13893165199) (lf 15906513073) (lf 109961363914776))) (node (node (node (lf 110510650499205) (lf 15435874371) (lf 110510650499205) (lf 110510650499205)) (lf 103915996881045) (lf 136904298930377) (lf 9445872513900345000124)) (node (lf 46731190509573) (lf 17181425852) (lf 6376087583) (lf 3391797)) (node (lf 34636831121435) (lf 8560226109437932765320) (lf 66527500509225) (lf 3482023)) (node (lf 1044931881915957384) (lf 14027448465) (lf 974899) (lf 116558702215196)))) (node (node (node (node (lf 1597575) (lf 136350046027806) (lf 1597575) (lf 1597575)) (lf 12684992653) (lf 14430134419) (lf 8389566549)) (node (node (lf 112711552868493) (lf 14227955796) (lf 112711552868493) (lf 112711552868493)) (lf 12685107355) (lf 9224371956933029675162) (lf 3187075)) (node (lf 7822230220957683957892) (lf 14295834821) (lf 12986944728738600452128) (lf 3244363)) (node (lf 53328528777241) (lf 6241755205) (lf 909419) (lf 3359103))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 1761367) (lf 974951)) (node (node (lf 82209907356971112272592904) (lf 15772467302) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 139100906021021) (lf 105181121531399715726917660) (lf 3522833)) (node (lf 14496768148) (lf 113812943986823) (lf 15638225061) (lf 3490135)) (node (lf 12148121765) (lf 6375989319) (lf 1957999) (lf 126453501706256))) (node (node (node (lf 40133852209159) (lf 12080472116) (lf 40133852209159) (lf 40133852209159)) (lf 1466419) (lf 123709622509769) (lf 16980599003)) (node (lf 12013707411) (lf 1564859) (lf 9298167940976811278492) (lf 3309863)) (node (lf 33537319477275) (lf 12101532526851584983048) (lf 108203214782563297027211302) (lf 3342691)) (node (lf 89464347790445215167578120) (lf 8781650092566125265038) (lf 1153052362330144944) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 1925315) (lf 92919001391241) (lf 92919001391241)) (lf 1098977826827436180) (lf 9150593986187843240136) (lf 1720442135784570974)) (node (lf 86321931657363) (lf 1597507) (lf 6375989279) (lf 3359035)) (node (lf 34636696870927) (lf 12175328519692063703106) (lf 15638257833) (lf 3252619)) (node (lf 1433773) (lf 123709085556881) (lf 679987) (lf 10469859356)))) (node (node (node (node (lf 1409359877) (lf 1597475) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 12544308438262509879364) (lf 2040053)) (node (node (lf 17043571204103) (lf 123159664394326) (lf 17043571204103) (lf 17043571204103)) (lf 16845856923) (lf 53332555816989) (lf 3260675)) (node (lf 47830836371475) (lf 14295801989) (lf 1585320401323032608) (lf 3359055)) (node (lf 303139) (lf 14832771277) (lf 1958123) (lf 3506559))) (node (node (node (lf 2617319431) (lf 126455112319016) (lf 2617319431) (lf 2617319431)) (lf 1369121227842879504) (lf 12618104419007622332438) (lf 8121147497)) (node (node (lf 82209907429036952849055752) (lf 16644923512) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12684992669) (lf 121510733455517) (lf 3277079)) (node (lf 1269787) (lf 127008023109831) (lf 1062977070576468132) (lf 3440987)) (node (lf 1368103) (lf 7449731087) (lf 16040911055) (lf 138548129792016))) (node (node (node (lf 40134926016521) (lf 13422362691) (lf 40134926016521) (lf 40134926016521)) (lf 12550840499) (lf 119311441666201) (lf 14020088513050675347548)) (node (lf 46730922074131) (lf 12819226783) (lf 53332690034775) (lf 3162411)) (node (lf 85837127663781805736230924) (lf 110514274869385) (lf 1071984270166999206) (lf 3457383)) (node (lf 97318121824393) (lf 53331750395977) (lf 1153051262549885104) (lf 138548666662936))) (node (node (node (lf 6198790635083801870468) (lf 16913031292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1458342) (lf 9150593986187843141784) (lf 1720439936224313406)) (node (lf 117110136283283) (lf 811075) (lf 122610245099679) (lf 3244351)) (node (lf 86441664369572614550765582) (lf 1925325) (lf 2040041) (lf 3449251)) (node (lf 1925295) (lf 15101206673) (lf 2007251) (lf 10603487262)))) (node (node (node (node (lf 9463472261) (lf 15033172003) (lf 9463472261) (lf 9463472261)) (lf 7449600047) (lf 12544308438262509764628) (lf 16980549845)) (node (node (lf 96216999387271) (lf 136353804124246) (lf 96216999387271) (lf 96216999387271)) (lf 68723570860085) (lf 68725987057749) (lf 3350935)) (node (lf 18143619768341) (lf 56630151028807) (lf 141302345474257) (lf 3391829)) (node (lf 1351717) (lf 13758931085) (lf 1639370194860736556) (lf 86871082516496))) (node (node (node (lf 9597689991) (lf 138549740404776) (lf 9597689991) (lf 9597689991)) (lf 11879686313) (lf 122060287959250) (lf 136905574121688)) (node (lf 792713258540826760) (lf 139100905971885) (lf 139103322218653) (lf 3408153)) (node (lf 87421711769747) (lf 8486430125394151096454) (lf 1892455) (lf 3375457)) (node (lf 15503532199) (lf 16040730831) (lf 17248936173) (lf 92369177608216))) (node (node (node (lf 110511187370119) (lf 14362001475) (lf 110511187370119) (lf 110511187370119)) (lf 1482805) (lf 123709622493337) (lf 14020088509751603462204)) (node (lf 46731190542357) (lf 17248542897) (lf 53332690001951) (lf 3326251)) (node (lf 990895282651873428) (lf 119311039013061) (lf 1908841) (lf 3244399)) (node (lf 128104984289417) (lf 12396644407632502292496) (lf 958547) (lf 98966515908636))) (node (node (node (lf 24740152582149) (lf 126457259802696) (lf 24740152582149) (lf 24740152582149)) (lf 8120606761) (lf 14967087323) (lf 17249050873)) (node (lf 99516071190661) (lf 1859779) (lf 1008928926708908190) (lf 3178821)) (node (lf 122058542669978) (lf 1794243) (lf 16712016041) (lf 3187075)) (node (lf 7315267629) (lf 6107603027) (lf 1859795) (lf 13087522846))))) (node (node (node (node (node (lf 1204357) (lf 126454441230366) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 14698586323) (lf 8389599349)) (node (node (lf 95117487743109) (lf 117661971955796) (lf 95117487743109) (lf 95117487743109)) (lf 4228341787) (lf 16846151899) (lf 17249018081)) (node (lf 117110136283269) (lf 117111747322053) (lf 53332690051105) (lf 3490121)) (node (lf 53328528793625) (lf 6241787981) (lf 136904835670185) (lf 3441021))) (node (node (node (lf 11074117765) (lf 98967321215016) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 9002984002601856041108) (lf 991351)) (node (node (lf 927837191354310790) (lf 136354475212896) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685107357) (lf 68725718556749) (lf 3383707)) (node (lf 119307280490633) (lf 98531217785703672605851654) (lf 1153045214430691536) (lf 3408215)) (node (lf 99517145063557) (lf 6376005711) (lf 16980484269) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 117659824472116) (lf 13356032135) (lf 13356032135)) (lf 11879653521) (lf 119311441764553) (lf 8389615675)) (node (lf 1204243) (lf 4228341791) (lf 9298167940976811344076) (lf 3211553)) (node (lf 120407194820755) (lf 57729796874309) (lf 108203214782563847118798886) (lf 3539297)) (node (lf 1035923583082487942) (lf 16040845519) (lf 17248886993) (lf 116558433779736))) (node (node (node (lf 92919001325701) (lf 15436636262) (lf 92919001325701) (lf 92919001325701)) (lf 846776247694688404) (lf 123709622395033) (lf 9445872513899808129212)) (node (lf 46732801187861) (lf 140750240579760) (lf 6376054863) (lf 3424565)) (node (lf 34636831121431) (lf 8560262138234951729288) (lf 1908967) (lf 3359091)) (node (lf 1044931881915941000) (lf 123709085556937) (lf 1007699) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 138549069316126) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 14698569875) (lf 8389566517)) (node (node (lf 95118293049477) (lf 15772319828) (lf 95118293049477) (lf 95118293049477)) (lf 12819325083) (lf 1810525) (lf 3195139)) (node (lf 47830433718291) (lf 117111478853765) (lf 1585320401457348640) (lf 3260747)) (node (lf 53328528777233) (lf 7315497029) (lf 876643) (lf 3383707))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 26941189333009) (lf 12618104422856248672326) (lf 974935)) (node (node (lf 82209907429028706310520840) (lf 136354877866086) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12685058221) (lf 123709890978005) (lf 3178773)) (node (lf 118757524668552) (lf 127008023060679) (lf 15906660549) (lf 3539287)) (node (lf 11611185285) (lf 7449731143) (lf 7449927759) (lf 9664552976))) (node (node (node (lf 40133852209157) (lf 15772057652) (lf 40133852209157) (lf 40133852209157)) (lf 3557187603) (lf 136904298930391) (lf 16980598971)) (node (lf 14161191059) (lf 12819325087) (lf 9298154428528259072156) (lf 3326247)) (node (lf 33537051025429) (lf 12101532530700077023240) (lf 131407277777063) (lf 3359079)) (node (lf 97318121824421) (lf 1712209) (lf 1071986469257216176) (lf 10201423896))) (node (node (node (lf 110511187435657) (lf 16643981379) (lf 110511187435657) (lf 110511187435657)) (lf 1098981675319459988) (lf 8265118743802991411352) (lf 1720442135784570942)) (node (lf 99516071190675) (lf 565315) (lf 123710025195735) (lf 3440955)) (node (lf 34636696838159) (lf 1695949) (lf 16712016103) (lf 3375481)) (node (lf 1532077) (lf 14027432081) (lf 111830139851395718072385586) (lf 15771861020)))) (node (node (node (node (lf 1409392645) (lf 13422362659) (lf 1409392645) (lf 1409392645)) (lf 4228259887) (lf 12544200348022960848916) (lf 16712114389)) (node (node (lf 25840603766799) (lf 126458199326806) (lf 25840603766799) (lf 25840603766799)) (lf 9224227824150620029082) (lf 68725718605909) (lf 3293443)) (node (lf 47830836371463) (lf 7822338331541218279556) (lf 141302345490649) (lf 3178833)) (node (lf 319523) (lf 15906513101) (lf 1925347) (lf 3539327))) (node (node (node (lf 4764852231) (lf 11275165736) (lf 4764852231) (lf 4764852231)) (lf 11879702697) (lf 12618104422856248573974) (lf 1693419988264583272)) (node (node (lf 114908697059469) (lf 16912449643) (lf 114908697059469) (lf 114908697059469)) (lf 16980091053) (lf 123709890928845) (lf 3293463)) (node (lf 17044376608787) (lf 118211393151111) (lf 1099005867595432100) (lf 3490139)) (node (lf 10846892702916925472774) (lf 100949364644900102929432590) (lf 16040911023) (lf 85772107743256))) (node (node (node (lf 84122371432583) (lf 13423370312) (lf 84122371432583) (lf 84122371432583)) (lf 12148170899) (lf 136903762043033) (lf 14020088513050675347516)) (node (lf 46731190509587) (lf 12819226783) (lf 6510338139) (lf 3195179)) (node (lf 103914386137229) (lf 119311039013063) (lf 1044962122311188646) (lf 3178861)) (node (lf 128104984289447) (lf 53331750395921) (lf 974965) (lf 86871887822876))) (node (node (node (lf 7379382255801213173892) (lf 116561655005256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1556646) (lf 9150593986187708924056) (lf 14093861976347205419070)) (node (lf 86321931657349) (lf 1614019) (lf 122609976598687) (lf 3309887)) (node (lf 122606218076303) (lf 1695939) (lf 1908937) (lf 3473785)) (node (lf 1925307) (lf 8265082710607389065360) (lf 2007219) (lf 92369580261406)))) (node (node (node (node (lf 10000343173) (lf 15435874339) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 121510599237829) (lf 16980549813)) (node (node (lf 96217938927759) (lf 138552827412566) (lf 96217938927759) (lf 96217938927759)) (lf 68723570810925) (lf 53332555767837) (lf 3416479)) (node (lf 1677910037) (lf 56630687899719) (lf 9445746397716005191888) (lf 3424597)) (node (lf 29139809902597) (lf 15906611405) (lf 2072813) (lf 9663963152))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 97318390276241) (lf 118761685926086) (lf 140754200363224)) (node (lf 936828446616682632) (lf 139100905971869) (lf 139103053717709) (lf 3522841)) (node (lf 102815008792731) (lf 8486466157489704943750) (lf 61029942616135) (lf 3408225)) (node (lf 127004935774343) (lf 14027448463) (lf 16040960209) (lf 98966247473176))) (node (node (node (lf 110512261111943) (lf 14362894422) (lf 110512261111943) (lf 110512261111943)) (lf 33538661834773) (lf 136903762026697) (lf 139104127525053)) (node (lf 29138736029701) (lf 17248526513) (lf 6510338127) (lf 3178801)) (node (lf 990895282651873420) (lf 114912455598217) (lf 66527500755017) (lf 3285391)) (node (lf 792726454291169416) (lf 123709085573321) (lf 1007735) (lf 10469531676))) (node (node (node (lf 24740957921293) (lf 13422649416) (lf 24740957921293) (lf 24740957921293)) (lf 8120606745) (lf 14832853203) (lf 17249050849)) (node (lf 117108257235077) (lf 1613893) (lf 1008928926440472734) (lf 3211591)) (node (lf 999903581552459918) (lf 1925339) (lf 15638012073) (lf 3219847)) (node (lf 7315365933) (lf 5704933395) (lf 1859763) (lf 109961766567966))))) (node (node (node (node (node (lf 1597573) (lf 10604077086) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 14295916691) (lf 8121131093)) (node (node (lf 95118293082253) (lf 123159530176596) (lf 95118293082253) (lf 95118293082253)) (lf 94905178124558541550665754) (lf 14967070875) (lf 2105569)) (node (lf 6641530511650192507012) (lf 13758963909) (lf 53332689952801) (lf 3162443)) (node (lf 53328528793617) (lf 7315529805) (lf 1925227) (lf 3506557))) (node (node (node (lf 13221601413) (lf 11274838056) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 9003002017000365523092) (lf 8121147495)) (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 16980091067) (lf 51132995575837) (lf 3178765)) (node (lf 10268868744) (lf 118211393167559) (lf 13060772241828601151522) (lf 3424599)) (node (lf 12148088997) (lf 7449747535) (lf 16980484301) (lf 116557896908816))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 1450153) (lf 136903762043093) (lf 1007707)) (node (lf 1543675923) (lf 4228243487) (lf 8265136760400524181660) (lf 3244321)) (node (lf 981886983952621714) (lf 12101532530700077023300) (lf 108202919607636519910162470) (lf 3228003)) (node (lf 1384489) (lf 14966972559) (lf 17248886961) (lf 117657945423896))) (node (node (node (lf 110511187370117) (lf 1925187) (lf 110511187370117) (lf 110511187370117)) (lf 1098981675319574692) (lf 136904298930329) (lf 9335178535360133824700)) (node (lf 46732801122309) (lf 17181425840) (lf 52232641437727) (lf 3506485)) (node (lf 17044242358287) (lf 8560262142083443769480) (lf 16712016103) (lf 3391859)) (node (lf 483373) (lf 14027432137) (lf 1007667) (lf 123155772080156)))) (node (node (node (node (lf 106662426886276) (lf 11274616867) (lf 106662426886276) (lf 106662426886276)) (lf 15906218125) (lf 8043744303020015894674) (lf 7852433461)) (node (node (lf 918828891648401540) (lf 136353669906516) (lf 918828891648401540) (lf 918828891648401540)) (lf 16845889723) (lf 53332555817045) (lf 3227907)) (node (lf 47830836387863) (lf 13490495621) (lf 12986944728738600452128) (lf 3293515)) (node (lf 53328528744465) (lf 7315496973) (lf 1007723) (lf 3408255))) (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (lf 26941055115281) (lf 12617996332616565440534) (lf 7986798679)) (node (node (lf 82209907429036952849072140) (lf 138553901154406) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685058205) (lf 123709890977949) (lf 3211543)) (node (lf 14496768136) (lf 118210990497927) (lf 1099008067021586628) (lf 3359067)) (node (lf 12148056197) (lf 5302181903) (lf 7449927727) (lf 15771762704))) (node (node (node (lf 22541666230281) (lf 136351522422836) (lf 22541666230281) (lf 22541666230281)) (lf 11289668610479358230546) (lf 123709622509721) (lf 1135045110511911098)) (node (lf 945853788618653843) (lf 1564847) (lf 9298167940976408625308) (lf 3375401)) (node (lf 85837127537679366701088780) (lf 12101532530700077006856) (lf 128108608413863) (lf 3408231)) (node (lf 92919941079177) (lf 53331750412361) (lf 1153052362329948336) (lf 15771828248))) (node (node (node (lf 110512261177481) (lf 16644595832) (lf 110512261177481) (lf 110512261177481)) (lf 12752142502) (lf 9150593986187843240088) (lf 1720442135784439870)) (node (lf 117108257235091) (lf 581699) (lf 123710025162959) (lf 3178813)) (node (lf 86441664369572614550798358) (lf 1679555) (lf 15638257865) (lf 3408249)) (node (lf 1925293) (lf 15101206729) (lf 2056437) (lf 136349911810076)))) (node (node (node (node (lf 2483200005) (lf 14227767331) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 12544308438262509879316) (lf 16712114357)) (node (node (lf 43432789811215) (lf 14362173526) (lf 43432789811215) (lf 43432789811215)) (lf 1548349) (lf 51133398294557) (lf 3318163)) (node (lf 10256524826167014998022) (lf 1630279) (lf 123709890961617) (lf 3342673)) (node (lf 417827) (lf 14832738501) (lf 2056427) (lf 83572547584016))) (node (node (node (lf 2617434119) (lf 15771959336) (lf 2617434119) (lf 2617434119)) (lf 11879702673) (lf 122610110881991) (lf 140754200461544)) (node (node (lf 97316511015049) (lf 16913358972) (lf 97316511015049) (lf 97316511015049)) (lf 16980091037) (lf 139103322218709) (lf 3326231)) (node (lf 32437673631771) (lf 127008023044231) (lf 1099008066618687652) (lf 3277149)) (node (lf 11745435815) (lf 14027448519) (lf 16040714415) (lf 86871619387416))) (node (node (node (lf 92918464454791) (lf 14227767363) (lf 92918464454791) (lf 92918464454791)) (lf 1532083) (lf 123709622493385) (lf 14020088513050675216444)) (node (lf 46732801122323) (lf 12819341489) (lf 53332690001999) (lf 3244331)) (node (lf 846763051944411276) (lf 114912455614601) (lf 1071984270166769830) (lf 3309933)) (node (lf 128104447402121) (lf 53331750363153) (lf 1007733) (lf 10469269532))) (node (node (node (lf 7379454313395251101828) (lf 117661166649416) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12752142502) (lf 1794139) (lf 17249050873)) (node (lf 99516339658901) (lf 1630403) (lf 1008928926708973774) (lf 3350935)) (node (lf 104464276209806) (lf 1794255) (lf 1908905) (lf 3506553)) (node (lf 128655344124076) (lf 1728595) (lf 2056419) (lf 98966650126366)))) (node (node (node (node (lf 11074084997) (lf 1925155) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 9003002018649834406084) (lf 2007253)) (node (node (lf 113810124972175) (lf 126458870415456) (lf 113810124972175) (lf 113810124972175)) (lf 68723570810909) (lf 68725987057741) (lf 3449251)) (node (lf 18143619768329) (lf 47833655336967) (lf 1153045214564942040) (lf 3490133)) (node (lf 99517413531813) (lf 14832738445) (lf 1941709) (lf 92368640737296))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 11879686313) (lf 122060287959238) (lf 2056315)) (node (lf 936845489248256140) (lf 139100905906333) (lf 121510330736797) (lf 3522845)) (node (lf 120407194837147) (lf 1646665) (lf 61029808365639) (lf 3440993)) (node (lf 11745419399) (lf 14966972615) (lf 16040730801) (lf 10201096216))) (node (node (node (lf 84122371432581) (lf 15033172035) (lf 84122371432581) (lf 84122371432581)) (lf 4094074901) (lf 119311307448473) (lf 9445872513900345131228)) (node (lf 46730922074117) (lf 12752224432) (lf 6510338079) (lf 3211569)) (node (lf 990895282651824268) (lf 119310502109321) (lf 66527500754985) (lf 3309935)) (node (lf 1044931881915957412) (lf 14027448521) (lf 974947) (lf 13087506460))) (node (node (node (lf 42333143965709) (lf 15772221512) (lf 42333143965709) (lf 42333143965709)) (lf 8120508441) (lf 16846135515) (lf 2105597)) (node (lf 117110136316053) (lf 46734412161093) (lf 1004422578034032798) (lf 3227975)) (node (lf 122058542669966) (lf 1053962173398220994) (lf 16712016073) (lf 3375485)) (node (lf 11879686309) (lf 6107619411) (lf 1728691) (lf 116558836432926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a45dc31d0859 0x9b245ec05500be 0x9c2132c2650bea 0x1904337426d84a2) (w 0x23061fc8430917f 0x230e102820702ad 0x231632985e50825 0x231e2f085e50cdd)) (q (w 0x232602d8067001d 0x10be21a85e1085d 0x199221ac39b011d 0x10ba2f7c6690bde) (w 0xabc134466589b6 0x232e3c687228cd3 0x1cf4466c7830f01 0x1434468c653119f))) (q (q (w 0x14cc2f8853891a7 0x14e60e982de8a67 0x108246ac5fd0aa5 0x105a210c4290be6) (w 0x3ec007442987f2 0x1e343c548d781da 0x19bc46dc77f11b3 0x190431684e90cae)) (q (w 0x13bc193843e91bb 0x414186842491bf 0x19960878664820b 0x22e2470c59d10a1) (w 0x229a471c6170c3a 0xb4c0fb48e58d0a 0x11a443a42cd859a 0x117c44742d388c2)))) (q (q (q (w 0x210a169c2d31102 0x1db2473c84108be 0x1c62474c78b0f1a 0x1c22475c7230f1a) (w 0x116c41848ed8efa 0x1e3439d48ef905a 0x14443c5c78b11e3 0x10b4475841891e7)) (q (w 0x17b247ac3f90c0e 0x221a3b2c6a50eca 0x21d247bc87908be 0x23de47b846508b6) (w 0x1cf438dc7830e35 0x23ee2ce852e91f3 0x10b4478c8f10e45 0x23fe0dd855491fb))) (q (q (w 0x1d0c3a04901865a 0x240e196843c8e83 0x1c72482c6110c71 0x179433549078ee6) (w 0x107a485c42d1213 0xcbc21f490d860a 0x23d631488f4921f 0x1dfa488c64d0529)) (q (w 0x1abc08b49138f1a 0x15fe2bf863c8d5f 0x24563ed80ff0fc5 0x108248bc23b03ed) (w 0x11943f34305860a 0x3fc41249198fc2 0x1844428491b905a 0x161431d491d8c2e))))) (q (q (q (q (w 0x24862ce85ee923f 0x223a34bc6970d69 0x210a35ac6110c36 0x2122491c61d0c36) (w 0x1c3a492c8451206 0x7a41b586d90e72 0x24a60dc8272924f 0xece1d783b31215)) (q (w 0x105620a85db0835 0x106e0f4869b0db5 0xb4436dc1b904e9 0x24ae07581269217) (w 0x1ac2496c25904e1 0x3e442146b18ed6 0x9a248ac91501ee 0x24c6311892f84a2))) (q (q (w 0x7da35bc69b0d6d 0x1e0c371493383fe 0x24d6437800e8dc7 0x130e26185a30bdd) (w 0x168e22984691135 0x168c440845510ed 0xaf615e82688b47 0x1c7a49bc1b704e9)) (q (w 0x126c3e949398e86 0x24f63b987709277 0xdfa49fc71b0edd 0x1d324a0c4b5095a) (w 0x17fc13949438f1a 0x1b6636c81e8928b 0xdfa4a3c3c10b71 0x14941df847b072e)))) (q (q (q (w 0x50424549498a46 0x24fc31a448b881a 0x253612382e69297 0x3a4a7c0f70261) (w 0x187415e47fb8ff6 0x91c0f142bd84a2 0xba24a9c58312a3 0x1dcc3c24955856e)) (q (w 0x2566251865692af 0xc124adc6150c75 0xc2c2124305897e 0x257e036812892bb) (w 0x195a4b0c06d025d 0x236c32a49638bba 0xe441ca852e91b7 0x2596188841e872b))) (q (q (w 0xb7a4b3c6130c75 0x4c24b4c221043a 0x3ac464496b81ea 0x13da4b6c12f0256) (w 0xc2c29a44f7890e 0x185422e863a92df 0xdac476875892e3 0x1dcc39348ed8b62)) (q (w 0x1c0a4bac79112e7 0x14441a6873f0ee6 0x1b5c3b5868e92ef 0x234428449798002) (w 0x1a743c0865691a3 0x25ee46786568d3b 0x1364216497d8a26 0x14ba4c0c62d12ff)))))) (q (q (q (q (q (w 0xafc0fb45a78b4e 0x69c29842ab8556 0x260e3c5866e857f 0x142234cc69b0d31) (w 0x1dfa34dc7930e82 0x1d0c39549859196 0x1a2c37d8302930f 0x262e12b81f69313)) (q (w 0x1ef24c6c6410ca5 0x39420b498f84da 0x18da4c8c60f093a 0x264e30986830a9e) (w 0x14d24cac6170c6d 0x190432b499785fa 0x266e46785129333 0x14324cec2cb05c5))) (q (q (w 0x23e428648fd91fa 0x1a7c3c28652933f 0x143238ec4170e3a 0x23c428649a192f6) (w 0x26963a187049347 0x1f6a35ec6a30d79 0x241c3c249a781b6 0x195c2f284169353)) (q (w 0x1a7c35087850e3e 0x234fc6e50dce 0x1a7a347c6910d1e 0x184c29746918c16) (w 0x105c475897e8d3f 0xb82350c3f90c5a 0x1722372c221043a 0x4f40bd471f87ea)))) (q (q (q (w 0x26b620d87609357 0x166a4d7c38d0ca5 0xdac383868b0eaa 0x7044c582709363) (w 0x26d612882669367 0x19b2368c6a30da1 0x1a8c37449b78586 0x1ba64bc81e88d47)) (q (w 0x7a24bcc1ab1369 0x178438e46d78dae 0x194a38ec60b0bba 0x1c643bf84170bca) (w 0x1c2c1b549b98c16 0x26ee15181f68e17 0x18da4dec20504d1 0x269a4dfc6110cee))) (q (q (w 0x16a433349a781c2 0x270e2d485309383 0x1aea4e2c5e70cdd 0x1a2400046bb8e36) (w 0xb4416f468b8d16 0x272624e8416938f 0x1a2600089890d11 0x26024c4c49d0a19)) (q (w 0x9b2352c6a50e46 0x1aec20b49cb8586 0x2736168826c8d77 0x268e26c89a31301) (w 0x1a3a4e7c3f91301 0xc4c29a49d18022 0x2756223863a93a7 0x56a4ebc5f504e1))))) (q (q (q (q (w 0x21c05f49d98276 0x277612080be93b7 0x277e21788f10a21 0xda24f0c3130841) (w 0xc2c20f49e38616 0x279e26c882e93cb 0x27a620382590c01 0x964078813b019d)) (q (w 0x7c0d849eb880e 0x27be341863693db 0x103c30049f18c26 0x256e230895a93e7) (w 0xd324fac13b02ed 0x1a4413049f7808e 0xa7c0c189a093f3 0x6644d649fb8c1a))) (q (q (w 0xe9c10d85ed0b62 0x16240fe829b04ba 0x195c284866b117e 0x1cec3c887690ca6) (w 0x1e343b987430efe 0x1a8439187270e56 0x183431683f9139e 0x10ea12ec49b0c82)) (q (w 0xa4430046a18806 0x136412e42918526 0xa4e1e9850884bb 0x28a395c047024d) (w 0x1c409847698446 0x26ee15689ba935b 0x26824fec1af04d5 0x100c21249ff831a)))) (q (q (q (w 0x280e4d486569403 0xa7c07284a90852 0x18544ea4a058c1a 0x281e11180a493ab) (w 0x184c23185790c75 0x28262b9863688c7 0x25e40fb4a0b8d0a 0x13a42174a0d9376)) (q (w 0x9441394a0f863a 0x284e3098a0a9423 0x18e250ac4a90851 0x113431c4a178c2e) (w 0x286e0d582cc9433 0x9ba50eca03082d 0x12a420b4a1f84a2 0x4dc09c89269443))) (q (q (w 0x28960d581f69447 0x22cc513c2cb059e 0x9e44278623136a 0x28444274a2984fe) (w 0x28ae13f82791426 0x18e2516c7730f21 0x28be342861508b2 0x14a42aa41098212)) (q (w 0x28ce2fa826e9463 0x28d642286851431 0x884506c2cb1419 0x286444c8a3784da) (w 0x9e43098a350d0a 0x8841384a359456 0x102427684389473 0x28f6205843c9477))))))) (q (q (q (q (q (q (w 0x28de42788b3146d 0x15362e7854d0ba5 0x28d44278621146d 0x28d6515827f04f2) (w 0x1c9c3b98791117d 0x223c51fc8c1146f 0x290631688e30c46 0x213c11089bb1451)) (q (w 0x28a613f88b304f2 0x1e4434088bf1171 0x2304393877305d2 0x26d40ff8a29111e) (w 0x43c31684e91482 0xb2c4dd880b03ee 0x22cc161822105a2 0x1c9e13f8279109e))) (q (q (w 0x28a646088eb082d 0x9e4427872704d9 0x1c9e51a8a2b04fe 0x26ea51cc2511471) (w 0x712520c2b1116e 0x26540e38a390ace 0xdf44f94a398d0a 0x6ac29581f70b2e)) (q (w 0x11644ca8251136a 0x14ae34286170c72 0x165c1be859513e5 0x9b4165852b1376) (w 0x28e4004800b037e 0x185c128863908b2 0x105a295c6850856 0x1c8c254878d0e32)))) (q (q (q (w 0x10c43ed8723934e 0x7dc08784e90566 0xb4416583f90fee 0x185448e82711086) (w 0x18bc50585f50c06 0x9e442681c31092 0xfe439188c093e7 0x1f6c30186151086)) (q (w 0x28e62b386368e47 0x290e15282b303ed 0x71434286131471 0x27ce29589f3038e) (w 0x27cc10e822105cd 0x1a1417149f38d0a 0x57c2578146948b 0x80e174820302ae))) (q (q (w 0x247410184e90e45 0x1fdc0fb810f1416 0x42452282d10596 0x71431780090006) (w 0x213408c81c71092 0x42634286e504f2 0x185448e8a3f1085 0x43c2748a390c5a)) (q (w 0x1a1416182d10fee 0x1aee35d81228407 0x27cc084820305c5 0x42613c86850a56) (w 0x2652101c9130e99 0x424393452b8ace 0x2892084ca2b146a 0x11413947238596))))) (q (q (q (q (w 0x1d36167826c8e4f 0x57a391c72304d9 0x16bc4934913840e 0x17a42a449958b5a) (w 0x282e309863893e7 0x712515c5290aa5 0x28e61388a358442 0x4ba51fc5ff128a)) (q (w 0x1c9c51a4a45807a 0x28d621e827304e2 0x9c41108a450389 0xb3c5214a4784e6) (w 0x2672524c2e705d2 0x90c11c81f71486 0x1d344dd499d9492 0x9d2526c9b51497))) (q (q (w 0x12a432b4a4f843a 0x19664d4865894a3 0xb32516ca2d0ea1 0x294e17182e90486) (w 0x148a3a9c7630ea5 0x25aa3b1c3e109de 0x12a446e496b80ce 0x1ba252bc29f14ab)) (q (w 0x4dc09a8093012a 0x24e0c0816f02e6 0x1ba634284671415 0x282e2d583170ab1) (w 0x2966097801d0255 0xb9a52dc56712cd 0x90c0fb4a5d843a 0xb8c17482cb059e)))) (q (q (q (w 0x292411c8a4294bf 0x195c4ab877094c3 0x181432087718c6a 0x1ef43e78a4a92af) (w 0x1db2531c7d104f6 0x18d42178a659196 0x12a44ab4a67863a 0x23a431a4a698c4a)) (q (w 0xb3c13d898e91d3 0x18d45328430931f 0xb2c0fb4a6587f2 0xa5609e829494d7) (w 0x29b631288e9117d 0xb2c0fb862112f1 0x9ec3de898f0f9e 0x29be22186a0931f))) (q (q (w 0x10fc0668727001d 0x298c4c74a718876 0x7c132498f8fa2 0x16ac2a84a63803a) (w 0x29d609e815a94e7 0x9ec3de898f04d9 0x42650981090fa2 0x24fe31a893f082d)) (q (w 0x263e2b1855f10f5 0x283611088b31419 0x22da53bc59d0cc1 0x7dc2cb85910cc2) (w 0x29044da82e903fe 0xf4227812e94f3 0x21ac30088d7081e 0x103e2cb837d0b2a)))))) (q (q (q (q (q (w 0x3b407f81ff03ee 0x94449789b505d2 0x223452a889894f7 0x235a52ac45b089e) (w 0x2954095812f007a 0x26ec43587ed1012 0x181453d8297055e 0x3b420748d794f2)) (q (w 0xfe444a440f81fe 0x103c5124a559112 0x235c16c892f136a 0x283412882d10596) (w 0x284413682c30442 0x235e10f8932881f 0x2882499c03f0aa9 0x18a45324a0d9296))) (q (q (w 0x299607f8424944b 0x289253cc6071449 0x17f41354a2589d2 0x100c5324a7b8be2) (w 0x1a640004a7d8c46 0x54c03e8a228d33 0x26ea03ec18102a2 0x29741374a238472)) (q (w 0x284c2074a5d859e 0xb3c4dd440f8c42 0x27f253fc2e905ce 0x13a43ff49fd8c42) (w 0x2a0e46e880a9503 0x7da542c1af04c9 0xaec1548a878e9a 0xaee3268a868553)))) (q (q (q (w 0x2832543c03d04e5 0x9aa506c60707f2 0xb0c13a49bd937a 0x18a45064a898366) (w 0x2a2e07d89fc941b 0x9d4546c22302fd 0xaa413442d585aa 0xfbc2b783668553)) (q (w 0xf402080ba951f 0x103e20781089523 0x28523a8c7730ea1 0x293c1734a158c0a) (w 0xa9c0fb8a4f859e 0x21343408a93856a 0x1f6a54ac40f04f6 0xa5c4268a6914c2))) (q (q (w 0x167c183852e952f 0x1494291847b099a 0x11941f7852912da 0x158c2af88411092) (w 0x103c13d883f0ab6 0x25b612b8270899b 0x2a5442884cd152d 0x1a1c208827b081e)) (q (w 0x29b4268851e899b 0x9d44ab82c3091a 0x2964077800f007a 0x18a441f812b025e) (w 0x2a66421845b0c0a 0xc2c10289ed06d1 0x21241f7852912de 0x156c2b1855f1082))))) (q (q (q (q (w 0xf400749ed838e 0x296413a80ef1537 0x2a6254ec12b025e 0xb6454e4a99852e) (w 0x210c22d89ed1532 0x2a54428883f099a 0x7da266c27b081e 0x29ca4f6c2b5054e)) (q (w 0x1344216866b062e 0x1e0c29187250f1e 0x21243c0846507de 0x158c2af86571082) (w 0x190454b84a90ab6 0x290c3ed89ed10a2 0x103c13d884d14ba 0x17d42f88629052e))) (q (q (w 0x17c61fc84cd0c06 0x17d42f882d904e1 0x187c42145f1899a 0x103c13d84cd0be2) (w 0x10f401f800e899b 0x2fa2f8c5ff04b2 0x14ec492807707d6 0x21340fb81c50416)) (q (w 0x3c06682cf007a 0xb5c01e837f140e 0x13c427684ef0596 0x17c4538827104e6) (w 0x113c095812f14b2 0x20fc0e384cd108a 0x1336207827b109a 0x29b23c0c6190cc1)))) (q (q (q (w 0x213452f49258c0a 0x1336266840f04f6 0x29760978a591535 0x2772266c6870999) (w 0xcb403b808b07d6 0x28f40e2837f140e 0xf427684ef03ee 0xb4416582cf14ba)) (q (w 0x17c4138827314e2 0x113c095812f14b2 0x183c0728a208be3 0x7ac0f882c093bb) (w 0xb2c10681f683e3 0x1542536c2e70b9e 0xb445414a718a52 0x42c12c82710586))) (q (q (w 0x1fbc14b84110952 0x27b445c860d1486 0x4ac42788b3149e 0x6741304a7394b2) (w 0x1d0c36086e70126 0x24e38187050ee6 0x14c418e85651159 0x107c1e682fd0692)) (q (w 0x29b21a4c8810a4a 0x1b061f08523078a 0x1fc0b382871329 0x9840e480b30162) (w 0x1bb43c886e70cea 0x24c3b987430d52 0xd2445687030e0a 0x11dc298855b0aca)))))))) (q (q (q (q (q (q (q (w 0x147c29284ff079a 0x21bc45886c11282 0x18b4215882110da 0x22e4320860d052e) (w 0x202c0c084e913da 0x213c4598a430fde 0x7e4102820d081e 0x92c2fa85fd03ee)) (q (w 0xb0c16882cb05ae 0x9d413989450f62 0x3bc52e88bd1192 0x3440238a73111e) (w 0x293c437812b025e 0x24e266840f1166 0x24c22d8a05111d 0x27b43f788b90c82))) (q (q (w 0x213c52788b31486 0x28a2049c4cd081e 0x183452b40b387f2 0x22cc0498a5e82cf) (w 0x16ac2ac4093899a 0x24e34380928393 0x9d21a4c0210849 0x1904502440f85a2)) (q (w 0x24c2f8889a8ceb 0x13340e388b310de 0x133637c86c28127 0x4aa2f8c8db117d) (w 0x1ba404946a981a2 0x1b063098a188127 0x1b0e3de827f109d 0x1b9e13d82790fa1)))) (q (q (q (w 0x24c08446c38d86 0x4261988a8e8127 0x1bb653f8a2314bd 0x10d2381c4e9117d) (w 0x1045034435804e 0x1dce02087688e0b 0x16e2327c5970c9d 0xbdc19e45b98b26)) (q (w 0xcee17b833a867b 0xc5219cc2f70671 0x112c46f431585ea 0x22f62c9894690df) (w 0x29f2464c6171369 0x3dc33448db8892 0x166e2c4859a8cd3 0x93a0dac1950369))) (q (q (w 0xbb4181424f832e 0xc9617783248607 0x149a2d8c58b0b61 0x187c4b745278b1a) (w 0x250630c89c291bf 0x29924a3c61f13a5 0x18bc45d496f8c46 0x270e0878a0e9177)) (q (w 0x255a4e9c60b1441 0x18b438149578c4a 0x252617a89488e07 0xeca503c6071449) (w 0x128c4fd43b389ca 0x283e3178a6693f7 0x24cac58b1329 0x1a3400046958d2a))))) (q (q (q (q (w 0x634980008d1b 0x7a2349c6d303d1 0x1b8412741e98daa 0xa1e3758286849f) (w 0xdaa369c70706d5 0x1c341b546d58e12 0x1bae387836a8dc3 0xed21b5c71106d5)) (q (w 0x1cbc23c43b58e26 0x1c2639884788e0f 0x11e2386c73508f1 0x1d1c29344798e66) (w 0x1c463a585268e1f 0x17b2293c7490a4d 0x1e3414345ed8ece 0xed63c683b4850f))) (q (q (w 0x1c22383c78d0e0d 0x1e0c2f647098f06 0x1c363a1870c8bdb 0x1aaa35fc6f90d7d) (w 0x1dec34946ab8df2 0x1b4e3bd86d28d27 0x7a2346c77d0d19 0x1df436a41e98efa)) (q (w 0x1b263b586c88dab 0x1c3a37cc76b0dfd 0x1d7400046ff8ed6 0x1b863ae86e08003) (w 0x1baa34ac7390d29 0x1bdc36646eb8e72 0x1bde435800e8d9b 0x3a1bac375001d)))) (q (q (q (w 0xbd400742f985f2 0x1c3e409800e85eb 0x3a389c869001d 0xbdc00742eb85d6) (w 0xbee17d800e85ef 0x3a1b7c36f001d 0x20a4007437b86f6 0x1cc642a800e8e5f)) (q (w 0x3a399c859001d 0x2174007473590e6 0x1d0e432800e8e73 0x3a3a3c7c1001d) (w 0x20fc007474990c2 0x1d763d1800e8e97 0xdfa007c7df001d 0x1c1bf400d801a))) (q (q (w 0x2e005837e800f 0x149a1bfc1990e21 0x66437f45278332 0x1c464d982748dff) (w 0x283a1d9c62d0765 0x16c08447678aba 0xfbc2ba89e28213 0x2c00689348ed7)) (q (w 0xda23bdc8b3000e 0x1df62ba83ef061e 0x1e0e0d3825504d5 0x1e3607780fd0e5d) (w 0x1e8e1f7858306cd 0x1f06420831d1091 0x10bc200831f0d1d 0x18a446047df8862)))))) (q (q (q (q (q (w 0x25140dc82f89027 0x14761f0851c9053 0x29aa41fc1bb0aa5 0xba417182370482) (w 0x216616782e690ab 0x99a42ec2fd084d 0x8dc0fb48618052 0xb0c16f42378482)) (q (w 0x22cc11b87b090cb 0x21ae3c5850c90d3 0x104a439c2d104e1 0x135428649b3891e) (w 0x105a507c48f13c7 0x1cec38d88d9118e 0x278a50cc50d0e7a 0x90404844938926))) (q (q (w 0xe6c04849e38736 0x243625e890c9443 0x288e27a84f30ef5 0x30a512c0830185) (w 0x2ea031c08300c6 0xb143374083810e 0x1e54266816e9453 0x295e24d851282df)) (q (w 0x16242c786551169 0x299637782a094bb 0x299e08184450845 0x104a082c6230209) (w 0x19ca535c2f105da 0x1d5a10ac215042e 0x1b4c38a42178dd6 0x10e2536c3d90e2b)))) (q (q (q (w 0x111421d4a73865a 0xe42a44a7d8806 0xac415787f094ff 0x1874158892e9507) (w 0x29fe01b8a7e951f 0x2a5630e82b11369 0x2a5e2c7858b0cd5 0x109a54cc32d0aa1)) (q (w 0xfc41b14a9b8806 0x14441d3866a953b 0x100c5334a9f89ba 0xb417a4a678c46) (w 0x2a8e26f89249543 0x19ba552c9a50eed 0x1d4c3ba4aa78586 0x26de2d589b68eeb))) (q (q (w 0xf8c2d983330795 0xbda1e5c4f5013e 0xe1c4624aa9801a 0x1d842d848c58706) (w 0x16d40e085528ec3 0x1c00587389557 0xb82556c899001a 0xb441704aaf859e)) (q (w 0x2ace197843c9563 0x104a55ac4030879 0x17743384ab787f6 0x19c646c85dd8ce6) (w 0x24ba339ca2d0bb9 0x2ae631182af0206 0x29ce222840314e5 0x2aee2b7832d06cd))))) (q (q (q (q (w 0x2af61ef83e70ef5 0x22fa55fc64d0cc1 0x137c406486b90d6 0x2b0e20584409583) (w 0x137c562c6411341 0x2a860058aa0958f 0x2b2626e84d50dd5 0x2b2e26e84d50e15)) (q (w 0x1cea4d9c3fb1365 0x111c21146718ce2 0x126c2864acd8806 0x90c11c81f6959f) (w 0x11042fd855495a3 0x2b5619b843c95a7 0x2aa6193832f1551 0xd82184c30906d1))) (q (q (w 0x10921b3c3670042 0x23e420b40f381e6 0x21841344ad78a1a 0x2b663a0850c90c3) (w 0x19aa56dc40b05f1 0x19aa56ec50d0f16 0x29ac42b4adf8c82 0xe9c1d1854295c3)) (q (w 0x30400d80be95c7 0x17842f2877095cb 0x1dc649e86348bc3 0x1322573c28f0c9d) (w 0x1dda264c4cf06e2 0x2ba628684cf8e82 0x14422bfc45d0afd 0x148a575c18f07ae)))) (q (q (q (w 0x8940514aed87ba 0x2412577c17b02f2 0xefc19e46798cf2 0x2bc630a8424920b) (w 0x1cba579c3f9127d 0x4bc0768af580b6 0x15a45234af78256 0x19842fb85f90a62)) (q (w 0x7dc17485a903fe 0x186416782cb13da 0x291e23288370d02 0x4ac09780eb15e9) (w 0xcb451e4af592d6 0x59c4178a3515f3 0x1e3412c80cd105a 0x4ac097805b0e5e))) (q (q (w 0xb0c57a87d914b2 0x19c07d813082cf 0x20ec0b3882515ee 0x59e3fa8465148e) (w 0x4bc02d892d0e5d 0x59e0b3846514b2 0x1da2523ca9305c5 0x5dc13a817b078e)) (q (w 0x1b439780c905a2 0x2964095812f00b6 0x28d20b3c46502ce 0x157431a47699206) (w 0x2bde01e872e95eb 0x1e32523c2d1148d 0x4ac097843d007e 0x2a4c52f4afb8806))))))) (q (q (q (q (q (q (w 0x2bf641b86811527 0x24e431a878712c5 0x23724b1c71b0ede 0x1a1431e48dd891a) (w 0x1fd2580c46715ff 0x9d416182d10e06 0x298653087d89607 0x2c163768825140a)) (q (w 0x20ec3208687106e 0x1a1c41b8a5f15fa 0x2c1452f4b07905e 0x20bc3438641106e) (w 0x1404097844f11de 0x2982582cafd1076 0x298641b829714d2 0x298653082d105c5))) (q (q (w 0x5fc01d80b700ed 0x286c16f40b785b6 0x20dc5318265016e 0x6c01d872e816f) (w 0x57c0ad813b02fe 0x209450287d905a2 0x88c13a40b7816e 0x29a40bf87d91486)) (q (w 0x145405b829705b2 0x49441c8a610a32 0x1904582883708ce 0x2de0b38afd1076) (w 0x3ac397803d081d 0x2bf441d8a0d0fb2 0x4ac0688a59160a 0x1ba441c40b7816e)))) (q (q (q (w 0x1cba05bc0b70a2b 0x7e412c86d713a2 0xc74419871104e2 0x232c13a842d007a) (w 0x44c16182c7058a 0x281c492876d022a 0x209c40788370c6a 0xfe4316860b106a)) (q (w 0x2dc3fa851509d2 0x20ac57e883b160a 0xfc19d40b782ce 0x145621d843d09de) (w 0x2dc41786850d81 0x9d412c8af68a33 0xb0c360ca5904e2 0x1b024e8c44f124a))) (q (q (w 0x2c14502c2c3089e 0x1d5427186d29437 0xbfc529859b0fea 0x194c1a7829703fa) (w 0x148c24683cd12ae 0x209c41b86870a3e 0x1dbc4668641106a 0x189431a8777134a)) (q (w 0x19b41d884d10c16 0x1db446c89d11436 0x146441c86250c6a 0x20ac05b882f089e) (w 0x182c582804702ce 0x2de57e883b0c82 0x154401f8a5900ed 0xa5c34e43b18a52))))) (q (q (q (q (w 0x16fc33682e90f1e 0xfcc1d886410b56 0x147c2918a05091a 0x1da1d8c44f0d0e) (w 0xfcc1f4800b000e 0x146601e893289c7 0x84003859f0a65 0x167c2e945bf803e)) (q (w 0x1cbc124800d1267 0x138c28c85bf00ee 0x113c3b183b109da 0x2c1c2948687106e) (w 0x20e4319855d1066 0x20ac05b855b1602 0x20ec3058b0502ce 0xf458140b795fa))) (q (q (w 0x1db446c812b0f1a 0xec631286050c6a 0x14a428c878d0255 0xec42ad855d1066) (w 0x20ec0b3882b105e 0x23bc4168b0515fa 0x2bec41c8501016e 0x140405b88ef105a)) (q (w 0x2de05b882d145e 0x59e3c68a87025d 0x236441981c90bb9 0x14444bb873b063a) (w 0xb0c0c683d709b2 0xfc41582750f3e 0x11c02d803d00aa 0x59c417812f0bfa)))) (q (q (q (w 0x1e3405b883115f6 0x156c0b3c0f90fb2 0x20cc29485188393 0x256c41c43b18aba) (w 0x16c41581670762 0x4ac3c681c9025e 0x726467850e82cf 0x138e28688f10861)) (q (w 0x9c2287c67b0c71 0x19044fd45bf8bfe 0x1a743c7478d89be 0x128c14f88bf0c82) (w 0x23be2678634919f 0x2a4a360c6c1025d 0x184428749d18cfe 0x268412f8a188a1f))) (q (q (w 0x27ee320849b0c1e 0x1e7c02a80eb0e5d 0x61c097812b14b2 0x20b43c689fb0fb2) (w 0x1fd426f82c302ce 0x1b0405b883105a2 0x1b0641b89d082cf 0x18ea0b3c1671076)) (q (w 0x15e44b349fb8ae6 0x286e4a2843c940b 0x1c6432b825f082d 0x16c17c4a2f8efe) (w 0x209407b812a94a7 0xefc19d4a6182ce 0x2a4e02a812e94c7 0x4ac07d80ed0e5d)))))) (q (q (q (q (q (w 0x6343cf8a9315ef 0x20ac2ae88329527 0x2bf6076812a95f7 0x24f431a855b0761) (w 0x20ac1eb85130e7e 0x4b402a805b0f3e 0x28621d8c6250c0e 0xec406886071396)) (q (w 0xec624e8a9315ee 0x10fc549c03f025d 0x2bdc1d884d113ce 0x209453087d9105a) (w 0xec605b883102ce 0x27ea530c0d1125d 0x20941d888390c2e 0x3fc49743b182ce))) (q (q (w 0xec407f812a93f7 0x27f20b3c167104a 0xaf43ec43b184a2 0x20b424d849d1076) (w 0x2dc418816708be 0x2bde02d8126857b 0x1f6232dc99b0cb5 0x24bc334829713fe)) (q (w 0x1e7c3108a8f1076 0x20ec4f3806d0c82 0x1cbc12a8a8f024e 0x117c416860715ee) (w 0x59c234883908a6 0xaf41d880b71062 0x3044f180bc84ab 0x1e7c3fa83630132)))) (q (q (q (w 0xc5c0c68183079a 0x1f64216850d0a12 0x232c39e89e7017b 0x105c2ad87190e36) (w 0x1f64397849d15e6 0x49407d80f701da 0x2dc418825501a2 0x117c41683f90c0e)) (q (w 0x20e4229882f0c52 0x20c212ac16708d2 0x1fd215ec45313ce 0x32c3ec818310e6) (w 0xb7a1d8c72f01d6 0x5dc521813d15a2 0xb4413a8041037e 0x924060499b906e))) (q (q (w 0x2c0604380c293c7 0x9d416581f7046e 0x1e7c4f180410136 0x2f44cd87f5030e) (w 0xf341b1802b0762 0x10b42868509062e 0x1c6438d88cb0e7a 0x49457984170ab6)) (q (w 0xfe4303883701a2 0x20bc314845f105a 0x26e234883908a6 0x177437e83ad0649) (w 0x1cec07388d90d1a 0x138c2868a190072 0xb443fa81871346 0x203c29d82710586))))) (q (q (q (q (w 0x28e205ec3f9104e 0x18d21d8c72f04b2 0x236449e85dd0a7a 0x143447e873b0e7e) (w 0xb0c16887f5030e 0x2f441983b104ea 0x31412c806d0f3e 0x181c19f872f024e)) (q (w 0x2bdc412862907f2 0x20e4229882f0136 0x2f622f882d08d2 0x26c05e8067024d) (w 0x20ea04dc831057a 0x95404d849b13a2 0x20c441b845f105a 0xb7a04dc167016e))) (q (q (w 0x137c3fa40bd8482 0x18d4267850884ab 0x263215ec62909b6 0x159c294852f0b32) (w 0x22ec17e88330c26 0x1c6c46688cb0826 0x126c284873d0e76 0x233a1d8c3f90c16)) (q (w 0xb9c41287d90586 0x1e7c12486ed1492 0x182c1d8899b87ae 0xec63168683106e) (w 0xec441d86111411 0x1a0c417882d13ce 0x26621d8c45508c2 0x128c284873d119a)))) (q (q (q (w 0x297c14b899d0fb2 0x1b0441d8605106e 0x18144cd83b11072 0x18a441b86c11076) (w 0x20ac1d88839105e 0x2dc41881670136 0x278e31182689337 0x246e412891b1261)) (q (w 0x104416182d9119e 0x16ac10685cc9263 0x2364419866b0e22 0x255c3bf855b0aba) (w 0x24c416f82970cae 0x190430288370946 0x9241e6867f1076 0x1cba498c3d70f3e))) (q (q (w 0x9d413881bf04b2 0x28e641b82df1486 0x2b9c30f852913d1 0x33c2ae81411066) (w 0x1cbc492840704b2 0x17c51c80550586 0x24c43ec80f9024e 0x20e41eb879f0492)) (q (w 0x24c633f883b0762 0x1424298848d1225 0x1d0430f85290b42 0x156c2ae87931066) (w 0xb6449288bf03ee 0x20dc16182cf0596 0xb7a489c67f1076 0x2b9e1218a398566))))))))) (q (q (q (q (q (q (q (q (w 0x1c4257bc8d504dd 0x27da573cae7106e 0x18d43bb8127134a 0x2b9c419855d063a) (w 0x20ec30280f91226 0x20e431489310cfe 0xa7c48d49138762 0x1cf44668657052e)) (q (w 0x244c3ec84a30a12 0x20ec30286411262 0x20bc314899b0cfe 0xec423584111072) (w 0x20c40b3809b1056 0x27cc45d482f816e 0x232c4a181b31227 0x18d4161876d04ea))) (q (q (w 0x15743148605124a 0x2adc10b491b863a 0xe1c1e783450b36 0x23343a086530a12) (w 0x1e3c3c981f90e36 0xb2c49288bf03ee 0x126c30382c3059e 0x6b429842178c82)) (q (w 0x1c440e185a10e5e 0x20dc2ad855d1066 0xa5c16f483384ea 0x20ce568883312ae) (w 0x17d42fe825704b2 0x20ec24d821704e2 0x20d441388370d82 0xec441c8449105a)))) (q (q (q (w 0xec441c882f0c4a 0x20c40b3809b1056 0xa5c4ab4217816e 0x96424d88328d83) (w 0x20ec2fa85fd04ae 0xb4441689d104e2 0x137c4f387f50892 0x85c1d88839106e)) (q (w 0x20ac0b380b71062 0xf34060409b8136 0x15444c9855282cf 0xec65748634842f) (w 0x49a417c5290a61 0x1a7a419c0f500be 0x22fa498c5670a52 0x19dc504499b8c5a))) (q (q (w 0x27ce18e842e8cef 0x1eec13e8ab91049 0x128c41687d90136 0x260c286482d8936) (w 0x27de513826c9307 0x9f44128837152a 0x2b62513c09b0f76 0x22fc3fa8793030a)) (q (w 0x1e7a55bc2c305a2 0x2b660c782df0492 0x2adc3c987410a1a 0x1894513883b105a) (w 0x2b62573c09b0f76 0x289c41d882d156e 0x26c3dd88390c4a 0xf561ea859a95b3))))) (q (q (q (q (w 0x2bc068816b029d 0x166c310838f125e 0x2094124879f07aa 0xb7c04d87bb04fa) (w 0x1d5416482a10462 0x1aac36f86f10dde 0x1d140f486930d7e 0x268428681fd0502)) (q (w 0x19ac10d8ad911a6 0x20b455b8ae7117e 0x289c41d86410c0a 0x189413e8835101e) (w 0x2be04d87bb1072 0x1814416818b1341 0xabc41d87d90c82 0x209405782970562))) (q (q (w 0x26c3dd883904fa 0x159c2948216815f 0x5ae3088676829f 0x2822118c3b30769) (w 0x2bc150c6830c26 0xe3e2bc8970815f 0x18ea1d9c403083d 0x279a1dac57908a2)) (q (w 0x9d42ff80450882 0x9521eac4d104e2 0x2a340e2425585a2 0x9d42ff84411326) (w 0x279c26f87f504e2 0x2bc268825507aa 0x209412a826c87ab 0x2bc1ea883904fa)))) (q (q (q (w 0x2792057c09b0f76 0x20dc525425588ae 0x11460878a0687ab 0x174a2bcc7010699) (w 0x27dc4da461187de 0xf5641b862107aa 0x20e40578a131061 0x1eec1ea882504fa)) (q (w 0x28b4336409b8136 0xae615c8978815f 0x124426983ff09c5 0x134e294860087ab) (w 0x1b7e20f802b0845 0x182c53546ef8c2a 0x187c21146f18936 0x1e7e18588528e03))) (q (q (w 0x1542040c6a70101 0x69c13246a78652 0x1fd6552834a8fb3 0x1674416c6190cbd) (w 0x3400382ea92e3 0x279e10481b093cb 0x2552503c2b70bdd 0x12745704a09848e)) (q (w 0x28b606888f4944f 0x292e21d83bf0879 0x10ea535c4670255 0x11842874a8d888e) (w 0x2ade0358126954b 0xe5e21183970849 0x4b256cc1850a19 0x24c4134ae181a2)))))) (q (q (q (q (q (w 0x2a362018a8c95cf 0x23ae43888eb0de1 0x247a574c30b0a5d 0x1640f14b0388d2) (w 0x257630f895c960b 0x100c222861b1219 0x2c1e16682de921b 0xd92584c3df06d1)) (q (w 0x1a0428f4b0b8662 0x20b6246882c961b 0x2792587c4070845 0x167455f49e58016) (w 0x279643389e4957f 0x25723bec0670ef9 0x1fd431a4b11880e 0x29da589c2ed05de))) (q (q (w 0xc2c1b04a778c32 0x259630d8964962b 0xbaa58bc4090875 0x23cc2ee4b1981de) (w 0x2c6607e8b189637 0x2c7630a80f91599 0x2c7e2e983bb0b95 0xc9c1ef85751629)) (q (w 0x2c8622486a0962b 0x2c8e02c806505d5 0x104a592c4db0a19 0x289c42b4b279296) (w 0xece18583b2944f 0xbac12c840b0ed1 0x1da6097807100b6 0x1da63b48067025d)))) (q (q (q (w 0x167438d86f110e1 0x235a594c6350ede 0x78c139827504ae 0x218c41381bb03c2) (w 0x235e433855d0ac6 0x12f4438829f12ad 0x20f420f87dd091a 0x236c30f842501f2)) (q (w 0x17ec29748db8806 0x1c6c57084189657 0x2cb6508883c95c3 0x2cbe438886713a1) (w 0x2cc613d8b23104d 0x14cc2b181a3104d 0x7dc2d084df124a 0xb4416782cb0ff2))) (q (q (w 0xbaa599c8670586 0x96401e8535003e 0x9c413a85f50bfa 0x1e0a597cb2f1666) (w 0x9ca3c1c62101da 0x6ec5918b3384b2 0x15742b18863104e 0x2cde0dd8514966b)) (q (w 0x2c8c12c840b04e6 0x4bc597885f15ce 0x259c436876910a6 0x14d44f3852e8ed3) (w 0xda259cc5f30bf6 0xe742654b3b87de 0x101454784210a5e 0x19a44b780ff0bf6))))) (q (q (q (q (w 0x1c6c513862104a2 0x13643ee842d0e4a 0xbbc12886210cd2 0x217c3b4885b05e2) (w 0x1da426c885a8fbb 0xbb435488f4944f 0x216c42f82ef144e 0x9ec4134a278ed2)) (q (w 0x4ac0778b30967b 0x216c31487dd107a 0x4bc51388570ed2 0x3bc5918ae68fbb) (w 0x4ac068841910ae 0xbb4178876f0e36 0x214a513c12f0fba 0x24c05b8071166a))) (q (q (w 0x216c3148a270c6a 0x2de09787dd0ed2 0x4ba3b4c0ef1621 0x197459547dd80b6) (w 0x3fc134896f0842 0x21c442b883d04a2 0x180c30286070c12 0x259c43640b7816e)) (q (w 0x1aa420c40b7816e 0xefc549833a8cbb 0x2da354c43d0876 0x181c31a4a278ae6) (w 0x1dbc0238ae09527 0xbb41788a931626 0x156c3128ae18c0e 0x11ec1df89e495cf)))) (q (q (q (w 0x236c20f843d0876 0x236e05b855b0806 0x2dc46d8ae710ad 0x286a46dca2710da) (w 0x3440d9812d06b2 0x1c6c4a184190a92 0x181c31a876f0eda 0xbcc17682f105de)) (q (w 0x15a443186270ab6 0x2acc07e82ea86b3 0x215c2018769084a 0x2dc46d885306b2) (w 0x28fa175ca2710da 0x3fc4b7812d00b6 0x15f4413827b107a 0x289c43680b70ad2))) (q (q (w 0x1dbc38d865c86b3 0xd6442b86070c6a 0x2dc2ad82ed05e2 0x21b4175885b0c52) (w 0x11c0974359944e 0x3fc154465d9626 0x1824438883d04a2 0x2b8442b865d0c0a)) (q (w 0x214c436855b10ce 0x21b41ac8629016e 0xaa6175885b144e 0x9cc09781d71679) (w 0xaa42fa8621107a 0x2de05b8a2710da 0x2dc22a862d10b5 0xaa4312886c8553))))))) (q (q (q (q (q (q (w 0xbae049885e8553 0x85a1acc61911f5 0x159c49886370b76 0x21c210bc5290c26) (w 0x261c3c9899b0b3a 0xbc4177898109b2 0x2cbc46b8b288acf 0x114c42b88530c0e)) (q (w 0x2dc2b3885b0892 0x159e10b886d0552 0x10642ddc0d1024d 0x1dbc023865d8e36) (w 0xbc446dc6351626 0x24c630388fb85da 0x236c513cb3511ad 0x215c429860711b7))) (q (q (w 0x159c42f845b08ca 0xbc443387110586 0x21b415480b705da 0x14bc29a8209042e) (w 0x235c4a545678a52 0x217c42986f1165e 0xaa405b844f08a6 0x21c430f88570c06)) (q (w 0x85c43685670c32 0x119446d885291af 0x235c42d825d10be 0x18844388857107a) (w 0x159c30186190c3e 0x2dc17682f105de 0x85c436853b0552 0x2a4c32e876e842f)))) (q (q (q (w 0x235e49888568acf 0x23ea10bc565042d 0x2cb246dc6070aba 0x152431a81b30c12) (w 0x1ca446587530eda 0xbbc4bf82f305de 0x217c42d855d05e2 0x236c42b845b0892)) (q (w 0x18d4352876c8e53 0x181c17882ef0d4b 0xbc417789808ea7 0x236c32e872491b7) (w 0x1d4c2af882700e2 0x217c42d88570c0e 0x214c232845308be 0x2dc17682f10e52))) (q (q (w 0x85e10b88630552 0x184c33b88eb11b5 0x118442f885b10ae 0x85c436846708aa) (w 0x1dd431a40b7816e 0xaa60dd8272842f 0x1976010802b0259 0x19de01e803f1435)) (q (w 0x216a3a9c37109f5 0x11c33b8b130c52 0x1dd6095812f1632 0x256a475c5fd04e5) (w 0x18a435248fb8ae6 0x116c224885f10b6 0x21b430282f105de 0x1dd442946a591f6))))) (q (q (q (q (w 0x21b430280b70616 0x156c513477591f6 0x24c435287749263 0xc2c42988fb10da) (w 0x3fc54746a5816e 0xefc25889e48eeb 0x10ec21e8423072e 0x21c430d84490806)) (q (w 0x1a0452348fb8d4a 0x2604274885f0ff2 0xbc443382ef085a 0x25fe33b812e8ff3) (w 0x216c22488fb1632 0x18d43b688cb0ff2 0x1dd441e86090c4a 0x21b23fcc6a510e2))) (q (q (w 0x1a9443887f9154a 0x21b4498879e8d4b 0x1a942ad80b712b6 0x1bc40b588708d4b) (w 0x1bc6374885e82d7 0x5ac42b479f91b6 0x1c9438d86f10d4a 0x291451f416b8f3e)) (q (w 0x259c2bd86a9128a 0x5ac42d845514b6 0x1aa62348a0482d7 0x89c0fb416b82d6) (w 0x68c139827504ae 0x235a378c8670376 0x21b442989310d4a 0x16d4391479f82d6)))) (q (q (q (w 0x21b4433827b107a 0x1364516472382d6 0xcb41a9885b025a 0xbbc312879f06a2) (w 0x1a9442b80b705da 0x1c8c2a8816b10da 0x2932175c2eb0a52 0xbac13d883d0c42)) (q (w 0xbae0b5886d10ce 0x1bc412c8b2303c1 0x209c0dd855304e6 0x9aa0f0c52905d6) (w 0x214a175c2510c42 0x4ac093872906be 0x5ac4368627016e 0x1a945498856816f))) (q (q (w 0xd4e06880b686a3 0xd443b7871b0832 0x181c17682f10abe 0x21b431386a510ae) (w 0xd4c47a435182d6 0x215c17682ef09b2 0x218c0b5886d0d4a 0x114c097435383c2)) (q (w 0x1c41a9885b06bf 0x5ac43686270f3e 0x7844318351104e 0x1546038812e86a7) (w 0x24c442986f188ca 0x5ac43686070c6a 0x1c6c3b786a510ae 0xbb417880d10832)))))) (q (q (q (q (q (w 0x189c35288570c0e 0xd4c42f816b10da 0x7844318351104e 0x2de0f08863016e) (w 0x1594431416b8aee 0x2dc0b5882706a2 0x5ae0a080ce816f 0x69c17541e1881a)) (q (w 0x10ec19b8ada86a3 0x94c1334353887e 0x8d448b4253834e 0xf0401f833c881b) (w 0x267a352c36106d2 0x1c8e24e89910306 0x182c24d864111a5 0x1e7e01681b08e53))) (q (q (w 0x150c2a482190369 0x1fe629488fe836b 0x47e1a6811f0a21 0x209e24d864115b9) (w 0x215e15b867f0bdd 0x216e06b80e70d31 0x1c005800d0e8d 0xa240fb48638f9e)) (q (w 0x235e3b9827490e3 0x96012801b03b9 0x25621d9c61f0765 0x195a46dc641053e) (w 0x117c09848fb853a 0x61c288491780e2 0xf1c220493187ae 0x11aa4acc0a30666)))) (q (q (q (w 0x256e093812b00da 0xc923fcc56b0ff1 0x3ac387499f8746 0x26ea4f2c12b14b2) (w 0x1432502c74d103e 0x207c4fb4a1b89be 0x15224fbca0504ce 0x6640ca862f063a)) (q (w 0x188412889f6832b 0x28160d38a9493ef 0x1732513c2cf126d 0x1be43ad4a2d87de) (w 0x12740c18a188eb7 0x24264848430947f 0x257210bc2170329 0xd1a522c403088a))) (q (q (w 0x67c0ef438d871a 0x19ce3398544948f 0x19aa526c3990629 0x10a2552c64109b2) (w 0x113c0954adb8936 0x1884151825295c3 0xa8e1a0850884a7 0x3e4130829f0fad)) (q (w 0x18340c9819701a2 0x4aa1a0c9f71022 0x117c4ae4ae788be 0x1b8c1a088151623) (w 0xf0419c4b13902e 0x91c5828b198aa6 0x20743fc81bb0a52 0x2c8e19f855b0aba))))) (q (q (q (q (w 0x1c3a594c059024d 0x2cb6139806504b2 0x2cbe0dd8b29024e 0x207210bc55d042d) (w 0x9ec4078217165e 0xd044fb88110c1a 0x118409542178dc6 0x1b8c1a082171042)) (q (w 0x17b41fb8b13102e 0x6644fb88110c1a 0x15ec4f74217832e 0x204413c880f0dc7) (w 0x23fa589c61513ee 0x9f44104b199632 0x27dc40888171626 0x2c9210bc2170f72))) (q (q (w 0x9f43dc4b13830a 0x2cbe0d481e4964b 0x1fca10bc641042d 0x2cc616182d10e06) (w 0x3e45738b231029 0x9f43dc827b101e 0x1e72573c9f71022 0x1a8c0c68341156e)) (q (w 0x236c25187891342 0x206c26c8ae70fae 0xb9c16f8687052e 0x1ee4306842b0c82) (w 0x9ec407824704fa 0x205c59889f71022 0x18d21a0c2170f1e 0x1dbc4fb88110c1a)))) (q (q (q (w 0x27ba1a0c341042e 0x20540ca881d0ada 0x185410b874f071e 0x65640b83411042) (w 0x208440b861513dd 0x6560ca855b0682 0xb7a10bc25704dd 0x207c0db8a43048e)) (q (w 0x2cc44ee87d704ea 0x17b43b2878f0e32 0x18340cc81970c82 0x9ec407819507f2) (w 0x27e21a0c9f71022 0x65c14f80e50952 0x27dc408860d0326 0xd044f88820871f))) (q (q (w 0xd061a088210af6 0x65c3208765145d 0x27dc408860d0332 0x6560ca83f90936) (w 0x203c0ca80931035 0x11944d641958682 0x49c038846a8333 0x207c4e843418256)) (q (w 0x6560ca88230adb 0xa523a7c4d90a11 0x2c14596429584ae 0x91c2b881bb03c6) (w 0x65631681948f3b 0x27524f8c1bb04e9 0xb3c13a49f98ab6 0x24062948900945f)))))))) (q (q (q (q (q (q (q (w 0x172c2e983bb0b71 0xb3c16581f70b4a 0x6dc4f645a5903e 0x1e742d282e104ea) (w 0x207c13d880f048e 0xa8441089f71022 0xb601683148b4b 0xa8441085a51649)) (q (w 0x240a2d2c9f71022 0x182431a479d88a6 0x2c16205882895cf 0x204413d8577101d) (w 0x1694150882113ee 0x130e15b84c28b4b 0x7922d2c5a51045 0x206c30881df166e))) (q (q (w 0x83410284030892 0x1fcc16088170f1a 0x1f5c1688289071e 0x91c52f8a4905ce) (w 0x9f42ad880f0f72 0x206440f863504f6 0x27dc4088609032a 0x208431285a50ca2)) (q (w 0x2b8440d4b238542 0x1f5c13088db01a2 0x91c52f8a49052e 0x9ec13e880f0f72) (w 0x20640c9881f032e 0x27dc4088609032a 0x1a8c15088210b4a 0x2c8c3b788cd0ef2)))) (q (q (q (w 0x96400f870e8327 0xcdc13981e303be 0x65440c87f90376 0x22fc26f87f2832f) (w 0xb7c46c82c305a2 0x2a4c14b82470eda 0x9ec407862512ae 0x208c227881b0936)) (q (w 0x206422488170ada 0x208413e87b9032a 0x15b64fb88110542 0x156c2ae81971039) (w 0x114c40a856d048e 0x9ec13e880f0f72 0x65440c89f71022 0x205a0cbc2a11042))) (q (q (w 0x1c3c3eb80ef071e 0x2964097867713ca 0x65440c81970256 0x65433f8822832b) (w 0xa844108b250326 0x1efa0c9c9f71022 0xbcc29340b7816e 0x65e17986fe832b)) (q (w 0x2b32179c2f306fd 0x11141d9437f8c2a 0xece22f8768871f 0x130a293c45315f1) (w 0x115c3b544c38cfe 0x42623281088adb 0xae22d2c27d016d 0x187c12a42b98c42))))) (q (q (q (q (w 0x1bfe30c8abe84ab 0x2c52387c4650ef9 0x15ac4804769888a 0x1df630688da8ed7) (w 0x258a3dcc62915e5 0x176c2f047bf8c0a 0x178630588c48bb7 0x13f23ebc62d1211)) (q (w 0x2a9227cc4f906ee 0x181c3dc44fd8c5a 0x178625285e08f73 0x24d23f9c60d119d) (w 0x10f2407c83900ba 0x19ca408ca3d1052 0x12641b546738c56 0x345504815891e))) (q (q (w 0x20664c78afa902f 0x26fa344c1930d11 0x26a44e9481b8b02 0x182c2f385eb0cae) (w 0x18a431788ac903b 0x208618e8542903f 0x10b41a383f710b9 0x1ddc4d2876d1196)) (q (w 0x17642ef893e9047 0x43421845d98bd2 0x18d426785128bbf 0x134415185489053) (w 0xcfc23584410bb2 0x1d043b689430c62 0x1dbc38d84150eee 0x42a151c6070c6a)))) (q (q (q (w 0x104a42ec0090006 0x1a64344836b092a 0x26bc20946898326 0x2316466871b094a) (w 0x64c34586ad01d1 0x1a2e22d813081d3 0x20a2356c4a3158d 0x128c4ab48cf87ae)) (q (w 0x29ec2bb894691b7 0x109a480c0ff034a 0xdbc1bd82f50996 0x137c26c88009213) (w 0x17fc5948908927f 0x188c3c181a704d6 0xabc158890101fe 0x1f52135c0ff0fb2))) (q (q (w 0x1e623c1c79b031a 0x1e0e3c18183030e 0x1d72480c5f50551 0x1ebc0058007001a) (w 0x142447888c09213 0x82c43848f18936 0x5e40ac815b044a 0xfc21f487182f6)) (q (w 0x263e1968a3a92c7 0x26a632384e10cd5 0x26be08784e90fad 0x24c2a8c5510135) (w 0xe1428649e588ca 0x64c03e49f78a22 0x26560c9899480fb 0x1a32000c1930001)))))) (q (q (q (q (q (w 0x64c34c468d8326 0x1a3e0c9868e8d33 0x1b6234ac1930d29 0x64c20d46d98326) (w 0x1b5e0c986d68837 0x7a2349c1930d25 0x64c3ef41e98326 0x249e0c989268fbf)) (q (w 0x27120c9c19310b5 0x112444d45e38bc6 0x11843e3485b8fa2 0x78a42dc85b088e) (w 0x28ee02c89c58372 0x29ee07580f51269 0x154a34ac6950db1 0x2a8629481bb0ad6))) (q (q (w 0x2a9644183d70f65 0x173255fc5b90b99 0x19e20ffc20903fe 0x2c3a44209889a) (w 0x19e6451800d000e 0x172a566c69906d5 0x102c21d4ae18aee 0xfbc2ce85d295e7)) (q (w 0x126c33387d295f3 0x7c0ef4afb891a 0x1b0c04d4b1583c6 0x38406c87e28d87) (w 0xd4c19d843e9647 0x139418c842c964b 0x64c1794b2d8c4a 0x1aba179c31d063e)))) (q (q (q (w 0xcdc2aa468d8d1a 0x114c4af41bd837a 0x257e06380e88d5f 0x9d413881b71315) (w 0x2cc617f8acc9317 0x53a32ec65d0629 0x6ec2ac414f8b26 0x2cde1238836966b)) (q (w 0x172259ec27b106d 0x2cfe2c8859307de 0x1e062c885970f01 0xdcc297802d0a61) (w 0x22da016c5950b22 0x2a8441b47818f02 0x53c459859304f6 0x126c2f788b6829f))) (q (q (w 0x2ba25a0c591091a 0x16542c8861f0ad2 0xb4449f899a95d3 0x1db446c842b0586) (w 0x2d0e30486290c6a 0x16442cb861b0cc1 0xce601f8338968b 0x20fe2ca8593107d)) (q (w 0x19e25a3c7031011 0x1f3a5a4c8991686 0x188c459827f13f6 0x2ba6574887e93f7) (w 0x164c0e187270ab1 0x33437b4b4b8b2a 0x21841348601169b 0x2d2c31085950b2e))))) (q (q (q (q (w 0x9a60a7884d05ae 0x218638586f90649 0x34407b8a0d0fd9 0x65e0cb870a9697) (w 0x53c426825104d1 0x9a607d8a84829f 0x14c0e581b31421 0x66c41b82491212)) (q (w 0x1b443108537034e 0xdcc11586350ef2 0x16542c8837d06f2 0x21fc2ae86070c4e) (w 0x8ae0a788ab1166 0x16442cb861d0cc1 0x223418a822a950b 0xdcc22a844908a6))) (q (q (w 0x20da115c2d704d2 0x2d3e298855f034e 0x16442ad86371166 0x2d2c4464b518b2a) (w 0x2d444978b4b81fe 0x8ac44c814f1156 0xb5c16d8a85116e 0x28dc4e74b519166)) (q (w 0x21fc33c831d09b2 0x11842348467111a 0xdf41bc837316a2 0xb5c54288b70586) (w 0x8ac44c862f05b6 0x8ae310814f1156 0x4ac5a5855b169d 0x22dc2ca85910c42)))) (q (q (q (w 0xb5c11582db150a 0x285a51bc14f1156 0x1bda50bc22b05b6 0x28dc5568afd12fe) (w 0x9a41158a171166 0xb5c1be837906e6 0x21341238b3c8457 0x76c0e242698456)) (q (w 0x17d40978273007a 0x9a4459863d0c72 0x9a60a782db03e6 0x112422d8b49116d) (w 0xdf41bc8373168a 0x19e45a18780942f 0x1e061be837306f2 0x10b427482d11011))) (q (q (w 0xc7431a876d1196 0xfe43c0846510fe 0x285c44686090c4e 0x164c124871e8f03) (w 0x1c7e2c8837906e6 0x1e04556844f08a6 0xb6c1be837906e6 0x21340a788ab05ae)) (q (w 0x1c7a16bc2690456 0x9a416d846908ce 0x119e2af8b3684d3 0x22ac13488b305ae) (w 0x15cc459414f829e 0x8ac4268247167a 0x9fc41b414f829e 0xdf40a788630457))))))) (q (q (q (q (q (q (w 0x53e123837306f2 0x1644185861f0a5d 0xb5e43f82698b2a 0xfd4016c4590059) (w 0x172431e869f06b6 0x22cc30982490ae6 0xdcc2c982db029e 0x53e2ca859106f2)) (q (w 0x18f41ad802d0e3d 0x184c2b9869f0b92 0x16542c885930d06 0x1166049871e805b) (w 0x1fb40c6849d1051 0xdf41b983790cf2 0x20a2234c88d0c0e 0x218c5a0863d831e))) (q (q (w 0x181c234894f055e 0xd6c1ae8679111a 0xf3422c8b3f04d2 0x14bc29885c90f3e) (w 0x16542c8859303de 0xde41248909106e 0xb4459837306fa 0xd6e13d884c84d3)) (q (w 0x189c23482e3055e 0xdcc1bc867907ae 0x634414435d86fa 0x2ae452087ed0946) (w 0x9ec42681f313f6 0x198222cc8b307ae 0x116430288b71482 0x19e41ae827b109a)))) (q (q (q (w 0xde41b981f30b2e 0x22cc313859106fa 0x2134158866086bb 0x165c3028609116e) (w 0x24c1ae44698b22 0x53c134857510fe 0xde41248909106e 0x119c313837306fa)) (q (w 0x21fa134c02d1166 0x10521aec30b08b2 0xd74446849b14c2 0x1e7c31a876f0e36) (w 0x14bc298860505fa 0x171c16e8679116e 0x7bc13486870cfe 0x242441b85950b22))) (q (q (w 0xdcc1be83790492 0xb445984670c4e 0x9a4310835a84d3 0x9a641b802d1166) (w 0x213216ec6130769 0x228a1aec27b04da 0x3bc37b43b58126 0x119e07e868a88b3)) (q (w 0x49a2e3c07106bd 0x9f442645c981f2 0x11a630184688cc3 0x9a2345c0fd0261) (w 0xd7441b4269848e 0x1c7e12c86f686bb 0x213413a81bb1679 0x53c13488ab04da))))) (q (q (q (q (w 0x21fa016c02d1166 0x2904542414f9532 0x14ba134c8b703e6 0x7bc3c0c5310f3e) (w 0x49a3cfc5950b22 0x24b437b490981ea 0x3b407d86f6929f 0x285e049809a93f7)) (q (w 0x199a51bc0ef0255 0x9a4340861d098e 0xdf41b98597116e 0x186c32f4a618b22) (w 0xafa542c5910b2e 0x10ea15fc5950b22 0x164c59a4a99928a 0x3f422c4aad8b2a))) (q (q (w 0xafe31082be88b3 0x244a16bc55d05ad 0x3ac37b4913863a 0xf40e981c495fb) (w 0x2cd6022843c83a7 0x244e46589431225 0x21fa59bc0450675 0x113c2328899063a)) (q (w 0x2d063208654967f 0x1fb25a2c4911329 0xb41734b49855e 0x2d265a482e89697) (w 0x20825a7c02d0316 0x25cc3a888bb0bd2 0x18ac26c84fd0f22 0x2bc407c84ca9043)))) (q (q (q (w 0x3e40954b51883e 0x2d56268843a96a7 0xcea5abc3f7082d 0x128c5a44b598086) (w 0xb44518b4f1052 0xa8445983cd08d2 0x16442c98ae088d3 0x11a41344b49805a)) (q (w 0x11a626f880884d3 0x22cc16182d1124a 0x9a41ad4b4f8542 0x22cc3128b49106e) (w 0x173c2e5855b0542 0x9a601685910b26 0x164c2e58577142d 0x1f3c134802d0b22))) (q (q (w 0x1fb4533889884d3 0x126c25184d9111a 0x63c4148511091a 0x181431283f10f5e) (w 0x299e1e682a11166 0xa84459883f0455 0x18d42678a668457 0xa8445986050c4a)) (q (w 0x157c15f8836899f 0x173415088b3099e 0x19842c88593005a 0xa84459822b1156) (w 0x246e26c891a899f 0xa8445982bf0cc1 0x2d3c4eb879e857f 0x8ac455855d057e)))))) (q (q (q (q (q (w 0x133c43f82a11166 0x1a1c451867f116e 0x22ac2ae8b4f04da 0x228c267887f0456) (w 0x22cc33f88b70d0e 0x9fc459422b8542 0x8ac2bb88370542 0x13742d6866a8457)) (q (w 0x1f3c1158268857f 0x9a638a83da8457 0xf6e3f682b70ccd 0x1ee2267c6190ccd) (w 0x1a62330ca790236 0x195238ac10d0222 0x22aa322c6450536 0x12dc542479f907e))) (q (q (w 0x1f3e154833a896f 0x22aa4ebc4990a25 0x3441a84a67955a 0x2d2616882e6950b) (w 0x8ac0dc89fb06a1 0x23161fc88c493f7 0x2d1e16182d1168d 0x4ac33b8b4d0a29)) (q (w 0x8ac227812f14b2 0x2d3e0108420969b 0x281e34084bb140d 0x9ca4f0c10113c1) (w 0x285c4fdc25113f6 0x1c6c416842896b7 0x16442cb842d0e4a 0x2cfc533442987f2)))) (q (q (q (w 0x10a2416c22b062e 0x1fb440480e509d2 0x16443408a071692 0x22cc3048625005a) (w 0x8ac22d888d0542 0x1a1c5a54429905a 0x18d43b688d9168e 0x18243128429116e)) (q (w 0x10a615088b3109a 0x394586848d0f71 0x2d243f6888d09fe 0xde43408a07096e) (w 0x10ac016859106fa 0xa84459884d0852 0x29a225bca1716b6 0x1fb444684ff853e))) (q (q (w 0x16437b80eb01de 0x22dc0958a59025e 0x213450b8429096e 0x8ac15088b316b6) (w 0x19dc38f82a88853 0x279452c812f169a 0x285c2148899089e 0x173a214c8a30456)) (q (w 0x28b443f44b787e6 0xb42c885930aba 0x156c45182a11166 0xed441b879f0852) (w 0x29821dac4290ab6 0x187415887750cd2 0x10a6128822b0ca2 0x172a30ec0f70681))))) (w 0x22ec43f85830cfe 0x260418b8aad1156 0x38fc8c7116e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(18,792726454290980997),(22,1925297),(49,7674750854955835465861),(62,3166850113202627131669033295454382120826470417),(64,14315015698960621871108),(65,6494033123002691993736),(73,1843241),(77,1376296),(87,1616859344355049534),(89,292188911588520833979833827348),(91,548888),(94,104466222522513),(116,163423802254450952530827460612),(121,73752444949314404689027219),(130,7969952822025367494789),(132,1040455222470844551),(143,58492684702407144246499531251719020567),(167,71939757281747201695604808),(179,792713258540793937),(181,8080619758073603588243),(183,115758115495227372037423126),(201,15089819494550180372486),(202,27112816739),(203,32040297801484556246286402),(204,1013420428419604628),(218,7261830582517546880698291272876038),(222,8560329705974398263431),(228,14056855885013754445856),(233,1035925232752582793),(240,986386185466314899),(244,1769972931565568044),(248,1135011022027219100),(255,1071984268623061157),(257,3121511),(260,139104932864215),(266,1720439935150202927),(267,12752216230),(277,1925272),(280,8377581055865370199753447348756550),(283,128655344148625),(295,1819486138784964626),(297,12550840489),(298,1013430876733325513),(302,37782695435645196773670965),(306,103366241058964),(308,262472305868950137102397882384),(309,1008923426667438233),(310,1556661),(323,124826092160020613624643610),(328,1099002567986733211),(329,12986944728738600427593),(330,9224227824150619873437),(336,249),(337,1373278402660988972130953988556382230398150290207592988692),(340,15503605929),(341,1139539361270186141),(348,12148121757),(349,1139548710138978476),(350,299616552193190517850470219807),(351,14093861976346735681615),(358,128655679651999),(361,977365239832674376),(362,14899601567),(363,8671014666863148605543),(366,16711868617),(373,12148048020),(377,245138425051357206955090681877),(378,108311694327940),(379,109411205955716),(380,116008275722372),(381,124804368744580),(385,1459208065542299652),(386,7969952819276588228756),(388,70125667467949770584162437),(394,954875284611965060),(402,12027736546106405347334),(412,963883583378350217),(413,1035941177416278150),(414,1035945575865442438),(416,74961665921338910543388820),(420,73752444949314401467441285),(424,12148088980),(425,1040453574210543748),(428,139103792021700),(429,129204696850473),(430,129205368324217),(431,118210990121096),(435,8560262142083443769477),(437,15053020595190753755202),(439,112709740839044),(442,113809252466820),(445,120406322233476),(447,1121517267924459668),(454,99135939067026007887781958),(455,120960709206217),(458,1099005867595538637),(459,9002984002601856114836),(472,299617157098853710880727334944),(473,117111478493331),(474,1925216),(485,1040449725315408017),(490,37783285731457754636484630),(493,76473782561670217298837532),(518,128655344148649),(519,1360031),(522,1531274456545656852),(525,1842030525603495980),(528,990910679573102740),(532,16980467893),(535,1540282755446259734),(538,108313439240333),(552,4464580488033418338329),(556,1058463020689301638),(561,16711950537),(563,1013427024415490181),(564,129203220258911),(572,126941712488478997090025498),(581,9224371956933029240979),(585,1585320401255530525),(603,9445804952208077619345),(609,16980222109),(612,1135030266232471708),(614,3547423),(615,1139548160517701820),(617,1126034062765080754),(625,292183169190877664491052728342),(635,1008928926440472731),(636,123160269340830),(638,1720443784515035223),(639,4612231011162609066013),(647,16980582616),(650,69521536635570077950345353),(652,1044962122310688903),(654,9445746397716005191887),(659,1040449724912705683),(661,140754200354997),(665,129757942939812),(668,855787294636171401),(678,9445795942258902958247),(680,118760745934888),(691,3103545425623751195717367082139716),(694,123709353959560),(700,15200585535083281694728),(703,140754200207561),(717,200118431744044),(721,977365239832690760),(722,8120721461),(723,9335151507164628623556),(728,1648378493358686254),(732,131407076245678),(733,10268770325),(735,1728702),(739,118210990252185),(740,117108525703304),(748,4464580494630958309396),(749,4612231011163079073852),(750,210014103650366),(751,103367511432038389123325971),(752,14021056788617746849869),(753,210013029646387),(758,126035018231867610875183154),(759,1153060608667254972),(760,309521886412797393246775394364),(776,9445795942809799827632),(782,614085967227608361769584795801),(798,2454463750953809599533818010869777),(802,14020088509751603191861),(807,138555311210682),(812,103065538357668497993728060),(813,309520072655047512638869700640),(814,7969948315127138263193),(816,299612925046774271741704544281),(818,12618009843414641926169),(820,1098977826827378841),(824,194071185047614),(825,33249297426094277888819238),(826,562997787881807901),(827,118761685328007),(828,1008926177124515936),(836,31058303747765227422242107913627348262702691696644),(837,972894627769155717),(838,19948382936384840604368900),(839,1787965337157812228),(840,11400650838089163833364),(841,1751958533056086060),(842,262463237744553761983627837444),(843,3318039),(844,1842008532686258180),(845,1724931989905834064),(846,15385147574505182036028),(847,1121526065158439108),(848,122060287959253),(849,3547445),(850,591805464962424588981524570308),(851,8781695141208057831625),(852,16711753881),(853,3547409),(854,37783211944464413677051933),(855,968384431072116881),(856,3252503),(858,139104663568468),(859,3350807),(861,2352987320683521356116354364768264),(862,3547417),(863,3547421),(864,851249057170784348),(865,136351522816152),(868,3252519),(870,3350823),(872,3547433),(873,14352044320389790793794),(874,14499618272979467206722),(875,1783483730447679532),(876,1819512527466643500),(877,12752068743),(879,9003002018649834406021),(880,14794766178158820032578),(881,16712106153),(882,140750106255527),(883,136349642825769),(884,16711950489),(885,14942340130748496445506),(886,17181786293),(887,9187469459386929922181),(888,123708548391065),(891,129202415255684),(892,3252551),(895,140754468438203),(896,990910679573217428),(897,1720443782971244575),(898,113260906135695),(899,124826092304153396034289690),(900,126035018123768025208995866),(901,14610298737421724516418),(902,129661795582611912733114394),(903,123708548259973),(904,128658364154028),(905,80273342496875),(906,15089828501747556081668),(909,3416405),(910,4612222006162847604756),(911,4259907878746616969004066535396884787720020030),(913,29319919496391666742583325),(915,13356122247),(916,4612172460519766794272),(917,10268868617),(919,756685010740740136),(920,900800198816596040),(921,954843394345042004),(922,1134987379439861884),(924,963850593599782998),(928,3514721),(929,1035908187637710950),(931,684627416702812184),(932,1008886589873487968),(933,810728206269186100),(934,1482927),(935,1585320401323090000),(936,3449191),(937,1008928925903593630),(941,3006791),(942,657604719426961424),(944,1837529677708247086),(945,1153045214162247887),(946,124826092412252981700476978),(947,36574286151890077655572502),(948,118211795869897),(949,127008023060649),(952,1896081971496255592),(953,113260906021007),(954,139102516584601),(957,1117012568181407864),(958,1711436584387518493),(960,73753182904654541010337960),(961,711654512695975969),(965,3137889),(966,563003283292282909),(974,1040449725517078681),(975,129208186904678),(977,8302007721203017785480),(988,4464580490782332067860),(991,12581242474750769070140),(992,8486403092793753395252),(999,7600959387707163091078),(1003,14094852763866106617878),(1004,103366241099924),(1006,118760745934983),(1007,8052963399303364416785811996065796),(1017,37783285731459402226376733),(1018,13909313446075121041416),(1020,15503769769),(1021,711649014467035166),(1031,74960817064825511073480744),(1032,972895730300952708),(1033,12618117933655130808342),(1034,123314344747336099095494722),(1035,8634058124478226407589),(1036,1035937876733272169),(1037,16980582569),(1038,37782326446705681365180436),(1039,136354877857879),(1040,37782990615084370416558153),(1041,4204022622071227701916506236163410933364367430),(1043,37783285790007848797380640),(1044,299617157098853710880593018912),(1047,1099008067021627556),(1049,86321931624581),(1055,129208187412649),(1066,140753193369745),(1067,139104060407965),(1068,17181311151),(1069,977398225181523992),(1070,954862087519248519),(1072,2150187984958800258232302042628102),(1073,981897982155882520),(1074,12617908287),(1076,1116994974048518160),(1077,37783285731459404239716384),(1079,123709488226505),(1080,70730351792703873494499476),(1081,1458335),(1117,12618036868861838114889),(1118,131407076188334),(1119,1720443785051881534),(1120,12618104422856248696854),(1121,779213455781740692),(1122,126035128930346450903801933),(1123,210013029818430),(1124,136901815607460),(1125,3383639),(1126,3416445),(1127,2454463750953809599533817541165073),(1128,309521886338974382107604516944),(1129,309521886338974382107604516896),(1130,1071984270166614182),(1131,113262449524879),(1132,3383679),(1133,4612231011163414429725),(1134,66797763742192078982447135),(1135,1044959372659728548),(1136,130304208502836),(1137,134702322122872),(1138,1157563659410440288),(1139,8006697660041149349940),(1140,1724945185656176744),(1141,1859750),(1142,274854729019115366590001463342),(1143,1589837196835061864),(1144,309520676712115436784521445398),(1145,1724931989905735712),(1146,36573474423088291454156820),(1147,977365238222061640),(1148,2892117),(1149,114852565098911131373051949),(1150,292183169190877664491053039648),(1151,1044962122311188649),(1152,16443564201),(1153,1040450275608510665),(1154,1035950524204638342),(1155,3449173),(1156,86321931550853),(1157,11342700679),(1158,1139528917520589001),(1159,999917878962102407),(1160,9334908288592877338778),(1161,1022574139598789428403421913126),(1162,689132662241525788),(1163,959377232891158676),(1164,8006589573650897764380),(1165,4612231010613658837065),(1166,136905640345652),(1167,1121530462131003561),(1168,140754468700348),(1169,139104663273524),(1170,563016480854884414),(1171,262470492037476332793191841836),(1172,11946762375),(1173,86321931640968),(1174,1556627),(1175,134153036538004),(1176,12986944728737324982289),(1177,1153049061915992240),(1178,1116972980930379896),(1179,12752117929),(1180,3514709),(1181,9297843613625530097688),(1182,3449209),(1183,117658348167263),(1184,1139538264241578148),(1185,3383655),(1186,1728678),(1187,1044959372659425413),(1188,77379886544991440625787077),(1189,1535794001306615912),(1190,17181425833),(1191,129205368045700),(1192,127554691580040),(1193,110512261349512),(1194,140754468339869),(1195,563016480854868028),(1196,69823399128548118870745222),(1197,74961665921338909469606033),(1198,972894631594893460),(1199,163423802254450953630540414980),(1200,118760745934993),(1201,999917878961578119),(1202,9335043411976606335181),(1203,16712007896),(1204,12617900199),(1205,972888030967963781),(1206,1556667),(1207,7969952822025031950489),(1208,140754468946140),(1209,3449175),(1210,3137879),(1211,257520848090832965900962103304),(1212,134153036538029),(1213,13023964333070359429180),(1214,309521886338924839761984585760),(1215,118761685459079),(1216,1540284404713799750),(1217,36876591366748432358686752),(1218,3121495),(1219,3514711),(1220,12986944728738130296861),(1221,128655612543145),(1222,1711436585663037532),(1223,8523409192380991725769),(1224,12544222866021097578525),(1225,136904701436071),(1226,33551491928950896100589612),(1227,1099005867595169861),(1228,1711436585662906428),(1229,1720443783441211454),(1230,17181786269),(1231,12027736547755672788998),(1232,309521886338924840862301519904),(1233,3579082729299630407712),(1234,3514697),(1235,810733700538114069),(1236,1720439936224288855),(1237,999903583431549085),(1238,972888031773270164),(1239,14094852763865636397081),(1240,32947139699609123953328172),(1241,12544308441011691626564),(1242,134153036538020),(1243,1720506462113841270),(1244,15200680126069894455316),(1245,128655545508014),(1246,1098977826827509908),(1247,16980582632),(1248,9335178535359059820717),(1249,12618036865012607475737),(1250,1044931881915711623),(1251,12617908383),(1252,102762974748764479068282900),(1253,1482815),(1254,1482911),(1255,1540284404713824326),(1256,2072810),(1257,12544348966810663755796),(1258,136904768676053),(1259,12986944723789992796192),(1260,8117414156583860076691),(1261,7674638263315883761806),(1262,12544348966810663952413),(1263,29319919505397767626555414),(1264,990910679572783237),(1265,959370086871089300),(1266,15101141145),(1267,1067452079008948356),(1268,1126034062429560979),(1269,117108659953811),(1270,139103925936302),(1271,16712106216),(1272,15503704233),(1273,12618036868861838041110),(1274,855771350912098446),(1275,1585320401457225760),(1276,136903627808873),(1277,15772065961),(1278,99517748904069),(1279,2535603292888472296343974051029009),(1280,9002984003701568995476),(1281,12581242475301330190396),(1282,16980025513),(1284,140754468282525),(1285,1040455769877504071),(1286,37783396443445195127889940),(1287,1585320401255964704),(1288,1482918),(1289,2040033),(1290,102763306898245296610058260),(1291,1843368),(1292,287231409033736142290602426388),(1293,1585320401322639391),(1294,309521886338902317915691253780),(1295,12752167078),(1296,887303695062114436),(1297,9150589481488032718968),(1298,7674638254518985359493),(1299,1433769),(1300,14093861976346131390495),(1301,130857454854310),(1303,1433766),(1304,127558852591782),(1305,16443228326),(1306,8486475169637500076200),(1307,118761551241363),(1308,104465417216157),(1309,1044931881915850887),(1310,118761685827731),(1311,287231409033704604446746714132),(1312,103915996954748),(1313,128655545450653),(1314,118211795820692),(1315,8560104498502420471974),(1316,140753193271453),(1317,118761685926095),(1318,1067469673342738564),(1319,2097327),(1320,114852565098911130903347229),(1321,7785431306752970793092),(1322,1035945576267300947),(1323,12987070831176964505632),(1324,14496768133),(1325,16711999704),(1326,1711506404651393084),(1327,17181786300),(1329,1035950523265114246),(1330,14314948152665208881180),(1332,4612231011162609123357),(1333,136904298406036),(1334,262470492148165809933201719312),(1335,123709958054101),(1336,130857454854342),(1337,1040453574143418569),(1338,8117414171977157157012),(1339,140754468946108),(1340,4464580491881843695638),(1341,9150292209824074612856),(1342,122060220833993),(1343,108203214755541699262603271),(1344,954849988797194324),(1345,103915996545052),(1346,12148088853),(1347,11946500231),(1348,516135),(1349,99517748945029),(1350,136904097587413),(1351,16980025492),(1352,792725353370058887),(1353,1693419988264484949),(1354,16980025508),(1355,210014640627806),(1356,122060287959206),(1357,9003002018100078477460),(1358,8560194582591139094664),(1359,115465402830529009944223776),(1360,15973802153),(1361,4612231011163414446111),(1362,9298059812248247607377),(1363,1720480069204230238),(1364,70730204196258027646017668),(1365,127558852821167),(1367,140750106263727),(1368,140750106263711),(1369,972895731106521223),(1370,118761685950662),(1371,92919001415825),(1372,14295670941),(1373,8523368657784785150088),(1374,1117012568382709880),(1375,71335183682455599869984942),(1376,1134993975838253151),(1377,122060220711059),(1378,37783211944483109401493536),(1379,37783211944482007742152735),(1380,14942340134597927993410),(1381,14610298741271156064322),(1382,262470492037476332790507159556),(1383,12987070831177568526368),(1384,15704998065),(1385,8560329703775375245478),(1386,1040450275608510599),(1387,287231409033736142291944603668),(1388,12986944728738600050713),(1389,102763306875732796166021140),(1390,36876591425296876916408352),(1391,1720443785052012638),(1392,1153052362329686185),(1393,108203214755541699263078479),(1394,936845489248256133),(1395,1693419988264484917),(1396,129208120156232),(1397,12986944728737324933137),(1398,9445746397715736682697),(1399,8191282197671789592710),(1400,9187451443338951557268),(1401,122060287959187),(1402,13872496543863466156105),(1403,1071984270166704294),(1404,9445872504003465126064),(1405,5071206586985648889196275609280536),(1406,8670676863907626270852),(1407,136904768757976),(1408,7674638263315883761800),(1409,1121530461124108441),(1410,118211661340804),(1411,1053945678710276255),(1412,8560262141533687939208),(1413,70126220906298579530875015),(1415,9003002018649833898131),(1416,959382182840967316),(1417,12986944727638752878617),(1418,1044931881915957381),(1419,122060489294039),(1420,574474002033391393987513073798),(1421,4058720597062372016160),(1422,9187469458837173674137),(1423,1153051262549876912),(1424,122060220833945),(1425,954848886466486293),(1426,67103352950438944727679108),(1427,299617157098853708131344203844),(1428,92919001415815),(1429,1099008067021463748),(1430,12618117929806504517705),(1431,1044931881915711621),(1432,17614096571487847391846150224063021060),(1433,1360019),(1434,972895731106242695),(1435,1035941177416278183),(1436,8560239617486827618436),(1437,8560302678878136598664),(1438,129203891544117),(1440,1711436585663037500),(1441,57730820117609706506870837),(1442,2535576054278599099717986134999084),(1444,17181311135),(1447,8117540287059636330629),(1448,343046003027137383000660290911573294743705),(1449,118761551274137),(1450,118761685925983),(1451,12544736293421719396372),(1452,1035941177416278159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514247,get4 s2514247 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514247 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a64928429116d 0x20b615088b31396 0x245a451c3b509b2 0x126c43f888d01f2) (w 0xb0445b89571236 0xb9c16f867f052e 0x8ac01681f503de 0x20dc4f888ab076a)) (q (w 0x22cc451884d04f6 0x2d0c38f41ef8542 0x232c46c81ef0586 0x9ec31a88370eda) (w 0x164c451884d0c12 0x22cc314802d0b22 0x7be1da84d90542 0xc520fac0651211))) (q (q (w 0x27d43f6471f8042 0x28c37b88a39012 0x16c0338187031a 0x114c35781290f5e) (w 0xed4115837903e6 0xa841ae88b28253 0x24c4451435d8586 0x1ebc05186f701ca)) (q (w 0x1940358059111a 0x4ac093887f0892 0x8ac1bc81f30252 0x26b2094c0d1076a) (w 0x2adc3d741f388a6 0x7cc43f83d70d5f 0x8ac1da81290a22 0xf6c45b412981a2)))) (q (q (q (w 0xa8c246849b093a 0x2cdc21e8449111a 0x66c0f2857d10fe 0x1a8c3a0812904c2) (w 0x165c31a87790eee 0x1404016859106f2 0x6cc2df8609076a 0x19413885f50496)) (q (w 0x22ac31381b9129e 0x7bc44c82750376 0x272c426822b0586 0xa8e15088b306ba) (w 0xa8c15084291165 0xf6e59e884c86bb 0x10a615088b306ba 0x1abe40489310d5d))) (q (q (w 0x4a40f982d110fe 0x4a611583b501a2 0x17d44a7802b0a6d 0x164413a82710372) (w 0x171c11548a38b2a 0x11040118b04922f 0x6ec3828b370176 0x24c43d7806b03ba)) (q (w 0x13ec404891710fe 0xdf41bc88a305a2 0x8ac1da8501005a 0x49a3d7c7770e82) (w 0x9d40dc894f00ca 0xb4435748a38456 0x1ebc0f9887f1146 0xed409482610336))))) (q (q (q (q (w 0x8ac15088b30c12 0x1ddc3a087790d46 0x22643b688d90bc6 0xd7442682a303de) (w 0x189445942a38852 0xa8445986350542 0x213430482a30853 0xa8e15088b306ba)) (q (w 0x22da1aec48d099d 0x1fb4263829f099e 0x16441be83730b2e 0x131e14b83b50a02) (w 0x1a8413a82d109f5 0xed4280837d06f2 0x8aa1bec22b0892 0x20b41ed445988b2))) (q (q (w 0x105a1edc2a11166 0x249446388b706ba 0x1d0409482df0586 0x1db43bb871b11b2) (w 0x16442cb84290ede 0xa5c0f78899005a 0x20b442686090546 0x4a615088b307b6)) (q (w 0x6ec22c81f30675 0xde41be843d0372 0x223411584490806 0xf6c0f788990252) (w 0xa8e2ff84408253 0xd7611580f515f9 0x4a41da89cd08d1 0xf6e24d895686fb)))) (q (q (q (w 0xa84459837d06b5 0x15dc2e6435b906e 0xed4485846888b3 0x133e094835d08d3) (w 0x102c12c87cf0881 0x49c03280590dee 0x22641bc85c7099e 0x8ac09484d103de)) (q (w 0x171c19d44cf86b6 0xb4413a84410376 0x137c4c8880907ee 0xde4214876f0e36) (w 0x4a426881ef1132 0xed415088b30c0e 0x133c3f6835b0456 0x4a4234837d109a))) (q (q (w 0x2c84446435b86b6 0x7bc44c822b06b6 0x1a3a094c12909a2 0xeb434441ef81ce) (w 0x13f406380190072 0x236420984171302 0x1cec38d88c51196 0x136428488f10e7a)) (q (w 0x19fc45b86410936 0x158c2e685cb079a 0x219c2c885870b26 0x181c094855b005a) (w 0xa844598629076a 0x28ec1ae435b87f2 0x8ac094855b005a 0xa8420885010682)))))) (q (q (q (q (q (w 0x22641ad8837076a 0x27ec41b435d8456 0x22da1bec89906b6 0x20744048b490cfe) (w 0x131c26c82610e46 0x181c208802d0336 0x1c8435180e5093a 0xa84459884d1322)) (q (w 0x10a61da83f90fda 0x494038865d0a65 0x16441b9842903ca 0x1044094855b005a) (w 0x10a6115835b106e 0xdf421481270455 0x17321aec89906ba 0xd74035807107ea))) (q (q (w 0x164c44c835b106e 0xb42c8837906e6 0x156c1da85010456 0x53c455402d8252) (w 0x16542c9855f0ac6 0x4a42ad82a11166 0x53c2e38836829f 0x15743cf422b8456)) (q (w 0x53c41b822b10fe 0x22cc094855b005a 0x158c574402d8542 0xb444682d71156) (w 0x4a42ad82a11166 0x53c41f8836829f 0xb444682d71156 0x4a42ad82a11166)))) (q (q (q (w 0x4a601c895e805b 0x10b40a7c3ad15bd 0x1cdc255422b89ca 0xa0c12742d78dc2) (w 0xba43408802849f 0x20321adc2b1138e 0x9fc04d435d881e 0x12540a7836a86e7)) (q (w 0x53e42582ef0c52 0x2494140821b0591 0x2b321bcc95715be 0xba21bec3010632) (w 0x19a21dac2b10d02 0xac4490442984a2 0x12a445384698cfe 0x188433487e7091a))) (q (q (w 0x211c3e487b904a2 0xb415d44ab86e6 0x131e0e185548577 0xae415d859d15f5) (w 0x2a0c3e987b50c42 0x1fc215cc49b093a 0xae423486210852 0x126c24e848d06e6)) (q (w 0x9c215cc0930956 0x7da15dc63f154e 0xb413882cb059e 0xaec33385a90853) (w 0x25a451744698c32 0x95c33385a903ee 0x1db446c84690bf2 0x1f6c30c82b70c6a))))) (q (q (q (q (w 0x126c24e82b910a2 0x12ac3148607091a 0xae63dc802d0126 0x38c24b84a71599) (w 0x2a0c310892e88d3 0x129e17f836a892f 0x22d2116c22d0dad 0x2492255c589131a)) (q (w 0x2a3c45384cf9396 0x96c15c80d10126 0x16463248a288b0f 0x19bc1d6864706d5) (w 0x191c3b245938bba 0xfe417f837d05e6 0x15d41b042f381ae 0x24822cac46507de))) (q (q (w 0x16543f045978d02 0xadc25d85968b8f 0x16a429b45978b8e 0x24c13d88468b8f) (w 0x60c34645878b0e 0x31c05b898901c6 0x1a2654787bc8c7f 0x19ac12783ad0dd5)) (q (w 0x93e54b85e70bc6 0x164c1d181650a21 0x1924140866e8bc7 0x12642f188148d47) (w 0x1adc40a45e3952e 0x16443358117075a 0xe454b80b70c92 0x64410a80ac8c93)))) (q (q (q (w 0x1ac437a86c70592 0xebc08b85110d2e 0x20542f185930746 0x126401c8a97016e) (w 0x2a3c3d040ad8c92 0x21421d7c68912b6 0x8640e54497892e 0x15040e54215842a)) (q (w 0xebc498822f064a 0x14042ee82150db2 0x8bc0544215952e 0xb1c0b2816d0db2) (w 0x1bac36a86fd042a 0x2a601c8a97016e 0x2a40c383a30a21 0x1adc08b8497075e))) (q (q (w 0x126424d8649015a 0x5400b84131366 0x31c07480130032 0x9ec15c863f01a2) (w 0x23643a0842d0072 0x1b44355871b1196 0x1de43b7876d0eee 0x161c280863514f2)) (q (w 0x10ac30384110c62 0xdcc05b83f90c52 0xc6418e81968027 0x129424a870a802b) (w 0x2a6117822c802f 0x2b643c84bb0fc1 0x3a62ce85750a65 0x65e40684bb0fa9))))))) (q (q (q (q (q (q (w 0x4a210ac4a70825 0x232c209842d0032 0x29e43b7876d0e36 0xfe431486070c6a) (w 0xe431f4129816e 0x1ddc4658741085a 0x181c31a8a790eda 0x4a609483f90c52)) (q (w 0x86617f831f06f9 0x10ca116c59d10ad 0x1acc1d584e7022e 0xfe40c9800106d6) (w 0x606b80e7016e 0x8be4538a95108d 0x106215cc4d90025 0x28446b437d9296))) (q (q (w 0x200c168817f0132 0x2a3c076874909d2 0xae43e488a7108e 0x9ec00984d106e6) (w 0x1f244238a8b0126 0x4e049827b06e6 0x24c0098251108d 0x11a2009c2b904f6)) (q (w 0x159429740a181aa 0x11a62d481b0875f 0x18641d7c529075d 0x7da24bc84911c2) (w 0xb44a441f7805a 0xb3601682cc8933 0xaaa253c02d0e21 0xb44dd42ab805a)))) (q (q (q (w 0x15060168a4289cf 0x1bb22c3c02d1491 0xb452f463f805a 0x1a5e01689ec8c93) (w 0x2152003c02d000d 0xb411b46af805a 0x2e016800a846f 0x2b42006c02d0019)) (q (w 0xb44e846b1805a 0x1b1e016899c8d67 0x1032368c02d1551 0xb4438440d805a) (w 0x1bb60168b068dc3 0x262a37bc02d102d 0x26f4214402d805a 0x2dc063868c8dfb))) (q (q (w 0xae60e382b8818f 0x19a414b8a690fcd 0x211c3108251125e 0x9ec1b980930f92) (w 0x4c15c80d1038e 0x126c3dc42b9838e 0x283433487e68e23 0x1f24423862104a2)) (q (w 0x1c440e3827b06e6 0xae60e38a170572 0x4a334c0070e95 0x2992009c1c70572) (w 0x8d42a042b98d26 0x1c8617382e30d27 0x1cde03885831675 0x19a23bcc1b709cd))))) (q (q (q (q (w 0x14c2334c00d0016 0x15dc3cfc1a30b42 0x1f3e009809a8f5f 0x1fb616f89ab0819) (w 0x15dc0d185a10a65 0xc5403281e49013 0xb3420682de902b 0x2076153840c902f)) (q (w 0x20b61a080d10f71 0x20de318842b0822 0xed61da82530819 0xba417182cb0819) (w 0x1a5c2068858907f 0x1fda426c83f054e 0x6d242ac7b701c2 0xd443e741b594fe))) (q (q (w 0x384423485781a2 0x167429948598f92 0x6643f048678aee 0x1cde232873690e3) (w 0x269c3da80e50f79 0x22362c1861090ff 0x1f2244cc1a71369 0x3d43a448a384fa)) (q (w 0x1fe444f48ab81d6 0x203448587349167 0x188444c48b79076 0x10a2478c2af1133) (w 0x20745a44917833e 0x181c4778ace903b 0x43c53c48ef8c52 0x23bc33081289293)))) (q (q (q (w 0x8ec51c41298e22 0x23be07380c68cc3 0x20da4a5c0d10681 0x4ec370494f8a02) (w 0x1c26321870892b7 0x19402c813b0e95 0x1742370c1270dc2 0x22ba4c5c3ef0b06)) (q (w 0x964154499d8ff2 0x26ae3788882934f 0xd924d6c2cb03ed 0x75616f853903aa) (w 0x4a24d9c0db1429 0x1d92094c4d90936 0x1f4a00ac495002a 0xe8c1b546898d12))) (q (q (w 0x144450789f70e2a 0xbbc26c811b01be 0x46c09486888237 0x1d0426c8a7901a2) (w 0x1db446589810eee 0xfe431486070c6a 0x1c4454188988253 0xfe40948417093a)) (q (w 0x181c31a876f0e36 0x2102344c7cf0c52 0x864168840f03aa 0x43c08682b70fee) (w 0x1a243de88510fb6 0x10ac280846f0f9e 0x136453c84110c62 0x232c4c0831705de)))))) (q (q (q (q (q (w 0x106417e87110eda 0x4a420b849d091e 0x18d43b7871b07f2 0x9ba086c6290c0e) (w 0x23c43e741298376 0x11be0db840e83ab 0x7543ea889909ce 0x215c50684e90f9e)) (q (w 0x1a2609e881683ab 0x56a388c5fd04dd 0x1a2616f823b0d12 0xb443f6846f0a81) (w 0x1ef43fb89b30fb6 0x13a426887cf03aa 0x181c31a876f0e36 0x6dc50f41d58c52))) (q (q (w 0x11be3ec8a41059e 0x91c2c186a51315 0x103406489108fb3 0xd6c15881a50e92) (w 0x8bc48582d104a2 0xd720d2c803114e 0xed444c8a41036e 0x754117c46f034a)) (q (w 0xd6e3e7810d09d2 0x20fa1aec0c902f5 0x1fdc40bc681103a 0x1f3c1ad884710a2) (w 0x7560ea84e9021a 0x75426780d108dd 0x14fc0ca435b8f9e 0x236433582830eca)))) (q (q (q (w 0x14fc43041958c82 0x44c12782190eca 0x86c01c86070592 0xeb417686eb0dea) (w 0x232c21688d90cd6 0x1bac0ca83f90c52 0x10b433582ed075a 0x1c6c46588d90832)) (q (w 0x1dbc3b684a5092a 0x249431a87b914f2 0x18a430383f90c82 0x1f3c086822e832b) (w 0x8be0ea835b032a 0x8bc4a48a050fa5 0x7541ad81950f9e 0x1bcc0a78378845f))) (q (q (w 0x232c46c868f085a 0x4440878715118a 0x18d453c876f0eda 0x18a430383f90c82) (w 0x1a04504414f907a 0x37c0a78851049f 0x34e3de887f01a6 0x214440b84510fed)) (q (w 0x211c3de80d3032a 0x1f3c08681d5045e 0x28434c821481a7 0x3c48587d48143) (w 0xd4407b80ed01f6 0x37e54284e9141a 0xed445b40f788de 0x10340f2410d834a))))) (q (q (q (q (w 0x11ac0d382530afa 0x3b407d810c829f 0x34c3e780df01ee 0x37e27484d90026) (w 0x28607180d50141 0x49c0db81bb03a5 0x356168827505be 0x255c3ed848d0dc1)) (q (w 0x134406a829714d2 0x34c3e784e90fee 0x8ec16640e381be 0x1d2a07bc2e305d2) (w 0x1f6c07a80eb1216 0x214407180d1141a 0x37c42387f7102e 0x34c3e784d909d2))) (q (q (w 0x38e16789ac81bf 0x164086c14f025d 0xd0407680fb001e 0x14044a7849d0c3a) (w 0x53e318842b0822 0x69613281d905bd 0x246424a831d11d9 0xa5c1578a6912ae)) (q (w 0x2b7c1d6821b034a 0x2364093812b085a 0x1dbc3b688c51196 0x190449286350586) (w 0x2dc314860707f2 0x34c06f814f0232 0x6963e7846f0f9e 0x18c421584110219)))) (q (q (q (w 0x4360a7874900b2 0x1194441831d1339 0xc5c39a8059025e 0x18d43b688cb085a) (w 0xed4314860707f2 0x3b407d8195021a 0x34c3e781a501a2 0x10441a040ed81be)) (q (w 0x43631880fb8856 0xb7c29c81db0aad 0x249456f82c30b56 0x2144340883e829f) (w 0x23b20a7c629029e 0x255c462821b092a 0x2dc320892515be 0x23643b780d30232))) (q (q (w 0x232c216831d165a 0x18a430386350eda 0x21320d2c0df07f2 0x69442881d58d02) (w 0xc5c3e0814f052e 0x232c46c8127085a 0x181c1fc86350eda 0x4340cc88410c52)) (q (w 0x3b43e780d301be 0x4362bb81e281a7 0x21420a7c8e115c1 0x3440ca81a58d66) (w 0x34e07680df01a6 0x1cc206fc3011661 0x256c39840ed80ca 0x10cc018834a832b)))))))) (q (q (q (q (q (q (q (w 0x26943b688cb063e 0xb3413a40318eee 0x76e4d588a683b3 0x181c1fc86410029) (w 0xd3a00ac2ef0c52 0x34400083850e56 0x1c6c46589a50832 0x1dbc3b687770062)) (q (w 0x18a430383f90c6a 0x85608c84e101a6 0x129428f86810fa5 0x106407088590002) (w 0x1db4018871b1196 0x181c1fc86350ede 0x1344069825b0c52 0x11c424684e109b2))) (q (q (w 0x104419f86310856 0x181c1fc8b27042a 0x1940ca40018c52 0x66443887fd024e) (w 0xc606880e51652 0x18a430383f906fa 0x123427484d101a6 0x1c42b341958002)) (q (w 0x181c1fc819510f2 0x2c9c00084d90c52 0x6314860707f2 0xb4434489370a81) (w 0x1064068887f10aa 0xfe431a876f0e36 0x34c12d86290c0e 0x6246800109d2)))) (q (q (q (w 0x2c9a0cac8170fa5 0x18a430383f90002 0x1b1a000c0130136 0x1a1c4a642158d0e) (w 0x15043f6422f85a2 0x8543ea426585a2 0xc7e27484a90507 0x13a418f81d51019)) (q (w 0x34406a431f845e 0xd464ab87b9052e 0x256c290867d0e69 0x4ec166817a86b7) (w 0xd6c25d87351012 0x7621adcb2905fa 0x1fc44048867039e 0xf3403282fd06b6))) (q (q (w 0x269410c8047069a 0x34406b80e50b76 0x181c31a87b90eee 0x134417680d30c52) (w 0x1384000831f06a2 0x394056803086b7 0xd441ad81db0f72 0x136426880d30de2)) (q (w 0xa0a018c31f09d2 0x2b60698957053e 0xd341e6867d0a41 0x269410c8197008e) (w 0x1ddc06b80e50b76 0x18a430386350f72 0x1ff440682ed01a6 0x2b43dc80d10332))))) (q (q (q (q (w 0x13a4268831f0062 0x22aa018c00109c2 0x27743f383411216 0x104431a876f0e36) (w 0x181c31883f90856 0xc440180d30c52 0x42a056c4d909d2 0x4ac168806506ba)) (q (w 0x104419f846b025e 0x34c12d86310856 0x1364274880309a2 0x4418141978292) (w 0xb440bd80c90e92 0x217417686d30df6 0x10ac31888030682 0x34c12d84110292))) (q (q (w 0x13441c582d7032e 0x13a417684e509c2 0xc4056882d09b2 0x4318842b0822) (w 0x86412680148003 0x9f43a3401585da 0xb5413287b48063 0x1c6c4ee84d104fa)) (q (w 0x181c31a876f07f2 0x2b606980010c52 0x13a4056827d0f6d 0x34a056c0d30002) (w 0x6543db40c984fa 0x13a426c80c90f92 0xb8a000c0ad0002 0x404d40ad8d2e)))) (q (q (q (w 0x1a3c00b40018026 0x106420980d701ce 0x17b412582708193 0x5437c83250a7e) (w 0x23141618495002e 0x2b7c1d680c90c82 0x232c216803911b2 0x181c31485a50e36)) (q (w 0x39c34a401587f2 0x105c47d86a301ae 0xe410d801512ae 0x232c46c842d15be) (w 0x1dbc3b6871b119a 0x249431a85a514f2 0x18a430383f90c82 0x7da00ac00101a6))) (q (q (w 0x24dc36b81f912da 0x26aa00bc2c3058e 0xe1418a834f0b2e 0x19400b85930702) (w 0x1a642c88127008e 0xe40cc80c70d1e 0x35c07280e7062e 0x269420c842d01a2)) (q (w 0x1ddc38d88cb11b2 0x18d453c876f0eda 0x18a430383f90822 0x2dc00a800101a6) (w 0x21344d540178232 0x1c6c4a58418818f 0x10ac20886350ede 0x18a4303863107f2)))))) (q (q (q (q (q (w 0x93c3e94017802e 0x1064064c0e110fe 0xfe431a876f0e36 0x34c12d86290c0e) (w 0x3220cac017002a 0x1a642f140c984b6 0x35c07380390d1a 0x1d0420c842d01c2)) (q (w 0x1ddc38d88cb11b2 0x169453c876f0eda 0x18a430383f90c6a 0x228a0cbc00101a6) (w 0x34c00b8197032a 0xc740ea899c802f 0x1a040634195862e 0x232c21681951356))) (q (q (w 0x181c1fc86350eda 0x31e00a80010c52 0xfe431481950859 0x91c2c18af8832b) (w 0x9f43e987c30d02 0x18d43b688cb032a 0x406986290c0e 0x1d0a0cac0c7002a)) (q (w 0x296409780590ff2 0x44c08c868d018a 0x11ac459848f0432 0x104419f8301063a) (w 0x5c17686310856 0x10b401c8317032a 0x181c31a876d1196 0x453c83f90c52)))) (q (q (q (w 0x31635988ae802f 0x220c3f0867f1411 0x1fc40758734832f 0x28ec1a086b30052) (w 0x1c4123858303ca 0x18c42158411032e 0x6dc34b8920832f 0x91c2c1807103c6)) (q (w 0x2644453867f10f2 0x5c24683f9032e 0x181c31a876f0e36 0x65400a80d30c52) (w 0x91c33f82e0802f 0x200c16889370d2e 0x65e3e488a7021e 0x9f43e9822d0f69))) (q (q (w 0x204c0cb849d091a 0x18d43b688cb002a 0x5c0ca86070c52 0x1c1a00bc0d30002) (w 0x37c2c985e702d2 0x104c17f8b2d05e6 0xe40c988d901ae 0x105c31488cb085a)) (q (w 0x20da0b4c3f90c0e 0xf62063c017018e 0x14240c383a30706 0x5a406487c90a1a) (w 0xe40c988ef0e2e 0x232c3a08413085a 0x1dbc3b687770e36 0x181c31a8a790f72))))) (q (q (q (q (w 0x9f405b80150002 0xfe431480d3002e 0x6009809b018e 0xb9200ac385068d) (w 0x151445440178d62 0x16342c581b30376 0x31c1258272818f 0xfe42c7876f0bda)) (q (w 0x18d43b689430b1a 0x400988350c0e 0x9f43e640018c52 0x20fc34985868027) (w 0x12a414f8658818f 0x265c1a540c993ba 0x1fbc06d87d081a7 0x230408d842c81b7))) (q (q (w 0x18b41fc89870e82 0x5a612886fc8237 0x1fdc34282d10e41 0x64e26c84e9108e) (w 0x10a411d86830b0d 0x49c032874b04b2 0x1a1406341959652 0x6660fe82b8832f)) (q (w 0x194c14081d58436 0x126c45f8adf0cae 0x247431b41db8c82 0x19ec287846d0b0a) (w 0x1e1c3c981db10a2 0x1ef40cb88470236 0x10440a48193032a 0x46e31680d10856)))) (q (q (q (w 0x64e26c8a6b108d 0x3543d0829713fd 0x1c2405040d5956e 0x53401c83190e36) (w 0x268447e84e30e7a 0x3543fb81830a1a 0x127441e80d10c82 0x2142050c3f90c5a)) (q (w 0x210405080d59036 0x29ac42386131606 0x46c3ed887f0326 0x40688a85109e) (w 0x139c07189368143 0x2364381411b855a 0xb0c16887191016 0xfe4471826d13a6))) (q (q (w 0x53448b89b4829b 0x94400087ef0236 0x10a40cf88c8829b 0x944478814d0236) (w 0x126c05940a18142 0x53619c81e28167 0x64e17089b70b95 0x184c00086e3109d)) (q (w 0x2860508001109e 0x25020cac11b1131 0x35442741978346 0x4050860b032a) (w 0x3562da85528143 0x7da0edc0591269 0x16439a42198b52 0x2934298424b80ca))))))) (q (q (q (q (q (q (w 0xac526424d8a6a 0x138a127c5350a62 0x1f6a132c4db030a 0xc1c2994283856e) (w 0x10340a642b98b3e 0x1fe412b88d50782 0xcf20a6c1bb0552 0xb5e1b28369076e)) (q (w 0x15f40d4830f0a65 0xb6166802c85cb 0x2302179c57b12cd 0xc0e26c8999130a) (w 0x2bda18fc72705ed 0x198401643258376 0xa5c432402d85a2 0xce61e08338868f))) (q (q (w 0xd2e20b88f90a11 0x16e21a7c3e90a49 0xc84566435187c2 0xb6c51d435b8646) (w 0x1c8c3f742db8db6 0xde649c899086bb 0xb44056ca4f0159 0x9e613c809a86fb)) (q (w 0x1abc17382a7046d 0xbb406f42a785a2 0xaee2fc82ba81bf 0x10a2176c0e3094d) (w 0x11a429a43818356 0x14d21c1c6190a5e 0x174a187c30f035e 0x1ac418386f707be)))) (q (q (q (w 0xe16298852f0c96 0x1ac21e0c27b0135 0x17dc1c243d98dfe 0x167430c8a770dfe) (w 0x54c03f807c870b 0x1fe168880a80fb 0x1cc21c2c5750709 0x106600680070016)) (q (w 0x1a9a219c3070b4d 0xa540fb44518b66 0x11a62b2882e852b 0x862236c2cd094d) (w 0xb3414a42198c9a 0x17ba14ac6670b52 0xaac10cc6630432 0x11be2438146859b))) (q (q (w 0x74a238c0271441 0x112c4c741d3843a 0xae62ba82b8843b 0x2b7a243c62d1351) (w 0x18144c6448f8c4a 0xc3e310830e8977 0x23ea228c56f08a1 0x2dc4af44cf8c1a)) (q (w 0x125e32884968a73 0x23ba15fc62b057d 0x18bc489453f81c2 0x159e17788608aa7) (w 0xd6a064c60d0191 0x15c40a6435b85de 0xa5630c8294829b 0x2b9a2c2c0eb12b5))))) (q (q (q (q (w 0x43c13245938c4a 0xa56155829484cb 0x1742155c3f915ad 0x7da2cbc3df0b6e) (w 0xf7400345a5832e 0x39442043e587ca 0x157c3e545a78fc2 0x17f413845b58f76)) (q (w 0x178e19882f68b77 0x16ac13b82c30bb9 0xc5c2aa85570bfa 0x136446588d91302) (w 0x17be29e842c8bdb 0x2c006800705f5 0x1936325865e8c3b 0x1e5c15b818d0f69))) (q (q (w 0xb8e16882a705c6 0x1ed43cb82b70d5d 0xb8c3db8183030e 0x251c014842085c7) (w 0x8dc05f46598626 0x198604f817e8cbf 0x198e294856911bd 0x27a436f81070845)) (q (w 0x199e30d864b080a 0x19ee25884bd0ef5 0x2c6210fc21f03ed 0x6a44a346898376) (w 0x16ac57b468d8a52 0x1794463866b0586 0x17b646c84d90bda 0x1a4e17d82f711fd)))) (q (q (q (w 0x13841ff864708f1 0x191e078874a88f3 0xbd2353c0f113b1 0xc4c188800b001a) (w 0x18b40dd85ec8daf 0x122e245800c8dc3 0x1b8e25884bd0cd1 0x10c627083ff0861)) (q (w 0x1bce34781150fbd 0x231c2ee8a0b0859 0x3bc07e87488def 0x76e03281da8df3) (w 0x257237dc41b0ec1 0x167418585751656 0x101420f46fd8c36 0x1b0a383c61b0962))) (q (q (w 0x13dc0bf471584b6 0x67c13344f782ee 0x1ec40288880833f 0x86634b82188e2f) (w 0x144a2e7c3e90b9d 0x1e5a250c3d30942 0x10b2390c7b5031a 0xa0a177c2ef05e2)) (q (w 0x3fc0b442838562 0xc2c22f841e82d3 0x1c8e0e1826e85e3 0x1bce3ef81130de5) (w 0x16c2393c055024d 0x129a395c66b0436 0x22ea05ec2d1017a 0x19c3454761918e)))))) (q (q (q (q (q (w 0x1d9611286968d17 0xb7a3dccab70f49 0x38a3e7c08701c6 0x1fb636d81dd0346) (w 0x1d8646588d90ec1 0xd8a409c5531512 0xd9240bc57d0616 0x1c41d9830b0bc6)) (q (w 0x121a2f1c68d08be 0xbe2243c3ff0bde 0x1574420481d800e 0x15743e1482d9092) (w 0xb2c10b482f8f96 0xda401f8360842f 0xf7c1f38006906f 0x444191842e90ab))) (q (q (w 0xc8e20085de8223 0x287a2efc24505bd 0x245409848578376 0x145c24084c48263) (w 0x30c0af81570726 0x218613e884a90b3 0x219620184430871 0x126c2a582030955)) (q (w 0x2a6444583170366 0x16342c58b21087e 0x1faa101c627116a 0x126c251888b163a) (w 0x114c43e4867891a 0x18d4268855d0406 0x1e1446c893d152e 0x22d430286250efe)))) (q (q (q (w 0x1fac2248b528407 0x12ac24d84a31116 0x22d4302820310e3 0x212c0dd83c08407) (w 0xb0c459c26d04ea 0x163c3bf88d90cda 0x22a443886250b16 0x80e45a86050406)) (q (w 0x4bc07586770e25 0xa7c3f5812b14b2 0x226450b4871889e 0xa5c438884b116f) (w 0x228445a860514ba 0x16fc21d48c58406 0x19b426882c31193 0x23143bf88d9152e))) (q (q (w 0x163c10188a1089e 0x5fa101c6250b16 0x22cc59b88c58786 0x114c45084df100e) (w 0x134421d8441089e 0x22ce13885ff04ea 0xf042ad89370b49 0x2a5c3c8893d0c6a)) (q (w 0x212c12b86091166 0x189413682710b76 0xac1b245a58406 0x114c0f980711022) (w 0x157c2ae883510fa 0x152c2a283170ab6 0x38a015c58d0b16 0x18d41e0855b032e))))) (q (q (q (q (w 0x17f4128884b0c12 0xae01581b304e6 0x6f42068b150d25 0x182431a83c10ab6) (w 0x94412c82571096 0x1a0cbc2730bfa 0x10cc204871308a2 0x1e7429385290c32)) (q (w 0x7ce2ad856310fa 0x182444587751095 0x20d40f986350c0e 0x22a40cb81bb0386) (w 0x1e4449e87510056 0x163c2d282c30cda 0xae10186250b16 0x2a6416184d10bb9))) (q (q (w 0x1154287419784ea 0x153c354833a83e7 0x10ec21e8b35077e 0x9c42fa85ff0c76) (w 0x296c454420388aa 0x162c2c6855b0ce6 0xb0c0d9845512ce 0x2bc2a344098406)) (q (w 0x156c2a788a90c56 0x10ec18b85f30c76 0x163c20484d1087e 0x6cc22a858d0b16) (w 0x2282057c2030586 0x2974329887110ce 0x18340cb878f119a 0x2bc13982511096)))) (q (q (q (w 0x162422a81f3116a 0x1452057c58b0b1e 0xac45841978816 0x2814425402b815e) (w 0x1134458827d142e 0xac3e6867d0ec6 0xd9c38940af912e 0x112c487832715e6)) (q (w 0xccc2d9855883e7 0x20d445481bb0a52 0x7cc43e85630aba 0x29c20f9c3e10ab6) (w 0x1a1c29042038b66 0x1dbc46684ab091a 0x22d430286250c6a 0x148a0f9c1f307c2))) (q (q (w 0x10e2204c44d0d0a 0x102431c83b70be6 0x7cc458844d0d0a 0x2cda057c897015e) (w 0x10fc2318a9914b6 0x65442541f3889a 0x7cc458827d142e 0x2bc44b802b0f9a)) (q (w 0x7ce0e682e0815f 0x22c413e83b51095 0x2182104ca170412 0x233432a8297116e) (w 0x22c4302848f0f1e 0x162410488b51426 0x13443e6858b0b1e 0x2be44b802b015e))))))))) (q (q (q (q (q (q (q (q (w 0x82613f81951069 0xed630b855b13dd 0x22d2204c49d1115 0xabc15887eb0d5a) (w 0xe044da4433852e 0x273440381850866 0x824458861704a2 0x22a4341852a8703)) (q (w 0x1e443a883b50a8a 0x9cc16181b30cda 0x16342c5858f04da 0x175410488b104a2) (w 0x8263e688a10702 0x2bc10480131095 0x212a009c8970056 0x102456e438184f2))) (q (q (w 0x10f431584d1088e 0x17fc0c588a90882 0x103c43987eb0376 0xb62c5858f005a) (w 0x222c39489bf1169 0x61426f858113aa 0x16241c0802d100e 0x152c454402d9162)) (q (w 0xb4413a81b31326 0x126c38e89b91286 0xc5c2c6858b0b12 0x206c13c438181c2) (w 0xe0445a82799096 0x137c4038a8d1116 0x150a1c0c84b09a2 0x2a5c3c8875113f2)))) (q (q (q (w 0xbd419b88a90c56 0xdfc377841f01e2 0x222c3f58403088e 0x234c39484a3091a) (w 0x184c13c88b50c1a 0x16342c5858f0b12 0x9e61c083171096 0x8dc1e183b715c9)) (q (w 0x264c0228b370e26 0x21cc13a825904ae 0x63c40387ad05a2 0x22c40168279030a) (w 0x82400988b105ba 0xac3e680af1142 0xa7c4d04013912e 0xf9c2dc81fe805b))) (q (q (w 0x10b2022c1eb06da 0x2be57183a50bd2 0x10ec21e84f50675 0x82613e87c483ff) (w 0x9e63e3827d1135 0xb76340884d142d 0x2a4a1c0c3270871 0x112c1c043b58c4a)) (q (w 0xd9c17c438189de 0xc9c1c0890f15e6 0xe06277844b07ba 0xf7622584ef15d9) (w 0x10261db800b0675 0x10ce30386091085 0x10fc21e848309f5 0xc2c2be853288ab))))) (q (q (q (q (w 0x9cc12b840c88c7 0x1e8403688408907 0x1b5c25a841e8957 0x17d42ff839689f7) (w 0x102c12c80ce8a1f 0x146647585188a43 0x70425382271455 0x95c35844a783d6)) (q (w 0xffc27088ba8a57 0xdb41c88abe8a87 0x178c3ee82d68a8b 0xb5e038857d0616) (w 0x184c29a89e70d3d 0xe2c00a45478ae6 0x2c84531843c802b 0x27221c5c4490806))) (q (q (w 0x35c0f7454b8c0e 0x156619d886483df 0xcea2bec33b0881 0x176c20b4581876e) (w 0x163e474848e8b1b 0x147a25cc4b90841 0x15622d2c4ed095a 0x16322acc37709da)) (q (w 0xbdc21e458d8c0e 0xbdc22045b385f2 0x111c57845d585f2 0x9bc0f989b48bb7) (w 0x24d20f9c2510236 0x2742a045dd84fa 0x178e311841e813b 0x1d2a2eac4d10ba9)))) (q (q (q (w 0x9fc13e872f032a 0x18542308b508be7 0x12e622d84b88c2f 0x18e6359860b1171) (w 0x10ea339c0fd0849 0x3fc4f1467d8892 0x164032873881ff 0x179c2f58a1c8d03)) (q (w 0x986305869104c2 0x2ce2101c3330405 0xef405d45e78616 0x179c4ae43bd8186) (w 0x1a0e2798b168bcf 0x135e26b83cf13bd 0x7da2edc4030bb5 0x9da342c42904ae))) (q (q (w 0x27a40dd81f7051e 0x1b5a348caab04b2 0xd4c21e847b077e 0x188c079469f8806) (w 0xd3e25a834e81e7 0x3ca354c481028d 0x128c46740f3880e 0x81c23846ad8c0a)) (q (w 0x1ab60c686ac88e3 0x77a377c4ed162d 0xc343394713848e 0x19ce2598422861b) (w 0xbda25cc0f90971 0x6c238ec0290196 0x16450b47299186 0x167c2bb85d28e5f)))))) (q (q (q (q (q (w 0x1dd602d874a8ea3 0x1eb61b683770995 0x1a3f5c4d91589 0x19a2193c6d1064e) (w 0x1b4623d83b90726 0x7da114c2290149 0xc0834227844e 0xf841f48668900f)) (q (w 0x116c02887bc87c3 0x13444d2851f069a 0x12b431a89250eee 0xf8442087c10f42) (w 0x18ac1e683ef07e6 0x1acc42886051092 0x174410682268a3f 0x210a113c2890ba6))) (q (q (w 0xfbc41680a10a3e 0xb9c17482c3044e 0x284c427884b048e 0x213a050c687142e) (w 0x182c155451f8542 0x25ec28442ab8936 0x1f06305849b0ba3 0x1fdc40dc2d11191)) (q (w 0x2b7a41ac4d109be 0x122432748618b56 0x24ca148c2910c02 0x1a5c1ec448987ce) (w 0xf4428443d98472 0x1d543ab86d31592 0x13ec33443d18b36 0x121430044fb8c3e)))) (q (q (q (w 0x1092242c0cb0876 0x100c24284230d3e 0xeba242c5290c3e 0x193e36b859b8b3e) (w 0x1d2c24282030cd2 0x14a441281bd0d1a 0x156c420882d0ac6 0x1b441b0469f8c3e)) (q (w 0x10fa3aaca73065a 0x7923abc3610da2 0xdec0d482e50b86 0xf9c1ab866915e6) (w 0xe3c3ab832f0ed2 0x2bcc3a542e58616 0xcbc172836900d2 0xb96185838f0eae))) (q (q (w 0xae40e7871d04e5 0x11ec368866906d2 0x20943ab832f05ca 0x1d54424855f0ed2) (w 0x1a7c1858a45071e 0x1e7c34842e58ab6 0x156c0de868d0e96 0x21042b188250c3e)) (q (w 0xb94222882d0a52 0xb9627684fa837b 0x1fe2242c0050909 0xa42134437886e) (w 0x168425d81b1091a 0xebc29a88510b32 0x14a429d861f092e 0x24c42340298aca))))) (q (q (q (q (w 0x1a363608850892f 0x1602114c3c90451 0x141a9843f06ae 0x4ec26543538012) (w 0x1543a58179028a 0xe4c36880b900be 0x13140a085208173 0xd4c09284490992)) (q (w 0x18142b182bd108a 0x20943a587f70a3e 0x1ac02f80550172 0xe4c368848d079a) (w 0x2e642888471082 0x50620184490871 0x63c3de8453087d 0xaf6229843a828b))) (q (q (w 0x11d21a9c6251051 0xd5658b844106aa 0x1b4420b83f9108a 0x131423e86050c62) (w 0x144c39e871b0726 0x211c42183cd091a 0xd521abc6b310a2 0xe4c262847d0da2)) (q (w 0x23021aac6310d66 0x4741aa884509b2 0x144c39d88cb06ae 0x210c423848d079a) (w 0x2740be411d8f7a 0x1b0c12282d105be 0x6143fb809d8c62 0x4743de818f0f42)))) (q (q (q (w 0x13241c984c50902 0x18cc42386b30da2 0x6401c8538823b 0x105c209842d1182) (w 0x1cf439d871b1196 0x661fc84d90a12 0x20940fa89a70d25 0x210441683370ac6)) (q (w 0x6442282bd0882 0x1814368848d079a 0x211c35988510ab6 0x47431281190292) (w 0xe4c26284c908fa 0xb0200cc8430d66 0x197417382891012 0x476412824705d2))) (q (q (w 0x1fdc0bec2d102f5 0x62402886bb021e 0x1f6c08e87bd10fe 0x158c1f084af0902) (w 0xe4c368848d1082 0x146c35988510c0a 0x641f987a10a2e 0xfbc421884507f2)) (q (w 0x2c5c1f0411d8032 0x1b4400c8517023a 0x47625683e08033 0x1b8439d41f58032) (w 0x158c41284d90a12 0x12341e68841105a 0x21140fa88470ab6 0x2a821aac019037a))))))) (q (q (q (q (q (q (w 0x187c294852f0b7a 0x641aa855b0616 0xd5c185802886af 0x634289873d119a) (w 0x12341e683f10f42 0x10141aa81f5108e 0xa600c84b30fb6 0x12ec2cc85bb0a5d)) (q (w 0x2094404855b01c6 0x144c39e88cd0abe 0x634423861f0616 0xa442483f10f42) (w 0x12341e684b30fb6 0x7d442386b310a2 0x19a200cc3550032 0xe4c1aa801907be))) (q (q (w 0x1ddc3a0874e8033 0x120404e40298c6a 0xeec5508a16813b 0x421d884483eb) (w 0x19a4256847d1086 0x145c00c83930da2 0x3d41bd41f583ea 0xcdc05a815701d6)) (q (w 0x137c3fb844102f2 0xa5c3bb87410a12 0x181431289570c6a 0x11f421d84750902) (w 0x1b444288019108e 0xfd431883cd091a 0x13241c984c506ee 0xd4a1aac1f50d66)))) (q (q (q (w 0xfc419687a1028a 0x1b4424683cd06aa 0x7d442380190c0a 0x1ef20a2c6b310a2) (w 0x12cc3ed818b0cfa 0x63c3de43538806 0xedc1e581410f42 0x137c3fb83530cd2)) (q (w 0x20a43bb87410a12 0x12341e686250c6a 0x6430283930da2 0x1acc42881f5108e) (w 0x18a40144145828a 0x12341e68145108a 0x7d442380190c0a 0x2c5a014c6b310a2))) (q (q (w 0xe4c368832708a6 0x5163688453087e 0xfbc3d0863d108d 0xf340a287bd07e2) (w 0x1acc4288605091a 0xa442486270032 0x160404c8178828b 0xf8c04e866883eb)) (q (w 0x6143ed87a10fee 0x1b4408c818b031e 0x212431388290726 0x214430280190052) (w 0x27624683cd0d66 0x1b5406882ff0829 0x2d426e854110b2 0x5e40bd843f044a))))) (q (q (q (q (w 0x1fdc0c881f50d8a 0x1b44246884b107a 0x2e405388410052 0x5143de85010d66) (w 0x210c0a4848108ee 0xf8c33484df0966 0x10fa05ac2490726 0x60c22487f703ea)) (q (w 0x1acc36887db0992 0x2d428081450052 0xe4c1f186690902 0x1d04284876f0e36) (w 0x189c41486350eee 0x181400c80291092 0x12341e686b310a2 0x131205ac09d0f7a))) (q (q (w 0xfd41bb83b70282 0x140404e87bd016a 0x51435983930da2 0xf8423e843a813b) (w 0x27442386d10a2e 0x1d3c08e8846813b 0x210c31a87770e82 0x189c04e88450002)) (q (w 0x181400c80291092 0x12341e686b310a2 0xa62d083ae8033 0x163200cc0190a3d) (w 0x4fc3ed409d8f7e 0x19fc34b8384816b 0x13cc27a86688173 0x4fe33f83d8823b)))) (q (q (q (w 0x165c33480190c99 0x19fc05c84890ba6 0x18642ce8575027e 0x137c0c285108283) (w 0x6460338a52828b 0x80a0fac36d0ea5 0x1cac33742038aca 0xbfe1548b36844b)) (q (w 0xd4e26e83cf0a11 0x236432981d5091d 0x1dbc3b68281119a 0x190431a892512ae) (w 0xb0c19241d58c4a 0x236424788bf0b56 0x2892192c6250e76 0x91c086435580c2))) (q (q (w 0xd5e2ad8950821b 0x1640dc84830fd9 0x7760d181dc875f 0x2b4a1dbc6250a3d) (w 0xfc4168473086e 0x156c280863100ba 0xd5e1d7851f06ae 0x11cc1ddc05d12a5)) (q (w 0x14041d7851f0c62 0x15e02b810c8797 0x9d4086c2c31249 0x111442143d98a3e) (w 0xf865758acf1082 0xd341fac3170881 0x21041eb8051134a 0x18d43bb8403088a)))))) (q (q (q (q (q (w 0xf8423a84d10c0a 0x18d43bb87410776 0x18c430280570f42 0x14041d787bd0a3e) (w 0x6941e583b706ae 0xd5e48587f680af 0x4740c580b502f1 0xf341f685110cd2)) (q (w 0x2d657587a10182 0x14421abc4df06ad 0x1e843fb818502ce 0x91c1ab8aeb016a) (w 0x1b0c01f8043066a 0x15a05ac6310232 0x2d436188110372 0x61431881190006))) (q (q (w 0x18401280c280af 0x862012cb330e96 0x128c428867f1246 0x21420b3c48d093a) (w 0x150435982df021a 0x940db81670fb6 0x92431881190d86 0x1741958816804b)) (q (w 0x126c1fc8264821b 0x99612c842882cf 0xcd61248687096d 0x100c42084451565) (w 0xd2607e834886af 0xb921dbc0fd169d 0x11242018b2109de 0xeee51b874a85cb)))) (q (q (q (w 0x1b8c1a484f512c6 0x11243fb84030c36 0x100c08e843a8797 0x5d432f43e18892) (w 0x3bc28780cf0286 0x15402f8b250e96 0xe7c3ed86ad0f42 0xcfc1f0836d097e)) (q (w 0x1fdc00c81bd0806 0x50e1e588510892 0x1e743a582591469 0x21041ab807100ce) (w 0xeea0bac4490806 0xfc55a439f8892 0x13444bb43bb8892 0x61c21e843b062e))) (q (q (w 0xe7c02f87a107ae 0x112420181750776 0x211a1cfc1bd008e 0x1fd21cfc39f05ca) (w 0xbf421e8635062e 0x100c21184210c06 0x1d2c01f843c85fb 0x50c1db82fd01de)) (q (w 0x1894172884702ea 0x112420181bd073e 0x11ec36b4143808e 0x1d2c077837f0bb6) (w 0xd2421e8a4b007e 0x50c4278615151a 0x30a0a1c4490806 0x50c09741758492))))) (q (q (q (q (w 0x18c428f41438892 0xbf6080864685cb 0x180c3ed818b0761 0xd262468397097e) (w 0x181412388e108b1 0x1cfc49e86350d86 0x1fdc1e281850a1a 0x100c1a4811d0cd2)) (q (w 0x18940de81430f7a 0x123426882e5109e 0x19a200cc47b0032 0x6442384ef096a) (w 0x1a84201870108f6 0xd260c581d48033 0x14321bfc4df15b1 0x18d43bb874116aa))) (q (q (w 0x21443ed86050316 0x12d425e84bf108e 0x50c3de8403091a 0xb944278625037a) (w 0x1d041a4850c872f 0x189430286350eee 0x86c35182c88693 0x1bd4320866f15be)) (q (w 0x2d41ab42c98dd6 0xd2425187db05fa 0x212c21d843d09a2 0x1ddc3a080190806) (w 0x50c3de86050c6a 0x213c0de88470c4a 0x259442840b585ca 0x13ec1cb8403016a)))) (q (q (q (w 0x2d61b8836d0806 0x9ca1abc4a30691 0x1b8c33385fd05fe 0x504525843d0cd2) (w 0x212c0a4835710a2 0x1b0c05a81bd0806 0x1ef4172884f106a 0xf640d242ff8286)) (q (w 0xbfc3ed82fd0372 0x640de86c3106a 0x66172884f0286 0x19a217ec009100d) (w 0x211c53784ed09de 0xd2200cc0b50032 0x1acc01f8851004a 0x9141e6884b0182))) (q (q (w 0x18d430281a4816b 0x2d40a2873f127a 0x211c26f8625037a 0x111c42786c30886) (w 0x2d60a187bd0032 0x5141bf83cd0049 0x289c052402589be 0x110405a80430786)) (q (w 0x6422386c30806 0x25da05ac7f70286 0x1e8402883d707ea 0x1fdc26f8185016a) (w 0x6f422288410806 0x111c4278443108e 0x1460a187bd0032 0x242c0dd88c50675)))))))) (q (q (q (q (q (q (w 0x110405ac40f05a2 0x50c20186c300a2 0x14600c8447088a 0x53a0a2c61f1535) (w 0x21442d5813f0cfe 0x175c30286c30cd6 0x1cfc46c893d0c6a 0x18940de81430e76)) (q (w 0x134400c8447109e 0x150416f414f80a2 0x1f6c161893705ff 0x9144258357124a) (w 0x24dc34b85de86af 0x1fdc02b802486e3 0xd5c428837105a2 0x1ef457587a10d86))) (q (q (w 0x18145a04025909e 0x13440a7802480af 0x210442381bd00a2 0x111c2228443109e) (w 0x2a6a00cc1430032 0xb2012c61f0626 0xb632084a30c1a 0xc52028c85b0845)) (q (w 0x2ba013c0270736 0x80410f40af8746 0x17a40da414f8512 0x250c465842f085a) (w 0x6f619884c6836b 0x6ac298820d04cd 0x188412885290403 0x14a40d5824d0ad2)))) (q (q (q (w 0xa24497421f8c42 0x33631080cd04da 0x334300828f04d9 0x33631082510a52) (w 0x14a40e0820103ed 0x2844066862104a2 0xc3c12789fc819b 0x1c8a0d7c621035e)) (q (w 0x33410f873501c6 0x3362948251035e 0x25e20d7c337098d 0x1d3431080e309ce) (w 0x171a10fc26d0403 0x14ba0d5c6210356 0x4422424d8dae 0x932127c843109e))) (q (q (w 0x26cc3ed424d8c3e 0x99e42888430f7a 0x109420f84b305f9 0x1254384428f880a) (w 0x188c0b4435787f6 0xdc622f868a82d3 0xdfe07780fd1269 0xa630f830b0051)) (q (w 0x134a0ccc2810331 0xcec21e43978c3e 0xe321cdc9290552 0x233400a84bb070e) (w 0x18d43bb89a50ede 0x2b7a00ac6050c4a 0x1dea1c6c99b0436 0x18e21cfc4ad096a))))) (q (q (q (q (w 0xab40cf43a38c0e 0xbc630f82f0833f 0xe121d8c60d0c89 0x19fc10c43858cfe) (w 0x53e0a782268433 0x1bea0ccc5890331 0xe642a242278b16 0x2be31780ae8733)) (q (w 0x1f7a1dbc31909ad 0xbbc37943bb85de 0xb5e22f82d685df 0x121a1e5c62d0bd9) (w 0x60403e43d98c5e 0x60654b82c880fb 0xb26441855d115d 0xe8c2548a031365))) (q (q (w 0x291a1f0c6410c62 0x215c16580e3081a 0x65450b43ed8376 0x22342cc80c887eb) (w 0x91c10a87c30f6a 0x1f2c320855d0d0e 0x1acc050827d0fa6 0x42ad83f507f2)) (q (w 0xa7c5014413942e 0x1ed432089dd0952 0x1fda211c27d0fa6 0x232c46c80f7135e) (w 0x99c1f08719052e 0x108c3de88510fb6 0xe8c3598411018e 0x285c1fa83f90c62)))) (q (q (q (w 0x99e12c812881ef 0x2a842d5868701ed 0x202207bca170826 0x38c1f0c1a3102a) (w 0xb9c174814f07d2 0x285c2ad8687048e 0x420880f713ca 0x53e071812881ef)) (q (w 0x7821fac3070b35 0x17bc56f41e184b2 0xf6627083d88827 0x8fe2d0823f0c21) (w 0x108e3f0855d0fd1 0x2092212c21f1081 0x10de2128563043e 0xf6e44083db10f1))) (q (q (w 0x89a21cc3d313ad 0x14244ca821b074e 0x2c3a21ec925091e 0xeb4247444581e2) (w 0xe9424743ab8756 0x1ebc0fb43a5874e 0x111e2dd8937074f 0xe9e2fe8257074d)) (q (w 0xeb40fe8281044d 0x234c56389830436 0x190426c862d104e 0x239431b42818936) (w 0x20ec2bd86130a02 0x126459d44738126 0x1014256825488ef 0x94c20681de84ab)))))) (q (q (q (q (q (w 0x3dc45c4253834e 0x654428440d88e6 0x22e413f827d0136 0x3341e0885088e7) (w 0x157c457855b0822 0x33645c80011076 0x794441847106c5 0x1ac1e6834302ea)) (q (w 0x63439e87b30e9e 0x3442a58ad70e36 0x10ac4e783170682 0x156c1d183f90822) (w 0x91c45c84d90002 0x127423987d3019a 0xd0620688a70fe2 0x1c9438d894b0a95))) (q (q (w 0x104421587f10682 0x33445388b907f2 0xd0623987d3081a 0x11cc3e980fb0199) (w 0x271439a40fb881a 0x3ec07a80eb0496 0x91c45c80010ab6 0xd0423987d3019a)) (q (w 0x3ee0f886e4819b 0x9d2066c2a10199 0x114c039424b807a 0xae41b18361003e) (w 0x204a1a0c30707ce 0xff406f440d89b2 0x37e20a841707f6 0x9a2238c93f0a19)))) (q (q (q (w 0x2542134c495094a 0x17d41d344738376 0x14340c181d488fb 0x255c0a581d48903) (w 0x24f424884790a1a 0x75626c87770e82 0xd7a23cc4d90719 0x6143de835f8956)) (q (w 0xd7c42044879082 0x1b2413f81b486bf 0x47c05783d30e16 0x136445d842f07fe) (w 0x232c4a189a50e82 0x212c57a876d0eee 0x1ef42ae8627107a 0x1acc4288605063a))) (q (q (w 0x8ae316822a823f 0xc9c3a583e70611 0x2c5c2058191065e 0x1312184c43b087e) (w 0x237a193c36d06ee 0xdde2fd8b39003e 0x136432086250449 0x1a24034874a8913)) (q (w 0x4a436d84730bfa 0x10ac31a86c30ab6 0x213c35988510c0a 0x1d7c244412985ca) (w 0x23643a08a9f0dd6 0x27ac094876d0eee 0x14ec41e884b0fee 0xb9442786410c4a))))) (q (q (q (w 0x128c3ed849f0922 0x1acc428849b1086 0xb0c4f886c28913 0x159a24ac11905ca) (w 0x19941d480350686 0x122201ac10f02e6 0x144401a87f705a2 0x1e4c26689730e82)) (q (w 0x19bc49287950f22 0x14ec248849f092a 0x214426c86410c4a 0xb9442781190d66) (w 0xc9436140359096 0xd41a4850d0ab6 0x46435988511096 0xd626c82e5109e))) (q (q (w 0xb9409482670d85 0x66432b412985a2 0x5ce32086050976 0x23b41d58121085d) (w 0x266c0b98491093e 0x232c46c84fd08f2 0x4a43b7876d119a 0xd40c581850fee)) (w 0x14ec41e884b09b2 0x46435988510c4a 0x1ac2e5109e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,876630),(10,4612231011162072358982),(11,140750240579770),(12,118211795648564),(18,990910129816895621),(19,116561655931021),(20,127007888842925),(21,14429659243),(22,4612122919271846379549),(24,5608467797629438206005),(26,8523206463318892380185),(34,8560325190828959309989),(40,604181237950603191449312477208),(43,1711436585998581820),(49,7674750854955835465861),(62,386578382959305066761281567924922548912145),(63,136352260620318),(64,14315015698960621871108),(65,6494033123002691993736),(73,1843241),(77,1376296),(78,37783396443447943907213332),(80,8560325201822665596980),(84,14610298719827592028177),(86,17181941950),(87,108211478896886720404004943),(89,2535593389368158013299027756630036),(90,999909081795076255),(91,548888),(92,16980189358),(94,127006210777233),(98,15436054630),(99,17181253789),(100,37783433354946641343717405),(102,138546787311701),(105,6653234534862955369246176437649416),(106,1044962122311000230),(109,9150287705672744869909),(111,6896306499370610955911931900362758),(113,1564844),(116,139101711401124),(118,60452526669359389095280712),(121,972894630655205523),(123,123703179010133),(125,9445867971813179711644),(127,959370086871089305),(130,7969952822025367494789),(132,1040455222470844551),(134,7859249837935705792647),(136,12618036868861837647879),(141,12685058217),(142,8228216242956611608628),(143,445704357788458244803807223860),(152,7969682565357942243356),(159,2072753),(160,139101711269940),(161,968391029953863732),(162,990910129817288852),(166,127007955943593),(167,127005539795113),(179,37783285731455555479003161),(180,14295670937),(181,8080619758073603588243),(183,115758115495227372037423126),(186,114358941221000),(190,14899470490),(192,63473172392112451738835725021121847326),(200,950370032562618505),(201,945863569974394007560475590774),(202,1482921),(203,69521536635570077278822537),(204,4021673968383801278492),(207,1098977826827509929),(210,12080611380),(213,1139534963693494445),(215,1044962122311327879),(218,8377363110718388754013192211447848),(222,1044962122311213191),(228,14056855885013754445856),(233,126455716831369),(234,62642404902181169236403923213869572148),(236,11544084639),(237,9150346253019401756792),(238,792728653515767944),(240,120407060545683),(244,1769972931565568044),(247,14647097636781151133702),(248,1135011022027219100),(249,1153055657777602729),(250,123160269267102),(251,12483674284),(255,69521204589670402100551814),(256,1564853),(257,15503909071),(260,954846692007116853),(266,1843357),(267,1532070),(268,139104597278894),(270,1040455223679312073),(271,181),(274,115465919339363074147336270),(275,4095636594410358423596),(276,131402243891334),(277,14094852772111974023247),(278,16980344989),(279,15100879007),(280,8377581055865370199753447348756550),(283,12483698833),(287,9445777924561388806313),(293,12751806599),(294,8707908162163903733966),(295,9150548947440507879476),(297,127555496911014),(298,123709756711113),(302,37782695435645196773670965),(304,37782326446705681499455508),(306,1409171),(308,2535563672762438451610998977085456),(309,1008923426667438233),(310,1556661),(316,1117010365533306933),(320,2535588433376760471600428205998111),(321,139100904914972),(323,124826092160020613624643610),(327,604180935829842289425464361095),(328,9298258015717600673947),(329,12986944728738600427593),(330,9335178522161833042077),(336,249),(337,122060220711091),(339,140754468200593),(340,15503605929),(341,37782510954693660795731988),(348,13758963876),(349,210023566196830),(350,999917328870744217),(351,1720442134777831503),(356,9298194951023394496617),(358,9445872510600199127197),(361,977365239832674376),(362,14899601567),(363,963887431735910553),(365,1157552658925691015),(366,2072801),(369,9445872460014408704024),(370,16711581748),(373,12148048020),(374,1892524),(375,983027758704023976658424029188),(376,990909030104375449),(377,16711876777),(378,108311694327940),(379,109411205955716),(380,116008275722372),(381,124804368744580),(382,810733705035423879),(383,104465417224349),(385,2535593389368158004291828502200342),(386,7969952819276588228756),(388,574471281581366883747800227892),(390,73752444949314405024342149),(391,1044959371854258309),(394,954875284611965060),(399,109413353537668),(401,12618104422856248205331),(403,1135030266232471759),(410,130857723240593),(412,1076477972109123721),(413,1035941177416278150),(414,1035945575865442438),(416,574469165555291136480278347910),(419,11811676221),(421,287231409033736142291944996884),(423,1153045214162231501),(424,1076486769879949486),(425,1585320401323024457),(426,7674638261116860506245),(427,15385147559110341468186),(428,139103792021700),(429,262474421489161483201370275844),(430,5030423855269224983958961460256799),(431,7932910683745505673232),(435,8560262142083443769477),(437,15053020595190753755202),(439,112709740839044),(440,117111478493317),(441,11275280409),(442,113809252466820),(443,574468561313742256951499489417),(444,15827743311141397766173),(445,120406322233476),(446,17181941919),(447,9150544411403207360632),(448,1044958823038181577),(449,76473118397796776538341508),(450,16980189372),(453,8486470664937689784454),(454,14093875487145013731375),(455,120960709206217),(458,1099005867595538637),(459,1126026914731540658),(460,8560325190828690899118),(461,65289927305010855410024617),(463,9150598491986426708088),(465,16643956821),(466,1720443785253101647),(467,134152432500905),(471,11342651527),(472,1711436585125765173),(473,117111478493331),(474,206716307046485),(475,3579060206902842753046),(477,983027758704023976658423955460),(478,932341889620869256),(480,11275280437),(485,15238055567002373464151),(488,58488242859655704614076269253718540305),(490,37783285731457754636484630),(492,14094852761117931561047),(493,614085966710707672201300607036),(494,1153045214095073481),(496,574468258824028421667058688153),(498,1013429776953188485),(502,127558852452521),(506,134155922415817),(516,8486484173537817460935),(518,15237479035876695269449),(519,1360031),(521,7748727257365095069549030187655250),(522,1531274456545656852),(524,981897982156275784),(525,1842030525603495980),(528,990910679573102740),(529,8486403079601895841820),(530,13422362676),(532,1458348),(535,1540282755446259734),(536,1540295949854367766),(537,116560313131125),(538,108313439240333),(539,900812292571865140),(540,12986944723789791436832),(542,34897276692591538705302151812328672086526349754412),(546,9003002018649833971859),(547,134153170796713),(552,127008761307337),(554,8265114240752717185182),(556,1071986467646341289),(561,1062966623538061476),(563,1013427024415490181),(564,134156258173092),(566,15503556767),(567,1004404982089474194),(568,12987471685079710531616),(569,127558852354184),(571,633895426113660074291994615944),(574,12013912233),(576,479138344266574292038283478226492316876831),(577,11879653542),(578,8523382169133892935827),(579,532368622133588814581826052112),(581,75566055071188231870718099),(583,1720443785253339230),(585,1585320401255530525),(587,98962489376809),(592,12986944719391476154397),(595,15571148975),(597,6641516992599805034512),(604,1013427027301343385),(605,1711436585998581852),(609,16980222109),(614,3547423),(615,14020088513049064284205),(625,292183169190877664491052728342),(635,8265105228604586057870),(636,123160269340830),(638,1720443784515035223),(639,4612231011162609066013),(650,69521536635570077950345353),(652,1044962118284157063),(654,9445746397716005191887),(656,118207835963539),(659,1040449724912705683),(661,1466545),(665,129757942939812),(671,3136185199805092503558),(672,12685000861),(673,1540287703517159497),(675,9187496469987362930820),(678,9445795942258902958247),(680,118760745934888),(681,124825428261900238379884582),(684,69521536649080877033783430),(694,123709353959560),(700,15200585535083281694728),(702,69521425950599287018160262),(703,140754200207561),(706,8191345248066774179987),(707,17181311133),(711,37783396506511534508015710),(712,1720439935150284831),(713,206716307046453),(714,1013420430366113945),(721,977365239832690760),(722,9445746396066469306581),(723,7379508363184359145493),(728,1648378493358686254),(729,972895726811005060),(730,8486258962214796730392),(732,131407076245678),(733,1859774),(735,1728702),(740,117108525703304),(743,9445804952208077856944),(744,309521886338924840862301683772),(746,968354193227153503),(748,4464580494630958309396),(750,9150242659781671559193),(752,14021056788617746849869),(753,8117540287063797563573),(755,574469468081893935421320233092),(760,309521886412797393246775394364),(761,657599221734514713),(776,9445795942809799827632),(779,5111783781967674704429161278636185),(782,124809201172684),(799,2097333),(804,2097340),(807,9003051559345247076557),(812,8560307184677793996933),(813,309520072655047512638869700640),(815,936850986806395020),(816,999912929481711761),(817,127007888842916),(818,12618009843414641926169),(824,194071185047614),(825,73752555643291296035217556),(826,562997787881807901),(827,118761685328007),(828,1008926177124515936),(829,9335169515514951745656),(832,7895967656007152246870),(833,120411020517535),(834,1425580),(838,76169300315695960577245236),(839,1787965337157812228),(842,262463237744553761983627837444),(843,16980091054),(844,1842008532686258180),(845,1724931989905834064),(846,15385147574505182036028),(849,1720439935150301243),(850,591805464962424588981524570308),(851,8117526762517597233299),(852,995397782834733202),(853,3547409),(855,17181409425),(856,1523889),(857,253),(858,139104663568468),(859,3350807),(862,3547417),(863,3547421),(864,851249057170784348),(865,136351522816152),(867,2097309),(870,3350823),(873,14352044320389790793794),(876,1819512527466643500),(877,12752068743),(879,9003002018649834406021),(883,136349642825769),(884,16711950489),(885,14942340130748496445506),(886,103365905580191),(887,123709756735703),(888,123708548391065),(891,7748727289405614060784448187326526),(892,8265100695865148883040),(894,1139529467276370068),(895,140754468438203),(897,1720443782971244575),(898,113260906135695),(899,1139531116745236676),(900,126035128804232467466305562),(901,14610298737421724516418),(902,129661795582611912733114394),(903,123708548259973),(904,15235268774),(905,127554691580068),(906,136350717378613),(907,9150485859658302169097),(909,3416405),(910,896314743211597958),(911,954875284611965065),(912,5756068777312087449624),(915,84122572824711),(916,54407860731847339786010756),(919,123705326903431),(920,900800198816596040),(921,954843394345042004),(922,1134987379439861884),(923,1013420430231675033),(924,963850593599782998),(928,3514721),(929,1035908187637710950),(931,684627416702812184),(932,1008886589873487968),(933,810728206269186100),(935,1585320401323090000),(936,1153035867574894761),(941,3006791),(942,657604719426961424),(944,15237474527328594370622),(945,1153045214162247887),(946,139101040255119),(947,36574286151890077655572502),(948,118211795869897),(949,127008023060649),(952,1896081971496255592),(953,113260906021007),(954,60755163952632667999076404),(956,103915996913831),(957,1117012568181407864),(958,1711436584387518493),(960,73753182904654541010337960),(961,711654512695975969),(965,3137889),(966,563003283292282909),(974,1040449725517078681),(977,8302007721203017785480),(982,1135030266232430748),(983,134155586609321),(988,7379458821943418486800),(992,37783433305411993446514748),(999,846773497506177165),(1003,14094852763866106617878),(1004,5192866378962946214104366486945961),(1006,118760745934983),(1013,37783211944482009554321440),(1017,37783285731459402226376733),(1020,15503769769),(1021,711649014467035166),(1028,13154754729),(1031,74960817064825511073480744),(1036,1035937876733272169),(1037,122060287959199),(1038,8043730788922128744582),(1039,136354877857879),(1040,37782990615084370416558153),(1041,4204022622071227701916506236163410933364367430),(1043,37783285790007848797380640),(1044,299617157098853710880593018912),(1046,8486403092796035375156),(1047,8486403077402872586264),(1049,86321931624581),(1051,8560262142083443753095),(1055,17181409449),(1062,17181941929),(1066,119860794826885),(1069,977398225181523992),(1070,954862087519248519),(1072,1720506457684623454),(1073,981897982155882520),(1076,1116994974048518160),(1077,37783285731459404239716384),(1079,123709488226505),(1081,1458335),(1087,810733705034899477),(1094,9445795938959898312873),(1100,12617949353),(1105,1008889887535661109),(1109,8264848494286016135264),(1117,12618036868861838114889),(1118,131407076188334),(1119,1720443785051881534),(1120,12618104422856248696854),(1123,210013029818430),(1125,3383639),(1126,3416445),(1128,309521886338974382107604516944),(1129,309521886338974382107604516896),(1130,1071984270166614182),(1131,113262449524879),(1132,3383679),(1133,4612231011163414429725),(1134,66797763742192078982447135),(1135,1044959372659728548),(1139,8006697660041149349940),(1142,274854729019115366590001463342),(1145,1724931989905735712),(1146,36573474423088291454156820),(1147,977365238222061640),(1152,16443564201),(1153,1040450275608510665),(1154,1035950524204638342),(1155,3449173),(1156,86321931550853),(1157,11342700679),(1158,1139528917520589001),(1165,4612231010613658837065),(1167,1121530462131003561),(1168,140754468700348),(1170,563016480854884414),(1171,262470492037476332793191841836),(1173,86321931640968),(1174,1556627),(1175,134153036538004),(1176,12986944728737324982289),(1178,1116972980930379896),(1180,3514709),(1181,9297843613625530097688),(1182,3449209),(1183,117658348167263),(1185,3383655),(1186,1728678),(1190,17181425833),(1194,140754468339869),(1195,563016480854868028),(1196,69823399128548118870745222),(1198,972894631594893460),(1200,118760745934993),(1201,999917878961578119),(1204,12617900199),(1205,972888030967963781),(1207,7969952822025031950489),(1208,140754468946140),(1209,3449175),(1210,3137879),(1211,257520848090832965900962103304),(1214,309521886338924839761984585760),(1215,118761685459079),(1217,36876591366748432358686752),(1219,3514711),(1220,12986944728738130296861),(1221,9445804946159153053865),(1224,12544222866021097578525),(1229,1720443783441211454),(1231,12027736547755672788998),(1232,309521886338924840862301519904),(1233,3579082729299630407712),(1234,3514697),(1235,15503532179),(1240,32947139699609123953328172),(1248,9335178535359059820717),(1249,12618036865012607475737),(1254,1482911),(1255,1540284404713824326),(1261,7674638263315883761806),(1263,29319919505397767626555414),(1264,990910679572783237),(1268,1126034062429560979),(1269,117108659953811),(1273,12618036868861838041110),(1280,9002984003701568995476),(1287,1585320401255964704),(1290,102763306898245296610058260),(1291,1843368),(1292,287231409033736142290602426388),(1293,1585320401322639391),(1297,9150589481488032718968),(1299,1433769),(1304,127558852591782),(1305,16443228326),(1307,118761551241363),(1310,118761685827731),(1311,287231409033704604446746714132),(1317,118761685926095),(1320,114852565098911130903347229),(1322,1035945576267300947),(1323,12987070831176964505632),(1324,14496768133),(1334,262470492148165809933201719312),(1335,123709958054101),(1338,8117414171977157157012),(1341,9150292209824074612856),(1342,122060220833993),(1344,954849988797194324),(1347,11946500231),(1352,792725353370058887),(1353,1693419988264484949),(1355,210014640627806),(1358,8560194582591139094664),(1360,15973802153),(1361,4612231011163414446111),(1362,9298059812248247607377),(1365,127558852821167),(1367,140750106263727),(1368,140750106263711),(1372,14295670941),(1373,8523368657784785150088),(1374,1117012568382709880),(1376,1134993975838253151),(1377,122060220711059),(1379,37783211944482007742152735),(1380,14942340134597927993410),(1381,14610298741271156064322),(1382,262470492037476332790507159556),(1386,1040450275608510599),(1389,102763306875732796166021140),(1390,36876591425296876916408352),(1391,1720443785052012638),(1399,8191282197671789592710),(1401,122060287959187),(1402,13872496543863466156105),(1407,136904768757976),(1408,7674638263315883761800),(1412,8560262141533687939208),(1413,70126220906298579530875015),(1416,959382182840967316),(1417,12986944727638752878617),(1418,1044931881915957381),(1421,4058720597062372016160),(1423,1153051262549876912),(1425,954848886466486293),(1428,92919001415815),(1431,1044931881915711621),(1433,1360019),(1435,1035941177416278183),(1436,8560239617486827618436),(1442,2535576054278599099717986134999084),(1449,118761551274137),(1451,12544736293421719396372),(1452,1035941177416278159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514247 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a40a780d5074d 0x15c438981a30c3e 0x213c07b88430376 0xd44238a1705ca) (w 0x1d2c19b87f8806b 0x6ec1238b33162a 0x1b0c01a88450ae2 0x115201ac11905ca)) (q (w 0x25841848341023a 0x14040e38453065a 0x6f401a87bd092e 0x35629484510ad2) (w 0x126c0c382811345 0xb4427b412187f2 0x1e8405181210fee 0x2f2051c8450a02))) (q (q (w 0x304052846d0416 0xfc4124806d02ea 0x114455580d50146 0x10cc42184970a76) (w 0xd43de82e5109e 0x21442b48529037a 0x18644e040a38282 0x1274428828301ab)) (q (w 0xaec284848d0936 0x486172884f0c4a 0x2f40d6820d0a61 0x70c4ac85d50a9e) (w 0x5fc2fa82590882 0xb4443985bf04ea 0x14a426884df0fee 0x214205ec2ed03d6)))) (q (q (q (w 0x90c35985cd10c2 0x4841e685650b42 0x23643a082ed017a 0x2a4c127876d0eee) (w 0x189442180a3086e 0xb944278497038e 0x6b42d085368147 0x9d40e1874b0626)) (q (w 0x266c15d82c313d2 0x125c42284d90c4a 0x1ef40a186b310a2 0x14a4172884f006a) (w 0x10da01ac0a30c3e 0xa6172884f0052 0x18d43b688d90069 0x18140e386250052))) (q (q (w 0x213c05186b310a2 0xe9a014c2ed05ca 0xaa44808571094e 0x1d2a014c029104a) (w 0x9c1084035925a 0x168440481a3111a 0x11439b81b08147 0x15d415c83070e1e)) (q (w 0x4861e78510817b 0x9c2094c5bf0881 0x168422c414388fa 0x4c44b58774829f) (w 0x27ac3ed884308be 0x45a0b9c8430fb6 0x22ec35b80370802 0xf4c283836b0aa6))))) (q (q (q (q (w 0xe1c32940379196 0x4c208bc49f0a12 0x61c0c188e70956 0x136c589850d0f7a) (w 0x6b622f8b528263 0x1f6c0d6891b1081 0x212424d84a31086 0x213c35988510052)) (q (w 0x246c42441ad85ca 0x213c35988510052 0x24ac3a541b185ca 0x209412383af06aa) (w 0x4c425580010abe 0x60c3d087db0362 0x142428683cd030e 0x213c0148849035a))) (q (q (w 0x111a098c4db05ca 0x38c16f81b1854a 0x91c30f830b1012 0x1ef408787671082) (w 0x214430280291092 0x1b0c172884f0d66 0x212431381671086 0x128c3ed84db0052)) (q (w 0x214409887bd1626 0x4c6172884f0d66 0xb5c42183f90825 0x10ac35988510c4e) (w 0xa4424855f104a 0x13f20dec2e5109e 0x6f43de86650a7a 0x24f457a86351082)))) (q (q (q (w 0x1cec39f88cb11b2 0x1acc42886050262 0xa4424862709b6 0x260a098c2e5109e) (w 0x190426f8ac7068e 0x209442882470936 0x189c416855f0282 0x10cc42180291092)) (q (w 0x213c09888450032 0x61c50d41bd85ca 0x5044988840849f 0x93a133c85109be) (w 0x1ddc3a082670936 0x189c0c381bd0c6a 0x10cc42180291092 0x213c09888450032))) (q (q (w 0x1574240424f85ca 0x14340c287bd06be 0x10cc01488491096 0x126c12782e5109e) (w 0x4c442280191086 0x121c0de426789be 0x21243138af50c6a 0x211400c84330052)) (q (w 0x93c172884f0262 0x1d0413381a48263 0x5a098c1310eee 0x126c42882830cfe) (w 0x640be8843027a 0x1f6c09887f705a2 0x21140d6811e802f 0x213c014884902fb)))))) (q (q (q (q (q (w 0x130c42841ad85ca 0x210c08e849b037b 0x1f6c0d68019002e 0x69200bc1310fee) (w 0x4a200bc0170946 0x5fc04f80990676 0xf5c3d084d9108a 0x5c286851309a2)) (q (w 0x4c43fb82d10052 0x5e19f87770e82 0x110402080b50389 0x5fc2df827505aa) (w 0x1f6a05ac02905a2 0x1a3416f4129837a 0xf5c3d082490d66 0xb4405a84d10a12))) (q (q (w 0x1ddc3a081310fee 0xb94427855d067e 0x47a0d2c0291092 0x2bc1ff80370232) (w 0x212c28488bb0ece 0x250c4658131107a 0x15743bb87410eda 0x211400b80291092)) (q (w 0x69435988510c0a 0x211426c82e5109e 0x126c0944017834a 0x2d4421811d093a) (w 0xcfc00b817d0032 0xa442482e5109e 0x1b0a00bc1310fee 0xb94008874b1216)))) (q (q (q (w 0x5cc42187db13d6 0x50442884a30936 0x179415f40379082 0x1a641ad836b085a) (w 0x212c0888323006e 0xa44248627107a 0x236446582e5109e 0x1ef4248849f0eda)) (q (w 0x4c43fb849b02e6 0x21040a088510946 0x75201bc4d9002e 0x45c32b818107b2) (w 0x20f442583a50c82 0x4c401488490c4e 0x2364465876f119a 0x50442886050eda))) (q (q (w 0x1d0428480171082 0x1364172884f0eee 0xfec3844037806e 0x16bc0c081990296) (w 0x123c45f84bb0cae 0x14242f083a50c82 0x2124313883d0a1a 0x233438d81310052)) (q (w 0x1d043b688d90ede 0xb9442786050eee 0x211400c88430936 0x21040a08851006e) (w 0x16fc15e40af802e 0x264031874a816b 0x1e8409d824907e2 0x18e0c5818f0fb6))))) (q (q (q (q (w 0x195c0fe83d114d9 0x135426e86410976 0x295c2f0849b0c0a 0x1ef403188cd0e36) (w 0x13440bd817f016a 0x211400c8843015e 0x213c41e884b006e 0x4c43fb82d105ca)) (q (w 0x21443bb87410ede 0x5e00b88410282 0x2cba01bca270285 0xb44123803500d2) (w 0x242c2ad8af51082 0x181431a855f104a 0x5c31386b310a2 0xb9442780291092))) (q (q (w 0xda00bc1310fee 0x20b411f803581c6 0x157c41286870ab6 0xb9442780291092) (w 0xa42bb80a0806f 0x211c50b8017108e 0x16640c94063802e 0x12a432b8653052e)) (q (w 0x285c12380c70fb6 0x181401488490c4e 0x190434382e5109e 0x5c42382dd10a2) (w 0x18c42280191086 0x1db446c876f119a 0x189c57a85770033 0x213c30280291092)))) (q (q (q (w 0xb744288a1705ca 0x18d2031c017108e 0x18c42085830032 0xa44248627142e) (w 0x213c16e88510c0a 0x5c423803705ca 0x66087842e802f 0xe4410882d90ea1)) (q (w 0x68c40483e1004e 0x2b0a014c2470b42 0xf0c5ac4037862e 0x2661f787d880c7) (w 0x1692050c2b1002d 0x127444840af8886 0x4463148634816b 0x25f208ec21f002d))) (q (q (w 0x182c14f89910bca 0x126c289873d0e36 0x22740668890823f 0x4c632085f08253) (w 0x5062e983510b95 0x1a520a1c4d90555 0xa7414d821b0072 0x138c06b80e71306)) (q (w 0x268c32087eb104e 0x183c26c81430c5a 0xd8206bc49b07f2 0x1de412940e78656) (w 0x52e13e80168287 0x5ce0bd83c702ed 0x5ee13e8195002d 0x9b413a80fb0d09))))))) (q (q (q (q (q (q (w 0xcb41b340fb81c6 0x189c44a417d8ade 0x3dc3e341818c52 0x11ec292418f8f8a) (w 0x3dc3f141938a46 0xc2c04c41998fca 0x115c343858307da 0x1a9419488628133)) (q (w 0x115c185825506c2 0xfbc04c801704fa 0x91c4c585830de2 0x63a04cc687142e) (w 0x285c378809902f6 0xb840f885b88133 0x6543b5823f01c6 0x91c4c580c705ba))) (q (q (w 0x285c2c183810d0e 0x3dc44440998132 0x1e8c50b417b912a 0x6962c18a16831f) (w 0x1a1c50b82470ea1 0x1f0a04cc09907de 0x8bc50b41ad84fa 0x67c07181f2837b)) (q (w 0x285c0a582510c46 0x38a0cfc7c30d0e 0x6ec1738713040a 0x7561238571107e) (w 0x1cc20cfc099033d 0x4bc09580ef0e5e 0x140420888f714b2 0x52a0cfc099033e)))) (q (q (q (w 0x28c071411b8236 0x285c123811b05c2 0x2640cf87c30d0e 0xfa42a685148147) (w 0x90c106840b1666 0x1bbc07d85b30832 0x1d8c3248a59025e 0x28c10a844f12fe)) (q (w 0x67c43a80f710ee 0x26616e86870132 0x174c404839107c1 0x169c1e0809d0ab6) (w 0xab41068883002e 0x90c1748297056a 0x2763f0849d0822 0x38c00b894d0781))) (q (q (w 0x1092051c63f013a 0x19417b411b8782 0x15c423987f905b6 0xbb404e811b134e) (w 0x10440148270813b 0x2a8a08dca270d0a 0x46c16187fd0ab6 0x289c23e827110e6)) (q (w 0x1ff426f88be8237 0x9b44e688d90586 0xf0431a80170eda 0x189c303811b1032) (w 0x19fc441809d10f6 0x156c014409d8146 0xb443fe84df124a 0x150434282df0586))))) (q (q (q (q (w 0x1acc4418247144e 0x10f40b183568147 0x2494351850d022e 0x1db446c864109be) (w 0x12ec0fe87770e82 0x181c31a876f119a 0xb7a08dc49b0c4a 0x1ff416888730a56)) (q (w 0x20641ed82970236 0x220c20888530146 0x28e43c809d0d66 0xbb4168824305bd) (w 0xa5c08d87fd0297 0x1acc441885307b6 0x10da0b1c0a310f2 0xa8404c81630782))) (q (q (w 0x269c0768472833f 0x58c2ad819f05b6 0xa8404e86c70146 0x3b204ec09910f2) (w 0x269c2b8847305b6 0x5a051c3c103aa 0x27443a80a302d2 0x1f8414b88da8147)) (q (w 0x9ac55c80ff1032 0x21d443c801704a2 0xf04076c6b31106 0x3fe04c809d0146) (w 0x128c3f08a270a81 0x1f820b1c29712ae 0x5a630f84a30362 0x1ac0ba80fd0121)))) (q (q (q (w 0x5dc0c688d70f72 0x150414587e102e6 0x167c51384470ffa 0x10bc2e6814f02ca) (w 0x1d3c2d5853d079a 0x23643a084fd1336 0x1fac3bf87871196 0x156c30f81690cae)) (q (w 0xe2c43b84d902c6 0x21ec16f86db052e 0x220c32082470c0a 0xec449340918d66) (w 0x124404ac0951362 0x122c28681710742 0x33c20e81870266 0x21c3988b530f4a))) (q (q (w 0x8440f280210732 0x20242d085f70bf6 0x187c1d387af0346 0x18d41c5855b09f2) (w 0x24f43a08b29022e 0x3e415984cd119a 0x1e543c787910f26 0x137c3f9866f0fc2)) (q (w 0xb4416781f90ffa 0x190404882c301c6 0x181407680ff048e 0x21ec31386b31106) (w 0x214c04e88750146 0x24604c887910fa 0x5aa04ecb570875 0x150453a40a384b2)))))) (q (q (q (q (q (w 0x6b2076c2390d62 0x65441540ff8122 0x1f0c07f801704fe 0x50c44c40918122) (w 0x50e163892681ff 0x53e492834712ad 0x58e24d84a30fc5 0x2e604882cf0171)) (q (w 0x1e020b4c3850121 0x15d430c859d0b76 0x2e408e825b0122 0x19fc4268169056a) (w 0x2e624f8b448123 0x5a630680e115b5 0x55a0b5c18d0059 0x1a7439241958d52))) (q (q (w 0x6b61f78476833f 0x14fa0d8c21b044d 0x182c56d41d58072 0x17420f9c6b3019a) (w 0x19ca0fec4910c86 0xf42ab421f880a 0x8be1f28366844f 0x143211cc00b1039)) (q (w 0x2364209423f8ce2 0x5a127c62b1196 0xc4c5004251855e 0x96080802484a7) (w 0x255a080c0f91621 0x5a08dc49b0236 0x4dc14341038206 0x99e30f864e826f)))) (q (q (q (w 0x5a083c25b020d 0x96c085426b8c42 0x9b612d82c08217 0x5a0d3c1a7002d) (w 0x25bc00b426384c6 0x7c612d81f08503 0x5a141c92f002d 0x96c59c4105820a)) (q (w 0xa2e1758016850f 0x21fa152c25b10b9 0x226400b42ab84b6 0xabe12d8382855b) (w 0x151a158c30f002d 0x178c00b42b584b6 0x3ce0798016857b 0x5a160c25b0e51))) (q (q (w 0x96c14742018402 0xb5612d82fc851f 0x2f20d5c1ab002d 0x96c1bb40bd84b6) (w 0x5e07f801685b3 0x1b0207fc25b0bcd 0x5e00b82ad0ab6 0x12a40cc82510559)) (q (w 0xb740948885002e 0xa40714017942e 0x285c34386f1129a 0x5c13c8a170aee) (w 0x1a0450b40178c62 0x116c095812f01de 0x226a014c893002e 0xa644980290dd2))))) (q (q (q (q (w 0x1dea0ccc6250b1d 0x9e623d825b8726 0x72625181c90ef9 0x12d4256886f0019) (w 0x6941b042ad871e 0x2c00382f705ea 0x12d415683ef0ed2 0x696225838f095a)) (q (w 0x332156c27d0fa5 0xa7c52840cd8d66 0xd0c47a42db8c16 0x41fc834b068a) (w 0x1f2a172c0cd0936 0x11ac09587bb029a 0x136c17280d10856 0x18a41d180cd02ce))) (q (q (w 0x158c19f841101ee 0x227a172c0010aba 0xcfc1728831029a 0x15742b180f70856) (w 0x29ec095414d8002 0x1fbc3e88a310386 0x9743c68167062e 0x3342b2811d0c5a)) (q (w 0x10ac280846b115a 0xa0a0b3c33f0822 0x36c0b4825104d6 0x4ac06880cd0fa2) (w 0x1c9438d8adb01a2 0x136c23581671176 0x10ac19f84110a02 0x36e1d180cd07f2)))) (q (q (q (w 0x36e06d82151149 0x36c3f786750199 0x197a06dc14d023a 0x1dec03b83eb0116) (w 0x4bc52580a50736 0x7ac205844f0dde 0x24d412c842903da 0x29ec51f87ee8117)) (q (w 0xb0c307812b01a2 0x22c45284df04e2 0x53649a825902c2 0x137c30780e5147d) (w 0x29412d89da82cf 0xf1c4ed40a583d6 0x29419984410772 0x1dc051808702be))) (q (q (w 0x28e49a840b024a 0x28c052ca7b024d 0xb0c0b387ef0566 0x58404588a504e2) (w 0x7ac59981c5029a 0x28e49a82590852 0x236453d88c706b9 0x24c403b873b024e)) (q (w 0x7b405188690482 0x137c13882c30852 0xcfc0b0808b114a 0x22e2051c93504b2) (w 0x1cec46c88bf0cfe 0x49c03587b11262 0x18ac3f780c714f6 0x28c15488ad02ce)))))))) (q (q (q (q (q (q (q (w 0x229426f82710586 0x96419f81610116 0xa6409b408b926a 0x1a3c05880a9058a) (w 0x17941fe8301012e 0x264420a80df0bd6 0x1cf439d86ab0e36 0x183c26f850b0e8a)) (q (w 0x14c24e80e507ae 0x49c41c80550f62 0x5240c1810b1652 0xbc004886d0822) (w 0xc5410785368147 0x11bc0fa82c102ae 0x1044092803f0882 0x113c0048161067e))) (q (q (w 0x126c4e088b88153 0x137c0c38a19091a 0x11bc13c815c8163 0x30c1de80430882) (w 0x1ec443480870176 0x2a409380d10162 0x17e42fa85fd0566 0x9d413982c301c6)) (q (w 0x5843078217128a 0x25fc22788a50012 0x21a404140438116 0x22e2041c1ed0f62) (w 0x37c24d80a98d66 0x25dc39e871b0636 0xf5c0c380531262 0x1a142b080d10106)))) (q (q (q (w 0xf40df88ad024e 0x137c02180410386 0x28c3f7802f0c1e 0x22c4bf844f114a) (w 0x120c0ee403d9072 0x289c0dc81db0d0a 0x260458009007a 0x7b4159819502bd)) (q (w 0x22e424d8ac6807b 0x9d44b48297056e 0x61c01e80e30d0a 0x20cc09387b10036) (w 0xc002816114f6 0x1fbc3c680a8800b 0x296422788a5000a 0x36c44d80090c1e))) (q (q (w 0x15d429740059162 0x2b2004c3070b3e 0x5c449401b8cfe 0xda201ec4110936) (w 0xdf2021c57510aa 0x117c09740838cfe 0x2c2a045c3b30322 0x16c17b40a38ad2)) (q (w 0xad2056c36906c2 0x24d417d836500e2 0xc2c14083b305ee 0x187c22f808b061a) (w 0x2c622f87dd0aea 0x15d41b2832f05ad 0xf04185845f00b6 0x117c04582810162))))) (q (q (q (q (w 0x1c4157405b8616 0xdec17d83650996 0xe4c1f7805b05ee 0xbc41868575015a) (w 0x117c04582810202 0x16e185861f0766 0x132c30e859d0499 0xa7c390865a8117)) (q (w 0x1ed2056c60904fa 0x2b415640b184fa 0x13640b540ad8162 0x15fc45c87ef0f62) (w 0x9ca058c3f10b82 0x2c4063c463039e 0x187c31d889a8163 0x2c448f88a481b7))) (q (q (w 0xfbc2ba861f01b6 0x2b42cc80c68163 0x10fc05888a300b6 0x7408380730196) (w 0x101423d84b112ba 0xfbc1f883df0116 0xd941b083cd0726 0x12342ba805b0616)) (q (w 0x257438e839680e7 0xd2056c40508fe 0xc2c38a80359012 0xd2058c63100b6) (w 0x1c1c04540358616 0x1da42ba830b121a 0xfbc4828522818f 0xb644ae40db8d0e)))) (q (q (q (w 0x761858069003a 0xae42ba80450851 0x132c30f80090bfa 0x29f40d280c708f6) (w 0xcf2022c073065a 0x1eb2063c36d07ea 0x1cc06dc33d01b6 0x2b40454101808a)) (q (w 0x15d40808329073e 0x2c430f8073018e 0x36a056c6b3008a 0xc2c056866301d2) (w 0x116150804500e6 0x174004856d0995 0x257437e80ff0bf6 0x11400182d5051e))) (q (q (w 0x15d402d830b0c3e 0x101c32c81068007 0xc20f84210bf6 0x15d402d830b0c3e) (w 0x174584800a8007 0x101414382f90012 0x107c4f084450bf6 0xc2ba830b0c3e)) (q (w 0xbe41ef810c8013 0xc2c2038239050e 0xf7c07340458aea 0x15fc2ee40738016) (w 0xbec1b0852f0b82 0x257407882f70e8e 0x1cc02d861f008a 0xc00484bf0966)))))) (q (q (q (q (q (w 0x10a022c30b0aea 0x242598045003a 0xe2ba830b0006 0x8e403982b106e9) (w 0xc144ae821f0bf6 0x3cc2ba861f0206 0x22a004c30b0006 0xbe41b082bd07de)) (q (w 0x15d417b836f06ea 0x24185800301e6 0x1cc1f38836803b 0xac42fd81048087) (w 0xc2c021801c808b 0x762ba8003008a 0x16d439086051051 0xc7a021c7c90fa6))) (q (q (w 0x3cc2ba80450bfa 0x10a039c30b0006 0xd92021c3730302 0xdec2fe8073150e) (w 0xc0798045003a 0x202a039c30b0aea 0x1af4091810f1562 0x1f4402785130e8a)) (q (w 0xcbc4b18364809f 0x226c0c5804e8117 0x1f4445287b11072 0x89c051404f8fde) (w 0x22c02780430662 0x170c2de85c10afe 0x237c29781a704c6 0x20dc1e683f100e6)))) (q (q (q (w 0xaf4068848d08f6 0x1014383837b12ba 0x24022801d04aa 0xc2c30f800301e6) (w 0x1c52001c57500b6 0xc22e811d00b6 0x13643eb4003806a 0x1642004c8d91196)) (q (w 0xbc06f401d89be 0x183c0f780de806b 0x22044f9889a8087 0x13e276877a808b) (w 0x1ce59182ab0f89 0xe942d684e50461 0xdaa045c8d91196 0x124c2508ac90242))) (q (q (w 0x2a8a051c6d90836 0x1ebc3e1809b0ac6 0x1f44294861f0006 0x1ebc50b40ad8542) (w 0x187c29480ad0f92 0x285c2bb8140815b 0x2b434386b10b42 0xb443db86b30fa6)) (q (w 0xb0c16782cb01c6 0x1f0c2ae8aa28163 0x1f2415080030fa2 0xb0c05687cb0162) (w 0x1f4c16887b701c6 0x21c3cb40ad8d66 0x68c0c385410422 0x1fcc1e089830f6a))))) (q (q (q (q (w 0x1ac42d087d10c4a 0x126c26f86410542 0xb2c16782c30f8a 0x2b416887b701c6) (w 0x2c610086b30fa6 0x233410a82db0f69 0x1894320866d0f1e 0x172c2bb83c0818f)) (q (w 0x1ac42d080c70b56 0x1acc10087d30d0e 0x1f1416182cb01c6 0x2b605887c9015a) (w 0x2b605682a10fa1 0x1fc2058caa10135 0x196a05ac163016a 0x63408f40c7831a))) (q (q (w 0x5cc3b9817681b7 0x3a60d3809a81cf 0x25e275809702e1 0x26a079c16f0cdd) (w 0x46c3fe40ff83ca 0x1364492410190ea 0x416179809a8207 0x208a083c003111d)) (q (w 0x1db446c84e5074a 0x16602c809a821b 0x84208fc97f0715 0x15dc1ac41218486) (w 0x26a09bc2b5024b 0x4941e041418b06 0x49639a82f505f6 0xbec09281370ef5)))) (q (q (q (w 0xdbc39a837b05ea 0x2854066412586ea 0x5260b480cc826f 0x3320a6c36d04cd) (w 0x6942ac415d84ba 0x58e316838c82c3 0x6620b3c78d0199 0x162c47641698c0a)) (q (w 0x5ce2c489b082df 0x3320bbc49b04d1 0xc8404540d781ae 0x65631781b48117) (w 0xb6c3c383f906f1 0x26a0ccc0cd0c82 0x8f404d41a58476 0x6860d0809a834f))) (q (q (w 0x26a0dac2350135 0x91c04d41bf848a 0x76e2bb809a8387 0x26a0eec56b0135) (w 0x1ac04d41cd839a 0x1be037809a80d7 0x26a038c0710135 0x18404d406580ca)) (q (w 0x17602e809a80c3 0x26a0ebc1d70135 0x6ec04d41b7836e 0x68e0d1809a8377) (w 0x26a0d4c1a90135 0x73c04d406980d2 0x7460e8809a839f 0x26a0dcc1b90135))))))) (q (q (q (q (q (q (w 0x78c04d41df83be 0x7160e381c48137 0x43203bc1c700ed 0x2abc0fb410d8c52) (w 0x19fc050813f0dfe 0x1cd417d82f50356 0x9ec08e40a1824a 0x15cc49a81db024b)) (q (w 0x9ac0748534827f 0x71e0e1809a8357 0x24d20f1c5f30e8d 0x6ec2aa41e58542) (w 0x1d0c2ae814e83db 0x19e4268849b03da 0x70c22087310e66 0x16cc2298449089e))) (q (q (w 0xbe417b80a105f6 0x4fc1ba837b06de 0x79409281e503c6 0x5040378a9c827f) (w 0x76c30f853483c7 0x80607182fe83df 0x68c06d800f036e 0x26c1e687490eba)) (q (w 0xd8c2ca81e301fe 0x157439881ab00e2 0xbec17a80a10ab6 0xd9206dc73305ee) (w 0x233402b41e388be 0x3c14f81110ede 0x9340d585990402 0x1d0c1c5855d0e72)))) (q (q (q (w 0x18140d181bb036e 0xdd41bd82fb0142 0x7440f18731039a 0x73617a82f7039e) (w 0x24d430b846115fd 0x28432882f5039a 0x7441bd836f05f2 0xb9c144826c839b)) (q (w 0x74625c868705d2 0x31e14f84a3018d 0x196c0c381d90ff5 0x51a0ecc0a10c0a) (w 0x1bb416f8157051a 0x109c24681d9052e 0xf5c063800f01f2 0x1d7404781d10e92))) (q (q (w 0xdec0e1809b00d6 0x68c2cc859f05f2 0x7bc398852f039a 0xbd4001861f03b6) (w 0x284302865105f6 0x6aa007c11d04f6 0x7b43a1408f83b6 0x42ad81c301b6)) (q (w 0x1ccc17d813f0e72 0x79409282f7001e 0x2860db8540801f 0xb44063c27505be) (w 0x51e0e182e681b7 0xc60f2800f0061 0x1d1c0f2827f011d 0xbd417d8031001e))))) (q (q (q (q (w 0x55e18e8194811f 0x7c0cacb33011d 0x73603281948357 0x2140d380610185) (w 0x7460ed85cc810b 0x6520ecc67f1241 0x656032805903ae 0x220444d831d0031)) (q (w 0x13e277804e8033 0x70c34381db0ba5 0x2fa0f1c3e90b3e 0x119a01dc0c30076) (w 0x17f437b41ef80ca 0x6ec13a82730586 0x4443b688d91196 0x164047420f8c4a))) (q (q (w 0x7bc22d8a37025e 0x25fc075808e842f 0x4ba10fc12b14b2 0x6e413a422780b2) (w 0x8d6077808e8463 0x2cda11cc1bf01fd 0x6ec0e6423b877e 0x9c411081c4847b)) (q (w 0x24b2110c2591666 0x73c06942418586 0x49c30f804703ae 0x16ec13a81b90df2) (w 0x55c274880305a2 0x150c00a836b0d9a 0x221c450885f063a 0x1db404588cb0002)))) (q (q (q (w 0x18a431a8777134a 0x229435988a70c0a 0x23dc2a840d38542 0x229400080d310f2) (w 0x229408e827b0542 0xb6c08e40d38542 0x190409b89390f0e 0xa8445286b3114e)) (q (w 0x394074828a826f 0x16c443813701a2 0x34c2af855d10f2 0x71a02dc2a1114a) (w 0x49c45580e98372 0x21e4038805b0fce 0x34c2ad855d0abe 0x83a02dc2a1114a))) (q (q (w 0x200c04d84e90ab6 0x9d417682d1034a 0x16c44f81bb0c0a 0xa8445286b3114e) (w 0x34c02c81cc81a7 0x49402d889f0376 0x49a02dc2a1114a 0x77404d40d380d6)) (q (w 0x18411c41258376 0x4de0e1895480c3 0x3a602e814101d1 0x2bca0e7c0030591) (w 0x23a0ebca3d0476 0x1e003800b001a 0x1a005c4ef0a39 0x110c3b180af069e)))))) (q (q (q (q (q (w 0x14941ce8006801b 0x2be22583dd0326 0x68c04381a70421 0x16403280308327) (w 0xef438280ba80cb 0x69c07f809b040e 0x96403240bb80d6 0x81e0358b00834f)) (q (w 0x2422107c05b1125 0x1f4a11cc13f00ca 0x157443c423b85ba 0x91e12f81f2848b) (w 0xb7a0c9c5a90325 0x28404d424d837e 0x1be0df806f049a 0x26e3da84ff0fa5))) (q (q (w 0x1c423281ad031d 0x8f40e340a18282 0x77429481af0376 0x6b611181c4831f) (w 0xc2111c1eb0389 0x22441982371522 0x1040d64031823a 0x79c0b983b08083)) (q (w 0x3f430f82528113 0x3e07e800e835b 0x5ca07ec0030f85 0x103a0f3c4bb099e) (w 0xdc1a642378376 0x8c201bc04700ca 0x2ccc032425185a2 0x7740dd81c704a7)))) (q (q (q (w 0x96e07a813e84ab 0x2b0209bc67f026d 0x9760e1813701b6 0x189430488290936) (w 0x17940f3825c84c7 0x233438d80b7082e 0x182431286350ede 0xc9c577425d89ba)) (q (w 0x1943cd85850276 0x974068812700d6 0x2b2c021802f026e 0x1dbc38d80b70a02) (w 0x1ddc3a08439141e 0x134430486250c6a 0x98c1eb850309ba 0x36a015c02b09be))) (q (q (w 0xac3db825d8386 0x38c126402b89be 0x5d4043812702aa 0x5d609b87b300d6) (w 0x1ddc3a08511079a 0x98e30486250c6a 0x5dc131822d0fa5 0x14341eb83cf091a)) (q (w 0x2dc0158a970a22 0x1ddc3a0876d11b2 0xae30486250c6a 0x8b626f825d0ffd) (w 0xb0c1268155024d 0x30c09b8891117e 0xf5c3d3806b037e 0x1f141168511079a))))) (q (q (q (q (w 0x1ddc46c87410056 0x182431286350eda 0x4dc441402b84fa 0x9743fe41558936) (w 0x554286422d89be 0x18d43bb8741045a 0xac43a86090c4a 0x2d635980b48057)) (q (w 0xed43bb87410a26 0x20343be87d482ab 0x27c19d82a2845b 0x1ac060823710e6) (w 0x19040f3409f8f66 0x13741da876f119a 0x70c04f41e789aa 0x1dbc46686b3045a))) (q (q (w 0xa9a04fc4df09a2 0x1f4c3db87970cfe 0x10c01781e7013e 0x5541e683d70a06) (w 0x1dbc38d80b71596 0xed43bb87410872 0x4c01584df09ba 0x1d9417440438856)) (q (w 0x6fc33f80c10036 0x1ed43cc87f100d6 0xf341eb83cf02ee 0x2a5c28889890a1a) (w 0x1ddc46c87410086 0x2dc31283b50eda 0x224200dc27d0056 0x1dbc466877d0d66)))) (q (q (q (w 0x1f8c30486250c6a 0x220a00dc02b0036 0x21d43f084ff0122 0x4fa00dc02b0036) (w 0x1ac419812701d6 0x9c412c82388057 0xac3d540438462 0x4fa015c1bb0372)) (q (w 0x3ac07a80df005e 0x96a017c60901a2 0x171405d409f81d6 0x1b1c0ba87b301c6) (w 0x4dc40681870086 0x2ee00d825d0936 0x141c01bc037024d 0x53c0ba40c189a2))) (q (q (w 0x14241e683d70386 0x10ac009802f0182 0xd4c4d2876f0e36 0x2ec1da87770e82) (w 0x70c16f402f8036 0x1f4c15b80bb815a 0x255c3e940c18936 0x3d605d8297056e)) (q (w 0x1e92017c02f0182 0xacc44181870326 0xb4407181010ffa 0x6c3e180b70086) (w 0x352017c27d005e 0xaec44880e3056e 0xb0c2468505117e 0x1e9c1e682068183))))))))) (q (q (q (q (q (q (q (q (w 0x69426f81870a12 0x30416880e30ffe 0x68c07f40c18086 0x6c06087c481ab) (w 0x1ddc3a0876d11b2 0x182401786250c6a 0x6dc34b402f84fa 0x40613a82df0183)) (q (w 0x1dbc46686b30459 0x4fe30486250c6a 0xb443d586610675 0x1240198549046e) (w 0xfdc2208317069a 0xa942ec841701be 0x1dbc38d803701a2 0x1ddc4d2876d1286))) (q (q (w 0x272019c6090c6a 0x4fc01984750556 0x1dbc38d85010c62 0x134430486250c6a) (w 0x141428384df09ba 0xbc21580130036 0xfdc330857c8027 0x8dc16882510f4a)) (q (w 0x1f843fe818d1322 0x1c6c26884df0026 0x182431286350ede 0x231a009c01b005e) (w 0x8c20b810b0482 0x1ac09380c301a2 0x8c359809a8047 0x1dbc38d8783037e)))) (q (q (q (w 0x14241e6876d11b2 0x189431a87770e82 0x1a5c55240238c12 0x694042814f05be) (w 0x95c0db808f03ee 0x21cc128827504b2 0x142401183cd05a2 0x18d43bb8741016a)) (q (w 0xbc00986090c4a 0x6ec0ff40138036 0x21cc12882750bfe 0x62c23a87d505a2) (w 0x18c40098119030a 0x4e017801b0a02 0x2244011c2d10201 0x1dbc0df88cd0efa))) (q (q (w 0x63431a87ff0f4e 0x4c3f186250306 0x4e304801b005e 0x27a00dc18f1009) (w 0xbe0e381270372 0x6e3fe855d0035 0x8f42c3867f0591 0xbc0718059034a)) (q (w 0x4c2ad849b0086 0x48401385328067 0xb22013c5a10346 0x8f426f886b026e) (w 0xb0c16880590036 0x156c0198043005e 0x77a019c6250026 0x6ec09280378356))))) (q (q (q (q (w 0x2b441782310386 0x4c2ad80330093 0xac2ae87a48067 0x734168801b030e) (w 0xbc021805900d6 0xae01980130ab6 0x14a455585410175 0x4c2ad802b105e)) (q (w 0x71c0d780368057 0xaa017c5290386 0x69c07f402b84fa 0x98400d819b10e6) (w 0x1acc164878d053e 0x156c211849d01ca 0x94c092401b8386 0x70c00d80338376))) (q (q (w 0x4c015855b0092 0x4f4073401b84fa 0x22240c782088057 0x4c00d88750aba) (w 0x16dc1ca80068027 0x6e2e985cb0bee 0x5ca01bc14d0ef5 0x187c028404983f2)) (q (w 0x80c01b405981f2 0x1fa407c87ca806f 0x27e2268104813b 0x6a05ac44f043d) (w 0x222200dc9710b3a 0x1f1206fc8af0936 0xa8437341059276 0x4860da8aae8217)))) (q (q (q (w 0x25c40ed864b0035 0x6e33f82190386 0x42e085861b091a 0x1fbc15b848d03b1) (w 0x2294085888f093a 0x23cc15f410b8542 0xfc0e3413f879e 0x10240e8403f8372)) (q (w 0x7840dd8311117a 0x51414881b70a5a 0x3c412c8b330a42 0x70c201803f03ca) (w 0xfe01281db0c3e 0x8c40ef81a301c5 0xee40e8414d8372 0xa443bd852d078a))) (q (q (w 0x96429081e1028a 0x7d40a681e501e2 0x76c012803f0882 0x36c201861f0006) (w 0x1fbc246888f0386 0x229445c849b0946 0x96150810b0dce 0x1fbc2548a6f111d)) (q (w 0x85401282dd1172 0x78c027403f804a 0x27c3738025007e 0x960128093004a) (w 0x79201fc0051015 0x14436f80ef12fe 0x223c35a840310b6 0x9408c848d0856)))))) (q (q (q (q (q (w 0x25a414a404f9172 0xb4443982750bf2 0x13c24e87ef056e 0x146452848d1172) (w 0x9421580050b45 0x87c02780511016 0x2294027849d0fde 0x4ac012404f804a)) (q (w 0x1fbc201805880a3 0x13c24d84a3111e 0x464246842b114a 0x7bc11a404f804a) (w 0x29ea02cc44f044e 0x223c25487ef044e 0x22e4227805100b2 0x24c012804f05ba))) (q (q (w 0x3fa012c2a1009e 0x2c7c33d404f80d2 0x70c00d81db0b3a 0xb8200dc61b0cfe) (w 0xb44028c2750182 0x1b4c040815280b3 0x137435f83d307ae 0xb43c4897d09aa)) (q (w 0xa7c306877d0c82 0x21b445880251102 0xb40a0804e805b 0x7dc00881a103f2) (w 0x96412b81b703ca 0x944168887304ea 0x1e34405402d8386 0x1acc45c818b005a)))) (q (q (q (w 0x1f443f780d9114a 0xe2403e8a6c809f 0x5440a982bf0272 0x1fcc35f88d9058e) (w 0x137c3c4877f0392 0xa7c3be86410c56 0x12fc259800680fb 0x2340d082108103)) (q (w 0x6dc12c8685011e 0x236118827504e2 0x18ac2d580b11159 0xb0c4358b1b013f) (w 0x234414b8599011a 0x70c26f8641158e 0xf5c12e880b030a 0x8fa058c8810f62))) (q (q (w 0x934161886b013e 0x27e12e880b09be 0x223c50c82c30119 0x27c0e180b10006) (w 0x137c32088d30b32 0x6143068ac7052e 0x97c012825d1016 0x6143068025158e)) (q (w 0x1acc45c825d1016 0x1b9c45287d1009e 0x17fc0208276809f 0x206a020c0630882) (w 0x1bbc003408d89e2 0x3204fc44b10de 0xcd2058c04f0d0e 0x83401d80bf0452))))) (q (q (q (q (w 0xb9c16880e30416 0xee34383f30d5e 0x814299871f01fd 0x76c07d80270b42) (w 0x8540e1868703c6 0x2c602782dd0162 0xfbc0a080af0c21 0x13c34381c30162)) (q (w 0x70c011404f8dce 0x8e02780051016 0x5fa057c48503c9 0x1444740418082) (w 0x4ac07780648163 0x216c08f40c1825e 0x1542078c42b0232 0x296404740fb88a6))) (q (q (w 0x352085c4530fba 0x6b405740d58282 0x46442d8ad5006e 0x18201bc4030856) (w 0x1ec40d080850b8a 0xb9c0c6808f04da 0x22e4128802d05be 0x1fbc07281c30046)) (q (w 0x21cc12b825905a2 0x8e02780051016 0x1ec40e2820b1521 0xb7c0b581f104da) (w 0x10435888b909a2 0x9d412b80230d66 0x1440582d110e6 0x22043f780f1111e)))) (q (q (q (w 0x229401b8023809e 0x17d4234402d809e 0x52c439820d040a 0xb444780051016) (w 0x13c452802305da 0x23401f40239102 0x34447804f089e 0x8e44080230d0e)) (q (w 0x24d2016c04f01f6 0x114c4bf83710442 0x42c065812a80c3 0x22e403e880b10e6) (w 0x18444780e50d66 0x944b087b1031a 0xcfc3f788b110da 0x22b4027802308a6))) (q (q (w 0x2aea016c8a5005a 0x1a0c4818abd0322 0x1142030c52708a6 0x114c3ce84550bf6) (w 0xb4030c061065a 0x27a016c04f0046 0x8c016804f017a 0x4240be893480fb)) (q (w 0xb41f7807d0a4e 0x8e027802308a6 0x4ec220806302f1 0x194093402d8816) (w 0x34401a8a7a80c7 0x3ac03240359162 0x9a03ec12f0256 0x195c14b86ed03b6))))))) (q (q (q (q (q (q (w 0x18340e189390f0e 0x1e2c1a940278c82 0x1a6c45f4085857e 0xb43d884d107ae) (w 0xd4093806500d6 0x223c315860d004e 0x22e432080850892 0x22040278023026e)) (q (w 0x1f02013c025115a 0x1ec4268808d87ae 0x49c032806b005a 0x195c3c28907006a) (w 0x9c16182df052e 0x1124447860d0386 0x4dc45c8641010a 0x22b4440804f0046))) (q (q (w 0x1124447803f004a 0x8a012c04f1102 0x96012804f00fa 0xb7c3d882970119) (w 0x134451186b10062 0x9d4020825704b2 0x22e432082d110e6 0x9401188810106)) (q (w 0xfc0278449111e 0x13c4408449111e 0x96011804f043e 0x9e39388331269) (w 0x8a012c0251149 0x940278453043e 0x96011804f016a 0x15940a58aab0a81)))) (q (q (q (w 0x8e01180250a52 0xb602780370049 0xb44478005009d 0x8e44080231016) (w 0x13c01180610049 0x4241178934805b 0xcb42b7802d043a 0x9401184530a4e)) (q (w 0x88c1394023809e 0xe6438f40258852 0x16840d180ff0a66 0x8a016c1eb034a) (w 0x62409140238542 0x2292018c7b10e2e 0x1c440f64035837a 0x40201bc1bb03ba))) (q (q (w 0x62c3f5403f8386 0xbfc3f7829f0946 0x6dc01f88b90c1a 0x1f4416881c304ea) (w 0xd437380231136 0xe241e78acc806b 0x54c2858139026a 0x22e414f84a302a2)) (q (w 0x48c025804d0036 0x43c458886d01b2 0x202c26d87d1030a 0x6e011889b006a) (w 0xadc26081210599 0x74201fc6b50cfe 0xf3414e86550b32 0x190400e85ab0172))))) (q (q (q (q (w 0x18342388adf13be 0x6c3f7803f1172 0x614087886d0386 0xd440584db0fa2) (w 0x223c011889b063a 0x1cec3c981490dce 0x1af435f871b119a 0x1cb439288cb130e)) (q (w 0x1f44456881f0032 0x226c01a880b09b6 0x89200cc0231102 0x3743af83bb12ea) (w 0x45c09186eb0e16 0xf543bf86b90e76 0x11c32083cb076e 0x7740dd81250c5a))) (q (q (w 0x43c458886d0386 0x202c26d87d1030a 0x183429d8881006a 0x226c00c86b31172) (w 0xc00cc6e70046 0x223c07080b28037 0x207c054860d0036 0x202c26d87d1021e)) (q (w 0x6e011889b006a 0x4940348b33101d 0x640e1801b0376 0x232c4e140198dce) (w 0x1fbc06c80310d72 0x43c45682150076 0x8c44d80351016 0x220400c88a50fa2)))) (q (q (q (w 0x146403a401b8386 0x49401d81df003e 0x70c00d81dd0376 0x6e3738019114a) (w 0x190408383f90191 0x8c44d82dd1172 0x6c0a086110b32 0x8543f781c30d0e)) (q (w 0x663738019114a 0x5ba00dc78b1261 0x10c40b183ad0526 0x243a08045085e) (w 0x1dfc3c388cb11b2 0x220443684a30efa 0x8c44d84d90c5a 0x7c2e487ee803f))) (q (q (w 0xacc21a40318032 0x101c353842702b2 0x12342e840358276 0x33c1eb85f5006a) (w 0x1ac203813b0f62 0x183407c803100ca 0x8c44d84d91102 0x6400f87ef0c82)) (q (w 0xc4235807c8063 0x64011801f0fde 0x58c0b740318a02 0x127c18e88d90012) (w 0x25f41db89df0e76 0xf5c0c3893103fa 0x2c2004c64109b6 0x243d8806b0b92)))))) (q (q (q (q (q (w 0xc4405801f0fde 0x8c44d886d1102 0x4ba018c60d0032 0x67c460403b85a6) (w 0x1364320803b0936 0x59c083403f8c5a 0x106011889b0fde 0xc419f8071007d)) (q (w 0x8c44d80190c1a 0x172444740318152 0x126c3168302807f 0x226c3068107008b) (w 0x2d4c3f7404b8046 0x126c251888f05a6 0x8c26c889a809b 0x11401f87ee809f))) (q (q (w 0x226c3068019003e 0x154c2bc403f8046 0x22b4030c31d0ac2 0xf5c35882ff0382) (w 0x6cc07387b1027a 0xb444f58275004e 0x1143f7888f01f2 0x11c3068019003e)) (q (w 0x8c44d804f007e 0x23740af404f9102 0x9c415980870586 0x24d412c802505da) (w 0x1ec407c805500be 0x11400487ef111e 0x183400c886d003e 0x202c011889b1102)))) (q (q (q (w 0x26025803f009e 0x1f740338a371269 0x24018401f825e 0xdfc09340098152) (w 0x33c2fa8034804b 0x19403584070276 0x223c3f780f9024e 0x64246849b0946)) (q (w 0x1ec403580248063 0x13640cc816b111e 0x6dc0e182ff0fde 0x6416882750372) (w 0x9605480231136 0x5b4493807b0155 0x1d8404482ef02c6 0x1aac46688cb11b2))) (q (q (w 0x1cf439d849f0e16 0x7f43f5813f0e8a 0x1ec41eb81871262 0x3e4093804700d6) (w 0x21b4320878d0fde 0x223c26d860d1162 0x22b440f8019000a 0x70c01980231136)) (q (w 0x220405480251016 0x982012c0190012 0xec018812701a2 0x29402040318032) (w 0x66c018880b01d2 0x2a40e1814101fe 0x64012833f00e2 0xc742b08976804b))))) (q (q (q (q (w 0x22b41eb80608063 0x9c0d981c10f62 0x27ac076827505fe 0x3e4093804705a2) (w 0x72c0fd8232804f 0x29c3bf86cf0caa 0x92c0d980770aa6 0xce2b0804704ea)) (q (w 0xb0c07180490261 0x1b74008819d0066 0x16bc38586d30d1e 0x13642b088210b5a) (w 0x1ec2008c6410c1a 0xb0c043899b0036 0x90c15982df02be 0x45400888ad05da))) (q (q (w 0x49c013880b0226 0x128c44787ef01f2 0x1234248849f0936 0x136431688b110da) (w 0x2401288810152 0x46011889b0032 0x7a200dc5610aa5 0x1c343ac81f9050a)) (q (w 0x5bc2d882ed07fe 0x9d40d9801b115a 0x1d3c1a982c307a6 0x1d044cd8adf02c6) (w 0x195c3bf878711b2 0x2a430686410022 0x22c4436862d09b2 0x94011889b1102)))) (q (q (q (w 0x6e22f801e8023 0x7cc4e7816503a9 0x266c001888f01ae 0x1e1446588d9120e) (w 0x190402686570efe 0x21b426c80a90c1a 0x64011889b1162 0xe008833f0012)) (q (w 0x24c407c80d30f61 0x1e4c0028741111e 0xb0c168899b1016 0x2a414f87ef05be) (w 0xc14b80190386 0x8c44d84d91102 0x4601388808013 0x3ca00fc2490f9d))) (q (q (w 0x9626c83b70286 0x2364055816d1335 0x1d1439d80250d56 0x14c1eb81871262) (w 0x44405801f0f62 0x56c0af813300f2 0x124424f888f01f2 0x22c4436848d0936)) (q (w 0x9632084d91102 0xb7c23581d3025d 0xb440a5801104ea 0x3ca008c5011136) (w 0x9e26c83b70362 0x21ac355816d0155 0xc456e8745004e 0x14c1eb81871262)))))))) (q (q (q (q (q (w 0x4cc03c801f0f62 0x223c07c815b02be 0x2204008880b000a 0x1fbc012864109b2) (w 0x2a414d829d053e 0xc14b862d0012 0x46011889b0032 0xb7c124802b0d61)) (q (w 0x21aa013c2d104ea 0x61c0188add0362 0x190426c805307ae 0x5cc2a188ac8057) (w 0x194c2cc85cd0aca 0x23344b98741022e 0x266c3c787910f26 0xb7c05f82c30792))) (q (q (w 0x1ec4124801f07c6 0x223c04083a10056 0x44013880b000a 0xa6c14e87ef004a) (w 0x2a43068641053e 0x21b431684d90012 0x220400182970032 0x30a004c0231136)) (q (w 0x1b41f88249003e 0x223c06b81870f62 0x21b4013880b0036 0xa5c011889b1162) (w 0x2a414f87ef0012 0x3a001c0190006 0x27ac031400981de 0x1403f400f81f2)))) (q (q (q (w 0x85c343888f028e 0x1600188a50032 0x460dc81db038d 0x282002c0051101) (w 0x229400c801b8d0e 0x229404980050006 0x17404740038006 0xa84001400580d2)) (q (w 0x224200cc27d0007 0x4c44a401f85ba 0x2212011c003113e 0x9600188870026) (w 0xae0dd81dd005d 0x1f1a017c0e300a1 0xae00c87cb0056 0x9bc01b833911a9))) (q (q (w 0x7740dd80ad024a 0x643e5842b0386 0x28a015c02b067e 0x1a5c00e87b50426) (w 0xb8c17087b7056e 0x23643a080ad00b2 0x164c3e4876d0eee 0x2dc3e9823b0cfe)) (q (w 0xac313855d0f9a 0xc600c81c30006 0x137c24780b901e9 0x1ed406d87b7003a) (w 0x640e180b70efa 0x1db446c876f119a 0x189c2ae86090c6a 0x173a00ec0030056))))) (q (q (q (q (w 0x166400580070b72 0x15c2218161091a 0xa7c3e281f112ae 0x1a1c3da809b05c2) (w 0x233400e87c9042a 0x14ec30486350ede 0xc01586270aba 0x2b411886510386)) (q (w 0x643e380310032 0x1f4c33f802e800f 0x640e1800703f2 0x15c3b887848017) (w 0x3fc01085330b32 0x99404781db0352 0x2c14e80ad0462 0x189c2ae86090386))) (q (q (w 0x7e400c80030056 0x1a1c0a34007800e 0x1db4056840d0f92 0x157430480070222) (w 0x9ec00c80030056 0x7c44340078006 0x1c04c80028017 0x1c00c80fc803b)) (q (w 0x3fc12c8004803f 0x1cc130819b10e6 0x1ed4251801f0f8a 0x6400387c30282) (w 0x743e4825d0386 0x1bc3cb40058032 0x1e340c387b5015a 0x137c00f81051342)))) (w 0x50430480050f6e 0x190432880070f86 0x6400e87c90006 0xb)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,983093),(2,684615866864017448),(3,10201145397),(4,117108257235078),(5,116556554829908),(6,140752589611221),(7,7859029134062951768104),(8,9127911464),(9,64987585124560023427915816),(10,4612231011162072358982),(11,1013427578130604118),(12,434201),(13,123708548259880),(17,569520125739493608946569486376),(18,67707668218673696745103400),(19,12617769117),(20,117658012614742),(22,8560325194677182898216),(30,7895769480027804713045),(33,7932955721946238459944),(45,123155570753623),(50,689131016530862120),(53,84122371432488),(56,110511187370024),(62,972863841442897960),(69,15237573621364877353039),(72,16979533896),(74,4237311746518375420279600279721436911402885135),(75,86441110967250403264249873),(78,8486461622547485261848),(90,123709487816857),(91,548888),(93,103364293885976),(96,972894627768475688),(98,15436054630),(99,104465417084968),(102,8322211925),(105,84122572824616),(106,905320293735661608),(111,9298194957618987671645),(113,1564844),(116,13489987624),(123,123703179010133),(125,118210990121000),(127,1044931881580167208),(129,4612231011163414650942),(134,4204022622071227701918622483582071036751454278),(136,1693419988130267223),(139,940940819941250617650820399181),(141,37783396443450692686331935),(142,52),(148,138552828133500),(160,15638011944),(167,6493816930426617053276),(171,1022627332334852472087108984872),(174,3763572688035064102965),(180,563016481257619550),(181,4612122919271846354961),(183,33551455035463848864268334),(189,8486515701484524347494),(192,126458199482487),(199,127008022667304),(202,128103373414440),(203,69521536635570077278822537),(219,11745419304),(220,11208286248),(223,11879456808),(225,1450024),(227,127554490007592),(230,747681659978039336),(231,9298194958170220077161),(235,8486475169636828897427),(237,1908776),(256,96768701595805),(263,123159664861280),(267,123709353566248),(274,115465919339363074147336270),(275,118757524561960),(277,14094852772111974023247),(290,8265042131474853978208),(291,12544222867120810598453),(295,124826203034163481707995218),(298,127003861098536),(304,37782326446705681499455508),(310,9298010295745312423989),(366,2072801),(453,8486470664937689784454),(518,15237479035876695269449),(519,1360031),(529,8486403079601895841820),(614,3547423),(639,4612231011162609066013),(672,12685000861),(673,1540287703517159497),(680,118760745934888),(827,118761685328007),(834,1425580),(857,253),(885,14942340130748496445506),(897,1720443782971244575),(909,3416405),(928,3514721),(935,1585320401323090000),(941,3006791),(958,1711436584387518493),(966,563003283292282909),(1077,37783285731459404239716384),(1109,8264848494286016135264),(1120,12618104422856248696854),(1125,3383639),(1126,3416445),(1132,3383679),(1147,977365238222061640),(1165,4612231010613658837065),(1176,12986944728737324982289),(1183,117658348167263),(1195,563016480854868028),(1231,12027736547755672788998),(1305,16443228326),(1322,1035945576267300947),(1344,954849988797194324),(1361,4612231011163414446111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2514247 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x6400282970175 0x1c0488002800b 0x9ec00c80050fa6 0x1e12a80058006) (w 0x1200cc0290009 0xb4136401d80fa 0xb9c174800d0512 0x70c34382dd0036)) (q (w 0x6400281db016a 0x63c44f400d800e 0x36002800d041e 0x5ea00cc0c10009) (w 0x10ac02d8007042e 0x360028003001a 0x1c6400dc2470cad 0x233400d401f8efe))) (q (q (w 0x126c00186090e36 0x86004812c8037 0x43200cc45f0031 0x5bc0db83191466) (w 0xb7c24684910a82 0x2743f481c3029e 0x23343a0877d022e 0xb0c3b787770436)) (q (w 0x1824081863502d2 0x19040028119016e 0x1c43d84d90006 0x2406987aa8057) (w 0x103c3f481b902d6 0xbe0028007001e 0x236438182c3018d 0x1ac3d589310e76)))) (q (q (q (w 0x49c26c8005000e 0x20143c68423013a 0x21ec01581c3005e 0xc00280070232) (w 0x34c3d2402b89b2 0x1f840dc816b0012 0x26002800f081e 0x23340b880970129)) (q (w 0x1e3c24f8491099a 0x1c0c43581f90f2a 0x61c06382c301c6 0x96406787a50266) (w 0x2dc032806b080e 0x3e40e1887d0232 0x243fe878d0fc2 0xc015891b09b2))) (q (q (w 0x1f8407c8127000a 0x246c00487fd0f1a 0x136400180050056 0x8607480208013) (w 0x85c10780190011 0x1400180070302 0x117c03880208013 0x18d43b6840d1106)) (q (w 0x3140e78217041e 0x182400286b30012 0x2600180070302 0x1ea416181bf018d) (w 0x200449f89311546 0x1d043be87e5001e 0x18d43b78777119a 0x60430488770aba))))) (q (q (q (q (w 0xa400388950006 0x1400c8009000a 0x3c359889c801f 0x93c00f40098012) (w 0x6614f8260801f 0x89200fc55d0819 0xe41a1899f0eb6 0x1e3c460874f0456)) (q (w 0x400d87250e7a 0x295406f815d09b2 0x1c0c0800d1112 0x190432880090006) (w 0x6dc06a8684801b 0x21d40388141038e 0x1448d81c30012 0x3a00dc00d0006))) (q (q (w 0x6c1fc80010936 0x1904001860909b2 0xb445404001801a 0x70c36582e702ae) (w 0x22c2a186eb0d0e 0x44400a876d1196 0x2dc304855d063a 0x3dc445800d0232)) (q (w 0xc0028001041e 0x154443a400d8012 0x3dc004800d11ee 0xc0028001041e) (w 0x44400f876c8003 0x33400580910aba 0x18240008129018a 0x600180070012)))) (q (q (q (w 0x157400e84ff0fc9 0x2214318887708d6 0x400b8007112a 0x9a005c0030012) (w 0x255c40087e5052e 0x46405b811b09fe 0xc01e8005041e 0x1f940728018801b)) (q (w 0x3540db819b0402 0x156c0e181c701fe 0xf40058071001a 0x22140018005002e) (w 0x4a2000c0010012 0x600480010d66 0x2600080fb0009 0x2e09380111155))) (q (q (w 0x14003819700c9 0x89c1c5400d8002 0x460978004801f 0x19dc03281d70399) (w 0x1400385510022 0x1c400640118002 0xb2006c005025e 0x10c00580e3032a)) (q (w 0x1acc45384ff0fce 0x113c22980250026 0x4421580050892 0x2e00180070002) (w 0x912007c449001d 0x2400780230026 0x10ac00380050006 0x32003c00b0002)))))) (w 0x140008007089e 0x8e800304f6 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h63 h64 h75 h80 h81 h91 h96 h114 h120 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2514247 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R u57 Z2080 57),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R Z270 u5 5),Z4111,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1449 21),(R u101 Z2311 101),(R u96 Z3306 96)⟩,⟨Z503,Z1727,Z2435,Z3652⟩,⟨Z779,Z1905,(R u120 Z2691 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4011,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),Z2165,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z344,Z4135,Z344,Z344⟩,(R Z1521 u32 32),Z2344,Z3337⟩,⟨(R u28 Z571 28),Z1782,(R Z2485 u80 80),Z3715⟩,⟨Z921,Z1958,(R u120 (R u114 Z2792 114) 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1222 96),(R (R Z2222 u75 75) u123 123),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z404 u80 80),Z1551,Z2374,Z3463⟩,⟨Z651,Z1819,Z2613,Z3762⟩,⟨(R u91 Z980 91),(R u101 Z1996 101),(R u120 Z2899 120),Z3927⟩⟩,⟨⟨⟨Z179,Z4086,Z179,Z179⟩,Z1313,Z2265,Z3206⟩,⟨Z475,(R u96 (R Z1654 u92 92) 96),(R u63 Z2394 63),Z3560⟩,⟨Z724,Z1865,Z2657,Z3825⟩,⟨(R Z1039 u92 92),(R u120 Z2045 120),(R u57 Z2921 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3976,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u121 Z2102 121),(R u57 Z2950 57)⟩,⟨⟨Z288,Z4117,Z288,Z288⟩,(R u85 Z1475 85),(R u101 Z2322 101),Z3317⟩,⟨Z509,Z1751,(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨Z788,(R u37 Z1909 37),(R u37 (R u21 Z2710 21) 37),Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),Z2169,(R u57 Z3002 57)⟩,⟨⟨Z374,Z4148,Z374,Z374⟩,Z1533,Z2348,Z3394⟩,⟨(R (R Z613 u75 75) u80 80),Z1797,(R u121 (R u114 Z2516 114) 121),Z3721⟩,⟨(R u114 Z925 114),(R u37 Z1962 37),(R u114 Z2797 114),Z3908⟩⟩,⟨⟨⟨Z148,Z4043,Z148,Z148⟩,(R u120 (R u96 Z1228 96) 120),Z2253,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u65 Z437 65),(R (R Z1574 u27 27) u32 32),Z2378,Z3501⟩,⟨Z671,Z1841,Z2618,Z3773⟩,⟨(R u28 Z1000 28),(R u101 Z2000 101),(R u120 Z2906 120),Z3931⟩⟩,⟨⟨⟨Z183,Z4093,Z183,Z183⟩,(R Z1337 u92 92),Z2269,Z3210⟩,⟨Z480,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u63 Z2401 63),Z3570⟩,⟨Z736,Z1870,(R u114 Z2676 114),Z3840⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2051 120),(R u57 Z2926 57),Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,Z3983,Z35,Z35⟩,Z1128,Z2117,(R u121 Z2973 121)⟩,⟨⟨(R Z298 u69 69),Z4122,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1490 85),Z2332,Z3322⟩,⟨Z521,(R u114 Z1755 114),(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨(R Z798 u32 32),(R u101 Z1932 101),(R u101 (R u85 Z2736 85) 101),Z3883⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4025,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1204 u32 32) u56 56),(R Z2193 u44 44),Z3052⟩,⟨⟨Z378,Z4156,Z378,Z378⟩,(R u96 Z1539 96),Z2361,Z3425⟩,⟨(R (R Z617 u80 80) u92 92),Z1801,(R u114 Z2589 114),Z3735⟩,⟨(R Z930 u81 81),(R u37 Z1972 37),(R Z2829 u56 56),Z3915⟩⟩,⟨⟨⟨Z159,Z4048,Z159,Z159⟩,(R u121 (R u91 Z1265 91) 121),Z2257,Z3158⟩,⟨Z459,(R u96 (R u91 Z1585 91) 96),Z2382,Z3515⟩,⟨Z694,Z1846,(R Z2641 u123 123),Z3787⟩,⟨Z1019,Z2020,(R u120 Z2910 120),Z3937⟩⟩,⟨⟨⟨Z187,Z4099,Z187,Z187⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2273,(R (R u63 Z3235 63) u64 64)⟩,⟨Z492,(R u37 (R u1 Z1677 1) 37),Z2415,Z3608⟩,⟨Z748,(R u101 Z1891 101),(R u120 Z2680 120),Z3860⟩,⟨(R u85 Z1066 85),(R u120 Z2056 120),(R u121 Z2932 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),(R Z2141 u44 44),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z331,Z4128,Z331,Z331⟩,Z1506,Z2340,Z3327⟩,⟨Z565,Z1770,Z2473,Z3707⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1937 101),Z2753,Z3896⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4031,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 (R u96 Z1217 96) 120),(R Z2217 u123 123),(R (R Z3101 u92 92) u123 123)⟩,⟨⟨Z386,Z4165,Z386,Z386⟩,Z1543,Z2368,Z3432⟩,⟨Z622,Z1813,(R u114 Z2593 114),Z3756⟩,⟨(R u91 Z970 91),(R u101 Z1986 101),(R Z2858 u127 127),Z3920⟩⟩,⟨⟨⟨Z175,Z4082,Z175,Z175⟩,(R u121 (R u91 Z1277 91) 121),Z2261,Z3183⟩,⟨Z471,(R u96 Z1636 96),(R u63 Z2388 63),Z3524⟩,⟨(R Z719 u80 80),Z1854,(R Z2646 u123 123),Z3820⟩,⟨Z1027,(R Z2034 u56 56),(R u57 Z2916 57),Z3943⟩⟩,⟨⟨⟨Z247,Z4105,Z247,Z247⟩,(R u28 Z1408 28),Z2299,Z3302⟩,⟨Z498,(R u101 (R u65 Z1703 65) 101),(R Z2431 u127 127),Z3620⟩,⟨(R (R Z772 u75 75) u80 80),(R u101 Z1896 101),(R u114 Z2687 114),Z3864⟩,⟨Z1076,(R u57 Z2067 57),(R u121 Z2941 121),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3972,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1105 85),(R u121 Z2093 121),Z2946⟩,⟨⟨Z284,Z4112,Z284,Z284⟩,(R u21 Z1458 21),(R u101 Z2313 101),(R u120 (R u96 Z3308 96) 120)⟩,⟨Z504,(R Z1735 u50 50),Z2437,Z3654⟩,⟨Z781,(R u37 Z1906 37),(R u120 Z2692 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4013,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1167 85),Z2166,(R u121 Z2982 121)⟩,⟨⟨(R Z349 u69 69),Z4136,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1527 96),Z2345,Z3339⟩,⟨(R Z587 u44 44),Z1785,(R Z2486 u80 80),Z3716⟩,⟨(R u114 Z922 114),(R u37 Z1959 37),(R u120 Z2793 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4039,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 (R u96 Z1223 96) 120),Z2250,(R u57 Z3111 57)⟩,⟨(R Z405 u80 80),Z1553,Z2375,Z3467⟩,⟨Z656,Z1824,Z2615,Z3763⟩,⟨(R u91 Z982 91),(R u101 Z1997 101),(R u120 Z2901 120),Z3928⟩⟩,⟨⟨⟨Z180,Z4089,Z180,Z180⟩,Z1331,Z2266,Z3207⟩,⟨Z477,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u63 Z2398 63),Z3564⟩,⟨Z727,Z1867,Z2667,Z3830⟩,⟨(R Z1040 u92 92),(R u120 Z2047 120),(R u57 Z2922 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3978,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1110 85),(R u121 Z2106 121),(R u57 Z2952 57)⟩,⟨⟨Z289,Z4118,Z289,Z289⟩,(R u85 Z1481 85),Z2325,Z3318⟩,⟨Z510,(R u114 Z1752 114),(R Z2457 u44 44),Z3665⟩,⟨Z790,(R u37 Z1910 37),(R u37 (R u21 Z2716 21) 37),Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2170,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z375,Z4149,Z375,Z375⟩,Z1536,Z2353,Z3399⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z1798,(R u114 Z2571 114),Z3722⟩,⟨(R u114 Z927 114),(R u37 Z1969 37),Z2806,Z3911⟩⟩,⟨⟨⟨Z150,Z4044,Z150,Z150⟩,Z1235,Z2254,(R u121 Z3137 121)⟩,⟨(R u65 Z440 65),(R u96 (R u91 Z1580 91) 96),Z2379,Z3505⟩,⟨Z674,(R Z1842 u44 44),Z2620,Z3774⟩,⟨Z1012,Z2009,(R u120 Z2907 120),Z3933⟩⟩,⟨⟨⟨Z184,Z4094,Z184,Z184⟩,(R Z1338 u92 92),Z2270,(R (R u63 Z3232 63) u64 64)⟩,⟨Z486,Z1659,(R u63 Z2402 63),Z3589⟩,⟨Z738,(R u37 (R Z1888 u5 5) 37),(R u114 Z2677 114),Z3854⟩,⟨(R u85 Z1060 85),Z2052,(R u57 Z2928 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3990,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R Z2138 u44 44),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z305,Z4124,Z305,Z305⟩,(R u85 Z1493 85),Z2333,Z3323⟩,⟨Z525,(R u114 Z1758 114),(R (R Z2461 u44 44) u64 64),Z3680⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1933 101),(R u101 (R u85 Z2742 85) 101),Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1206 u32 32) u56 56),(R Z2194 u44 44),(R u28 Z3061 28)⟩,⟨⟨Z379,Z4157,Z379,Z379⟩,(R u96 Z1540 96),Z2362,Z3427⟩,⟨Z618,Z1808,(R u114 Z2590 114),Z3737⟩,⟨Z936,(R u37 Z1974 37),(R u120 Z2838 120),Z3916⟩⟩,⟨⟨⟨Z160,Z4079,Z160,Z160⟩,(R u121 Z1268 121),Z2258,(R Z3179 u64 64)⟩,⟨Z463,(R u96 Z1587 96),Z2383,Z3517⟩,⟨Z697,Z1848,(R Z2642 u123 123),Z3789⟩,⟨Z1021,Z2022,(R u120 Z2911 120),Z3938⟩⟩,⟨⟨⟨Z188,Z4100,Z188,Z188⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2274,(R (R u63 Z3236 63) u64 64)⟩,⟨Z495,(R u37 (R u1 Z1678 1) 37),Z2421,Z3609⟩,⟨Z749,(R u101 Z1892 101),(R u120 (R u114 Z2684 114) 120),Z3861⟩,⟨(R u85 Z1068 85),(R u120 Z2057 120),(R u121 Z2933 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3999,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1144 21),(R Z2143 u44 44),(R u121 Z2978 121)⟩,⟨⟨Z332,Z4130,Z332,Z332⟩,Z1507,Z2341,Z3328⟩,⟨Z566,Z1771,Z2475,Z3708⟩,⟨Z883,(R u101 Z1938 101),(R (R Z2776 u50 50) u56 56),Z3897⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1219 96),(R (R Z2219 u75 75) u123 123),(R (R Z3102 u92 92) u123 123)⟩,⟨(R Z400 u80 80),Z1544,Z2371,Z3433⟩,⟨Z645,Z1814,Z2594,Z3758⟩,⟨(R u91 Z971 91),(R u101 Z1987 101),(R u120 Z2887 120),Z3922⟩⟩,⟨⟨⟨Z176,Z4083,Z176,Z176⟩,Z1288,Z2262,(R Z3184 u64 64)⟩,⟨Z472,(R u96 Z1641 96),Z2389,Z3525⟩,⟨(R Z720 u80 80),Z1855,Z2647,Z3821⟩,⟨Z1034,(R Z2035 u56 56),(R u57 Z2917 57),Z3944⟩⟩,⟨⟨⟨Z259,Z4107,Z259,Z259⟩,(R u28 Z1409 28),(R u101 Z2304 101),(R u96 Z3303 96)⟩,⟨Z499,(R u101 (R u65 Z1704 65) 101),(R Z2432 u127 127),Z3632⟩,⟨(R (R Z773 u75 75) u80 80),(R u101 Z1898 101),(R u114 Z2688 114),Z3866⟩,⟨(R u21 Z1080 21),(R u57 Z2070 57),(R u121 Z2942 121),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3974,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R u121 Z2096 121),(R u57 Z2947 57)⟩,⟨⟨Z285,Z4114,Z285,Z285⟩,(R u21 Z1461 21),(R u101 Z2316 101),(R u96 Z3309 96)⟩,⟨Z505,Z1749,Z2439,Z3658⟩,⟨Z784,(R u37 Z1907 37),Z2693,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),Z2167,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R Z352 u69 69),Z4138,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1529 96),Z2346,Z3341⟩,⟨Z606,Z1788,(R Z2487 u80 80),Z3718⟩,⟨Z923,(R u37 Z1960 37),(R u120 Z2794 120),Z3906⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4040,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1225 96),Z2251,(R u57 Z3112 57)⟩,⟨Z406,(R u63 Z1569 63),Z2376,Z3470⟩,⟨Z657,Z1830,Z2616,Z3764⟩,⟨(R Z985 u81 81),(R u101 Z1998 101),(R u120 Z2902 120),Z3929⟩⟩,⟨⟨⟨Z181,Z4090,Z181,Z181⟩,(R Z1335 u92 92),Z2267,Z3208⟩,⟨Z478,(R u96 (R Z1656 u80 80) 96),(R u63 Z2399 63),Z3566⟩,⟨Z730,Z1868,(R u120 (R u114 Z2674 114) 120),Z3833⟩,⟨(R Z1041 u92 92),Z2048,(R u57 Z2924 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3979,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),(R u121 Z2109 121),(R u57 Z2953 57)⟩,⟨⟨Z290,Z4119,Z290,Z290⟩,(R u85 Z1487 85),Z2329,Z3319⟩,⟨Z516,Z1753,(R (R Z2458 u44 44) u64 64),Z3666⟩,⟨Z792,(R u37 Z1911 37),(R u37 (R u21 Z2719 21) 37),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1188,(R Z2191 u44 44),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z376,Z4151,Z376,Z376⟩,(R u96 Z1537 96),Z2356,Z3412⟩,⟨(R (R Z615 u75 75) u92 92),Z1799,(R u114 Z2573 114),Z3724⟩,⟨(R u114 Z928 114),(R u37 Z1970 37),(R u63 Z2823 63),Z3912⟩⟩,⟨⟨⟨Z156,Z4045,Z156,Z156⟩,(R u57 Z1245 57),Z2255,(R u121 Z3138 121)⟩,⟨(R u65 Z441 65),(R u96 Z1582 96),Z2380,Z3506⟩,⟨Z677,(R Z1843 u44 44),Z2627,Z3784⟩,⟨Z1016,Z2011,(R u120 Z2908 120),Z3934⟩⟩,⟨⟨⟨Z185,Z4097,Z185,Z185⟩,(R Z1340 u92 92),Z2271,(R (R u63 Z3233 63) u64 64)⟩,⟨Z488,(R u37 (R u1 Z1666 1) 37),Z2409,Z3593⟩,⟨Z741,(R u101 Z1889 101),(R u120 Z2678 120),Z3858⟩,⟨(R u85 Z1062 85),(R u120 Z2053 120),(R u57 Z2929 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3993,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1131 21),(R Z2139 u44 44),(R u121 Z2975 121)⟩,⟨⟨Z308,Z4126,Z308,Z308⟩,Z1496,Z2335,Z3325⟩,⟨Z530,Z1760,Z2467,Z3689⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1934 101),(R u101 (R u85 Z2745 85) 101),Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4028,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1213 96),(R Z2195 u44 44),(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z383,Z4158,Z383,Z383⟩,(R u96 Z1541 96),Z2366,Z3428⟩,⟨Z619,Z1809,(R u114 Z2591 114),Z3739⟩,⟨(R Z957 u27 27),Z1983,(R u120 Z2839 120),Z3918⟩⟩,⟨⟨⟨Z172,Z4080,Z172,Z172⟩,(R u121 Z1271 121),Z2259,(R Z3180 u64 64)⟩,⟨Z466,(R u91 Z1596 91),(R u63 Z2385 63),Z3519⟩,⟨Z714,Z1849,(R Z2644 u123 123),Z3810⟩,⟨Z1022,Z2026,(R u57 Z2914 57),Z3940⟩⟩,⟨⟨⟨Z189,Z4103,Z189,Z189⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2275,(R u63 Z3237 63)⟩,⟨Z496,(R u101 (R u65 Z1692 65) 101),Z2426,Z3611⟩,⟨Z765,(R u101 Z1894 101),(R u120 (R u114 Z2685 114) 120),Z3862⟩,⟨(R u85 Z1073 85),Z2059,(R u121 Z2934 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4003,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),Z2154,(R u121 Z2979 121)⟩,⟨⟨Z334,Z4131,Z334,Z334⟩,Z1518,Z2342,Z3331⟩,⟨(R u28 Z568 28),Z1773,Z2482,Z3710⟩,⟨Z897,(R u101 Z1939 101),(R u120 (R u114 Z2790 114) 120),Z3898⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1220,(R (R Z2220 u75 75) u123 123),(R (R Z3103 u92 92) u123 123)⟩,⟨(R Z401 u80 80),Z1545,Z2372,Z3439⟩,⟨Z647,Z1817,Z2600,Z3759⟩,⟨Z972,(R u101 Z1988 101),(R u120 Z2888 120),Z3923⟩⟩,⟨⟨⟨Z177,Z4084,Z177,Z177⟩,Z1294,Z2263,Z3204⟩,⟨Z473,(R u96 Z1647 96),(R u63 Z2390 63),Z3545⟩,⟨(R Z721 u80 80),Z1857,Z2655,Z3823⟩,⟨(R Z1036 u92 92),Z2042,(R u57 Z2919 57),Z3947⟩⟩,⟨⟨⟨Z261,Z4108,Z261,Z261⟩,(R u28 Z1410 28),(R u101 Z2307 101),(R u120 Z3304 120)⟩,⟨Z500,Z1712,(R Z2433 u127 127),Z3644⟩,⟨(R Z774 u80 80),(R u101 Z1901 101),(R u114 Z2689 114),Z3868⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),(R u121 Z2943 121),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),(R u121 Z2100 121),(R u57 Z2949 57)⟩,⟨⟨Z287,Z4115,Z287,Z287⟩,Z1470,(R u101 Z2317 101),(R u120 (R u96 Z3310 96) 120)⟩,⟨Z506,(R u114 Z1750 114),Z2444,Z3661⟩,⟨Z786,(R u37 Z1908 37),Z2700,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),Z2168,(R u57 Z3001 57)⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,(R u96 Z1530 96),Z2347,Z3372⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z1796,(R Z2511 u50 50),Z3719⟩,⟨(R u114 Z924 114),(R u37 Z1961 37),(R u114 Z2796 114),Z3907⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,(R u120 (R u96 Z1226 96) 120),Z2252,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u1 Z408 1),(R u63 Z1573 63),Z2377,Z3471⟩,⟨(R Z670 u69 69),(R Z1839 u44 44),Z2617,Z3769⟩,⟨Z989,(R u101 Z1999 101),(R u120 Z2903 120),Z3930⟩⟩,⟨⟨⟨Z182,Z4092,Z182,Z182⟩,(R Z1336 u92 92),Z2268,Z3209⟩,⟨Z479,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2400,Z3569⟩,⟨Z735,Z1869,(R u114 Z2675 114),Z3835⟩,⟨(R u21 Z1046 21),(R u120 Z2049 120),(R u57 Z2925 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3981,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1112 85),Z2112,(R u57 Z2956 57)⟩,⟨⟨(R Z296 u69 69),Z4121,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1488 85),Z2330,Z3321⟩,⟨Z519,(R u114 Z1754 114),(R Z2459 u64 64),Z3668⟩,⟨Z795,(R u37 Z1915 37),(R u37 (R u21 Z2720 21) 37),Z3882⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,Z1194,(R Z2192 u44 44),(R u57 Z3013 57)⟩,⟨⟨Z377,Z4152,Z377,Z377⟩,(R u96 Z1538 96),Z2359,Z3424⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z1800,(R u114 Z2588 114),Z3733⟩,⟨(R u114 Z929 114),(R u37 Z1971 37),(R u63 Z2824 63),Z3913⟩⟩,⟨⟨⟨Z158,Z4047,Z158,Z158⟩,(R Z1256 u27 27),Z2256,(R Z3155 u127 127)⟩,⟨(R Z455 u75 75),(R u96 (R u91 Z1584 91) 96),Z2381,Z3508⟩,⟨Z693,(R Z1844 u44 44),Z2630,Z3786⟩,⟨Z1018,Z2016,(R u120 Z2909 120),Z3935⟩⟩,⟨⟨⟨Z186,Z4098,Z186,Z186⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2272,(R (R u63 Z3234 63) u64 64)⟩,⟨Z489,(R u37 (R u1 Z1672 1) 37),Z2413,Z3598⟩,⟨Z747,(R u101 Z1890 101),(R u120 Z2679 120),Z3859⟩,⟨(R u85 Z1064 85),(R u120 Z2054 120),(R u121 Z2931 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3995,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),(R Z2140 u44 44),(R u121 Z2976 121)⟩,⟨⟨Z309,Z4127,Z309,Z309⟩,Z1500,Z2336,Z3326⟩,⟨(R Z533 u27 27),Z1765,Z2472,Z3696⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1936 101),(R u101 (R u85 Z2746 85) 101),Z3895⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4029,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1216 96),Z2201,(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z385,Z4159,Z385,Z385⟩,(R u96 Z1542 96),Z2367,Z3430⟩,⟨Z621,Z1811,(R u114 Z2592 114),Z3746⟩,⟨(R u91 Z967 91),(R u101 Z1985 101),(R u120 Z2842 120),Z3919⟩⟩,⟨⟨⟨Z173,Z4081,Z173,Z173⟩,(R u121 (R u91 Z1274 91) 121),Z2260,(R Z3181 u64 64)⟩,⟨Z469,(R u96 Z1634 96),Z2387,Z3521⟩,⟨(R Z718 u80 80),Z1851,(R Z2645 u123 123),Z3816⟩,⟨Z1025,Z2029,(R u57 Z2915 57),Z3941⟩⟩,⟨⟨⟨Z190,Z4104,Z190,Z190⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2276,(R u120 Z3301 120)⟩,⟨Z497,(R u101 (R u65 Z1698 65) 101),(R Z2429 u127 127),Z3613⟩,⟨(R (R Z771 u75 75) u80 80),(R u101 Z1895 101),(R u120 (R u114 Z2686 114) 120),Z3863⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2064,(R u121 Z2939 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4006,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),Z2164,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z335,Z4134,Z335,Z335⟩,Z1519,Z2343,Z3333⟩,⟨Z570,Z1774,(R Z2484 u80 80),Z3713⟩,⟨Z920,(R u101 Z1940 101),(R u120 (R u114 Z2791 114) 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1221 120),(R (R Z2221 u75 75) u123 123),Z3105⟩,⟨(R Z403 u80 80),Z1546,Z2373,Z3458⟩,⟨Z648,Z1818,Z2606,Z3760⟩,⟨(R u91 Z979 91),(R u101 Z1995 101),(R u120 Z2895 120),Z3926⟩⟩,⟨⟨⟨Z178,Z4085,Z178,Z178⟩,(R u28 Z1300 28),Z2264,Z3205⟩,⟨Z474,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u63 Z2392 63),Z3546⟩,⟨(R Z723 u80 80),Z1859,Z2656,Z3824⟩,⟨(R Z1037 u92 92),(R u120 Z2043 120),(R u57 Z2920 57),Z3948⟩⟩,⟨⟨⟨Z262,Z4109,Z262,Z262⟩,(R u28 Z1414 28),(R u101 Z2310 101),(R u120 (R u96 Z3305 96) 120)⟩,⟨Z501,Z1723,(R Z2434 u127 127),Z3645⟩,⟨(R (R Z775 u75 75) u80 80),(R u101 (R Z1904 u69 69) 101),(R u120 Z2690 120),Z3873⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),(R u121 Z2944 121),Z3970⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
